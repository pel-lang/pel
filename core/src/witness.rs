use crate::flow::sample::Gap;
use crate::model::*;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const SLOTS: usize = 512;
const CELLS: usize = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Slot {
    Register(usize),
    Memory(Region, u64),
}

#[derive(Default)]
struct Point(BTreeMap<Slot, u64>, Option<Zeros>);

struct Zeros {
    seen: RefCell<Vec<(Slot, u64)>>,
    work: Cell<usize>,
}

enum Probe {
    Missing(Slot),
    Unread(Region, u64, u64),
    Invalid,
}

impl Point {
    fn lookup(&self, slot: Slot) -> Result<u64, Probe> {
        self.0.get(&slot).copied().ok_or(Probe::Missing(slot))
    }
    fn zero(&self, region: Region, i: u64, size: u64) -> Option<u64> {
        let seen = &mut *self.1.as_ref()?.seen.borrow_mut();
        let cell = (Slot::Memory(region, i), size);
        seen.retain(|other| *other != cell);
        if seen.len() == CELLS {
            seen.remove(0);
        }
        seen.push(cell);
        Some(0)
    }
    fn read(&self, gap: &Gap) -> Option<u64> {
        let slot = match *gap {
            Gap::Argument(r) => Slot::Register(r),
            Gap::Byte(region, i) => Slot::Memory(region, i),
            Gap::Cell(region, i, size) => return self.zero(region, i, size),
            Gap::Invalid => return None,
        };
        self.0.get(&slot).copied()
    }
    fn value<E>(&self, m: &Graph<E>, x: Id) -> Result<u64, Probe> {
        match m.value(x) {
            Value::Num(n) | Value::Variant(_, n) => Ok(n),
            Value::Argument(r) => self.lookup(Slot::Register(r)),
            Value::Read(Version::Entry, region, index, size) => {
                let i = self.value(m, index)?;
                let unit = m.signature.unit(region).stride;
                let count = self.lookup(Slot::Register(region.length()))?;
                let length = count.checked_mul(unit).ok_or(Probe::Invalid)?;
                if i > length || size.bytes() > length - i {
                    return Err(Probe::Invalid);
                }
                let known = |k| self.0.contains_key(&Slot::Memory(region, i + k));
                if !(0..size.bytes()).any(known) {
                    let zero = self.zero(region, i, size.bytes());
                    return zero.ok_or(Probe::Unread(region, i, size.bytes()));
                }
                let mut value = 0;
                for k in 0..size.bytes() {
                    let byte = self.lookup(Slot::Memory(region, i + k))?;
                    value |= byte << (8 * k);
                }
                Ok(value)
            }
            Value::Minus(a, b) => self
                .value(m, a)?
                .checked_sub(self.value(m, b)?)
                .ok_or(Probe::Invalid),
            Value::Times(a, b) => self
                .value(m, a)?
                .checked_mul(self.value(m, b)?)
                .ok_or(Probe::Invalid),
            Value::Plus(a, b) => self
                .value(m, a)?
                .checked_add(self.value(m, b)?)
                .ok_or(Probe::Invalid),
            _ => Err(Probe::Invalid),
        }
    }
    fn forget(&self) {
        if let Some(zeros) = &self.1 {
            zeros.seen.borrow_mut().clear();
        }
    }
    fn next<E>(&self, m: &Graph<E>) -> Result<(), Probe> {
        let mut missing = None;
        for &Test(a, op, b) in &m.requires {
            self.forget();
            match (self.value(m, a), self.value(m, b)) {
                (Ok(x), Ok(y)) if op.test(x, y) => {}
                (Err(Probe::Invalid), _) | (_, Err(Probe::Invalid)) | (Ok(_), Ok(_)) => {
                    return Err(Probe::Invalid)
                }
                (left, right) => {
                    for result in [left, right] {
                        let found = match result {
                            Err(Probe::Missing(slot)) => (slot, 1),
                            Err(Probe::Unread(region, i, size)) => (Slot::Memory(region, i), size),
                            _ => continue,
                        };
                        missing = Some(found.min(missing.unwrap_or(found)));
                    }
                }
            }
        }
        if let (None, Some(demand)) = (missing, &m.library.demand) {
            let read = |gap: &Gap| self.read(gap);
            let found = match &self.1 {
                None => demand.holds(&read),
                Some(zeros) => demand.fits(&read, &|| self.forget(), &zeros.work),
            };
            return found.map_err(|gap| match gap {
                Gap::Argument(r) => Probe::Missing(Slot::Register(r)),
                Gap::Byte(region, i) => Probe::Missing(Slot::Memory(region, i)),
                Gap::Cell(region, i, size) => Probe::Unread(region, i, size),
                Gap::Invalid => Probe::Invalid,
            });
        }
        match missing {
            None => Ok(()),
            Some((slot, 1)) => Err(Probe::Missing(slot)),
            Some((Slot::Memory(region, i), size)) => Err(Probe::Unread(region, i, size)),
            Some((slot, _)) => Err(Probe::Missing(slot)),
        }
    }
    fn explore<E>(&mut self, m: &Graph<E>, choices: &BTreeSet<u64>, fuel: &mut usize) -> bool {
        if *fuel == 0 || self.0.len() > SLOTS {
            return false;
        }
        *fuel -= 1;
        let (slot, size) = match self.next(m) {
            Ok(()) => return self.allocate(m),
            Err(Probe::Invalid) => return self.repair(m, choices, fuel),
            Err(Probe::Missing(slot)) => (slot, 1),
            Err(Probe::Unread(region, i, size)) => (Slot::Memory(region, i), size),
        };
        let slots = match slot {
            Slot::Register(_) => vec![slot],
            Slot::Memory(region, i) => (i..i + size).map(|i| Slot::Memory(region, i)).collect(),
        };
        self.fill(m, choices, fuel, &slots)
    }
    fn repair<E>(&mut self, m: &Graph<E>, choices: &BTreeSet<u64>, fuel: &mut usize) -> bool {
        let seen = self.1.as_ref().map(|zeros| zeros.seen.borrow().clone());
        seen.into_iter().flatten().rev().any(|(slot, size)| {
            let Slot::Memory(region, i) = slot else {
                return false;
            };
            let slots = (i..i + size).map(|i| Slot::Memory(region, i));
            self.fill(m, choices, fuel, &slots.collect::<Vec<_>>())
        })
    }
    fn fill<E>(
        &mut self,
        m: &Graph<E>,
        choices: &BTreeSet<u64>,
        fuel: &mut usize,
        slots: &[Slot],
    ) -> bool {
        let bound = match slots[0] {
            Slot::Register(i) => m.limit(m.signature.scalar(i).unwrap_or(Width::Word)),
            Slot::Memory(..) => 1u64.checked_shl(8 * slots.len() as u32),
        };
        for &x in choices {
            if bound.is_some_and(|bound| x >= bound) {
                break;
            }
            match slots[..] {
                [slot] => _ = self.0.insert(slot, x),
                _ => {
                    for (k, &slot) in slots.iter().enumerate() {
                        self.0.insert(slot, x >> (8 * k) & 255);
                    }
                }
            }
            if self.explore(m, choices, fuel) {
                return true;
            }
            if *fuel == 0 {
                break;
            }
        }
        for slot in slots {
            self.0.remove(slot);
        }
        false
    }
    fn allocate<E>(&mut self, m: &Graph<E>) -> bool {
        let mut base = 0u64;
        for b in &m.signature.buffers {
            let n = self
                .0
                .get(&Slot::Register(b.region.length()))
                .copied()
                .unwrap_or(0);
            self.0.insert(Slot::Register(b.region.0), base);
            let size = n.checked_mul(b.unit.stride);
            let Some(next) = size.and_then(|n| base.checked_add(n)) else {
                return false;
            };
            base = next;
        }
        if let Some(n) = m.signature.stack {
            let top = base.checked_add(n);
            let Some(top) = top.and_then(|n| n.checked_next_multiple_of(16)) else {
                return false;
            };
            self.0.insert(Slot::Register(31), top);
        }
        true
    }
    fn function(&self, registers: bool) -> String {
        let mut result = "0".to_string();
        for (&slot, &v) in &self.0 {
            if v == 0 {
                continue;
            }
            let i = match slot {
                Slot::Register(r) if registers => r as u64,
                Slot::Memory(region, i) if !registers => self.0[&Slot::Register(region.0)] + i,
                _ => continue,
            };
            result = format!("(if j = {i} then {v} else {result})");
        }
        result
    }
}

impl<E> Graph<E> {
    pub(crate) fn witness(
        &self,
        label: &str,
        premise: &str,
        inputs: &str,
    ) -> Result<String, String> {
        let mut choices = BTreeSet::from([0, 1, 255, u64::MAX]);
        let near = |most| {
            let all = self.library.demand.iter().flat_map(|d| d.numbers(most));
            all.flat_map(|n| [n.saturating_sub(1), n, n.saturating_add(1)])
                .collect::<Vec<_>>()
        };
        choices.extend(near(64));
        let mut seen = BTreeSet::new();
        let mut stack = self
            .requires
            .iter()
            .flat_map(|t| [t.0, t.2])
            .collect::<Vec<_>>();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            match self.value(id) {
                Value::Num(x) | Value::Variant(_, x) => {
                    choices.extend([x.saturating_sub(1), x, x.saturating_add(1)]);
                }
                Value::Argument(_) => {}
                Value::Read(Version::Entry, _, index, size) => {
                    if let Value::Num(i) = self.value(index) {
                        let end = i
                            .checked_add(size.bytes())
                            .ok_or("precondition read overflows the address space")?;
                        choices.insert(end);
                    } else {
                        stack.push(index);
                        choices.insert(size.bytes());
                    }
                }
                Value::Same(..)
                | Value::Find(..)
                | Value::Decide(_)
                | Value::And(..)
                | Value::Reply
                | Value::Answer(_)
                | Value::Decoded
                | Value::Read(..)
                | Value::Bound
                | Value::Carried(..)
                | Value::Index => return Err("unsupported precondition read".into()),
                Value::Plus(a, b) | Value::Minus(a, b) | Value::Times(a, b) => stack.extend([a, b]),
            }
        }
        let mut point = Point::default();
        for &Test(left, op, right) in &self.requires {
            if op != Cmp::Eq {
                continue;
            }
            for (a, b) in [(left, right), (right, left)] {
                if let (Value::Read(Version::Entry, region, index, size), Value::Num(n)) =
                    (self.value(a), self.value(b))
                {
                    if let Value::Num(i) = self.value(index) {
                        for k in 0..size.bytes() {
                            point
                                .0
                                .insert(Slot::Memory(region, i + k), (n >> (k * 8)) & 255);
                        }
                    }
                }
            }
        }
        let start = point.0.clone();
        let found = point.explore(self, &choices, &mut 8192) || {
            let zeros = Zeros {
                seen: RefCell::default(),
                work: Cell::new(1 << 25),
            };
            point = Point(start, Some(zeros));
            choices.extend(near(usize::MAX));
            point.explore(self, &choices, &mut (1 << 17))
        };
        if !found {
            return Err("no entry witness found for the preconditions".into());
        }
        let regs = point.function(true);
        let memory = point.function(false);
        let reads = if point.1.is_some() && memory != "0"
            || seen.iter().any(
                |&id| matches!(self.value(id), Value::Read(_, _, _, size) if size != Size::Byte),
            ) {
            ", read_number, load_def"
        } else {
            ""
        };
        let own = format!("{label}_");
        let (empty, blank) = match point.1.is_some() && memory == "0" {
            false => (String::new(), String::new()),
            true => (
                format!("theorem {own}empty: !n a. load n (\\j. 0) a = 0\nproof apply num_induct >> intro >> simp [load_def] qed\n\n"),
                format!(", {own}empty"),
            ),
        };
        let demand = self.library.demand.as_ref();
        let steps = match demand.map(|d| d.unrolled(&|gap| point.read(gap), &own)) {
            None => Default::default(),
            Some(steps) => steps.ok_or("the preconditions need too many steps of a recursive specification for an entry witness")?,
        };
        let (theorems, notes, unrolled) = steps;
        let plain = self.library.functions.iter();
        let plain =
            plain.filter(|(name, _)| !theorems.contains(&format!("theorem {own}{name}_first:")));
        let rules = plain.map(|(name, _)| format!(", {name}_def"));
        let rules = rules.chain(unrolled.iter().map(|name| format!(", {name}")));
        let rules = rules.collect::<String>();
        let close = match &self.library.demand {
            None => String::new(),
            Some(demand) => {
                let open = " [read_number, load_def]";
                let mut tries = String::new();
                let read = |gap: &Gap| point.read(gap);
                let wide = point.1.is_some();
                let ranges = match wide {
                    true => demand.special(&read),
                    false => {
                        let all = demand.ranges(&read).into_iter();
                        all.map(|(name, last)| (name, (0..last).collect()))
                            .collect()
                    }
                };
                let rest = match wide {
                    true => format!("intro; {{ arith | ifs >> {{ arith | simp }} | {{ simp{open} >> ifs >> simp }} }}"),
                    false => "intro; arith".to_string(),
                };
                for (name, places) in ranges {
                    tries.push_str(" | { intro1; ");
                    for n in &places {
                        let case = format!("{name} = {n}");
                        write!(tries, "cases \"{case}\" {{ have same \"{case}\" {{ assumption }}; rewrite [same]; simp{open} }} {{ ").unwrap();
                    }
                    tries.push_str(&rest);
                    tries.push_str(&" }".repeat(places.len() + 1));
                }
                tries.push_str(" | compute [and_byte, or_byte, xor_byte, anded_if, ored_if, xored_if, and_bit_def, or_bit_def, xor_bit_def]");
                format!(" >> {{ conjs >> {{ assumption | arith | {{ simp{open} >> arith }} | {{ intro; {{ arith | absurd | {{ simp >> arith }} }} }}{tries} }} }}")
            }
        };
        Ok(format!(
            r#"{empty}{theorems}theorem {label}: {premise}
proof
{notes}  unfold [{premise}_def]
  exists "\j. {regs}"
  exists "\j. {memory}"
  have bytes_ok "!j. {memory} < 256" {{ intro; repeat {{ apply conditional_byte {{ simp }} }}; simp }}
  simp [{inputs}_def, permits_def, ordinary_def, separate_def, WORD_def, bytes_ok{blank}{reads}{rules}]{close}
qed

"#
        ))
    }
}
