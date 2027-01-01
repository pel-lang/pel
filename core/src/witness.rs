use crate::flow::sample::Gap;
use crate::flow::SPILL;
use crate::model::*;
use crate::shade;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const SLOTS: usize = 512;
const CELLS: usize = 16;
const CANDIDATES: usize = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Slot {
    Register(usize),
    Memory(Region, u64),
}

const SEAT: usize = 32;

#[derive(Default)]
struct Point(BTreeMap<Slot, u64>, Option<Zeros>, Option<(Region, Region)>);

struct Zeros {
    fixed: bool,
    seen: RefCell<Vec<(Slot, u64)>>,
    work: Cell<usize>,
}

enum Probe {
    Missing(Slot),
    Unread(Region, u64, u64),
    Invalid,
}

impl Point {
    fn seen(&self, region: Region) -> Region {
        match self.2 {
            Some((h, g)) if g == region => h,
            _ => region,
        }
    }
    fn lookup(&self, slot: Slot) -> Result<u64, Probe> {
        match self.0.get(&slot) {
            Some(&n) => Ok(n),
            None if matches!(slot, Slot::Memory(..))
                && self.1.as_ref().is_some_and(|z| z.fixed) =>
            {
                Ok(0)
            }
            None => Err(Probe::Missing(slot)),
        }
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
            Gap::Byte(region, i) => Slot::Memory(self.seen(region), i),
            Gap::Cell(region, i, size) => return self.zero(self.seen(region), i, size),
            Gap::Invalid | Gap::Long(_) => return None,
        };
        self.lookup(slot).ok()
    }
    fn value<E>(&self, m: &Graph<E>, x: Id) -> Result<u64, Probe> {
        match m.value(x) {
            Value::Num(n) | Value::Variant(_, n) => Ok(n),
            Value::Argument(r) => self.lookup(Slot::Register(r)),
            Value::Read(Version::Entry, region, index, size) => {
                let i = self.value(m, index)?;
                let unit = m.signature.unit(region).stride;
                let count = match m.signature.known(region) {
                    Some(n) => n,
                    None => {
                        let count = m.signature.size(region);
                        let n = self.lookup(Slot::Register(count.slot))?;
                        count.value(n).ok_or(Probe::Invalid)?
                    }
                };
                let length = count.checked_mul(unit).ok_or(Probe::Invalid)?;
                if i > length || size.bytes() > length - i {
                    return Err(Probe::Invalid);
                }
                let region = self.seen(region);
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
                Gap::Byte(region, i) => Probe::Missing(Slot::Memory(self.seen(region), i)),
                Gap::Cell(region, i, size) => Probe::Unread(self.seen(region), i, size),
                Gap::Invalid | Gap::Long(_) => Probe::Invalid,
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
        let zeros = self.1.as_ref().filter(|zeros| !zeros.fixed);
        let seen = zeros.map(|zeros| zeros.seen.borrow().clone());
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
        self.arrange(m, m.signature.stack)
    }
    fn arrange<E>(&mut self, m: &Graph<E>, room: Option<u64>) -> bool {
        let size = |b: &Buffer| {
            let known = b.fixed.filter(|_| b.known);
            let found = || self.0.get(&Slot::Register(b.count().slot)).copied();
            let count = match known.or_else(found) {
                Some(n) if known.is_none() => match b.count().value(n) {
                    Some(n) => Some(n),
                    None => return None,
                },
                found => found,
            };
            count.map_or(Some(0), |n| n.checked_mul(b.unit.stride))
        };
        let mut all = m.signature.buffers.iter();
        if !all.all(|b| size(b).is_some_and(|n| n < LONGEST)) {
            return false;
        }
        let mut base = 0u64;
        let far = |b: &Buffer| b.region.0 >= DIRECT && b.region.0 < INPUTS;
        for b in m.signature.placed() {
            let known = b.fixed.filter(|_| b.known);
            let found = || self.0.get(&Slot::Register(b.count().slot)).copied();
            let found = || b.count().value(found().unwrap_or(0));
            let n = known.or_else(found).unwrap_or(0);
            let own = if far(b) && n == 0 { 0 } else { base };
            self.0.insert(Slot::Register(b.region.0), own);
            let size = n.checked_mul(b.unit.stride);
            let Some(next) = size.and_then(|n| base.checked_add(n)) else {
                return false;
            };
            base = next;
        }
        if let Some((h, g)) = self.2 {
            let own = self.0[&Slot::Register(h.0)];
            self.0.insert(Slot::Register(g.0), own);
        }
        if let Some(n) = room {
            let top = base.checked_add(n);
            let Some(top) = top.and_then(|n| n.checked_next_multiple_of(16)) else {
                return false;
            };
            self.0.insert(Slot::Register(31), top);
        }
        true
    }
    fn seat(&mut self, words: usize) -> Result<(), String> {
        let ends = self.0.keys().filter_map(|slot| match *slot {
            Slot::Memory(region, i) if !region.shade() => {
                Some(self.0[&Slot::Register(region.0)] + i + 1)
            }
            _ => None,
        });
        let fail = "not enough address space for the argument words";
        let end = ends
            .max()
            .unwrap_or(0)
            .checked_next_multiple_of(16)
            .ok_or(fail)?;
        let top = *self.0.entry(Slot::Register(31)).or_insert(end);
        top.checked_add(8 * words as u64).ok_or(fail)?;
        self.0.insert(Slot::Register(SEAT), top);
        for k in 0..words {
            let value = self.0.get(&Slot::Register(REGISTERS + k)).copied();
            let value = value.unwrap_or(0);
            for (i, byte) in value.to_le_bytes().into_iter().enumerate() {
                let slot = Slot::Memory(Region(SEAT), (8 * k + i) as u64);
                self.0.insert(slot, byte.into());
            }
        }
        Ok(())
    }
    fn function(&self, registers: bool) -> String {
        let seated = self.0.contains_key(&Slot::Register(SEAT));
        let mut result = "0".to_string();
        let mut put = |i: u64, v: u64| {
            if v > 0 {
                result = format!("(if j = {i} then {v} else {result})");
            }
        };
        for (&slot, &v) in &self.0 {
            match slot {
                Slot::Register(SEAT | SHADES..) => {}
                Slot::Register(REGISTERS..INPUTS) if seated => {}
                Slot::Register(r @ DIRECT..INPUTS) if registers => {
                    let low = 64 + 16 * (r - DIRECT) as u64;
                    let bytes = v.to_le_bytes().into_iter().zip(low..);
                    bytes.for_each(|(byte, i)| put(i, byte.into()));
                }
                Slot::Register(r) if registers => put(crate::arm::state_index(r) as u64, v),
                Slot::Memory(region, i) if !registers && !region.shade() => {
                    put(self.0[&Slot::Register(region.0)] + i, v);
                }
                _ => {}
            }
        }
        result
    }
}

impl Point {
    fn given<E>(m: &Graph<E>) -> Self {
        let buffers = m.signature.buffers.iter().filter_map(Buffer::length);
        let scalars = m.signature.scalars.iter().map(|s| s.slot);
        let slots = buffers.chain(scalars).map(|k| (Slot::Register(k), 0));
        Self::seed(&m.library.example, slots.collect())
    }
    fn seed(entries: &[Given], mut out: BTreeMap<Slot, u64>) -> Self {
        for own in entries {
            let Some((at, size)) = own.bytes else {
                out.insert(Slot::Register(own.slot), own.value);
                continue;
            };
            for k in 0..size.bytes() {
                let byte = own.value >> (8 * k) & 255;
                out.insert(Slot::Memory(Region(own.slot), at + k), byte);
            }
        }
        let zeros = Zeros {
            fixed: true,
            seen: RefCell::default(),
            work: Cell::new(1 << 25),
        };
        Self(out, Some(zeros), None)
    }
    fn ghosts(&self, signature: &Signature) -> Vec<String> {
        let mut all = BTreeMap::new();
        for b in signature.buffers.iter().filter(|b| b.shade()) {
            let bytes = self.0.iter().filter_map(|(slot, &v)| match *slot {
                Slot::Memory(region, i) if region == b.region && v > 0 => Some((i, v)),
                _ => None,
            });
            let text = bytes.fold("0".to_string(), |rest, (i, v)| {
                format!("(if j = {i} then {v} else {rest})")
            });
            all.insert(b.region.0, format!("\\j. {text}"));
            all.insert(b.region.length(), self.word(b.region.length()));
        }
        for s in signature.scalars.iter().filter(|s| s.shade()) {
            all.insert(s.slot, self.word(s.slot));
        }
        all.into_values().collect()
    }
    fn word(&self, slot: usize) -> String {
        let found = self.0.get(&Slot::Register(slot));
        found.copied().unwrap_or(0).to_string()
    }
}

impl Declaration {
    pub(crate) fn suggest(&mut self, callee: &Self, actual: impl Fn(usize) -> Option<usize>) {
        let library = &callee.library;
        if self.library.candidates.len() == CANDIDATES
            || library.example.is_empty() && library.candidates.is_empty()
        {
            return;
        }
        let mut places = BTreeMap::new();
        for from in callee.signature.real() {
            let Some(slot) = actual(from.region.0) else {
                continue;
            };
            let Some(to) = self.signature.real().find(|b| b.region.0 == slot) else {
                continue;
            };
            if from.unit != to.unit
                || from.known != to.known
                || from.fixed != to.fixed
                || from.sized.is_some()
                || to.sized.is_some()
                || from.access == Access::Write && to.access != Access::Write
            {
                continue;
            }
            if let Some(length) = from.length() {
                if actual(length) != to.length() {
                    continue;
                }
                places.insert(length, to.region.length());
            }
            places.insert(from.region.0, slot);
        }
        for from in &callee.signature.scalars {
            if let Some(slot) = actual(from.slot) {
                if !from.shade() && self.signature.scalar(slot) == Some(from.width) {
                    places.insert(from.slot, slot);
                }
            }
        }
        for example in std::iter::once(&library.example).chain(&library.candidates) {
            if self.library.candidates.len() == CANDIDATES {
                break;
            }
            if example.is_empty() || example.len() > SLOTS {
                continue;
            }
            let mut mapped = BTreeMap::new();
            let inputs = example.iter().map(|given| {
                let slot = *places.get(&given.slot)?;
                if mapped
                    .insert(slot, given.slot)
                    .is_some_and(|old| old != given.slot)
                    || self
                        .signature
                        .scalar(slot)
                        .is_some_and(|w| given.value > w.most(&self.enums))
                    || given.bytes.is_some_and(|(_, size)| size.bytes() > 8)
                {
                    return None;
                }
                Some(Given {
                    slot,
                    ..given.clone()
                })
            });
            if let Some(values) = inputs.collect::<Option<Vec<_>>>() {
                if !self.library.candidates.contains(&values) {
                    self.library.candidates.push(values);
                }
            }
        }
    }
}

enum Entry {
    Registers,
    Separate,
    Framed,
}

impl<E> Graph<E> {
    pub(crate) fn frame_witness(&self) -> Result<String, String> {
        self.prove_witness(
            None,
            ["frame_entry", "frame_possible", "asked"],
            0,
            Entry::Framed,
        )
    }

    pub(crate) fn witness(
        &self,
        label: &str,
        premise: &str,
        inputs: &str,
        words: usize,
    ) -> Result<String, String> {
        self.witness_with(None, [label, premise, inputs], words)
    }

    pub(crate) fn witness_with(
        &self,
        pair: Option<(usize, usize)>,
        names: [&str; 3],
        words: usize,
    ) -> Result<String, String> {
        self.prove_witness(pair, names, words, Entry::Registers)
    }

    pub(crate) fn incoming(&self, words: usize, separate: bool) -> Result<String, String> {
        let names = ["seated", crate::stacked::POSSIBLE, crate::stacked::ADMITTED];
        self.prove_witness(
            None,
            names,
            words,
            if separate {
                Entry::Separate
            } else {
                Entry::Registers
            },
        )
    }

    fn prove_witness(
        &self,
        pair: Option<(usize, usize)>,
        [label, premise, inputs]: [&str; 3],
        words: usize,
        entry: Entry,
    ) -> Result<String, String> {
        let pair = pair.map(|(h, g)| (Region(h), Region(g)));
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
        let mut point = Point(BTreeMap::new(), None, pair);
        for &Test(left, op, right) in &self.requires {
            if op != Cmp::Eq {
                continue;
            }
            for (a, b) in [(left, right), (right, left)] {
                if let (Value::Read(Version::Entry, region, index, size), Value::Num(n)) =
                    (self.value(a), self.value(b))
                {
                    if let Value::Num(i) = self.value(index) {
                        let own = point.seen(region);
                        for k in 0..size.bytes() {
                            point
                                .0
                                .insert(Slot::Memory(own, i + k), (n >> (k * 8)) & 255);
                        }
                    }
                }
            }
        }
        let start = point.0.clone();
        let example = &self.library.example;
        let mut found = if example.is_empty() || pair.is_some() {
            point.explore(self, &choices, &mut 8192)
        } else {
            point = Point::given(self);
            if point.next(self).is_err() || !point.allocate(self) {
                let read = |gap: &Gap| point.read(gap);
                let demand = self.library.demand.as_ref();
                let missed = demand.and_then(|d| d.missed(&read));
                return Err(match missed.and_then(|k| self.library.lines.get(k)) {
                    Some(line) => format!("line {line}: the example does not meet this condition"),
                    None => "the example does not meet the preconditions".into(),
                });
            }
            true
        };
        for (fixed, fuel) in [(true, 1 << 14), (false, 1 << 17)] {
            if !found {
                let zeros = Zeros {
                    fixed,
                    seen: RefCell::default(),
                    work: Cell::new(1 << 25),
                };
                point = Point(start.clone(), Some(zeros), pair);
                choices.extend(near(usize::MAX));
                found = point.explore(self, &choices, &mut fuel.clone());
            }
        }
        let mut suggested = false;
        if !found && pair.is_none() {
            for example in &self.library.candidates {
                point = Point::seed(example, start.clone());
                if point.explore(self, &choices, &mut 8192) {
                    found = true;
                    suggested = true;
                    break;
                }
            }
        }
        if !found {
            return Err(match pair {
                None => "no entry witness found for the preconditions".into(),
                Some((h, g)) => {
                    let name = |r: Region| {
                        self.signature
                            .buffers
                            .iter()
                            .find(|b| b.region == r)
                            .map_or("", |b| &b.name)
                    };
                    format!("no inputs found that meet the preconditions when '{}' and '{}' are the same memory: leave out 'same or apart' if they cannot be", name(h), name(g))
                }
            });
        }
        let far = self.signature.slots() > DIRECT;
        let seated = match words {
            0 if far => ", dget_def, lanes_def, slice_def".into(),
            0 => String::new(),
            _ => {
                format!(", bounded_def, admitted_def, lowered_def, {SPILL}, read_number, load_def")
            }
        };
        let memory = point.function(false);
        let demand = self.library.demand.as_ref();
        let reads = if point.1.is_some() && memory != "0"
            || point.1.is_none() && demand.is_some_and(|d| d.reads_words())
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
        let most = if self.library.example.is_empty() && !suggested {
            64
        } else {
            1024
        };
        let steps = match demand.map(|d| d.unrolled(&|gap| point.read(gap), &own, most)) {
            None => Default::default(),
            Some(steps) => steps.ok_or("the preconditions need too many steps of a recursive specification for an entry witness")?,
        };
        let (mut theorems, notes, unrolled) = steps;
        let plain = self.library.functions.iter();
        let plain =
            plain.filter(|(name, _)| !theorems.contains(&format!("theorem {own}{name}_first:")));
        let rules = plain.map(|(name, _)| format!(", {name}_def"));
        let rules = rules.chain(unrolled.iter().map(|name| format!(", {name}")));
        let mut rules = rules.collect::<String>();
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
                let counts = if demand.counts_zeros() {
                    write!(
                        theorems,
                        r#"theorem {own}length: !n x. alen n x =
  (if n = 0 then 0 else if x = 0 then 0 else 1 + alen (DIFF n 1) (DIV x 2))
proof
  apply num_induct
  {{ intro; simp [alen_def] }}
  {{ intro
    have prev "DIFF (SUC n) 1 = n" {{ rewrite [arith_suc_add]; diffs; arith }}
    have pos "~(SUC n = 0)" {{ rewrite [arith_suc_add]; arith }}
    simp [alen_def, prev, pos] }}
qed
theorem {own}reverse: !n b x a. arev n b x a =
  (if n = 0 then a else arev (DIFF n 1) b (DIV x b) (a * b + MOD x b))
proof
  apply num_induct
  {{ intro; simp [arev_def] }}
  {{ intro
    have prev "DIFF (SUC n) 1 = n" {{ rewrite [arith_suc_add]; diffs; arith }}
    have pos "~(SUC n = 0)" {{ rewrite [arith_suc_add]; arith }}
    simp [arev_def, prev, pos] }}
qed
"#
                    )
                    .unwrap();
                    rules.push_str(", aone_def, aclz_def, abits_def");
                    format!(", {own}length, {own}reverse")
                } else {
                    String::new()
                };
                let ops = format!("[and_byte, or_byte, xor_byte, anded_if, ored_if, xored_if, and_bit_def, or_bit_def, xor_bit_def{counts}]");
                let bits = format!("compute {ops}");
                let rest = match wide {
                    true => format!("intro; {{ arith | {{ reduce {ops} >> {{ arith | ifs >> {{ arith | simp }} | close }} }} | ifs >> {{ arith | simp }} | {{ simp{open} >> ifs >> simp }} | close }}"),
                    false => "intro; arith".to_string(),
                };
                for (name, places) in ranges {
                    tries.push_str(" | { intro1; ");
                    for n in &places {
                        let case = format!("{name} = {n}");
                        write!(tries, "cases \"{case}\" {{ have same \"{case}\" {{ assumption }}; rewrite [same]; simp{open} >> {bits} }} {{ ").unwrap();
                    }
                    tries.push_str(&rest);
                    tries.push_str(&" }".repeat(places.len() + 1));
                }
                write!(
                    tries,
                    " | {bits} | {{ rewrite [nnf_imp]; {bits} }} | {{ intro; close }}"
                )
                .unwrap();
                format!(" >> {{ conjs >> {{ assumption | arith | {{ simp{open} >> arith }} | {{ intro; {{ arith | absurd | {{ simp >> arith }} }} }}{tries} }} }}")
            }
        };
        if words > 0 {
            if matches!(entry, Entry::Separate)
                && self.signature.stack.is_none()
                && !point.arrange(self, Some(0))
            {
                return Err("no space above the buffers for incoming arguments".into());
            }
            point.seat(words)?;
        }
        let (regs, memory) = (point.function(true), point.function(false));
        let (mut ghosts, mut octets, mut bytes) = (String::new(), String::new(), String::new());
        for (k, value) in point.ghosts(&self.signature).iter().enumerate() {
            writeln!(ghosts, "  exists \"{value}\"").unwrap();
            if let Some(text) = value.strip_prefix("\\j. ") {
                writeln!(octets, "  have octets{k} \"!j. {text} < 256\" {{ intro; repeat {{ apply conditional_byte {{ simp }} }}; simp }}").unwrap();
                write!(bytes, ", octets{k}").unwrap();
            }
        }
        if !ghosts.is_empty() {
            bytes.push_str(", plain_start_def, ghosts_typed_def");
            let names = self.library.needs.iter().any(|n| shade::dark(n));
            let tests = self
                .requires
                .iter()
                .any(|&t| shade::dark(&self.predicate(t)));
            if names || tests {
                bytes.push_str(", ghosts_chosen_def");
            }
        }
        let (begin, end) = match entry {
            Entry::Framed => ("split\n  { ", " }\n  { intro; repeat { apply register_choice { simp [WORD_def] } }; simp [WORD_def] }"),
            _ => ("", ""),
        };
        Ok(format!(
            r#"{empty}{theorems}theorem {label}: {premise}
proof
{notes}  unfold [{premise}_def]
{ghosts}  exists "\j. {regs}"
  exists "\j. {memory}"
  have bytes_ok "!j. {memory} < 256" {{ intro; repeat {{ apply conditional_byte {{ simp }} }}; simp }}
{octets}  {begin}simp [{inputs}_def, permits_def, ordinary_def, separate_def, WORD_def, bytes_ok{bytes}{seated}{blank}{reads}{rules}]{close}{end}
qed

"#
        ))
    }
}
