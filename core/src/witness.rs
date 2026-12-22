use crate::model::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Slot {
    Register(usize),
    Memory(Region, u64),
}

#[derive(Default)]
struct Point(BTreeMap<Slot, u64>);

impl Point {
    fn value<E>(&self, m: &Graph<E>, x: Id) -> Result<Option<u64>, ()> {
        Ok(match m.value(x) {
            Value::Num(n) | Value::Variant(_, n) => Some(n),
            Value::Argument(r) => self.0.get(&Slot::Register(r)).copied(),
            Value::Read(Version::Entry, region, index) => {
                let Some(i) = self.value(m, index)? else {
                    return Ok(None);
                };
                if self
                    .0
                    .get(&Slot::Register(region.length()))
                    .is_some_and(|n| i >= *n)
                {
                    return Err(());
                }
                self.0.get(&Slot::Memory(region, i)).copied()
            }
            Value::Same(..)
            | Value::Decide(_)
            | Value::Reply
            | Value::Answer(_)
            | Value::Read(..)
            | Value::Bound
            | Value::Carried(..)
            | Value::Index => return Err(()),
            Value::Minus(a, b) => match (self.value(m, a)?, self.value(m, b)?) {
                (Some(a), Some(b)) => Some(a.checked_sub(b).ok_or(())?),
                _ => None,
            },
            Value::Plus(a, b) => match (self.value(m, a)?, self.value(m, b)?) {
                (Some(a), Some(b)) => Some(a.checked_add(b).ok_or(())?),
                _ => None,
            },
        })
    }
    fn valid<E>(&self, m: &Graph<E>) -> bool {
        m.requires
            .iter()
            .all(|t| match (self.value(m, t.0), self.value(m, t.2)) {
                (Err(_), _) | (_, Err(_)) => false,
                (Ok(Some(a)), Ok(Some(b))) => t.1.test(a, b),
                _ => true,
            })
    }
    fn explore<E>(
        &mut self,
        m: &Graph<E>,
        variables: &[(Slot, Width)],
        choices: &BTreeSet<u64>,
        fuel: &mut usize,
    ) -> bool {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        if !self.valid(m) {
            return false;
        }
        let Some(((slot, width), rest)) = variables.split_first() else {
            return self.allocate(m);
        };
        for &x in choices {
            if m.limit(*width).is_some_and(|bound| x >= bound) {
                break;
            }
            self.0.insert(*slot, x);
            if self.explore(m, rest, choices, fuel) {
                return true;
            }
            if *fuel == 0 {
                break;
            }
        }
        self.0.remove(slot);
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
            let Some(next) = base.checked_add(n) else {
                return false;
            };
            base = next;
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
        let mut variables = BTreeMap::new();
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
                Value::Argument(r) => {
                    variables.insert(
                        Slot::Register(r),
                        self.signature.scalar(r).unwrap_or(Width::Word),
                    );
                }
                Value::Read(Version::Entry, region, index) => {
                    let Value::Num(i) = self.value(index) else {
                        return Err("unsupported precondition read".into());
                    };
                    variables.insert(Slot::Register(region.length()), Width::Word);
                    variables.insert(Slot::Memory(region, i), Width::Byte);
                    choices.insert(i.saturating_add(1));
                }
                Value::Same(..)
                | Value::Decide(_)
                | Value::Reply
                | Value::Answer(_)
                | Value::Read(..)
                | Value::Bound
                | Value::Carried(..)
                | Value::Index => return Err("unsupported precondition read".into()),
                Value::Plus(a, b) | Value::Minus(a, b) => stack.extend([a, b]),
            }
        }
        let args = variables.into_iter().collect::<Vec<_>>();
        let mut point = Point::default();
        if args.len() > 64 || !point.explore(self, &args, &choices, &mut 8192) {
            return Err("no entry witness found for the preconditions".into());
        }
        let regs = point.function(true);
        let memory = point.function(false);
        Ok(format!(
            r#"theorem {label}: {premise}
proof
  unfold [{premise}_def]
  exists "\j. {regs}"
  exists "\j. {memory}"
  have bytes_ok "!j. {memory} < 256" {{ intro; repeat {{ apply conditional_byte {{ simp }} }}; simp }}
  simp [{inputs}_def, permits_def, ordinary_def, separate_def, WORD_def, bytes_ok]
qed

"#
        ))
    }
}
