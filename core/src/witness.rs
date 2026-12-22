use crate::model::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Slot {
    Register(usize),
    Memory(u64),
}

#[derive(Default)]
struct Point(BTreeMap<Slot, u64>);

impl Point {
    fn value(&self, m: &Model, x: Id) -> Result<Option<u64>, ()> {
        Ok(match m.value(x) {
            Value::Num(n) | Value::Variant(_, n) => Some(n),
            Value::Argument(r) => self.0.get(&Slot::Register(r)).copied(),
            Value::Read(Version(0), i) => {
                if self.0.get(&Slot::Register(1)).is_some_and(|n| i >= *n) {
                    return Err(());
                }
                self.0.get(&Slot::Memory(i)).copied()
            }
            Value::Read(_, _)
            | Value::Element(_)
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
    fn valid(&self, m: &Model) -> bool {
        m.requires
            .iter()
            .all(|t| match (self.value(m, t.0), self.value(m, t.2)) {
                (Err(_), _) | (_, Err(_)) => false,
                (Ok(Some(a)), Ok(Some(b))) => t.1.test(a, b),
                _ => true,
            })
    }
    fn explore(
        &mut self,
        m: &Model,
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
            return true;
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
    fn function(&self, registers: bool) -> String {
        let mut result = "0".to_string();
        for (&slot, &v) in &self.0 {
            if v == 0 {
                continue;
            }
            let i = match slot {
                Slot::Register(r) if registers => r as u64,
                Slot::Memory(i) if !registers => i,
                _ => continue,
            };
            result = format!("(if j = {i} then {v} else {result})");
        }
        result
    }
}

impl Model {
    pub fn witness(&self) -> Result<String, String> {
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
                        if self.memory.is_some() && r == 1 {
                            Width::Word
                        } else {
                            self.args[r - self.first_arg()]
                        },
                    );
                }
                Value::Read(Version(0), i) => {
                    variables.insert(Slot::Register(1), Width::Word);
                    variables.insert(Slot::Memory(i), Width::Byte);
                    choices.insert(i.saturating_add(1));
                }
                Value::Read(_, _)
                | Value::Element(_)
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
            r#"theorem inhabited: possible
proof
  unfold [possible_def]
  exists "\j. {regs}"
  exists "\j. {memory}"
  have bytes_ok "!j. {memory} < 256" {{ intro; repeat {{ apply conditional_byte {{ simp }} }}; simp }}
  simp [admitted_def, permits_def, ordinary_def, WORD_def, bytes_ok]
qed

"#
        ))
    }
}
