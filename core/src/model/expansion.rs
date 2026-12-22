use super::{Id, Model, Outcome, Test, Value, Version};

struct Budget<'a> {
    model: &'a Model,
    remaining: usize,
}

impl Budget<'_> {
    fn value(&mut self, x: Id, depth: usize) -> Result<(), String> {
        if self.remaining == 0 || depth > 128 {
            return Err("expression expansion exceeds the proof budget".into());
        }
        self.remaining -= 1;
        match self.model.value(x) {
            Value::Read(v, _) => self.memory(v, depth + 1),
            Value::Element(k) => self.value(k, depth + 1),
            Value::Plus(a, b) | Value::Minus(a, b) => {
                self.value(a, depth + 1)?;
                self.value(b, depth + 1)
            }
            _ => Ok(()),
        }
    }
    fn memory(&mut self, mut v: Version, mut depth: usize) -> Result<(), String> {
        while let Some(store) = self.model.store(v) {
            depth += 1;
            self.value(store.value, depth)?;
            v = store.parent;
        }
        Ok(())
    }
    fn test(&mut self, t: Test) -> Result<(), String> {
        self.value(t.0, 0)?;
        self.value(t.2, 0)
    }
    fn visit(&mut self, out: &Outcome) -> Result<(), String> {
        match out {
            Outcome::Return(x, v) => {
                self.value(*x, 0)?;
                self.memory(*v, 0)
            }
            Outcome::Next(values) => values.iter().try_for_each(|&x| self.value(x, 0)),
            Outcome::Case(t, a, b) => {
                self.test(*t)?;
                self.visit(a)?;
                self.visit(b)
            }
            Outcome::Traverse {
                header,
                step,
                finish,
            } => {
                for &x in &header.initial {
                    self.value(x, 0)?;
                }
                for &t in &header.bounds {
                    self.test(t)?;
                }
                self.visit(step)?;
                self.visit(finish)
            }
        }
    }
}
impl Model {
    pub(super) fn check_expansion(&self) -> Result<(), String> {
        let mut budget = Budget {
            model: self,
            remaining: 131072,
        };
        for t in &self.requires {
            budget.test(*t)?;
        }
        for c in &self.checks {
            for t in &c.assumptions {
                budget.test(*t)?;
            }
            budget.test(c.goal)?;
        }
        budget.visit(&self.effect)
    }
}
