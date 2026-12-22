use super::{Graph, Id, Model, Outcome, Test, Value, Version};

pub(super) struct Budget<'a, E> {
    model: &'a Graph<E>,
    remaining: usize,
}

impl<E> Budget<'_, E> {
    fn value(&mut self, x: Id, depth: usize) -> Result<(), String> {
        if self.remaining == 0 || depth > 128 {
            return Err("expression expansion exceeds the proof budget".into());
        }
        self.remaining -= 1;
        match self.model.value(x) {
            Value::Find(v, x) => {
                for _ in 0..2 {
                    self.value(v.start, depth + 1)?;
                    self.value(v.length, depth + 1)?;
                    self.memory(v.version, depth + 1)?;
                    self.value(x, depth + 1)?;
                }
                Ok(())
            }
            Value::Same(a, b) => {
                for v in [a, b] {
                    self.value(v.start, depth + 1)?;
                    self.value(v.length, depth + 1)?;
                    self.memory(v.version, depth + 1)?;
                }
                Ok(())
            }
            Value::And(Test(a, _, b), tail) => {
                self.value(a, depth + 1)?;
                self.value(b, depth + 1)?;
                self.value(tail, depth + 1)
            }
            Value::Decide(Test(a, _, b)) => {
                self.value(a, depth + 1)?;
                self.value(b, depth + 1)
            }
            Value::Read(v, _, k, _) => {
                self.value(k, depth + 1)?;
                self.memory(v, depth + 1)
            }
            Value::Plus(a, b) | Value::Minus(a, b) | Value::Times(a, b) => {
                self.value(a, depth + 1)?;
                self.value(b, depth + 1)
            }
            _ => Ok(()),
        }
    }
    fn memory(&mut self, mut v: Version, mut depth: usize) -> Result<(), String> {
        while let Some(store) = self.model.store(v) {
            depth += 1;
            self.value(store.index, depth)?;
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
            Outcome::Enter => Ok(()),
            Outcome::Resume(_, next) => self.visit(next),
            Outcome::Tail(args) => args.iter().try_for_each(|&x| self.value(x, 0)),
            Outcome::Return(x, v) => {
                self.value(*x, 0)?;
                self.memory(*v, 0)
            }
            Outcome::Next(values, v) => {
                self.memory(*v, 0)?;
                values.iter().try_for_each(|&x| self.value(x, 0))
            }
            Outcome::Case(t, a, b) => {
                self.test(*t)?;
                self.visit(a)?;
                self.visit(b)
            }
            Outcome::Traverse {
                entry,
                header,
                step,
                finish,
            } => {
                self.visit(entry)?;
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
impl<E> Graph<E> {
    pub(super) fn check_terms(&self) -> Result<Budget<'_, E>, String> {
        let mut budget = Budget {
            model: self,
            remaining: 131072,
        };
        if let Some(super::Reduction { rule, view, .. }) = &self.reduction {
            for (count, id) in rule.uses().into_iter().zip([view.start, view.length]) {
                for _ in 0..count {
                    budget.value(id, 0)?;
                }
            }
        }
        for t in &self.requires {
            budget.test(*t)?;
        }
        for c in self.checks.iter().chain(&self.laws) {
            for t in &c.assumptions {
                budget.test(*t)?;
            }
            budget.test(c.goal)?;
        }
        Ok(budget)
    }
}
impl Model {
    pub(super) fn check_expansion(&self) -> Result<(), String> {
        self.check_terms()?.visit(&self.effect)
    }
}
