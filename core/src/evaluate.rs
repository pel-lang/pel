use crate::model::*;

struct Evaluation<'a> {
    m: &'a Model,
    input: &'a [u8],
    args: &'a [u64],
    cache: Vec<Option<u64>>,
    cursor: u64,
    carried: Vec<u64>,
    bound: u64,
}

impl Evaluation<'_> {
    fn eval(&mut self, id: Id) -> Result<u64, String> {
        if let Some(x) = self.cache[id.0] {
            return Ok(x);
        }
        let x = match self.m.value(id) {
            Value::Num(x) | Value::Variant(_, x) => x,
            Value::Index => self.cursor,
            Value::Carried(k, _) => self.carried[k],
            Value::Bound => self.bound,
            Value::Element(index) => {
                let k = self.eval(index)?;
                *self.input.get(k as usize).ok_or("read outside range")? as u64
            }
            Value::Argument(1) if self.m.memory.is_some() => self.input.len() as u64,
            Value::Argument(i) => self.args[i - self.m.first_arg()],
            Value::Minus(a, b) => self
                .eval(a)?
                .checked_sub(self.eval(b)?)
                .ok_or("subtraction underflow")?,
            Value::Plus(a, b) => self
                .eval(a)?
                .checked_add(self.eval(b)?)
                .ok_or("addition overflow")?,
            Value::Read(mut version, index) => {
                let mut x = *self.input.get(index as usize).ok_or("read outside range")? as u64;
                while let Some(store) = self.m.store(version) {
                    if store.index == index {
                        x = self.eval(store.value)?;
                        break;
                    }
                    version = store.parent;
                }
                x
            }
        };
        self.cache[id.0] = Some(x);
        Ok(x)
    }
    fn holds(&mut self, conditions: &[Test]) -> Result<bool, String> {
        for &t in conditions {
            if !self.test(t)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    fn check(&mut self, phase: Phase) -> Result<(), String> {
        self.cache.fill(None);
        for check in self.m.checks.iter().filter(|c| c.phase == phase) {
            let valid = if let Some((lo, hi)) = check.range {
                if !self.holds(&check.assumptions[..check.assumptions.len() - 2])? {
                    continue;
                }
                let mut valid = true;
                for j in self.eval(lo)?..self.eval(hi)? {
                    self.cache.fill(None);
                    self.bound = j;
                    if !self.test(check.goal)? {
                        valid = false;
                        break;
                    }
                }
                valid
            } else {
                !self.holds(&check.assumptions)? || self.test(check.goal)?
            };
            if !valid {
                return Err(format!("line {}: {:?} failed", check.line, check.why));
            }
        }
        Ok(())
    }
    fn run(&mut self, mut path: &Outcome) -> Result<Option<(u64, Version)>, String> {
        loop {
            match path {
                Outcome::Next(items) => {
                    let cursor = self.eval(items[0])?;
                    if cursor <= self.cursor {
                        return Err("loop cursor did not advance".into());
                    }
                    let next = items[1..]
                        .iter()
                        .map(|&id| self.eval(id))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.cursor = cursor;
                    self.carried = next;
                    return Ok(None);
                }
                Outcome::Case(t, a, b) => path = if self.test(*t)? { a } else { b },
                Outcome::Return(x, v) => return Ok(Some((self.eval(*x)?, *v))),
                Outcome::Traverse {
                    header,
                    step,
                    finish,
                } => {
                    self.cursor = self.eval(header.initial[0])?;
                    self.carried = header.initial[1..]
                        .iter()
                        .map(|&id| self.eval(id))
                        .collect::<Result<Vec<_>, _>>()?;
                    while self.cursor < self.input.len() as u64 {
                        self.check(Phase::Step)?;
                        if let Some(answer) = self.run(step)? {
                            return Ok(Some(answer));
                        }
                    }
                    self.check(Phase::Finish)?;
                    path = finish;
                }
            }
        }
    }
    fn test(&mut self, t: Test) -> Result<bool, String> {
        Ok(t.1.test(self.eval(t.0)?, self.eval(t.2)?))
    }
}

impl Model {
    pub fn evaluate(&self, memory: &mut [u8], args: &[u64]) -> Result<u64, String> {
        if args.len() != self.args.len()
            || self
                .args
                .iter()
                .zip(args)
                .any(|(w, x)| self.limit(*w).is_some_and(|bound| *x >= bound))
        {
            return Err("incorrect scalar inputs".into());
        }
        let mut ev = Evaluation {
            m: self,
            input: memory,
            args,
            cache: vec![None; self.values.len()],
            cursor: 0,
            carried: Vec::new(),
            bound: 0,
        };
        for &pre in &self.requires {
            if !ev.test(pre)? {
                return Err("precondition failed".into());
            }
        }
        ev.check(Phase::Entry)?;
        let (result, v) = ev.run(&self.effect)?.ok_or("missing result")?;
        if self.limit(self.result).is_some_and(|n| result >= n) {
            return Err("return value outside its declared type".into());
        }
        let mut changes = Vec::new();
        for store in self.writes(v) {
            let b = u8::try_from(ev.eval(store.value)?).map_err(|_| "not a byte")?;
            changes.push((store.index as usize, b));
        }
        for (i, b) in changes {
            memory[i] = b;
        }
        Ok(result)
    }
}
