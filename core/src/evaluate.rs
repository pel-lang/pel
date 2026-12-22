use crate::model::*;

struct Evaluation<'a> {
    m: &'a Model,
    input: &'a [u8],
    heap: std::borrow::Cow<'a, [u8]>,
    words: [u64; 8],
    cache: Vec<Option<u64>>,
    cursor: u64,
    carried: Vec<u64>,
    bound: u64,
}

impl Evaluation<'_> {
    fn address(&mut self, region: Region, index: Id) -> Result<usize, String> {
        let offset = self.eval(index)?;
        if offset >= self.words[region.length()] {
            return Err("access outside range".into());
        }
        Ok((self.words[region.0] + offset) as usize)
    }
    fn eval(&mut self, id: Id) -> Result<u64, String> {
        if let Some(x) = self.cache[id.0] {
            return Ok(x);
        }
        let x = match self.m.value(id) {
            Value::Num(x) | Value::Variant(_, x) => x,
            Value::Index => self.cursor,
            Value::Carried(k, _) => self.carried[k],
            Value::Bound => self.bound,
            Value::Answer(_) => return Err("unbound result".into()),
            Value::Argument(i) => self.words[i],
            Value::Minus(a, b) => self
                .eval(a)?
                .checked_sub(self.eval(b)?)
                .ok_or("subtraction underflow")?,
            Value::Plus(a, b) => self
                .eval(a)?
                .checked_add(self.eval(b)?)
                .ok_or("addition overflow")?,
            Value::Read(mut version, region, index) => {
                let at = self.address(region, index)?;
                let mut x = if self.m.base(version) == Version::Loop {
                    self.heap[at]
                } else {
                    self.input[at]
                } as u64;
                while let Some(store) = self.m.store(version) {
                    if region == store.region && self.address(region, store.index)? == at {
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
            let valid = if let Some(Quantifier { lo, hi, guards }) = check.range {
                let split = check.assumptions.len() - guards;
                if !self.holds(&check.assumptions[..split - 2])? {
                    continue;
                }
                let mut valid = true;
                for j in self.eval(lo)?..self.eval(hi)? {
                    self.cache.fill(None);
                    self.bound = j;
                    if self.holds(&check.assumptions[split..])? && !self.test(check.goal)? {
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
    fn apply(&mut self, v: Version) -> Result<(), String> {
        let mut updates = Vec::new();
        for w in self.m.writes(v) {
            let i = self.address(w.region, w.index)?;
            let x = u8::try_from(self.eval(w.value)?).map_err(|_| "not a byte")?;
            updates.push((i, x));
        }
        for (i, x) in updates {
            self.heap.to_mut()[i] = x;
        }
        Ok(())
    }
    fn run(&mut self, mut path: &Outcome) -> Result<Option<(u64, Version)>, String> {
        loop {
            match path {
                Outcome::Next(items, v) => {
                    let cursor = self.eval(items[0])?;
                    if cursor <= self.cursor {
                        return Err("loop cursor did not advance".into());
                    }
                    let next = items[1..]
                        .iter()
                        .map(|&id| self.eval(id))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.apply(*v)?;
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
                    while self.cursor < self.words[header.length] {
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
        if self.signature.buffers.is_empty() {
            self.evaluate_in(memory, &[], args)
        } else {
            let all = 0..memory.len();
            self.evaluate_in(memory, std::slice::from_ref(&all), args)
        }
    }
    pub fn evaluate_in(
        &self,
        memory: &mut [u8],
        ranges: &[std::ops::Range<usize>],
        args: &[u64],
    ) -> Result<u64, String> {
        let buffers = &self.signature.buffers;
        if ranges.len() != buffers.len() || args.len() != self.signature.scalars.len() {
            return Err("incorrect argument count".into());
        }
        let mut words = [0; 8];
        for (a, &x) in self.signature.scalars.iter().zip(args) {
            if self.limit(a.width).is_some_and(|bound| x >= bound) {
                return Err("incorrect scalar input".into());
            }
            words[a.slot] = x;
        }
        for (i, (range, b)) in ranges.iter().zip(buffers).enumerate() {
            if range.start > range.end || range.end > memory.len() {
                return Err("invalid input range".into());
            }
            words[b.region.0] = range.start as u64;
            words[b.region.length()] = range.len() as u64;
            for (other, a) in ranges[..i].iter().zip(buffers) {
                if (b.access == Access::Write || a.access == Access::Write)
                    && range.start.max(other.start) < range.end.min(other.end)
                {
                    return Err("overlapping exclusive borrow".into());
                }
            }
        }
        let mut ev = Evaluation {
            m: self,
            input: memory,
            heap: std::borrow::Cow::Borrowed(memory),
            words,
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
        ev.apply(v)?;
        if let std::borrow::Cow::Owned(bytes) = ev.heap {
            memory.copy_from_slice(&bytes);
        }
        Ok(result)
    }
}
