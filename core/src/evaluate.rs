use crate::model::*;
use std::borrow::Cow;

struct Evaluation<'m, 'a> {
    m: &'m Model,
    targets: &'m [Model],
    result: Option<u64>,
    decoded: Option<u64>,
    input: &'a [u8],
    heap: Cow<'a, [u8]>,
    words: [u64; 8],
    cache: Vec<Option<u64>>,
    cursor: u64,
    carried: Vec<u64>,
    bound: u64,
}

impl Evaluation<'_, '_> {
    fn address(&mut self, region: Region, index: Id) -> Result<usize, String> {
        let offset = self.eval(index)?;
        if offset >= self.words[region.length()] {
            return Err("access outside range".into());
        }
        Ok((self.words[region.0] + offset) as usize)
    }
    fn read(&mut self, mut version: Version, region: Region, at: usize) -> Result<u64, String> {
        let mut x = if matches!(self.m.base(version), Version::Loop | Version::Final) {
            self.heap[at]
        } else {
            self.input[at]
        } as u64;
        while let Some(store) = self.m.store(version) {
            if region == store.region {
                let start = self.address(region, store.index)?;
                if let Some(i) = at
                    .checked_sub(start)
                    .filter(|&i| i < store.size.bytes() as usize)
                {
                    x = self.eval(store.value)?.to_le_bytes()[i] as u64;
                    break;
                }
            }
            version = store.parent;
        }
        Ok(x)
    }
    fn extent(&mut self, v: View) -> Result<(u64, u64), String> {
        let start = self.eval(v.start)?;
        let length = self.eval(v.length)?;
        let bound = self.words[v.region.length()];
        if start > bound || length > bound - start {
            return Err("slice outside range".into());
        }
        Ok((self.words[v.region.0] + start, length))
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
            Value::Reply => self.result.ok_or("unbound call result")?,
            Value::Answer(_) => self.result.ok_or("unbound result")?,
            Value::Decoded => self.decoded.ok_or("unbound decoded value")?,
            Value::Argument(i) => self.words[i],
            Value::Minus(a, b) => self
                .eval(a)?
                .checked_sub(self.eval(b)?)
                .ok_or("subtraction underflow")?,
            Value::Times(a, b) => self
                .eval(a)?
                .checked_mul(self.eval(b)?)
                .ok_or("multiplication overflow")?,
            Value::Plus(a, b) => self
                .eval(a)?
                .checked_add(self.eval(b)?)
                .ok_or("addition overflow")?,
            Value::And(t, tail) => {
                if self.test(t)? {
                    self.eval(tail)?
                } else {
                    0
                }
            }
            Value::Decide(t) => u64::from(self.test(t)?),
            Value::Find(v, x) => {
                let (start, len) = self.extent(v)?;
                let needle = self.eval(x)?;
                let mut i = 0;
                while i < len && self.read(v.version, v.region, (start + i) as usize)? != needle {
                    i += 1;
                }
                i
            }
            Value::Same(a, b) => {
                let (start_a, n) = self.extent(a)?;
                let (start_b, m) = self.extent(b)?;
                let mut equal = n == m;
                if equal {
                    for i in 0..n {
                        if self.read(a.version, a.region, (start_a + i) as usize)?
                            != self.read(b.version, b.region, (start_b + i) as usize)?
                        {
                            equal = false;
                            break;
                        }
                    }
                }
                u64::from(equal)
            }
            Value::Read(version, region, index, size) => {
                let at = self.address(region, index)?;
                if self.words[region.length()] - self.eval(index)? < size.bytes() {
                    return Err("access outside range".into());
                }
                let mut value = 0;
                for i in 0..size.bytes() as usize {
                    value |= self.read(version, region, at + i)? << (8 * i);
                }
                value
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
        self.verify(self.m.checks.iter().filter(|c| c.phase == phase))
    }
    fn verify<'c>(
        &mut self,
        obligations: impl Iterator<Item = &'c Obligation>,
    ) -> Result<(), String> {
        self.cache.fill(None);
        for check in obligations {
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
            let n = w.size.bytes() as usize;
            let end = self.words[w.region.0] + self.words[w.region.length()];
            let x = self.eval(w.value)?;
            if i as u64 + w.size.bytes() > end || u128::from(x) >= w.size.limit() {
                return Err("invalid slice write".into());
            }
            updates.push((i, n, x.to_le_bytes()));
        }
        for (i, n, bytes) in updates {
            self.heap.to_mut()[i..i + n].copy_from_slice(&bytes[..n]);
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
                Outcome::Resume(args, next) => {
                    let mut words = self.words;
                    for (slot, &v) in args.iter().enumerate() {
                        words[slot] = self.eval(v)?;
                    }
                    let (callee, imports) = self
                        .targets
                        .split_last()
                        .ok_or("missing runtime implementation for imported function")?;
                    let (reply, heap) = callee.execute(self.input, words, imports)?;
                    if heap.as_ref() != self.input {
                        return Err("read-only call changed memory".into());
                    }
                    self.result = Some(reply);
                    self.check(Phase::Resume)?;
                    path = next;
                }
                Outcome::Tail(args) => {
                    let mut words = self.words;
                    for (slot, &v) in args.iter().enumerate() {
                        words[slot] = self.eval(v)?;
                    }
                    let (target, rest) = self
                        .targets
                        .split_last()
                        .ok_or("missing runtime implementation for imported function")?;
                    let (value, heap) = target.execute(self.input, words, rest)?;
                    self.heap = heap;
                    self.result = Some(value);
                    if self.m.reduction.as_ref().is_none_or(|r| !r.named) {
                        self.verify(self.m.laws.iter())?;
                    }
                    return Ok(Some((value, Version::Final)));
                }
                Outcome::Return(x, v) => return Ok(Some((self.eval(*x)?, *v))),
                Outcome::Enter => return Ok(None),
                Outcome::Traverse {
                    entry,
                    header,
                    step,
                    finish,
                } => {
                    if let Some(answer) = self.run(entry)? {
                        return Ok(Some(answer));
                    }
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
        self.evaluate_with(memory, ranges, args, &[])
    }
    pub(crate) fn evaluate_with(
        &self,
        memory: &mut [u8],
        ranges: &[std::ops::Range<usize>],
        args: &[u64],
        targets: &[Model],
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
        let (result, heap) = self.execute(memory, words, targets)?;
        if let Cow::Owned(bytes) = heap {
            memory.copy_from_slice(&bytes);
        }
        Ok(result)
    }
    fn execute<'a>(
        &self,
        memory: &'a [u8],
        words: [u64; 8],
        targets: &[Model],
    ) -> Result<(u64, Cow<'a, [u8]>), String> {
        let mut ev = Evaluation {
            targets,
            result: None,
            decoded: None,
            m: self,
            input: memory,
            heap: Cow::Borrowed(memory),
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
        if let Some(Reduction { rule, view, named }) = &self.reduction {
            ev.cache.fill(None);
            let (start, length) = ev.extent(*view)?;
            let bytes = &memory[start as usize..(start + length) as usize];
            let value = rule.decode(bytes)?;
            if value.is_none() || !named && value != Some(result) {
                return Err(format!("result does not satisfy fold '{}'", rule.name()));
            }
            if *named {
                ev.result = Some(result);
                ev.decoded = value;
                ev.verify(self.laws.iter())?;
            }
        }
        ev.apply(v)?;
        Ok((result, ev.heap))
    }
}
