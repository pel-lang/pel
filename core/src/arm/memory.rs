use super::{Insn, Key, Selection};
use crate::model::{Access, Id, Model, Outcome, Test, Value, Version};
use std::collections::BTreeSet;

#[derive(Default)]
struct Reads {
    values: BTreeSet<Id>,
    visited: BTreeSet<Id>,
    memory: BTreeSet<usize>,
}

impl Reads {
    fn value(&mut self, m: &Model, x: Id) {
        if !self.visited.insert(x) {
            return;
        }
        match m.value(x) {
            Value::Read(v, region, index, _) => {
                if m.signature
                    .buffers
                    .iter()
                    .any(|b| b.region == region && b.access == Access::Write)
                {
                    self.values.insert(x);
                }
                self.value(m, index);
                self.writes(m, v);
            }
            Value::And(Test(a, _, b), rest) => {
                self.value(m, a);
                self.value(m, b);
                self.value(m, rest);
            }
            Value::Decide(Test(a, _, b))
            | Value::Minus(a, b)
            | Value::Plus(a, b)
            | Value::Times(a, b) => {
                self.value(m, a);
                self.value(m, b);
            }
            _ => {}
        }
    }

    fn writes(&mut self, m: &Model, mut version: Version) {
        while let Version::Stored(i) = version {
            if !self.memory.insert(i) {
                break;
            }
            let w = m.stores[i];
            self.value(m, w.index);
            self.value(m, w.value);
            version = w.parent;
        }
    }

    fn outcome(&mut self, m: &Model, outcome: &Outcome) {
        match outcome {
            Outcome::Case(Test(a, _, b), left, right) => {
                self.value(m, *a);
                self.value(m, *b);
                self.outcome(m, left);
                self.outcome(m, right);
            }
            Outcome::Return(x, v) => {
                self.value(m, *x);
                self.writes(m, *v);
            }
            Outcome::Next(values, v) => {
                for &x in values {
                    self.value(m, x);
                }
                self.writes(m, *v);
            }
            _ => {}
        }
    }

    fn latest(&self, m: &Model, selection: &Selection) -> Option<usize> {
        self.values
            .iter()
            .filter_map(|&x| {
                if selection.values.contains_key(&Key::Captured(x)) {
                    return None;
                }
                let Value::Read(Version::Stored(i), region, index, size) = m.value(x) else {
                    return None;
                };
                let w = m.stores[i];
                (w.region != region || w.index != index || w.size != size).then_some(i)
            })
            .max()
    }
}

impl Selection {
    pub(super) fn order(
        &mut self,
        m: &Model,
        e: &Outcome,
        out: &mut Vec<Insn<usize>>,
    ) -> Result<bool, String> {
        if m.stores.is_empty() {
            return Ok(false);
        }
        let mut reads = Reads::default();
        let stop = match e {
            Outcome::Case(Test(a, _, b), _, _) => {
                reads.value(m, *a);
                reads.value(m, *b);
                let Some(last) = reads.latest(m, self) else {
                    return Ok(false);
                };
                Version::Stored(last)
            }
            Outcome::Return(_, v) | Outcome::Next(_, v) => *v,
            _ => return Ok(false),
        };
        reads.outcome(m, e);
        if self.written.is_none() && reads.latest(m, self).is_none() {
            return Ok(false);
        }
        let mut chain = Vec::new();
        let mut at = stop;
        while let Version::Stored(i) = at {
            if self.written == Some(i) {
                break;
            }
            chain.push(i);
            at = m.stores[i].parent;
        }
        if let Some(last) = self.written {
            if at != Version::Stored(last) {
                return Err("inconsistent memory order".into());
            }
        }
        for i in chain.into_iter().rev() {
            let w = m.stores[i];
            for &id in &reads.values {
                if matches!(m.value(id),Value::Read(v,..) if v==w.parent) {
                    let value = self.compute(m, id, out)?;
                    self.values.insert(Key::Captured(id), value);
                }
            }
            let index = self.compute(m, w.index, out)?;
            let data = self.compute(m, w.value, out)?;
            out.push(Insn::Store(data, w.region.0, index, w.size));
            self.written = Some(i);
        }
        Ok(true)
    }
}
