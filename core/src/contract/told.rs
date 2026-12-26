use crate::model::*;
use std::collections::BTreeSet;

const MOST: usize = 8;

impl<E> Graph<E> {
    pub(super) fn told(&self, c: &Obligation) -> String {
        let goal = self.say(c.goal);
        let goal = match self.fields.get(&c.goal) {
            Some(field) => format!("{field} needs {goal}"),
            None => goal,
        };
        let mut own = BTreeSet::new();
        self.leaves(c.goal, &mut own);
        let mut out = vec![goal];
        for &fact in &c.assumptions {
            let mut near = BTreeSet::new();
            self.leaves(fact, &mut near);
            let text = self.say(fact);
            let wide = self.value(fact.2) == Value::Num(u64::MAX);
            if !wide && !own.is_disjoint(&near) && !out.contains(&text) && out.len() <= MOST {
                out.push(text);
            }
        }
        out.join("\u{1f}")
    }

    fn leaves(&self, Test(a, _, b): Test, out: &mut BTreeSet<usize>) {
        let mut stack = vec![a, b];
        while let Some(x) = stack.pop() {
            match self.value(x) {
                Value::Plus(a, b) | Value::Times(a, b) | Value::Minus(a, b) => stack.extend([a, b]),
                Value::Read(_, _, index, _) => stack.push(index),
                Value::Decide(t) => stack.extend([t.0, t.2]),
                Value::And(t, tail) => stack.extend([t.0, t.2, tail]),
                Value::Find(v, x) => stack.extend([v.start, v.length, x]),
                Value::Same(a, b) => stack.extend([a.start, b.start, a.length]),
                Value::Num(_) | Value::Variant(..) => {}
                _ => _ = out.insert(x.0),
            }
        }
    }

    fn say(&self, Test(a, op, b): Test) -> String {
        let truth = |x| {
            matches!(
                self.value(x),
                Value::Num(1) | Value::Variant(Width::Bool, 1)
            )
        };
        let op = match op {
            Cmp::Eq if truth(b) && self.claims(a) => return self.speak(a, false),
            Cmp::Eq if truth(a) && self.claims(b) => return self.speak(b, false),
            Cmp::Eq => "==",
            Cmp::Ne => "!=",
            Cmp::Lt => "<",
            Cmp::Le => "<=",
            Cmp::Gt => ">",
            Cmp::Ge => ">=",
        };
        format!("{} {op} {}", self.speak(a, false), self.speak(b, false))
    }

    fn claims(&self, x: Id) -> bool {
        matches!(
            self.value(x),
            Value::Decide(_) | Value::And(..) | Value::Same(..)
        )
    }

    fn speak(&self, x: Id, inner: bool) -> String {
        let pair = |a, op, b| match inner {
            true => format!("({} {op} {})", self.speak(a, true), self.speak(b, true)),
            false => format!("{} {op} {}", self.speak(a, true), self.speak(b, true)),
        };
        match self.value(x) {
            Value::Num(n) => n.to_string(),
            Value::Variant(Width::Bool, n) => (n == 1).to_string(),
            Value::Variant(Width::Enum(k), n) => {
                let all = &self.enums[k];
                format!("{}::{}", all.name, all.variants[n as usize])
            }
            Value::Variant(_, n) => n.to_string(),
            Value::Argument(k) => self.argument(k),
            Value::Answer(_) | Value::Decoded => "result".into(),
            Value::Reply => "the result of the call".into(),
            Value::Index | Value::Carried(..) | Value::Bound => match self.titles.get(&x.0) {
                Some(name) => name.clone(),
                None => "i".into(),
            },
            Value::Plus(a, b) => pair(a, "+", b),
            Value::Times(a, b) => pair(a, "*", b),
            Value::Minus(a, b) => pair(a, "-", b),
            Value::Decide(t) => format!("({})", self.say(t)),
            Value::And(t, tail) => format!("({} && {})", self.say(t), self.speak(tail, true)),
            Value::Find(v, needle) => {
                format!("find({}, {})", self.range(v), self.speak(needle, false))
            }
            Value::Same(a, b) => format!("{} == {}", self.range(a), self.range(b)),
            Value::Read(version, region, index, size) => {
                let name = self.name(region);
                let at = self.speak(index, false);
                let text = match size {
                    Size::Byte => format!("{name}[{at}]"),
                    _ => format!("{name}.read_u{}_le({at})", 8 * size.bytes()),
                };
                self.dated(version, region, text)
            }
        }
    }

    fn dated(&self, version: Version, region: Region, text: String) -> String {
        let written = self.signature.buffers.iter();
        let mut written = written.filter(|b| b.region == region);
        match version == Version::Entry && written.any(|b| b.access == Access::Write) {
            true => format!("old({text})"),
            false => text,
        }
    }

    fn range(&self, v: View) -> String {
        let name = self.name(v.region);
        let whole = self.value(v.start) == Value::Num(0)
            && match self.signature.known(v.region) {
                Some(n) => self.value(v.length) == Value::Num(n),
                None => self.counted(v.length, self.signature.size(v.region)),
            };
        let text = match whole {
            true => name,
            false => {
                let (from, count) = (self.speak(v.start, true), self.speak(v.length, true));
                match self.value(v.start) == Value::Num(0) {
                    true => format!("{name}[0..{count}]"),
                    false => format!("{name}[{from}..{from} + {count}]"),
                }
            }
        };
        self.dated(v.version, v.region, text)
    }

    fn counted(&self, x: Id, count: Count) -> bool {
        let (mut x, number) = (x, |x| self.value(x));
        if count.plus != 0 {
            match self.value(x) {
                Value::Plus(a, b) if number(b) == Value::Num(count.plus) => x = a,
                _ => return false,
            }
        }
        if count.times != 1 {
            match self.value(x) {
                Value::Times(a, b) if number(b) == Value::Num(count.times) => x = a,
                _ => return false,
            }
        }
        self.value(x) == Value::Argument(count.slot)
    }

    fn name(&self, region: Region) -> String {
        let mut all = self.signature.buffers.iter();
        let found = all.find(|b| b.region == region);
        found.map_or("memory".into(), |b| b.name.clone())
    }

    fn argument(&self, k: usize) -> String {
        let signature = &self.signature;
        if let Some(s) = signature.scalars.iter().find(|s| s.slot == k) {
            return s.name.clone();
        }
        let mut all = signature.buffers.iter();
        if let Some(b) = all.clone().find(|b| b.length() == Some(k)) {
            return format!("{}.len()", b.name);
        }
        let own = all.find(|b| b.region.0 == k);
        own.map_or_else(|| format!("r{k}"), |b| crate::model::address(&b.name))
    }
}
