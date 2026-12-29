use super::{Fact, Flow, Logic, Model, Node, Quick, Search, Term, FAR};
use crate::flow::act::Act;
use crate::flow::spec::FORMAL;
use crate::model::Size;

struct Values<'a> {
    flow: &'a Flow,
    model: &'a Model,
    seen: Quick<Term, u128>,
    memory: u128,
}

fn vector(act: Act, size: Size, a: u128, b: u128) -> Option<u128> {
    let bits = u32::try_from(8 * size.bytes()).ok()?;
    let mask = 1u128.checked_shl(bits)? - 1;
    let part = |v: u128, i: u32| (v >> i) & mask;
    if act == Act::At {
        let at = u32::try_from(b).ok()?.checked_mul(bits)?;
        return (at < 128).then(|| part(a, at));
    }
    let mut z = 0;
    for i in (0..128).step_by(bits as usize) {
        let (x, y) = (part(a, i), part(b, i));
        let word = match act {
            Act::Spread => a,
            Act::Add => x + y,
            Act::Sub => x.wrapping_sub(y),
            Act::Mul => x * y,
            Act::And => x & y,
            Act::Or => x | y,
            Act::Xor => x ^ y,
            Act::Equal => u128::from(x == y) * mask,
            Act::Above => u128::from(x > y) * mask,
            Act::Least => u128::from(x >= y) * mask,
            Act::Left(k) => x.checked_shl(k.into())?,
            Act::Right(k) => x.checked_shr(k.into())?,
            _ => return None,
        };
        z |= (word & mask) << i;
    }
    Some(z)
}

impl<'a> Values<'a> {
    fn new(flow: &'a Flow, model: &'a Model, memory: u128) -> Self {
        Self {
            flow,
            model,
            memory,
            seen: Quick::default(),
        }
    }

    fn holds(&mut self, Fact(a, op, b): Fact) -> Option<bool> {
        Some(op.test(self.at(a)?, self.at(b)?))
    }

    fn at(&mut self, x: Term) -> Option<u128> {
        if let Some(&n) = self.seen.get(&x) {
            return Some(n);
        }
        let value = match self.flow.node(x) {
            Node::Num(n) => n.into(),
            Node::Arg(r) if r >= FORMAL => return None,
            Node::Arg(_) | Node::Param(_) => {
                let n = self.model.get(&x).copied().unwrap_or(0);
                u64::try_from(n).ok()?.into()
            }
            Node::Load(m, r, i, size)
                if self.flow.node(m) == Node::Memory
                    && !self.flow.fixed.contains_key(&r.0)
                    && !self.flow.tabled.contains_key(&r) =>
            {
                self.at(i)?;
                self.memory >> (8 * (16 - size.bytes()))
            }
            Node::Add(a, b) => self.at(a)?.checked_add(self.at(b)?)?,
            Node::Sub(a, b) => self.at(a)?.saturating_sub(self.at(b)?),
            Node::Mul(a, b) => self.at(a)?.checked_mul(self.at(b)?)?,
            Node::Div(a, b) => self.at(a)?.checked_div(self.at(b)?)?,
            Node::Mod(a, b) => self.at(a)?.checked_rem(self.at(b)?)?,
            Node::Wrap(a) => self.at(a)? & u128::from(u64::MAX),
            Node::Bits(Logic::And, a, b) => self.at(a)? & self.at(b)?,
            Node::Bits(Logic::Or, a, b) => self.at(a)? | self.at(b)?,
            Node::Bits(Logic::Xor, a, b) => self.at(a)? ^ self.at(b)?,
            Node::Decide(a, op, b) => u128::from(self.holds(Fact(a, op, b))?),
            Node::Lane(op, size, [a, b, _]) => vector(op, size, self.at(a)?, self.at(b)?)?,
            _ => return None,
        };
        self.seen.insert(x, value);
        Some(value)
    }
}

impl Flow {
    pub(in crate::flow) fn arithmetic_example(&self, facts: &[Fact]) -> bool {
        let zero = Model::default();
        let mut guess = Values::new(self, &zero, 0);
        if self.fits_example(facts, &mut guess).is_some() {
            return true;
        }
        let load = |&x| matches!(self.node(x), Node::Load(..));
        guess.seen.keys().any(load)
            && self
                .fits_example(facts, &mut Values::new(self, &zero, u128::MAX))
                .is_some()
    }

    fn fits_example(&self, facts: &[Fact], guess: &mut Values) -> Option<()> {
        let mut rows = Vec::new();
        for &fact in facts {
            let mark = rows.len();
            self.rows(fact, &mut rows)?;
            for row in &mut rows[mark..] {
                let fixed = |(x, _): &mut (Term, i128)| {
                    !matches!(self.node(*x), Node::Arg(_) | Node::Param(_))
                };
                for (x, c) in row.atoms.extract_if(.., fixed) {
                    let value = i128::try_from(guess.at(x)?).ok()?;
                    row.constant = row.constant.checked_add(c.checked_mul(value)?)?;
                    if row.constant.unsigned_abs() > FAR {
                        return None;
                    }
                }
                if row.conflict() {
                    return None;
                }
                row.tighten();
            }
        }
        let Search::Found(model) = self.model(rows) else {
            return None;
        };
        let mut actual = Values::new(self, &model, guess.memory);
        facts
            .iter()
            .all(|&f| actual.holds(f) == Some(true))
            .then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{Cmp, Region};

    #[test]
    fn a_projected_assignment_must_satisfy_the_original_facts() {
        let mut flow = Flow::default();
        let x = flow.term(Node::Arg(0));
        let zero = flow.constant(0);
        let two = flow.constant(2);
        let five = flow.constant(5);
        let parity = flow.term(Node::Mod(x, two));
        let given = Fact(x, Cmp::Eq, five);
        assert!(flow.arithmetic_example(&[given, Fact(zero, Cmp::Lt, x)]));
        assert!(!flow.arithmetic_example(&[given, Fact(parity, Cmp::Eq, zero)]));
        assert!(!flow.arithmetic_example(&[given, Fact(x, Cmp::Ne, five)]));
        let invalid = flow.term(Node::Div(x, zero));
        assert!(!flow.arithmetic_example(&[given, Fact(invalid, Cmp::Lt, five)]));
    }

    #[test]
    fn different_lanes_use_the_same_input_bytes() {
        let mut flow = Flow::default();
        let heap = flow.term(Node::Memory);
        let zero = flow.constant(0);
        let one = flow.constant(1);
        let index = flow.constant(7);
        let bytes = flow.term(Node::Load(heap, Region(0), zero, Size::Quad));
        let active = flow.term(Node::Lane(Act::Above, Size::Byte, [bytes, zero, zero]));
        let mask = flow.term(Node::Lane(Act::Right(7), Size::Byte, [active, zero, zero]));
        let lane = flow.term(Node::Lane(Act::At, Size::Byte, [mask, index, zero]));
        let byte = flow.term(Node::Load(heap, Region(0), index, Size::Byte));
        assert!(flow.arithmetic_example(&[Fact(lane, Cmp::Eq, one)]));
        assert!(flow.arithmetic_example(&[Fact(lane, Cmp::Eq, zero)]));
        assert!(!flow.arithmetic_example(&[Fact(lane, Cmp::Gt, one)]));
        assert!(!flow.arithmetic_example(&[Fact(lane, Cmp::Eq, one), Fact(byte, Cmp::Eq, zero)]));
        let changed = flow.term(Node::Store(heap, Region(0), index, one, Size::Byte));
        let loaded = flow.term(Node::Load(changed, Region(0), index, Size::Byte));
        assert!(!flow.arithmetic_example(&[Fact(loaded, Cmp::Eq, zero)]));
    }

    #[test]
    fn no_overflow_or_exhaustion_becomes_an_assignment() {
        let mut flow = Flow::default();
        let count = flow.term(Node::Param(0));
        let full = flow.constant(u64::MAX);
        let two = flow.constant(2);
        let twice = flow.term(Node::Mul(count, two));
        let goal = Fact(twice, Cmp::Gt, full);
        assert!(flow.arithmetic_example(&[goal]));
        flow.most.set(Some(0));
        assert!(!flow.arithmetic_example(&[goal]));
        flow.most.set(None);
        let huge = flow.term(Node::Mul(twice, full));
        assert!(!flow.arithmetic_example(&[Fact(count, Cmp::Eq, full), Fact(huge, Cmp::Gt, full)]));
    }
}
