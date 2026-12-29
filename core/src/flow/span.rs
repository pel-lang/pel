use super::spec::{Actual, Tree, FORMAL};
use super::{Claim, Fact, Flow, Logic, Node, Term};
use crate::model::{Cmp, Region, WORDS};
use std::cell::Cell;
use std::collections::BTreeMap;

type Reach = (u64, u64);

#[derive(Clone, Copy)]
enum Word {
    Memory,
    Place(Region, Reach),
    Value(Reach),
}

#[derive(Default)]
struct Frame {
    params: BTreeMap<usize, Reach>,
    words: Vec<Option<Word>>,
}

pub(super) struct Span<'a> {
    flow: &'a Flow,
    size: &'a dyn Fn(usize) -> Option<u64>,
    fuel: Cell<usize>,
    first_room: usize,
}

impl<'a> Span<'a> {
    pub fn new(flow: &'a Flow, size: &'a dyn Fn(usize) -> Option<u64>, fixed: bool) -> Self {
        let fuel = Cell::new(1 << 16);
        let first_room = if fixed { 0 } else { 2 };
        Self {
            flow,
            size,
            fuel,
            first_room,
        }
    }

    pub fn claim(&self, claim: &Claim) -> Option<bool> {
        let mut frame = Frame::default();
        if let Some((p, lo, hi)) = claim.bound {
            let ends = self.value(lo, &frame).zip(self.value(hi, &frame));
            let (lo, hi) = ends.map(|(lo, hi)| (lo.0, hi.1))?;
            let Some(last) = hi.checked_sub(1).filter(|&last| lo <= last) else {
                return Some(true);
            };
            frame.params.insert(p, (lo, last));
        }
        let guards = claim.guards.iter().map(|&g| self.test(g, &frame));
        let guards = guards.collect::<Vec<_>>();
        match self.test(claim.goal, &frame) {
            _ if guards.contains(&Some(false)) => Some(true),
            Some(false) if guards.iter().any(|g| g.is_none()) => None,
            found => found,
        }
    }

    fn test(&self, Fact(a, op, b): Fact, frame: &Frame) -> Option<bool> {
        let (a, b) = (self.value(a, frame)?, self.value(b, frame)?);
        let ordered = |a: Reach, b: Reach, strict: bool| match strict {
            true if a.1 < b.0 => Some(true),
            true if a.0 >= b.1 => Some(false),
            false if a.1 <= b.0 => Some(true),
            false if a.0 > b.1 => Some(false),
            _ => None,
        };
        let equal = match () {
            () if a.1 < b.0 || b.1 < a.0 => Some(false),
            () if a.0 == a.1 && a == b => Some(true),
            () => None,
        };
        match op {
            Cmp::Eq => equal,
            Cmp::Ne => equal.map(|e| !e),
            Cmp::Lt => ordered(a, b, true),
            Cmp::Le => ordered(a, b, false),
            Cmp::Gt => ordered(b, a, true),
            Cmp::Ge => ordered(b, a, false),
        }
    }

    fn place(&self, region: Region, at: Reach, frame: &Frame) -> Option<(Region, Reach)> {
        if region.0 < FORMAL {
            return Some((region, at));
        }
        match frame.words.get(region.0 - FORMAL)? {
            Some(Word::Place(region, from)) => Some((
                *region,
                (from.0.checked_add(at.0)?, from.1.checked_add(at.1)?),
            )),
            _ => None,
        }
    }

    fn value(&self, x: Term, frame: &Frame) -> Option<Reach> {
        self.fuel.set(self.fuel.get().checked_sub(1)?);
        let pair = |a, b| self.value(a, frame).zip(self.value(b, frame));
        match self.flow.node(x) {
            Node::Num(n) => Some((n, n)),
            Node::Arg(w) if w >= FORMAL => match frame.words.get(w - FORMAL)? {
                Some(Word::Value(own)) => Some(*own),
                _ => None,
            },
            Node::Arg(r) => (self.size)(r).map(|n| (n, n)),
            Node::Param(p) => frame.params.get(&p).copied(),
            Node::Add(a, b) => {
                let (a, b) = pair(a, b)?;
                Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?))
            }
            Node::Sub(a, b) => {
                let (a, b) = pair(a, b)?;
                Some((a.0.checked_sub(b.1)?, a.1 - b.0))
            }
            Node::Mul(a, b) => {
                let (a, b) = pair(a, b)?;
                Some((a.0.checked_mul(b.0)?, a.1.checked_mul(b.1)?))
            }
            Node::Div(a, b) => {
                let (a, b) = pair(a, b)?;
                Some((a.0.checked_div(b.1)?, a.1.checked_div(b.0)?))
            }
            Node::Mod(a, b) => {
                let (a, b) = pair(a, b)?;
                match a.1 < b.0 {
                    true => Some(a),
                    false if a.0 == a.1 && b.0 == b.1 => a.0.checked_rem(b.0).map(|n| (n, n)),
                    false => Some((0, b.1.checked_sub(1).filter(|_| b.0 > 0)?)),
                }
            }
            Node::Bits(op, a, b) => {
                let (a, b) = pair(a, b)?;
                let one = a.0 == a.1 && b.0 == b.1;
                let (x, y) = (a.0, b.0);
                match op {
                    Logic::And if one => Some((x & y, x & y)),
                    Logic::And => Some((0, a.1.min(b.1))),
                    Logic::Or if one => Some((x | y, x | y)),
                    Logic::Xor if one => Some((x ^ y, x ^ y)),
                    _ => None,
                }
            }
            Node::Decide(a, op, b) => Some(match self.test(Fact(a, op, b), frame) {
                Some(found) => (u64::from(found), u64::from(found)),
                None => (0, 1),
            }),
            Node::Load(_, region, index, size) => {
                let index = self.value(index, frame)?;
                let (region, at) = self.place(region, index, frame)?;
                let room = (self.first_room..WORDS).contains(&region.0);
                let known = self.flow.fixed.get(&region.0).copied();
                let count = known.or_else(|| {
                    let count = self.flow.size(region);
                    (self.size)(count.slot).and_then(|n| count.value(n))
                });
                let count = count.filter(|_| room)?;
                let limit = count.checked_mul(self.flow.unit(region).stride)?;
                let end = at.1.checked_add(size.bytes())?;
                (end <= limit).then_some((0, 0))
            }
            Node::Spec(k, list) => self.spec(k, list, frame),
            _ => None,
        }
    }

    fn spec(&self, k: usize, list: usize, frame: &Frame) -> Option<Reach> {
        let mut words = Vec::new();
        for actual in &self.flow.lists[list] {
            let own = |x| self.value(x, frame).map(Word::Value);
            match *actual {
                Actual::Slice(_, region, start, len) => {
                    let start = self.value(start, frame);
                    let place = start.and_then(|s| self.place(region, s, frame));
                    let place = place.map(|(region, start)| Word::Place(region, start));
                    words.extend([Some(Word::Memory), place, own(len)]);
                }
                Actual::Scalar(x) => words.push(own(x)),
            }
        }
        let def = &self.flow.specs[k];
        if def.least() {
            return None;
        }
        let mut at = &def.step;
        if let (Some(w), Some(base)) = (def.descent, &def.base) {
            let Some(Word::Value((n, same))) = words[w] else {
                return None;
            };
            match n.checked_sub(1) {
                _ if n != same || n > 1 << 10 => return None,
                None => at = base,
                Some(n) => words[w] = Some(Word::Value((n, n))),
            }
        }
        let params = BTreeMap::new();
        let next = Frame { params, words };
        loop {
            match at {
                Tree::Leaf(x) => return self.value(*x, &next),
                Tree::Test(f, yes, no) => at = if self.test(*f, &next)? { yes } else { no },
            }
        }
    }
}
