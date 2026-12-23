use super::spec::{Actual, Tree, FORMAL};
use super::{Claim, Fact, Flow, Logic, Node, Term};
use crate::model::Region;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum Gap {
    Argument(usize),
    Byte(Region, u64),
    Invalid,
}

#[derive(Clone, Copy)]
enum Word {
    Memory,
    Place(Region, u64),
    Value(u64),
}

#[derive(Clone, Default)]
struct Frame {
    params: BTreeMap<usize, u64>,
    words: Vec<Word>,
}

type Look<'a> = &'a dyn Fn(&Gap) -> Option<u64>;

pub(crate) struct Demand {
    flow: Flow,
    claims: Vec<Claim>,
}

impl std::fmt::Debug for Demand {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} claims", self.claims.len())
    }
}

struct Sample<'a> {
    flow: &'a Flow,
    look: Look<'a>,
    fuel: Cell<usize>,
}

impl Demand {
    pub fn new(flow: Flow, claims: Vec<Claim>) -> Self {
        Self { flow, claims }
    }

    pub fn numbers(&self) -> Vec<u64> {
        let nodes = self.flow.nodes.iter();
        let mut out = nodes
            .filter_map(|n| match n {
                Node::Num(n) => Some(*n),
                _ => None,
            })
            .collect::<Vec<_>>();
        out.sort_unstable();
        out.truncate(64);
        out
    }

    pub fn recursive(&self) -> bool {
        let mut flow = self.flow.clone();
        let mut seen = BTreeSet::new();
        let mut stack = Vec::new();
        for claim in &self.claims {
            let bound = claim.bound.into_iter().flat_map(|b| [b.1, b.2]);
            stack.extend(bound);
            let facts = claim.guards.iter().chain([&claim.goal]);
            stack.extend(facts.flat_map(|f| [f.0, f.2]));
        }
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            flow.children(x, &mut |_, y| {
                stack.push(y);
                y
            });
            if let Node::Spec(k, _) = flow.node(x) {
                let def = &flow.specs[k];
                if def.descent.is_some() {
                    return true;
                }
                stack.extend(def.step.terms());
            }
        }
        false
    }

    pub fn ranges(&self, look: Look<'_>) -> Vec<(String, u64)> {
        let sample = self.sample(look);
        let bounds = self.claims.iter().filter_map(|c| c.bound);
        bounds
            .filter_map(|(p, _, hi)| {
                let last = sample.value(hi, &Frame::default()).ok()?;
                Some((super::plain(super::Slot::Param(p)), last))
            })
            .collect()
    }

    fn sample<'a>(&'a self, look: Look<'a>) -> Sample<'a> {
        Sample {
            flow: &self.flow,
            look,
            fuel: Cell::new(1 << 16),
        }
    }

    pub fn holds(&self, look: Look<'_>) -> Result<(), Gap> {
        let sample = self.sample(look);
        self.claims.iter().try_for_each(|c| sample.claim(c))
    }
}

impl Sample<'_> {
    fn claim(&self, claim: &Claim) -> Result<(), Gap> {
        let mut frame = Frame::default();
        let Some((p, lo, hi)) = claim.bound else {
            return self.clause(claim, &frame);
        };
        let (lo, hi) = (self.value(lo, &frame)?, self.value(hi, &frame)?);
        if hi.saturating_sub(lo) > 64 {
            return Err(Gap::Invalid);
        }
        for n in lo..hi {
            frame.params.insert(p, n);
            self.clause(claim, &frame)?;
        }
        Ok(())
    }

    fn clause(&self, claim: &Claim, frame: &Frame) -> Result<(), Gap> {
        for &guard in &claim.guards {
            if !self.test(guard, frame)? {
                return Ok(());
            }
        }
        match self.test(claim.goal, frame)? {
            true => Ok(()),
            false => Err(Gap::Invalid),
        }
    }

    fn test(&self, f: Fact, frame: &Frame) -> Result<bool, Gap> {
        Ok(f.1.test(self.value(f.0, frame)?, self.value(f.2, frame)?))
    }

    fn slice(&self, region: Region, at: u64, frame: &Frame) -> Result<(Region, u64), Gap> {
        if region.0 < FORMAL {
            return Ok((region, at));
        }
        match frame.words.get(region.0 - FORMAL) {
            Some(&Word::Place(region, start)) => {
                Ok((region, start.checked_add(at).ok_or(Gap::Invalid)?))
            }
            _ => Err(Gap::Invalid),
        }
    }

    fn get(&self, gap: Gap) -> Result<u64, Gap> {
        (self.look)(&gap).ok_or(gap)
    }

    fn value(&self, x: Term, frame: &Frame) -> Result<u64, Gap> {
        self.fuel
            .set(self.fuel.get().checked_sub(1).ok_or(Gap::Invalid)?);
        let pair = |a, b| Ok::<_, Gap>((self.value(a, frame)?, self.value(b, frame)?));
        let found = match self.flow.node(x) {
            Node::Num(n) => Some(n),
            Node::Arg(w) if w >= FORMAL => match frame.words.get(w - FORMAL) {
                Some(&Word::Value(n)) => Some(n),
                _ => None,
            },
            Node::Arg(r) => Some(self.get(Gap::Argument(r))?),
            Node::Param(p) => frame.params.get(&p).copied(),
            Node::Add(a, b) => pair(a, b).map(|(a, b)| a.checked_add(b))?,
            Node::Sub(a, b) => pair(a, b).map(|(a, b)| a.checked_sub(b))?,
            Node::Mul(a, b) => pair(a, b).map(|(a, b)| a.checked_mul(b))?,
            Node::Div(a, b) => pair(a, b).map(|(a, b)| a.checked_div(b))?,
            Node::Mod(a, b) => pair(a, b).map(|(a, b)| a.checked_rem(b))?,
            Node::Bits(op, a, b) => pair(a, b).map(|(a, b)| match op {
                Logic::And => Some(a & b),
                Logic::Or => Some(a | b),
                Logic::Xor => Some(a ^ b),
            })?,
            Node::Decide(a, op, b) => Some(u64::from(self.test(Fact(a, op, b), frame)?)),
            Node::Load(_, region, index, size) => {
                let (region, at) = self.slice(region, self.value(index, frame)?, frame)?;
                let limit = self.get(Gap::Argument(region.length()))?;
                if at > limit || size.bytes() > limit - at {
                    return Err(Gap::Invalid);
                }
                let mut all = 0;
                for k in 0..size.bytes() {
                    all |= self.get(Gap::Byte(region, at + k))? << (8 * k);
                }
                Some(all)
            }
            Node::Spec(k, list) => return self.spec(k, list, frame),
            _ => None,
        };
        found.ok_or(Gap::Invalid)
    }

    fn spec(&self, k: usize, list: usize, frame: &Frame) -> Result<u64, Gap> {
        let mut next = Frame::default();
        for actual in &self.flow.lists[list] {
            match *actual {
                Actual::Slice(_, region, start, len) => {
                    let (region, start) = self.slice(region, self.value(start, frame)?, frame)?;
                    let len = self.value(len, frame)?;
                    let words = [Word::Memory, Word::Place(region, start), Word::Value(len)];
                    next.words.extend(words);
                }
                Actual::Scalar(x) => next.words.push(Word::Value(self.value(x, frame)?)),
            }
        }
        let def = &self.flow.specs[k];
        let mut at = &def.step;
        if let (Some(w), Some(base)) = (def.descent, &def.base) {
            let Word::Value(n) = next.words[w] else {
                return Err(Gap::Invalid);
            };
            match n.checked_sub(1) {
                None => at = base,
                Some(n) => next.words[w] = Word::Value(n),
            }
        }
        loop {
            match at {
                Tree::Leaf(x) => return self.value(*x, &next),
                Tree::Test(f, yes, no) => at = if self.test(*f, &next)? { yes } else { no },
            }
        }
    }
}
