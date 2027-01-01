use super::spec::{Actual, Tree, FORMAL};
use super::{Claim, Fact, Flow, Logic, Node, Term};
use crate::model::Region;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

pub(crate) enum Gap {
    Argument(usize),
    Byte(Region, u64),
    Cell(Region, u64, u64),
    Invalid,
    Long(u64),
}

#[derive(Clone, Copy)]
enum Word {
    Memory,
    Place(Region, u64),
    Value(u64),
    Unknown(usize),
}

#[derive(Clone, Default)]
struct Frame {
    params: BTreeMap<usize, u64>,
    words: Vec<Word>,
}

const DEPTH: usize = 1 << 13;
pub(super) const MOST: u64 = 1 << 14;

type Look<'a> = &'a dyn Fn(&Gap) -> Option<u64>;

#[derive(Clone)]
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
    next: &'a dyn Fn(),
    most: u64,
    fuel: Cell<usize>,
    depth: Cell<usize>,
    deep: RefCell<BTreeSet<(usize, u64)>>,
}

pub(super) fn constant(flow: &Flow, spec: usize, at: u64) -> Option<u64> {
    let sample = Sample {
        flow,
        look: &|_| None,
        next: &|| (),
        most: 64,
        fuel: Cell::new((1 << 16) - 2),
        depth: Cell::new(1),
        deep: Default::default(),
    };
    let frame = Frame {
        words: vec![Word::Value(at)],
        ..Frame::default()
    };
    sample.apply(spec, frame).ok()
}

impl Demand {
    pub fn new(flow: Flow, claims: Vec<Claim>) -> Self {
        Self { flow, claims }
    }

    pub fn counts_zeros(&self) -> bool {
        self.flow
            .nodes
            .iter()
            .any(|n| matches!(n, Node::Bits(Logic::Leading | Logic::Trailing, ..)))
    }

    pub fn reads_words(&self) -> bool {
        self.flow
            .nodes
            .iter()
            .any(|n| matches!(n, Node::Load(_, _, _, size) if size.bytes() > 1))
    }

    pub fn numbers(&self, most: usize) -> Vec<u64> {
        let nodes = self.flow.nodes.iter();
        let mut out = nodes
            .filter_map(|n| match n {
                Node::Num(n) => Some(*n),
                _ => None,
            })
            .collect::<Vec<_>>();
        out.sort_unstable();
        out.truncate(most);
        out
    }

    pub fn unrolled(
        &self,
        look: Look<'_>,
        label: &str,
        most: usize,
    ) -> Option<(String, String, Vec<String>)> {
        let sample = self.widely(look);
        let _ = self.claims.iter().try_for_each(|c| sample.claim(c));
        let reached = sample.deep.into_inner();
        if reached.len() > most {
            return None;
        }
        let (mut theorems, mut notes, mut rules) = (String::new(), String::new(), Vec::new());
        let mut steps = 0;
        let equal = self.flow.specs.iter().filter(|def| def.equates());
        rules.extend(equal.map(|def| def.opened()));
        if self.flow.nodes.iter().any(|n| matches!(n, Node::Pow2(_))) {
            rules.push("pow2_num".into());
        }
        for (k, def) in self.flow.specs.iter().enumerate() {
            let own = reached.iter().filter(|r| r.0 == k).map(|r| r.1);
            let own = own.collect::<Vec<_>>();
            if own.is_empty() {
                continue;
            }
            let name = &def.name;
            theorems.push_str(&self.flow.recursion(k, label));
            theorems.push_str(&self.flow.unrolling(k, label));
            for n in own {
                match n.checked_sub(1) {
                    None => rules.push(format!("{label}{name}_first")),
                    Some(last) => {
                        steps += 1;
                        writeln!(
                            notes,
                            "  note step {label}{name}_later \"{last}\"; unfold_at step [add_zero]"
                        )
                        .unwrap();
                        rules.push(format!("h{steps}"));
                    }
                }
            }
        }
        Some((theorems, notes, rules))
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

    pub fn special(&self, look: Look<'_>) -> Vec<(String, Vec<u64>)> {
        let seen = RefCell::new(BTreeSet::new());
        let watch = |gap: &Gap| {
            let found = look(gap);
            if found.is_some_and(|x| x > 0) {
                if let Gap::Byte(region, _) | Gap::Cell(region, _, _) = gap {
                    seen.borrow_mut().insert(*region);
                }
            }
            found
        };
        let sample = self.widely(&watch);
        let bounds = self.claims.iter().filter_map(|c| Some((c, c.bound?)));
        let found = bounds.filter_map(|(claim, (p, lo, hi))| {
            let mut frame = Frame::default();
            let (lo, hi) = (sample.value(lo, &frame), sample.value(hi, &frame));
            let (lo, hi) = (lo.ok()?, hi.ok()?);
            if hi.saturating_sub(lo) > sample.most {
                return None;
            }
            let mut touches = BTreeMap::<Region, Vec<u64>>::new();
            for n in lo..hi {
                seen.borrow_mut().clear();
                frame.params.insert(p, n);
                sample.clause(claim, &frame).ok()?;
                for region in seen.borrow().iter() {
                    let places = touches.entry(*region).or_default();
                    if places.len() <= 64 {
                        places.push(n);
                    }
                }
            }
            let places: BTreeSet<_> = touches
                .into_values()
                .filter(|cells| cells.len() <= 64)
                .flatten()
                .collect();
            let name = super::plain(super::Slot::Param(p));
            (places.len() <= 64).then(|| (name, places.into_iter().collect()))
        });
        found.collect()
    }

    fn sample<'a>(&'a self, look: Look<'a>) -> Sample<'a> {
        Sample {
            flow: &self.flow,
            look,
            next: &|| (),
            most: 64,
            fuel: Cell::new(1 << 16),
            depth: Cell::new(0),
            deep: Default::default(),
        }
    }

    fn widely<'a>(&'a self, look: Look<'a>) -> Sample<'a> {
        Sample {
            most: MOST,
            fuel: Cell::new(1 << 19),
            ..self.sample(look)
        }
    }

    pub fn holds(&self, look: Look<'_>) -> Result<(), Gap> {
        let sample = self.widely(look);
        self.claims.iter().try_for_each(|c| {
            if let Some((_, lo, hi)) = c.bound {
                let ends = [lo, hi].map(|x| sample.value(x, &Frame::default()));
                if let [Ok(lo), Ok(hi)] = ends {
                    if hi.saturating_sub(lo) > sample.most {
                        return Err(Gap::Long(hi - lo));
                    }
                }
            }
            sample.claim(c)
        })
    }

    pub fn missed(&self, look: Look<'_>) -> Option<usize> {
        let sample = self.widely(look);
        self.claims.iter().position(|c| {
            sample.fuel.set(1 << 19);
            sample.claim(c).is_err()
        })
    }

    pub fn fits(&self, look: Look<'_>, next: &dyn Fn(), work: &Cell<usize>) -> Result<(), Gap> {
        let most = work.get().min(1 << 19);
        let sample = Sample {
            next,
            fuel: Cell::new(most),
            ..self.widely(look)
        };
        let mut found = Ok(());
        for claim in &self.claims {
            match sample.claim(claim) {
                Err(Gap::Invalid) => {
                    found = Err(Gap::Invalid);
                    break;
                }
                gap => found = found.and(gap),
            }
        }
        work.set(work.get() - (most - sample.fuel.get()));
        found
    }
}

impl Sample<'_> {
    fn claim(&self, claim: &Claim) -> Result<(), Gap> {
        let mut frame = Frame::default();
        let Some((p, lo, hi)) = claim.bound else {
            return self.clause(claim, &frame);
        };
        let (lo, hi) = (self.value(lo, &frame)?, self.value(hi, &frame)?);
        if hi.saturating_sub(lo) > self.most {
            return Err(Gap::Invalid);
        }
        for n in lo..hi {
            frame.params.insert(p, n);
            self.clause(claim, &frame)?;
        }
        Ok(())
    }

    fn clause(&self, claim: &Claim, frame: &Frame) -> Result<(), Gap> {
        (self.next)();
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
        let depth = self.depth.get();
        if depth == DEPTH {
            return Err(Gap::Invalid);
        }
        self.depth.set(depth + 1);
        let found = self.step(x, frame);
        self.depth.set(depth);
        found
    }

    fn step(&self, x: Term, frame: &Frame) -> Result<u64, Gap> {
        let pair = |a, b| Ok::<_, Gap>((self.value(a, frame)?, self.value(b, frame)?));
        let found = match self.flow.node(x) {
            Node::Num(n) => Some(n),
            Node::Arg(w) if w >= FORMAL => match frame.words.get(w - FORMAL) {
                Some(&Word::Value(n)) => Some(n),
                Some(&Word::Unknown(r)) => return Err(Gap::Argument(r)),
                _ => None,
            },
            Node::Arg(r) => Some(self.get(Gap::Argument(r))?),
            Node::Param(p) => frame.params.get(&p).copied(),
            Node::Add(a, b) => pair(a, b).map(|(a, b)| a.checked_add(b))?,
            Node::Sub(a, b) => pair(a, b).map(|(a, b)| a.checked_sub(b))?,
            Node::Mul(a, b) => pair(a, b).map(|(a, b)| a.checked_mul(b))?,
            Node::Div(a, b) => pair(a, b).map(|(a, b)| a.checked_div(b))?,
            Node::Mod(a, b) => pair(a, b).map(|(a, b)| a.checked_rem(b))?,
            Node::Pow2(a) => u32::try_from(self.value(a, frame)?)
                .ok()
                .and_then(|n| 1u64.checked_shl(n)),
            Node::Wrap(a) => match self.flow.node(a) {
                Node::Add(a, b) => pair(a, b).map(|(a, b)| Some(a.wrapping_add(b)))?,
                Node::Mul(a, b) => pair(a, b).map(|(a, b)| Some(a.wrapping_mul(b)))?,
                _ => Some(self.value(a, frame)?),
            },
            Node::Bits(op, a, b) => pair(a, b).map(|(a, b)| match op {
                Logic::And => Some(a & b),
                Logic::Or => Some(a | b),
                Logic::Xor => Some(a ^ b),
                Logic::Minus => Some(a.wrapping_sub(b)),
                Logic::Swap => Some(a.swap_bytes()),
                Logic::Carry => Some(u64::from(a.checked_add(b).is_none())),
                Logic::Flip => Some(a ^ super::TOP),
                Logic::Extend => Some(super::extended(a, b)),
                Logic::Slide => Some((a.cast_signed() >> (b & 63)).cast_unsigned()),
                Logic::Share => Some(super::shared(a, b)),
                Logic::Leading => Some(u64::from(a.leading_zeros())),
                Logic::Trailing => Some(u64::from(a.trailing_zeros())),
                Logic::Mirror => Some(a.reverse_bits()),
            })?,
            Node::Decide(a, op, b) => Some(u64::from(self.test(Fact(a, op, b), frame)?)),
            Node::Load(_, region, index, size) => {
                let (region, at) = self.slice(region, self.value(index, frame)?, frame)?;
                let count = match self.flow.fixed.get(&region.0) {
                    Some(&n) => n,
                    None => {
                        let count = self.flow.size(region);
                        let n = self.get(Gap::Argument(count.slot))?;
                        count.value(n).ok_or(Gap::Invalid)?
                    }
                };
                let unit = self.flow.unit(region).stride;
                let limit = count.checked_mul(unit).ok_or(Gap::Invalid)?;
                if at > limit || size.bytes() > limit - at {
                    return Err(Gap::Invalid);
                }
                let mut all = 0;
                let known = |k| (self.look)(&Gap::Byte(region, at + k)).is_some();
                if !(0..size.bytes()).any(known) {
                    return self.get(Gap::Cell(region, at, size.bytes()));
                }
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
        let word = |x| match self.value(x, frame) {
            Err(Gap::Argument(r)) => Ok(Word::Unknown(r)),
            found => found.map(Word::Value),
        };
        let mut next = Frame::default();
        for actual in &self.flow.lists[list] {
            match *actual {
                Actual::Slice(_, region, start, len) => {
                    let (region, start) = self.slice(region, self.value(start, frame)?, frame)?;
                    let words = [Word::Memory, Word::Place(region, start), word(len)?];
                    next.words.extend(words);
                }
                Actual::Scalar(x) => next.words.push(word(x)?),
            }
        }
        self.apply(k, next)
    }

    fn apply(&self, k: usize, mut next: Frame) -> Result<u64, Gap> {
        let def = &self.flow.specs[k];
        if def.least() {
            return Err(Gap::Invalid);
        }
        let mut at = &def.step;
        if let (Some(w), Some(base)) = (def.descent, &def.base) {
            let n = match next.words[w] {
                Word::Value(n) => n,
                Word::Unknown(r) => return Err(Gap::Argument(r)),
                _ => return Err(Gap::Invalid),
            };
            self.deep.borrow_mut().insert((k, n));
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
