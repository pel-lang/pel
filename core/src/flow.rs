mod build;
mod bytes;
pub mod cache;
mod carry;
mod checks;
mod closed;
mod data;
mod emit;
mod infer;
mod inline;
mod lane;
mod linear;
mod merge;
mod prefix;
mod proof;
mod ring;
pub(crate) mod sample;
mod scan;
mod signed;
mod solve;
mod spec;
mod system;
mod tell;

use crate::arm::{cell, input};
use crate::model::{Cmp, Declaration, Id, Obligation, Reason, Region, Size, Test, Value, Version};
use crate::parse::Op;
pub use inline::Inline;
use std::collections::{BTreeMap, BTreeSet};

pub use build::build;
pub use spec::{Actual, Definition, Proved};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Slot {
    Param(usize),
    Arg(usize),
    Memory,
    After,
    Answer(usize),
}
type Names<'a> = &'a dyn Fn(Slot) -> String;

fn plain(slot: Slot) -> String {
    match slot {
        Slot::Param(p) => format!("v{p}"),
        Slot::Arg(k) if k < spec::FORMAL => format!("({})", cell("r", input(k))),
        Slot::Arg(k) => format!("a{}", k - spec::FORMAL),
        Slot::Memory => "h".into(),
        Slot::After => "after".into(),
        Slot::Answer(0) => "answer".into(),
        Slot::Answer(k) => format!("answer{k}"),
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Term(pub usize);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Num(u64),
    Arg(usize),
    Param(usize),
    Answer(usize),
    Decide(Term, Cmp, Term),
    Spec(usize, usize),
    Load(Term, Region, Term, Size),
    Store(Term, Region, Term, Term, Size),
    Memory,
    After,
    Link,
    Add(Term, Term),
    Sub(Term, Term),
    Mul(Term, Term),
    Div(Term, Term),
    Mod(Term, Term),
    Bits(Logic, Term, Term),
    Wrap(Term),
    Pow2(Term),
    Scan(Term, Region, Term, usize, Option<scan::Key>),
    Lane(lane::Act, Size, [Term; 3]),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Logic {
    And,
    Or,
    Xor,
    Leading,
    Trailing,
    Minus,
    Swap,
    Carry,
    Flip,
    Extend,
    Slide,
    Share,
}

impl Logic {
    fn turns(self) -> bool {
        matches!(self, Self::And | Self::Or | Self::Xor | Self::Carry)
    }

    fn single(self) -> bool {
        matches!(
            self,
            Self::Leading | Self::Trailing | Self::Swap | Self::Flip | Self::Extend
        )
    }

    fn joins(self) -> bool {
        matches!(self, Self::And | Self::Or | Self::Xor)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Fact(pub Term, pub Cmp, pub Term);

impl Fact {
    fn invert(self) -> Self {
        Self(self.0, self.1.invert(), self.2)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    bound: Option<(usize, Term, Term)>,
    guards: Vec<Fact>,
    goal: Fact,
}

impl From<Fact> for Claim {
    fn from(goal: Fact) -> Self {
        Self {
            bound: None,
            guards: Vec::new(),
            goal,
        }
    }
}

impl Claim {
    fn is_plain(&self) -> bool {
        self.bound.is_none() && self.guards.is_empty()
    }

    fn parts(&self) -> impl Iterator<Item = Fact> + '_ {
        let bound = self.bound.map(|(_, lo, hi)| Fact(lo, Cmp::Le, hi));
        self.guards.iter().copied().chain([self.goal]).chain(bound)
    }
}

#[derive(Clone, Debug)]
enum Item {
    Need(usize, Reason, Claim),
    Typed(Term, Fact),
    Learned(Claim, usize, usize, usize),
    Write(Term),
    Lane(Term),
    Test(Term),
}

impl Item {
    fn fact(&self) -> Option<Fact> {
        match self {
            Self::Need(_, _, claim) => claim.is_plain().then_some(claim.goal),
            Self::Typed(_, fact) => Some(*fact),
            Self::Learned(claim, ..) => claim.is_plain().then_some(claim.goal),
            Self::Write(_) | Self::Lane(_) | Self::Test(_) => None,
        }
    }

    fn claim(&self) -> Option<Claim> {
        match self {
            Self::Need(_, _, claim) | Self::Learned(claim, ..) => Some(claim.clone()),
            Self::Typed(_, fact) => Some((*fact).into()),
            Self::Write(_) | Self::Lane(_) | Self::Test(_) => None,
        }
    }
}

#[derive(Clone, Debug, Default)]
enum End {
    #[default]
    Open,
    Jump(usize, Vec<Term>),
    Branch(Fact, usize, usize),
    Call(usize, Vec<Term>, usize),
    Return(usize, Vec<Term>),
}

#[derive(Clone, Debug, Default)]
struct Path {
    facts: Vec<Fact>,
    claims: Vec<Claim>,
    inner: Vec<Vec<Path>>,
}

impl Path {
    fn is_empty(&self) -> bool {
        self.facts.is_empty() && self.claims.is_empty() && self.inner.is_empty()
    }

    fn size(&self) -> usize {
        let own = self.facts.len() + self.claims.len();
        own + self.inner.iter().flatten().map(Self::size).sum::<usize>()
    }

    fn mentions(&self, test: &impl Fn(Fact) -> bool) -> bool {
        let claims = self.claims.iter().flat_map(Claim::parts);
        self.facts.iter().copied().chain(claims).any(test)
            || self.inner.iter().flatten().any(|p| p.mentions(test))
    }
}

#[derive(Clone, Debug, Default)]
struct Block {
    line: usize,
    params: Vec<usize>,
    above: Option<usize>,
    via: Option<Fact>,
    height: Option<Term>,
    entries: Vec<usize>,
    inferred: Vec<Fact>,
    stated: Vec<(usize, Claim)>,
    cases: Vec<Path>,
    notes: Vec<(usize, Claim, Fact)>,
    items: Vec<Item>,
    loops: Vec<usize>,
    rank: Option<(Term, Term)>,
    endless: bool,
    level: bool,
    state: Vec<Term>,
    tanks: Vec<(usize, usize)>,
    memory: Option<Term>,
    left: Option<Term>,
    fresh: Option<usize>,
    needs: Vec<(Claim, Claim)>,
    posed: Vec<usize>,
    raised: Vec<Claim>,
    end: End,
}

impl Block {
    fn owned(&self) -> impl Iterator<Item = usize> + '_ {
        let own = self.params.iter().copied();
        own.chain(self.fresh).chain(self.tanks.iter().map(|t| t.1))
    }

    fn fuel(&self) -> Option<Term> {
        self.state.first().copied()
    }

    fn tank(&self) -> Option<usize> {
        self.tanks.iter().find(|t| t.0 == 0).map(|t| t.1)
    }

    fn refilled<'a>(&'a self, from: &'a Self) -> impl Iterator<Item = (usize, Term)> + 'a {
        let known = self.tanks.iter().filter(|t| t.0 < from.state.len());
        known.map(|&(k, p)| (p, from.state[k]))
    }

    fn targets(&self) -> Vec<usize> {
        match &self.end {
            End::Jump(to, _) | End::Call(_, _, to) => vec![*to],
            End::Branch(_, yes, no) => vec![*yes, *no],
            End::Open | End::Return(..) => Vec::new(),
        }
    }
}

#[derive(Clone)]
pub struct Flow {
    nodes: Vec<Node>,
    turned: bool,
    ids: linear::Quick<Node, Term>,
    free: Vec<BTreeSet<usize>>,
    blocks: Vec<Block>,
    order: Vec<usize>,
    params: usize,
    loose: BTreeSet<usize>,
    globals: Vec<Fact>,
    duties: Vec<(usize, Claim)>,
    units: BTreeMap<usize, crate::model::Unit>,
    fixed: BTreeMap<usize, u64>,
    specs: Vec<Definition>,
    lemmas: Vec<Proved>,
    carry: BTreeSet<Term>,
    idle: BTreeSet<usize>,
    memory: std::cell::RefCell<linear::Memory>,
    work: std::cell::Cell<usize>,
    lists: Vec<Vec<Actual>>,
    labels: BTreeMap<usize, String>,
    ensures: Vec<Claim>,
    asked: Vec<Claim>,
    found: BTreeMap<usize, Vec<Claim>>,
    answers: usize,
    words: usize,
    rich: bool,
    classes: Vec<scan::Class>,
    glides: BTreeMap<usize, scan::Glide>,
    measure: Option<Term>,
    swaps: Vec<(Fact, Fact)>,
    checks: BTreeMap<Term, checks::Check>,
    titles: tell::Titles,
    wide: BTreeSet<Term>,
    places: BTreeMap<Term, (Term, u16)>,
    spots: BTreeMap<Term, (Term, Term, u8)>,
    joints: BTreeMap<Term, merge::Joint>,
}

pub struct Unit {
    pub image: Vec<u8>,
    pub listing: String,
    pub reference: String,
    pub demands: String,
    pub source: String,
    pub candidate: String,
    pub files: Vec<proof::File>,
    pub origins: String,
    pub reasons: String,
    pub(crate) failed: Vec<String>,
    pub(crate) unsolved: usize,
    pub(crate) partial: bool,
    pub checks: String,
}

impl Flow {
    fn node(&self, x: Term) -> Node {
        self.nodes[x.0]
    }

    fn number(&self, x: Term) -> Option<u64> {
        match self.node(x) {
            Node::Num(n) => Some(n),
            _ => None,
        }
    }

    fn term(&mut self, node: Node) -> Term {
        let folded = match node {
            Node::Add(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_add(b)),
            Node::Sub(a, b) => self
                .number(a)
                .zip(self.number(b))
                .map(|(a, b)| a.saturating_sub(b)),
            Node::Mul(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_mul(b)),
            Node::Div(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_div(b)),
            Node::Mod(a, b) => self
                .number(a)
                .zip(self.number(b))
                .and_then(|(a, b)| a.checked_rem(b)),
            Node::Bits(op, a, b) => self.number(a).zip(self.number(b)).map(|(a, b)| match op {
                Logic::And => a & b,
                Logic::Or => a | b,
                Logic::Xor => a ^ b,
                Logic::Leading => u64::from(a.leading_zeros()),
                Logic::Trailing => u64::from(a.trailing_zeros()),
                Logic::Minus => a.wrapping_sub(b),
                Logic::Swap => a.swap_bytes(),
                Logic::Carry => u64::from(a.checked_add(b).is_none()),
                Logic::Flip => a ^ TOP,
                Logic::Extend => extended(a, b),
                Logic::Slide => (a.cast_signed() >> (b & 63)).cast_unsigned(),
                Logic::Share => shared(a, b),
            }),
            Node::Wrap(a) => self.number(a),
            Node::Pow2(a) => self.number(a).filter(|&n| n < 64).map(|n| 1 << n),
            _ => None,
        };
        let node = match folded {
            Some(n) => Node::Num(n),
            None => match node {
                Node::Add(a, b) if self.number(b) == Some(0) => return a,
                Node::Add(a, b) if self.number(a) == Some(0) => return b,
                Node::Sub(a, b) if self.number(b) == Some(0) => return a,
                Node::Mul(a, b) if self.number(b) == Some(1) => return a,
                Node::Mul(a, b) if self.number(a) == Some(1) => return b,
                Node::Mul(a, b) if self.number(a).is_some() => Node::Mul(b, a),
                Node::Div(a, b) if self.number(b) == Some(1) => return a,
                Node::Mod(_, b) if self.number(b) == Some(1) => Node::Num(0),
                Node::Bits(Logic::Minus, a, b) if self.number(b) == Some(0) => return a,
                Node::Bits(Logic::Carry, _, b) if self.number(b) == Some(0) => Node::Num(0),
                Node::Bits(op, a, b) if self.number(a).is_some() && op.turns() => {
                    return self.term(Node::Bits(op, b, a))
                }
                Node::Bits(Logic::And, a, b)
                    if self
                        .number(b)
                        .is_some_and(|m| m != u64::MAX && (m + 1).is_power_of_two()) =>
                {
                    let size = self.constant(self.number(b).unwrap() + 1);
                    return self.term(Node::Mod(a, size));
                }
                Node::Add(a, b) if self.number(a).is_some() && self.number(b).is_none() => {
                    return self.term(Node::Add(b, a));
                }
                Node::Add(a, b) => match (self.node(a), self.number(b)) {
                    (Node::Add(x, c), Some(d)) => match self.number(c) {
                        Some(c) if c.checked_add(d).is_some() => {
                            let c = self.constant(c + d);
                            return self.term(Node::Add(x, c));
                        }
                        _ => node,
                    },
                    _ => node,
                },
                Node::Sub(a, b) => match (self.node(a), self.number(b)) {
                    (Node::Add(x, c), Some(d)) => match self.number(c) {
                        Some(c) if c >= d => {
                            let c = self.constant(c - d);
                            return self.term(Node::Add(x, c));
                        }
                        _ => node,
                    },
                    _ => node,
                },
                node => node,
            },
        };
        if let Some(&x) = self.ids.get(&node) {
            return x;
        }
        let x = Term(self.nodes.len());
        self.free.push(match node {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Answer(_)
            | Node::Memory
            | Node::After
            | Node::Link => BTreeSet::new(),
            Node::Spec(_, list) => {
                let mut out = BTreeSet::new();
                for actual in &self.lists[list] {
                    match actual {
                        Actual::Slice(m, _, a, b) => {
                            for x in [m, a, b] {
                                out.extend(&self.free[x.0]);
                            }
                        }
                        Actual::Scalar(a) => out.extend(&self.free[a.0]),
                    }
                }
                out
            }
            Node::Param(p) => BTreeSet::from([p]),
            Node::Lane(_, _, [a, b, c]) => &(&self.free[a.0] | &self.free[b.0]) | &self.free[c.0],
            Node::Load(m, _, index, _) => &self.free[m.0] | &self.free[index.0],
            Node::Scan(m, _, index, _, key) => {
                let mut out = &self.free[m.0] | &self.free[index.0];
                for x in key.iter().flat_map(|k| [k.byte, k.wide]) {
                    out.extend(&self.free[x.0]);
                }
                out
            }
            Node::Store(m, _, index, x, _) => {
                &(&self.free[m.0] | &self.free[index.0]) | &self.free[x.0]
            }
            Node::Wrap(a) | Node::Pow2(a) => self.free[a.0].clone(),
            Node::Decide(a, _, b)
            | Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b) => &self.free[a.0] | &self.free[b.0],
        });
        self.nodes.push(node);
        self.ids.insert(node, x);
        x
    }

    fn constant(&mut self, n: u64) -> Term {
        self.term(Node::Num(n))
    }

    fn children(&mut self, x: Term, with: &mut dyn FnMut(&mut Self, Term) -> Term) -> Term {
        let node = match self.node(x) {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Param(_)
            | Node::Answer(_)
            | Node::Memory
            | Node::After
            | Node::Link => return x,
            Node::Wrap(a) => Node::Wrap(with(self, a)),
            Node::Lane(act, size, all) => Node::Lane(act, size, all.map(|a| with(self, a))),
            Node::Pow2(a) => Node::Pow2(with(self, a)),
            Node::Scan(m, region, index, class, key) => {
                let (m, index) = (with(self, m), with(self, index));
                let key = key.map(|k| scan::Key {
                    byte: with(self, k.byte),
                    wide: with(self, k.wide),
                });
                Node::Scan(m, region, index, class, key)
            }
            Node::Decide(a, op, b) => Node::Decide(with(self, a), op, with(self, b)),
            Node::Add(a, b) => Node::Add(with(self, a), with(self, b)),
            Node::Sub(a, b) => Node::Sub(with(self, a), with(self, b)),
            Node::Mul(a, b) => Node::Mul(with(self, a), with(self, b)),
            Node::Div(a, b) => Node::Div(with(self, a), with(self, b)),
            Node::Mod(a, b) => Node::Mod(with(self, a), with(self, b)),
            Node::Bits(op, a, b) => Node::Bits(op, with(self, a), with(self, b)),
            Node::Load(m, region, index, size) => {
                Node::Load(with(self, m), region, with(self, index), size)
            }
            Node::Store(m, region, index, value, size) => Node::Store(
                with(self, m),
                region,
                with(self, index),
                with(self, value),
                size,
            ),
            Node::Spec(k, list) => {
                let mut out = Vec::new();
                for actual in self.lists[list].clone() {
                    out.push(match actual {
                        Actual::Slice(m, region, a, b) => {
                            Actual::Slice(with(self, m), region, with(self, a), with(self, b))
                        }
                        Actual::Scalar(a) => Actual::Scalar(with(self, a)),
                    });
                }
                Node::Spec(k, self.list(out))
            }
        };
        self.term(node)
    }

    fn replace(&mut self, x: Term, with: &BTreeMap<usize, Term>) -> Term {
        match self.node(x) {
            Node::Param(p) => with.get(&p).copied().unwrap_or(x),
            _ => self.children(x, &mut |flow, y| flow.replace(y, with)),
        }
    }

    fn replace_fact(&mut self, fact: Fact, with: &BTreeMap<usize, Term>) -> Fact {
        Fact(
            self.replace(fact.0, with),
            fact.1,
            self.replace(fact.2, with),
        )
    }

    fn replace_claim(&mut self, claim: &Claim, with: &BTreeMap<usize, Term>) -> Claim {
        Claim {
            bound: claim
                .bound
                .map(|(p, lo, hi)| (p, self.replace(lo, with), self.replace(hi, with))),
            guards: claim
                .guards
                .iter()
                .map(|&g| self.replace_fact(g, with))
                .collect(),
            goal: self.replace_fact(claim.goal, with),
        }
    }

    fn recall(&mut self, x: Term, old: Term, new: Term) -> Term {
        match self.node(x) {
            Node::Memory => old,
            Node::After => new,
            _ => self.children(x, &mut |flow, y| flow.recall(y, old, new)),
        }
    }

    fn recall_claim(&mut self, claim: &Claim, old: Term, new: Term) -> Claim {
        let fact = |flow: &mut Self, f: Fact| {
            Fact(flow.recall(f.0, old, new), f.1, flow.recall(f.2, old, new))
        };
        Claim {
            bound: claim.bound,
            guards: claim.guards.iter().map(|&g| fact(self, g)).collect(),
            goal: fact(self, claim.goal),
        }
    }

    fn claim_scope(&self, claim: &Claim) -> BTreeSet<usize> {
        let mut out = self.scope(claim.goal);
        for &g in &claim.guards {
            out.extend(self.scope(g));
        }
        if let Some((p, lo, hi)) = claim.bound {
            self.mentions(lo, &mut out);
            self.mentions(hi, &mut out);
            out.remove(&p);
        }
        out
    }

    fn adopt(&mut self, law: &Declaration, o: &Obligation) -> Option<Claim> {
        let mut fact = |t: &Test| Some(Fact(self.import(law, t.0)?, t.1, self.import(law, t.2)?));
        Some(Claim {
            bound: None,
            guards: o.assumptions.iter().map(&mut fact).collect::<Option<_>>()?,
            goal: fact(&o.goal)?,
        })
    }

    fn import(&mut self, law: &Declaration, x: Id) -> Option<Term> {
        let node = match law.value(x) {
            Value::Num(n) | Value::Variant(_, n) => Node::Num(n),
            Value::Argument(k) => Node::Arg(k),
            Value::Answer(_) => Node::Answer(0),
            Value::Bound => {
                let p = match self.labels.first_key_value() {
                    Some((&p, _)) => p,
                    None => {
                        self.params += 1;
                        self.labels.insert(self.params - 1, "j".into());
                        self.params - 1
                    }
                };
                Node::Param(p)
            }
            Value::Read(version, region, index, size) => {
                let memory = self.term(match version {
                    Version::Entry => Node::Memory,
                    Version::Final if law.signature.writes(region) => Node::After,
                    Version::Final => Node::Memory,
                    _ => return None,
                });
                Node::Load(memory, region, self.import(law, index)?, size)
            }
            Value::Plus(a, b) => Node::Add(self.import(law, a)?, self.import(law, b)?),
            Value::Times(a, b) => Node::Mul(self.import(law, a)?, self.import(law, b)?),
            Value::Minus(a, b) => Node::Sub(self.import(law, a)?, self.import(law, b)?),
            Value::Decide(Test(a, op, b)) => {
                Node::Decide(self.import(law, a)?, op, self.import(law, b)?)
            }
            _ => return None,
        };
        Some(self.term(node))
    }

    fn reply_at(&self, k: usize) -> usize {
        match k.checked_sub(crate::model::WORDS) {
            Some(j) => self.answers + j,
            None => k,
        }
    }

    fn replies(&self) -> Vec<usize> {
        let own = 0..self.answers.max(1);
        own.chain((0..self.words).map(|j| crate::model::WORDS + j))
            .collect()
    }

    fn finished(&mut self, claim: &Claim, answer: &[Term], memory: Term) -> Claim {
        let mut swap = |x: Term| self.answered(x, answer, memory);
        Claim {
            bound: claim.bound.map(|(p, lo, hi)| (p, swap(lo), swap(hi))),
            guards: claim
                .guards
                .iter()
                .map(|g| Fact(swap(g.0), g.1, swap(g.2)))
                .collect(),
            goal: Fact(swap(claim.goal.0), claim.goal.1, swap(claim.goal.2)),
        }
    }

    fn answered(&mut self, x: Term, answer: &[Term], memory: Term) -> Term {
        match self.node(x) {
            Node::Answer(k) => answer[self.reply_at(k)],
            Node::After => memory,
            _ => self.children(x, &mut |flow, y| flow.answered(y, answer, memory)),
        }
    }

    fn mentions(&self, x: Term, out: &mut BTreeSet<usize>) {
        out.extend(&self.free[x.0]);
    }

    fn within(&self, fact: Fact, scope: &BTreeSet<usize>) -> bool {
        self.free[fact.0 .0].is_subset(scope) && self.free[fact.2 .0].is_subset(scope)
    }

    fn touches(&self, fact: Fact, scope: &BTreeSet<usize>) -> bool {
        !self.free[fact.0 .0].is_disjoint(scope) || !self.free[fact.2 .0].is_disjoint(scope)
    }

    fn scope(&self, fact: Fact) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        self.mentions(fact.0, &mut out);
        self.mentions(fact.2, &mut out);
        out
    }

    fn facts_before(&self, block: usize) -> Vec<Fact> {
        let mut chain = Vec::new();
        let mut at = Some(block);
        while let Some(k) = at {
            chain.push(k);
            at = self.blocks[k].above;
        }
        let mut out = Vec::new();
        for &k in chain.iter().rev() {
            let b = &self.blocks[k];
            out.extend(b.via);
            out.extend(&b.inferred);
            out.extend(b.stated.iter().filter(|c| c.1.is_plain()).map(|c| c.1.goal));
            if k != block {
                out.extend(b.items.iter().filter_map(Item::fact));
            }
        }
        out
    }

    fn facts_after(&self, block: usize) -> Vec<Fact> {
        let mut out = self.facts_before(block);
        out.extend(self.blocks[block].items.iter().filter_map(Item::fact));
        out
    }

    fn resumes(&self, k: usize) -> bool {
        let entries = &self.blocks[k].entries;
        entries
            .iter()
            .any(|&from| matches!(self.blocks[from].end, End::Call(..)))
    }

    fn edges(&self, to: usize) -> Vec<(usize, BTreeMap<usize, Term>)> {
        self.blocks[to]
            .entries
            .iter()
            .map(|&from| {
                let mut map: BTreeMap<_, _> = match &self.blocks[from].end {
                    End::Jump(_, args) => self.blocks[to]
                        .params
                        .iter()
                        .copied()
                        .zip(args.iter().copied())
                        .collect(),
                    _ => BTreeMap::new(),
                };
                let block = &self.blocks[from];
                if !matches!(block.end, End::Call(..)) {
                    map.extend(self.blocks[to].fresh.zip(block.left));
                    map.extend(self.blocks[to].refilled(block));
                }
                (from, map)
            })
            .collect()
    }
}

impl Flow {
    fn passes(&self, from: usize, back: Option<usize>) -> bool {
        let mut open = vec![from];
        let mut seen = BTreeSet::new();
        while let Some(k) = open.pop() {
            match self.blocks[k].end {
                End::Return(..) if back.is_none() => return false,
                End::Call(_, _, to) => {
                    let after = &self.blocks[to];
                    if after.tank().is_some() && matches!(after.via, Some(Fact(_, Cmp::Lt, _))) {
                        continue;
                    }
                }
                _ => {}
            }
            for to in self.blocks[k].targets() {
                if Some(to) == back {
                    return false;
                }
                if seen.insert(to) {
                    open.push(to);
                }
            }
        }
        true
    }

    fn depth(
        &self,
        callees: &[emit::Depth],
        own: usize,
        frame: u16,
        bound: Option<u64>,
    ) -> Result<emit::Depth, String> {
        let frame = u64::from(frame);
        let mut inner = 0;
        for &k in &self.order {
            let End::Call(index, ..) = self.blocks[k].end else {
                continue;
            };
            if index == own {
                continue;
            }
            let depth = callees[index];
            let height = self.blocks[k].height.and_then(|x| self.number(x));
            inner = inner.max(match (depth.unit, height, bound) {
                (0, ..) => depth.base,
                (unit, Some(n), _) => {
                    let all = unit.checked_mul(n).and_then(|n| n.checked_add(depth.base));
                    all.ok_or("the stack exceeds the address space")?
                }
                (_, None, Some(_)) => depth.base,
                _ => return Err("the depth of a call varies, so state a stack bound here".into()),
            });
        }
        let base = frame + inner;
        let unit = if self.measure.is_some() { frame } else { 0 };
        match bound {
            None => Ok(emit::Depth { unit, base }),
            Some(_) if unit > 0 => {
                Err("the measure of a recursive function bounds its stack already".into())
            }
            Some(n) if base > n && self.checks.is_empty() => {
                Err(format!("needs {base} {EXCEEDED} {n}"))
            }
            Some(n) => Ok(emit::Depth {
                unit,
                base: base.max(n),
            }),
        }
    }
}

#[derive(Clone)]
struct Part {
    flow: Flow,
    law: Declaration,
    inner: Option<Declaration>,
    code: emit::Code,
    system: Option<crate::parse::System>,
    spent: bool,
}

impl Part {
    fn release(&mut self) {
        let flow = &mut self.flow;
        flow.nodes = Vec::new();
        flow.ids = linear::Quick::default();
        flow.free = Vec::new();
        flow.blocks = Vec::new();
        flow.globals = Vec::new();
        flow.duties = Vec::new();
        flow.specs = Vec::new();
        flow.lemmas = Vec::new();
        flow.memory = std::cell::RefCell::default();
        flow.lists = Vec::new();
        flow.wide = BTreeSet::new();
        flow.places = BTreeMap::new();
        flow.spots = BTreeMap::new();
        flow.joints = BTreeMap::new();
        self.law.library = crate::model::Library::default();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goal {
    Image,
    Scalar,
    Checked,
    Outline,
    Proof,
    Apart,
}

const EXCEEDED: &str = "bytes of stack, but the bound is";

pub fn compile(src: &str, goal: Goal) -> Result<Unit, String> {
    let (mut typed, mut limit) = (BTreeSet::new(), usize::MAX);
    let mut found = compact(src, goal, &typed, Some(limit))?;
    for _ in 0..ROUNDS {
        if !found.partial {
            return Ok(found);
        }
        limit = found.unsolved;
        let mut wider = typed.clone();
        wider.extend(found.failed);
        found = match compact(src, goal, &wider, Some(limit)) {
            Ok(next) if !next.partial || next.unsolved < limit => next,
            _ => break,
        };
        typed = wider;
    }
    compact(src, goal, &typed, None)
}

fn compact(
    src: &str,
    goal: Goal,
    typed: &BTreeSet<String>,
    limit: Option<usize>,
) -> Result<Unit, String> {
    let probe = proof::Probe { typed, limit };
    match settle(src, goal, true, &probe) {
        Err(e) if e.contains(EXCEEDED) => settle(src, goal, false, &probe),
        found => found,
    }
}

fn settle(src: &str, goal: Goal, deep: bool, probe: &proof::Probe) -> Result<Unit, String> {
    let plan = |tight| arrange(src, goal, (tight, deep), probe);
    match plan(false) {
        Err(e) if e.contains(emit::PRESSURE) => plan(true).map_err(|again| {
            if again.contains(emit::PRESSURE) {
                e
            } else {
                again
            }
        }),
        found => found,
    }
}

fn typed(lemma: &crate::parse::Lemma) -> crate::parse::Lemma {
    use crate::parse::{Claim, Condition, Expr, Kind};
    let mut lemma = lemma.clone();
    for (name, kind) in &lemma.params {
        if *kind != Kind::Slice(crate::model::Unit::BYTE) {
            continue;
        }
        let at = "octet".to_string();
        let index = Box::new(Expr::Name(at.clone()));
        let byte = Expr::At(name.clone(), index, crate::model::Part::Element);
        let claim = Claim {
            range: Some((at, Expr::Num(0), Expr::Length(name.clone()))),
            guards: Vec::new(),
            goal: Condition(byte, Cmp::Le, Expr::Num(255)),
        };
        lemma.requires.push((lemma.line, claim));
    }
    lemma
}

fn arrange(
    src: &str,
    goal: Goal,
    (tight, deep): (bool, bool),
    probe: &proof::Probe,
) -> Result<Unit, String> {
    let mut function = crate::parse::parse(src)?;
    function.bare().signature.exported(function.effects)?;
    inline::expand(&mut function)?;
    prefix::expand(&mut function);
    if function.helpers.iter().all(|f| f.system.is_none()) && function.signature.words.is_empty() {
        function.effects = false;
        function.helpers.iter_mut().for_each(|f| f.effects = false);
    }
    if !probe.typed.is_empty() {
        let helpers = function.helpers.iter_mut().map(|f| &mut f.lemmas);
        for lemmas in helpers.chain([&mut function.lemmas]) {
            let mut known = Vec::new();
            for (i, lemma) in lemmas.iter_mut().enumerate() {
                let above = known
                    .iter()
                    .any(|&j| lemma.steps.iter().any(|s| s.calls(j)));
                if above || probe.typed.contains(&format!("lemma_{}", lemma.name)) {
                    *lemma = typed(lemma).into();
                    known.push(i);
                }
            }
        }
    }
    let function = function;
    if function.others.len() > 1 {
        return Err("a public function returns at most two values".into());
    }
    let drafted = matches!(goal, Goal::Image | Goal::Scalar | Goal::Checked);
    let checked = goal == Goal::Checked;
    let mut rows = checks::Rows::default();
    let mut parts = Vec::<Part>::new();
    let mut chains = Vec::<BTreeSet<usize>>::new();
    let all = function.helpers.iter().chain([&function]);
    for (index, part) in all.enumerate() {
        let private = index < function.helpers.len();
        let law = if drafted && private {
            crate::model::outline(part)?
        } else {
            crate::model::declare(part)?
        };
        if law.reduction.is_some() {
            return Err("the control graph does not support folds yet".into());
        }
        lane::passes(part)?;
        if !private && !part.tables.is_empty() {
            crate::model::declare(&part.bare())?;
        }
        let recursive = part.decreases.is_some();
        if recursive && !private {
            return Err("only a private function can be recursive".into());
        }
        if !part.locals.is_empty() && function.signature.stack.is_none() {
            return Err("a local array needs a stack bound on the selected function".into());
        }
        if recursive && function.signature.stack.is_none() {
            return Err("a recursive function needs a stack bound on the selected function".into());
        }
        if let Some(system) = &part.system {
            let flow = build::contract(part, true)?;
            let code = system::code(system);
            chains.push(BTreeSet::new());
            parts.push(Part {
                flow,
                law,
                inner: None,
                code,
                system: Some(system.clone()),
                spent: true,
            });
            continue;
        }
        let known = index + usize::from(recursive);
        let spent = parts.iter().map(|p| p.spent).collect::<Vec<_>>();
        let brief = (drafted && private, checked);
        let mut flow = build(part, &function.helpers[..known], private, &spent, brief)?;
        if !drafted && flow.laned() {
            return Err(format!("{}: {}", part.name, crate::VECTORS));
        }
        let used = flow.passes(flow.order[0], None);
        flow.infer();
        let tall = function.signature.stack.is_some();
        if checked {
            let hidden = 2 * part.tables.len();
            flow.arm((!private).then_some(hidden), &mut rows);
        } else if !part.effects && open(part) && flow.accelerate() {
            flow.infer();
        }
        let calls = flow.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        let codes = parts.iter().map(|p| &p.code).collect::<Vec<_>>();
        let mode = emit::Mode {
            private,
            roomy: tall || checked,
            recursive,
            upper: tight && private && calls,
            deep,
        };
        let found = flow.emit(&codes, mode);
        let direct = flow.blocks.iter().filter_map(|b| match b.end {
            End::Call(i, ..) => Some(i),
            _ => None,
        });
        let mut below = BTreeSet::new();
        for i in direct {
            below.insert(i);
            below.extend(chains.get(i).into_iter().flatten().copied());
        }
        let named = |e: String| match e.ends_with(emit::PRESSURE) {
            true => format!(
                "{}: {e}{}",
                part.name,
                crowd(&function, &parts, &chains, &below)
            ),
            false => format!("{}: {e}", part.name),
        };
        let mut code = found.map_err(named)?;
        let depths = codes.iter().map(|c| c.depth).collect::<Vec<_>>();
        code.depth = flow
            .depth(&depths, index, code.frame, part.signature.stack)
            .map_err(named)?;
        let inner = (!part.locals.is_empty()).then(|| {
            let mut inner = law.clone();
            for (name, unit, count) in &part.locals {
                inner.signature.add_local(name.clone(), *unit, *count);
            }
            inner
        });
        chains.push(below);
        parts.push(Part {
            flow,
            law,
            inner,
            code,
            system: None,
            spent: used,
        });
        if let Some(part) = parts.last_mut().filter(|_| drafted && private) {
            part.release();
        }
    }
    let needed = parts.last().map_or(0, |p| p.code.depth.base);
    if needed > 0 && function.signature.stack.is_none() && !checked {
        return Err(format!(
            "'{}' needs a stack bound of {needed} bytes",
            function.name
        ));
    }
    let last = parts.len() - 1;
    let mut data = data::Data::new(&function, &parts[last].flow, checked)?;
    data.place(&mut parts)?;
    if drafted {
        let mut unit = proof::unproven(&parts, &data);
        if checked {
            let places = crate::parse::place::Places::of(src);
            let list = data.list(&parts);
            rows.add(&mut unit.image, &list, data.stub.len(), &places);
            unit.checks = rows.text(&places);
        }
        return Ok(unit);
    }
    let calls = parts.iter().any(|p| p.system.is_some());
    for part in parts.iter_mut().filter(|p| calls && p.system.is_none()) {
        for (&k, segment) in &mut part.code.segments {
            let state = part.flow.blocks[k].state.iter().enumerate();
            let state = state.map(|(j, &x)| (x, crate::arm::FUEL + j as crate::arm::Reg));
            segment.entry.extend(state);
        }
    }
    proof::unit(
        &mut parts,
        &data,
        &function,
        goal != Goal::Outline,
        goal == Goal::Apart,
        probe,
    )
}

fn crowd(
    function: &crate::parse::Function,
    parts: &[Part],
    chains: &[BTreeSet<usize>],
    below: &BTreeSet<usize>,
) -> String {
    let mut held = BTreeSet::new();
    let mut shares = Vec::new();
    for &i in below {
        let mut own = parts.get(i).map_or_else(BTreeSet::new, |p| p.code.places());
        for &j in &chains[i] {
            own.retain(|r| !parts[j].code.places().contains(r));
        }
        held.extend(own.iter().copied());
        if !own.is_empty() {
            shares.push((own.len(), function.helpers[i].name.as_str()));
        }
    }
    shares.sort_unstable_by(|a, b| b.cmp(a));
    let shares = shares
        .iter()
        .take(6)
        .map(|(n, name)| format!("'{name}' {n}"));
    let shares = shares.collect::<Vec<_>>().join(", ");
    match held.len() {
        0 => String::new(),
        n => format!(
            ". The functions called from here hold {n} of {} places: {shares}",
            emit::PLACES
        ),
    }
}

fn open(function: &crate::parse::Function) -> bool {
    let mut ends = function.ensures.iter().map(|(_, c)| c);
    ends.all(|c| !c.searches() || c.sought().is_some())
}

pub(crate) fn scans(src: &str) -> bool {
    let Ok(function) = crate::parse::parse(src) else {
        return false;
    };
    if function.signature.stack.is_some() || !open(&function) {
        return false;
    }
    let known = function.helpers.len();
    build(
        &function,
        &function.helpers[..known],
        false,
        &[],
        (false, false),
    )
    .is_ok_and(|mut flow| {
        flow.infer();
        flow.accelerate()
    })
}

pub(crate) fn library(function: &crate::parse::Function) -> Result<crate::model::Library, String> {
    let given = function.requires.iter().all(|(_, c)| c.plain().is_some());
    let plain_ends = !function.ensures.iter().any(|(_, c)| c.specified());
    let within = function.helpers.iter().all(|f| f.system.is_none());
    if given && plain_ends && within && function.others.is_empty() {
        return Ok(crate::model::Library::default());
    }
    let mut flow = build::contract(function, false)?;
    let claims = std::mem::take(&mut flow.ensures);
    let stated = flow.blocks[0].stated.iter();
    let needs = stated.map(|(_, c)| c.clone()).collect::<Vec<_>>();
    Ok(crate::model::Library {
        definitions: flow.library(),
        functions: flow
            .specs
            .iter()
            .map(|d| (d.name.clone(), d.formals().join(" ")))
            .collect(),
        clauses: claims
            .iter()
            .map(|claim| flow.announce(claim, &plain))
            .collect(),
        needs: needs
            .iter()
            .map(|claim| flow.announce(claim, &plain))
            .collect(),
        demand: (!needs.is_empty()).then(|| sample::Demand::new(flow.clone(), needs)),
    })
}

pub fn sizes(src: &str) -> Result<Vec<Option<u64>>, String> {
    use crate::model::Cmp;
    use crate::parse::{constant, Expr};
    let function = crate::parse::parse(src)?.bare();
    let rooms = function.signature.real().skip(1);
    let size = |name: &str| {
        function.requires.iter().find_map(|(_, claim)| {
            let whole = claim.range.is_none() && claim.guards.is_empty();
            let (count, length) = match (&claim.goal.0, &claim.goal.2) {
                (Expr::Length(x), n) | (n, Expr::Length(x)) => (n, x),
                _ => return None,
            };
            let fixed = whole && claim.goal.1 == Cmp::Eq && length == name;
            fixed.then(|| constant::value(count).ok())?
        })
    };
    Ok(rooms.map(|b| size(&b.name)).collect())
}

pub fn fits(src: &str, rooms: &[u64]) -> Result<(), String> {
    let function = crate::parse::parse(src)?;
    let flow = build::contract(&function.bare(), false)?;
    let given = |r: usize| match r {
        crate::model::WORDS.. => Some(0),
        2.. if r % 2 == 1 => rooms.get(r / 2 - 1).copied(),
        _ => None,
    };
    let look = |gap: &sample::Gap| match *gap {
        sample::Gap::Argument(r) => given(r),
        sample::Gap::Byte(region, _) => given(region.length()).map(|_| 0),
        _ => None,
    };
    for (line, claim) in flow.duties.clone() {
        let demand = sample::Demand::new(flow.clone(), vec![claim]);
        let why = match demand.holds(&look) {
            Ok(()) => continue,
            Err(sample::Gap::Invalid) => "does not hold for these rooms",
            Err(_) => "depends on the arguments, which the start code does not check",
        };
        return Err(format!("line {line}: the 'requires' {why}"));
    }
    Ok(())
}

fn exponent(n: u64) -> Option<u8> {
    n.is_power_of_two().then(|| n.trailing_zeros() as u8)
}

fn wide(mask: u64) -> bool {
    let (mut rest, mut runs) = (mask, 0);
    while rest > 0 {
        rest >>= rest.trailing_zeros();
        let ones = rest.trailing_ones();
        if !(4..=63).contains(&ones) {
            return false;
        }
        rest >>= ones;
        runs += 1;
    }
    runs > 1 || runs == 1 && mask.trailing_zeros() > 0
}

struct Axiom {
    guards: Vec<Fact>,
    fact: Fact,
    proof: String,
}

impl Flow {
    fn fields(&mut self, a: Term, mask: u64, told: bool, steps: &mut Vec<String>) -> Term {
        let word = self.told(a, told);
        let low = mask.trailing_zeros();
        if low > 0 {
            let (by, rest) = (self.constant(1 << low), mask >> low);
            let high = self.term(Node::Div(a, by));
            let inner = self.fields(high, rest, told, steps);
            let c = 1u64 << low;
            let at = steps.len();
            steps.push(format!("have cut{at} \"BAND {word} ({c} * {rest}) = {c} * BAND (DIV {word} {c}) {rest}\" {{ apply mask_skip \"{word}\" \"{low}\" \"{}\" {{ simp [pow2_num] }} {{ simp }} {{ simp }} {{ simp [pow2_num] }} }}; have sum{at} \"{c} * {rest} = {mask}\" {{ simp }}; unfold_at cut{at} [sum{at}]", 64 - low));
            return self.term(Node::Mul(inner, by));
        }
        let ones = mask.trailing_ones();
        let b = 1u64 << ones;
        let size = self.constant(b);
        let first = self.term(Node::Mod(a, size));
        let left = mask >> ones;
        if left == 0 {
            let at = steps.len();
            steps.push(format!("have cut{at} \"BAND {word} {mask} = MOD {word} {b}\" {{ apply mask_low \"{word}\" \"{ones}\" {{ simp [pow2_num] }} {{ simp }} {{ simp }} }}"));
            return first;
        }
        let gap = left.trailing_zeros();
        let (k, g, rest) = (ones + gap, 1u64 << gap, left >> gap);
        let c = 1u64 << k;
        let by = self.constant(c);
        let high = self.term(Node::Div(a, by));
        let inner = self.fields(high, rest, told, steps);
        let at = steps.len();
        steps.push(format!("have cut{at} \"BAND {word} ({} + {c} * {rest}) = MOD {word} {b} + {c} * BAND (DIV {word} {c}) {rest}\" {{ apply mask_run \"{word}\" \"{ones}\" \"{k}\" \"{}\" \"{b}\" \"{c}\" \"{g}\" >> {{ simp [pow2_num] }} }}; have sum{at} \"{} + {c} * {rest} = {mask}\" {{ simp }}; unfold_at cut{at} [sum{at}]", b - 1, 64 - k, b - 1));
        let whole = self.term(Node::Mul(inner, by));
        self.term(Node::Add(first, whole))
    }

    fn told(&self, x: Term, told: bool) -> String {
        match told {
            true => self.show(x, &plain),
            false => String::new(),
        }
    }

    fn turns(&self, x: Term, out: &mut BTreeSet<Term>) {
        let (a, b) = match self.node(x) {
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b) => (a, b),
            Node::Wrap(a) | Node::Pow2(a) => (a, a),
            _ => return,
        };
        for y in [a, b] {
            if matches!(self.node(y), Node::Sub(m, _) if self.number(m) == Some(u64::MAX)) {
                out.insert(y);
            }
            self.turns(y, out);
        }
    }

    fn topped(&self, x: Term, proof: String) -> String {
        if !self.turned {
            return proof;
        }
        let mut all = BTreeSet::new();
        self.turns(x, &mut all);
        let mut out = String::new();
        for (n, y) in all.into_iter().enumerate() {
            let text = self.show(y, &plain);
            out += &format!("have cap{n} \"{text} <= 18446744073709551615\" {{ diffs; arith }}; ");
        }
        out + &proof
    }

    fn axioms(&mut self, x: Term, told: bool) -> Vec<Axiom> {
        let mut all = self.signed(x).unwrap_or_else(|| self.unsigned(x, told));
        all.extend(self.tail(x));
        all
    }

    fn unsigned(&mut self, x: Term, told: bool) -> Vec<Axiom> {
        let max = self.constant(u64::MAX);
        let one = self.constant(1);
        let zero = self.constant(0);
        let show = |flow: &Self, x: Term| flow.told(x, told);
        let mut out = Vec::new();
        let mut add = |guard: Option<Fact>, fact: Fact, proof: String| {
            let guards = guard.into_iter().collect();
            out.push(Axiom {
                guards,
                fact,
                proof,
            });
        };
        if let Some((a, b)) = self.upper(x) {
            let most = self.constant(u64::MAX - 1);
            add(
                None,
                Fact(x, Cmp::Le, most),
                format!("apply high_most >> {SMALL}"),
            );
            for (a, rule) in [(a, "high_left"), (b, "high_right")] {
                add(None, Fact(x, Cmp::Le, a), format!("apply {rule}; {SMALL}"));
            }
            return out;
        }
        if self.spun(x).is_some() {
            let most = self.constant(u64::from(u32::MAX));
            add(None, Fact(x, Cmp::Le, most), "apply spin_most; simp".into());
            return out;
        }
        match self.node(x) {
            Node::Div(a, b) => {
                let guard = self.number(b).is_none().then_some(Fact(zero, Cmp::Lt, b));
                let proof = format!(
                    "have positive \"0 < {}\" {POSITIVE}; note bounds quotient_bounds \"{}\" \"{}\"; arith",
                    show(self, b),
                    show(self, a),
                    show(self, b)
                );
                let whole = self.term(Node::Mul(b, x));
                let next = self.term(Node::Add(whole, b));
                add(guard, Fact(x, Cmp::Le, a), proof.clone());
                add(guard, Fact(whole, Cmp::Le, a), proof.clone());
                add(guard, Fact(a, Cmp::Lt, next), proof);
                if let Some((inner, limit, rule)) = self.home(x) {
                    let limit = self.constant(limit);
                    let proof = format!("apply {rule}; arith");
                    let guard = Some(Fact(inner, Cmp::Lt, limit));
                    add(guard, Fact(x, Cmp::Eq, inner), proof);
                }
            }
            Node::Mod(a, b) => {
                let guard = self.number(b).is_none().then_some(Fact(zero, Cmp::Lt, b));
                let proof = format!(
                    "have positive \"0 < {}\" {POSITIVE}; note parts div_mod \"{}\" \"{}\"; arith",
                    show(self, b),
                    show(self, a),
                    show(self, b)
                );
                let quotient = self.term(Node::Div(a, b));
                let whole = self.term(Node::Mul(b, quotient));
                let sum = self.term(Node::Add(whole, x));
                let under = format!("{{ {{ apply mod_under; arith }} | {{ {proof} }} }}");
                add(guard, Fact(x, Cmp::Lt, b), under);
                add(guard, Fact(a, Cmp::Eq, sum), proof);
            }
            Node::Scan(..) => {
                let lanes = self.constant(scan::LANES);
                add(None, Fact(x, Cmp::Le, lanes), "apply run_most".into());
            }
            Node::Bits(Logic::Leading | Logic::Trailing, a, _) => {
                let inner = match self.node(x) {
                    Node::Bits(Logic::Leading, ..) => show(self, a),
                    _ => format!("(MOD (aone 1 0 {}) 18446744073709551616)", show(self, a)),
                };
                let most = self.constant(64);
                let proof = format!("note bounds zeros_bounds \"{inner}\"; arith");
                add(None, Fact(x, Cmp::Le, most), proof);
                if matches!(self.node(x), Node::Bits(Logic::Leading, ..)) {
                    let most = self.constant(63);
                    let proof = format!("have some \"0 < {inner}\" {POSITIVE}; note bounds zeros_some \"{inner}\"; arith");
                    add(Some(Fact(zero, Cmp::Lt, a)), Fact(x, Cmp::Le, most), proof);
                    let raised = self.term(Node::Pow2(x));
                    let moved = self.term(Node::Mul(a, raised));
                    let bottom = self.constant(1 << 63);
                    let whole = show(self, moved);
                    let proof = format!("have some \"0 < {inner}\" {POSITIVE}; have small \"{inner} < 18446744073709551616\" {{ arith }}; note bounds zeros_cover \"{inner}\"; have both \"{whole} < 18446744073709551616 /\\ 9223372036854775808 <= {whole}\" {{ apply bounds >> assumption }}; arith");
                    for fact in [Fact(moved, Cmp::Le, max), Fact(bottom, Cmp::Le, moved)] {
                        add(Some(Fact(zero, Cmp::Lt, a)), fact, proof.clone());
                    }
                } else {
                    let text = show(self, a);
                    let small = match self.node(a) {
                        Node::Bits(Logic::And, l, r) => format!(
                            "arith | {{ note bounds band_facts \"{}\" \"{}\"; arith }}",
                            show(self, l),
                            show(self, r)
                        ),
                        _ => "arith".into(),
                    };
                    for bits in (8..=64).step_by(8) {
                        let size = 1u128 << bits;
                        let count = self.constant(bits);
                        let low = match u64::try_from(size) {
                            Ok(size) => {
                                let size = self.constant(size);
                                self.term(Node::Mod(a, size))
                            }
                            Err(_) => {
                                let top = self.constant(1 << 56);
                                self.term(Node::Div(a, top))
                            }
                        };
                        let proof = format!("have none \"MOD {text} {size} = 0\" {{ apply trailing_rest \"{text}\" \"{size}\" \"{bits}\" {{ simp [pow2_num] }} {{ arith }} {{ {small} }} {{ arith }} }}; arith");
                        add(
                            Some(Fact(count, Cmp::Le, x)),
                            Fact(low, Cmp::Eq, zero),
                            proof,
                        );
                    }
                }
            }
            Node::Bits(Logic::Minus, a, b) => {
                let (left, right) = (show(self, a), show(self, b));
                let proof = |rule: &str, first: &str, second: &str| {
                    format!("have one \"{first}\" {{ {CLOSE} }}; have two \"{second} <= 18446744073709551615\" {{ {CLOSE} }}; note bounds {rule} \"{left}\" \"{right}\"; {{ {CLOSE} }}")
                };
                let most = format!("note bounds minus_bounds \"{left}\" \"{right}\"; arith");
                add(None, Fact(x, Cmp::Le, max), most);
                let rest = self.term(Node::Sub(a, b));
                add(
                    Some(Fact(b, Cmp::Le, a)),
                    Fact(x, Cmp::Eq, rest),
                    proof("minus_plain", &format!("{right} <= {left}"), &left),
                );
                let whole = self.term(Node::Add(x, b));
                let next = self.term(Node::Add(a, max));
                let next = self.term(Node::Add(next, one));
                add(
                    Some(Fact(a, Cmp::Lt, b)),
                    Fact(whole, Cmp::Eq, next),
                    proof("minus_round", &format!("{left} < {right}"), &right),
                );
            }
            Node::Bits(Logic::Swap, a, _) => {
                if let Some((inner, _, rule)) = self.home(x) {
                    let proof = format!("apply {rule}; {CLOSE}");
                    add(None, Fact(x, Cmp::Eq, inner), proof);
                }
                let proof = format!("note bounds swap_bounds \"{}\"; arith", show(self, a));
                add(None, Fact(x, Cmp::Le, max), proof);
            }
            Node::Bits(Logic::Carry, a, b) => {
                let sum = self.term(Node::Add(a, b));
                add(None, Fact(x, Cmp::Le, one), CLOSE.into());
                add(
                    Some(Fact(sum, Cmp::Le, max)),
                    Fact(x, Cmp::Eq, zero),
                    CLOSE.into(),
                );
                add(
                    Some(Fact(max, Cmp::Lt, sum)),
                    Fact(x, Cmp::Eq, one),
                    CLOSE.into(),
                );
            }
            Node::Bits(op, a, b) => {
                let mask = self.number(b).filter(|&n| op == Logic::And && wide(n));
                if let Some(mask) = mask.filter(|_| self.tree(a, &mut None).is_none()) {
                    let mut steps = Vec::new();
                    let sum = self.fields(a, mask, told, &mut steps);
                    add(None, Fact(x, Cmp::Eq, sum), steps.join("; ") + "; arith");
                }
                let (left, right) = (show(self, a), show(self, b));
                let rule = match op {
                    Logic::And => "band",
                    Logic::Or => "bor",
                    Logic::Xor => "bxor",
                    _ => return out,
                };
                let proof = format!("note bounds {rule}_facts \"{left}\" \"{right}\"; arith");
                add(None, Fact(x, Cmp::Le, max), proof.clone());
                let sum = self.term(Node::Add(a, b));
                match op {
                    Logic::And => {
                        add(None, Fact(x, Cmp::Le, a), proof.clone());
                        add(None, Fact(x, Cmp::Le, b), proof);
                    }
                    Logic::Or => {
                        let proof = format!("have small \"{left} < WORD\" {{ arith }}; note bounds or_bounds \"{left}\" \"{right}\"; arith");
                        let guard = Some(Fact(a, Cmp::Le, max));
                        add(guard, Fact(a, Cmp::Le, x), proof.clone());
                        add(guard, Fact(x, Cmp::Le, sum), proof);
                        let proof = format!("have small \"{right} < WORD\" {{ arith }}; note bounds or_bounds \"{right}\" \"{left}\"; note swap bor_comm \"{left}\" \"{right}\"; arith");
                        add(Some(Fact(b, Cmp::Le, max)), Fact(b, Cmp::Le, x), proof);
                    }
                    _ => add(
                        None,
                        Fact(x, Cmp::Le, sum),
                        format!("note bounds xor_bounds \"{left}\" \"{right}\"; arith"),
                    ),
                }
            }
            Node::Wrap(a) => {
                let text = show(self, a);
                add(None, Fact(x, Cmp::Le, max), "arith".into());
                add(
                    Some(Fact(a, Cmp::Le, max)),
                    Fact(x, Cmp::Eq, a),
                    format!("apply arith_mod \"{text}\" \"18446744073709551616\" \"0\" \"{text}\" >> {{ arith | {{ diffs; arith }} }}"),
                );
            }
            Node::Pow2(b) => {
                let text = show(self, b);
                add(
                    None,
                    Fact(one, Cmp::Le, x),
                    format!("note bounds pow2_pos \"{text}\"; arith"),
                );
                let limit = self.constant(63);
                let top = self.constant(1 << 63);
                add(
                    Some(Fact(b, Cmp::Le, limit)),
                    Fact(x, Cmp::Le, top),
                    "apply power_bounds; arith".into(),
                );
                if let Node::Add(l, r) = self.node(b) {
                    let twice = |k, n| (self.number(n) == Some(1)).then_some(k);
                    if let Some(k) = twice(l, r).or_else(|| twice(r, l)) {
                        let lower = self.term(Node::Pow2(k));
                        let two = self.constant(2);
                        let product = self.term(Node::Mul(lower, two));
                        let proof = format!("note next power_step \"{}\"; arith", show(self, k));
                        add(None, Fact(x, Cmp::Eq, product), proof);
                    }
                }
            }
            _ => {}
        }
        out
    }

    fn upper(&self, x: Term) -> Option<(Term, Term)> {
        let half = |x: Term| match self.node(x) {
            Node::Div(a, b) if self.number(b) == Some(1 << 32) => Some(a),
            _ => None,
        };
        match self.node(half(half(x)?)?) {
            Node::Mul(a, b) => Some((a, b)),
            _ => None,
        }
    }

    fn spun(&self, x: Term) -> Option<(Term, u8)> {
        let Node::Add(high, low) = self.node(x) else {
            return None;
        };
        let (Node::Mod(product, size), Node::Div(own, step)) = (self.node(high), self.node(low))
        else {
            return None;
        };
        let (Node::Mul(same, scale), Node::Mod(a, word)) = (self.node(product), self.node(own))
        else {
            return None;
        };
        let [scale, step] = [self.number(scale)?, self.number(step)?];
        let whole = [size, word].map(|n| self.number(n)) == [Some(1 << 32); 2];
        let fits = same == own && scale.checked_mul(step) == Some(1 << 32);
        (whole && fits).then_some((a, exponent(step)?))
    }

    fn bitwise(&self) -> bool {
        self.nodes.iter().any(|n| {
            matches!(
                n,
                Node::Div(..) | Node::Mod(..) | Node::Bits(..) | Node::Wrap(_) | Node::Pow2(_)
            )
        })
    }

    fn home(&self, x: Term) -> Option<(Term, u64, &'static str)> {
        let swapped = |x: Term| match self.node(x) {
            Node::Bits(Logic::Swap, a, _) => Some(a),
            _ => None,
        };
        let turned = |x: Term| match self.node(x) {
            Node::Div(a, b) => Some((swapped(a)?, self.number(b)?)),
            _ => Some((swapped(x)?, 1)),
        };
        let (middle, shift) = turned(x)?;
        let (inner, other) = turned(middle)?;
        let rule = match (shift, other) {
            (0x1_0000_0000_0000, 0x1_0000_0000_0000) => (1 << 16, "turn_home_two"),
            (0x1_0000_0000, 0x1_0000_0000) => (1 << 32, "turn_home_four"),
            (1, 1) => (u64::MAX, "turn_home_eight"),
            _ => return None,
        };
        Some((inner, rule.0, rule.1))
    }

    fn turned_twice(&self) -> bool {
        let swaps = |n: &&Node| matches!(n, Node::Bits(Logic::Swap, ..));
        self.nodes.iter().filter(swaps).count() > 1
    }

    fn worded(&self) -> bool {
        self.nodes.iter().any(|n| match n {
            Node::Bits(op, ..) => !op.joins() && !matches!(op, Logic::Leading | Logic::Trailing),
            Node::Sub(a, _) => self.turned && self.number(*a) == Some(u64::MAX),
            _ => false,
        })
    }

    fn operate(&mut self, op: Op, a: Term, b: Term) -> Result<Node, String> {
        Ok(match op {
            Op::Div => Node::Div(a, b),
            Op::Rem => Node::Mod(a, b),
            Op::And => Node::Bits(Logic::And, a, b),
            Op::Or => Node::Bits(Logic::Or, a, b),
            Op::Xor => Node::Bits(Logic::Xor, a, b),
            Op::Minus => Node::Bits(Logic::Minus, a, b),
            Op::Flip => Node::Bits(Logic::Flip, a, b),
            Op::Extend => Node::Bits(Logic::Extend, a, b),
            Op::Slide => Node::Bits(Logic::Slide, a, b),
            Op::Share => Node::Bits(Logic::Share, a, b),
            Op::Signed | Op::Natural | Op::Into | Op::Onto | Op::Fits => self.node(a),
            Op::Join => match self.number(b).filter(|&n| n >= TOP) {
                Some(n) => {
                    let n = self.constant(n.wrapping_neg());
                    Node::Bits(Logic::Minus, a, n)
                }
                None => return self.operate(Op::Add, a, b),
            },
            Op::Take => Node::Bits(Logic::Minus, a, b),
            Op::Grow => return self.operate(Op::Mul, a, b),
            Op::Rest => {
                let share = self.term(Node::Bits(Logic::Share, a, b));
                let whole = self.operate(Op::Mul, share, b)?;
                let whole = self.term(whole);
                Node::Bits(Logic::Minus, a, whole)
            }
            Op::Exact => return Err("signed arithmetic in a contract can only be compared".into()),
            Op::Swap => Node::Bits(Logic::Swap, a, b),
            Op::Not => {
                self.turned = true;
                match self.node(a) {
                    Node::Sub(m, x) if self.number(m) == Some(u64::MAX) => self.node(x),
                    _ => Node::Sub(self.constant(u64::MAX), a),
                }
            }
            Op::Carry => Node::Bits(Logic::Carry, a, b),
            Op::Leading => Node::Bits(Logic::Leading, a, b),
            Op::Trailing => Node::Bits(Logic::Trailing, a, b),
            Op::Add | Op::Mul => {
                let whole = self.term(match op {
                    Op::Add => Node::Add(a, b),
                    _ => Node::Mul(a, b),
                });
                match self.node(whole) {
                    Node::Add(..) | Node::Mul(..) => Node::Wrap(whole),
                    node => node,
                }
            }
            Op::High => {
                let whole = self.term(Node::Mul(a, b));
                let half = self.constant(1 << 32);
                Node::Div(self.term(Node::Div(whole, half)), half)
            }
            Op::Spin => {
                let n = self.number(b).filter(|n| (1..32).contains(n));
                let n = n.ok_or(SPIN)?;
                let size = self.constant(1 << 32);
                let own = self.term(Node::Mod(a, size));
                let (scale, step) = (self.constant(1 << n), self.constant(1 << (32 - n)));
                let product = self.term(Node::Mul(own, scale));
                let high = self.term(Node::Mod(product, size));
                let low = self.term(Node::Div(own, step));
                let whole = self.term(Node::Add(high, low));
                self.node(whole)
            }
            Op::Shl | Op::Shr => {
                let power = match self.number(b) {
                    Some(n) if n > 63 => return Err("a shift distance must be below 64".into()),
                    Some(n) => self.constant(1 << n),
                    None => self.term(Node::Pow2(b)),
                };
                if op == Op::Shr {
                    Node::Div(a, power)
                } else {
                    let product = self.term(Node::Mul(a, power));
                    if self.number(power) == Some(1) {
                        return Ok(self.node(a));
                    }
                    Node::Wrap(product)
                }
            }
        })
    }
}

impl Flow {
    fn known_word(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Num(_)
            | Node::Load(..)
            | Node::Answer(_)
            | Node::Decide(..)
            | Node::Bits(..)
            | Node::Wrap(_)
            | Node::Scan(..) => true,
            Node::Arg(k) => k < spec::FORMAL,
            Node::Param(p) => !self.loose.contains(&p),
            Node::Sub(a, _) => self.known_word(a),
            Node::Div(a, b) => self.known_word(a) && self.number(b).is_some_and(|b| b > 0),
            Node::Mod(_, b) => self.number(b).is_some_and(|b| b > 0),
            Node::Spec(..)
            | Node::Add(..)
            | Node::Mul(..)
            | Node::Pow2(_)
            | Node::Store(..)
            | Node::Memory
            | Node::After
            | Node::Link
            | Node::Lane(..) => false,
        }
    }

    fn low(&mut self, x: Term) -> Term {
        match self.known_word(x) {
            true => x,
            false => self.term(Node::Wrap(x)),
        }
    }

    fn stated(&mut self, op: Op, a: Term, b: Term) -> Result<Node, String> {
        match op {
            Op::Div
            | Op::Rem
            | Op::Shr
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Spin
            | Op::Flip
            | Op::Extend => self.operate(op, a, b),
            Op::Add | Op::Mul | Op::Shl => {
                let whole = self.operate(op, a, b)?;
                let whole = self.term(whole);
                let low = self.low(whole);
                Ok(self.node(low))
            }
            Op::Not => {
                let a = self.low(a);
                match self.node(a) {
                    Node::Sub(_, x) if !self.known_word(x) => {
                        self.turned = true;
                        Ok(Node::Sub(self.constant(u64::MAX), a))
                    }
                    _ => self.operate(op, a, b),
                }
            }
            Op::High
            | Op::Leading
            | Op::Trailing
            | Op::Minus
            | Op::Swap
            | Op::Carry
            | Op::Signed
            | Op::Natural
            | Op::Exact
            | Op::Into
            | Op::Onto
            | Op::Fits
            | Op::Join
            | Op::Take
            | Op::Grow
            | Op::Share
            | Op::Rest
            | Op::Slide => {
                let (a, b) = (self.low(a), self.low(b));
                self.operate(op, a, b)
            }
        }
    }
}

pub(crate) const SPIN: &str = "a rotation distance must be a constant from 1 to 31";
const SMALL: &str = "{ assumption | arith | { unfold [WORD_def]; arith } }";
const ROUNDS: usize = 3;
const CLOSE: &str = "arith | { diffs; arith }";
const TOP: u64 = 1 << 63;
const POSITIVE: &str = "{ arith | assumption | { apply pow2_pos } }";

fn extended(a: u64, bits: u64) -> u64 {
    let off = 64 - bits.clamp(1, 64);
    ((a << off).cast_signed() >> off).cast_unsigned()
}

fn shared(a: u64, b: u64) -> u64 {
    match b {
        0 => 0,
        b => a
            .cast_signed()
            .wrapping_div(b.cast_signed())
            .cast_unsigned(),
    }
}
