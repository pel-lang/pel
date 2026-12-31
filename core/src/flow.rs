pub(crate) mod act;
pub mod adopt;
mod alone;
mod behavior;
pub(crate) use behavior::prove_tree;
pub use behavior::{behavior, Behavior};
mod blocks;
mod build;
mod bytes;
pub mod cache;
mod carry;
mod chain;
mod checks;
mod climb;
mod closed;
pub(crate) mod data;
mod drive;
mod emit;
mod entry;
mod even;
pub mod facts;
mod frame;
mod grow;
mod infer;
mod inline;
mod keep;
mod lane;
mod least;
mod left;
mod linear;
mod merge;
pub mod only;
mod order;
mod pages;
pub use pages::page_plan;
mod parts;
mod placement;
mod prefix;
pub(crate) use prefix::guard as expand_patterns;
mod proof;
mod ratio;
mod release;
mod reuse;
mod ring;
mod rounds;
pub(crate) mod sample;
mod scale;
mod scan;
pub mod separate;
mod sieve;
pub(crate) mod signed;
mod solve;
mod span;
mod spec;
mod system;
mod tell;
mod together;
mod turn;
mod why;
mod wipe;
mod words;

use crate::arm::{cell, input};
use crate::model::{Cmp, Declaration, Id, Obligation, Reason, Region, Size, Test, Value, Version};
use crate::parse::Op;
pub use inline::Inline;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use build::build;
use drive::Part;
pub use drive::{compile, constants, fits, placed, sizes, Feedback, Goal, RunChecks};
pub(crate) use drive::{iterates, library, measured, scans};
pub use entry::{Entry, Prepared};
pub use frame::{proof_frames, FrameWords};
pub use placement::placed_inputs;
pub use proof::events::{events, prefixes, process};
pub use proof::process::LinuxEntry;
pub use proof::workers;
pub(crate) use proof::{File, SPILL};
pub use reuse::Helpers;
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
        Slot::Answer(k) => format!("answer{}", crate::arm::state_index(k)),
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
    Lane(act::Act, Size, [Term; 3]),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Logic {
    And,
    Or,
    Xor,
    Leading,
    Trailing,
    Mirror,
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
            Self::Leading | Self::Trailing | Self::Mirror | Self::Swap | Self::Flip | Self::Extend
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
    Forward(Fact, solve::ReadBack),
    Learned(Claim, usize, usize, usize),
    Write(Term),
    Lane(Term),
    Test(Term),
}

impl Item {
    fn fact(&self) -> Option<Fact> {
        match self {
            Self::Need(_, _, claim) => claim.is_plain().then_some(claim.goal),
            Self::Typed(_, fact) | Self::Forward(fact, _) => Some(*fact),
            Self::Learned(claim, ..) => claim.is_plain().then_some(claim.goal),
            Self::Write(_) | Self::Lane(_) | Self::Test(_) => None,
        }
    }

    fn claim(&self) -> Option<Claim> {
        match self {
            Self::Need(_, _, claim) | Self::Learned(claim, ..) => Some(claim.clone()),
            Self::Typed(_, fact) | Self::Forward(fact, _) => Some((*fact).into()),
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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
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
    soft: bool,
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
struct Numbers {
    table: usize,
    declarations: usize,
    earlier: Arc<[u64]>,
    observed: Arc<[std::sync::atomic::AtomicU64]>,
    budget: usize,
}

#[derive(Clone, Default)]
pub struct Flow {
    numbers: Option<Numbers>,
    nodes: Vec<Node>,
    turned: bool,
    tested: bool,
    ids: linear::Quick<Node, Term>,
    free: Vec<BTreeSet<usize>>,
    blocks: Vec<Block>,
    dispatch_exits: BTreeSet<usize>,
    order: Vec<usize>,
    params: usize,
    loose: BTreeSet<usize>,
    globals: Vec<Fact>,
    rooms: Vec<crate::model::Region>,
    entry_slots: usize,
    resources: frame::Frame,
    halved: bool,
    refused: std::collections::BTreeSet<usize>,
    duties: Vec<(usize, Claim)>,
    typed: Vec<(usize, Fact)>,
    units: BTreeMap<usize, crate::model::Unit>,
    fixed: BTreeMap<usize, u64>,
    tabled: BTreeMap<Region, usize>,
    known: BTreeSet<usize>,
    sizes: BTreeMap<usize, crate::model::Count>,
    specs: Vec<Arc<Definition>>,
    lemmas: Vec<Arc<Proved>>,
    keeping: bool,
    quiet: usize,
    apart: Vec<(usize, usize)>,
    climbing: bool,
    bare: bool,
    others: bool,
    twins: Vec<(usize, usize)>,
    share: usize,
    awake: bool,
    brisk: bool,
    carry: BTreeSet<Term>,
    idle: BTreeSet<usize>,
    memory: std::cell::RefCell<linear::Memory>,
    work: std::cell::Cell<usize>,
    most: std::cell::Cell<Option<usize>>,
    lists: Vec<Vec<Actual>>,
    labels: BTreeMap<usize, String>,
    ensures: Vec<Claim>,
    asked: Vec<Claim>,
    freed: Vec<(usize, Claim)>,
    found: BTreeMap<usize, Vec<Claim>>,
    patterns: BTreeMap<usize, prefix::Pattern<Claim>>,
    answers: usize,
    words: usize,
    rich: bool,
    classes: Vec<scan::Class>,
    glides: BTreeMap<usize, scan::Glide>,
    vector_loops: BTreeMap<usize, blocks::VectorLoop>,
    licences: Vec<String>,
    single: BTreeMap<usize, String>,
    clean: BTreeSet<usize>,
    measure: Option<Term>,
    swaps: Vec<(Fact, Fact)>,
    checks: BTreeMap<Term, checks::Check>,
    sources: sieve::Sources,
    titles: tell::Titles,
    wide: BTreeSet<Term>,
    places: BTreeMap<Term, lane::Place>,
    lookups: BTreeMap<Term, (Vec<Term>, Term)>,
    seats: BTreeMap<Term, u16>,
    spots: BTreeMap<Term, (Term, Term, u8)>,
    joints: BTreeMap<Term, merge::Joint>,
    arithmetic_steps: BTreeMap<Term, scale::Step>,
    lane_steps: BTreeMap<Term, ratio::Step>,
    shaded: bool,
    lanes: bool,
    turning: bool,
    strips: Vec<Strip>,
    halt: Option<rounds::Halt>,
}

struct Mark {
    terms: usize,
    lists: usize,
    memory: linear::Memory,
    work: usize,
}

#[derive(Clone, Copy)]
struct Strip {
    region: Region,
    at: usize,
    own: usize,
    lows: usize,
    highs: usize,
    alone: bool,
}

fn strips(part: &crate::parse::Function, helpers: &[crate::parse::Function]) -> Vec<Strip> {
    let all = helpers.iter().filter_map(|h| h.team.as_ref());
    let own = |t: &&crate::parse::Team| part.name == t.piece || part.team.as_ref() == Some(*t);
    let Some(team) = all.into_iter().find(own) else {
        return Vec::new();
    };
    let each = team.strips.iter().filter_map(|s| {
        let region = part.signature.buffer(&s.slice)?.region;
        Some(Strip {
            region,
            at: s.at,
            own: s.own,
            lows: s.lows,
            highs: s.highs,
            alone: s.alone,
        })
    });
    each.collect()
}

const FLOORS: [&str; 7] = [
    "16 <= j ==> ",
    "promises 16 ",
    "observed t 16 ",
    "covered 16 ",
    "certified 16 ",
    "apply same_keeping \"t\" \"16\" \"18\" ",
    "covered_deeper \"16\" ",
];

pub fn eased(text: &str) -> String {
    let all = FLOORS.iter();
    all.fold(text.to_string(), |text, old| {
        text.replace(old, &old.replace("16", "18"))
    })
}

fn passing(image: &[u8]) -> bool {
    let words = image.as_chunks::<4>().0.iter();
    let words = words.map(|w| u32::from_le_bytes(*w));
    let steps = words.map_while(crate::arm::Insn::read);
    let mut all = steps.flat_map(crate::arm::Insn::written);
    all.any(|r| r == 16 || r == 17)
}

pub struct Unit {
    pub(crate) touched: std::collections::BTreeSet<crate::arm::Reg>,
    pub(crate) kernel: Option<crate::parse::Kernel>,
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
    pub lacking: Vec<(usize, String)>,
    pub(crate) finer: bool,
    pub found: String,
    pub checks: String,
    pub left: String,
    pub facts: String,
}

impl Unit {
    pub fn whole(&self) -> bool {
        self.unsolved == 0 && self.lacking.is_empty()
    }

    pub fn eased(mut self: Box<Self>) -> Box<Self> {
        if passing(&self.image) {
            for text in [&mut self.reference, &mut self.demands, &mut self.candidate] {
                *text = eased(text);
            }
            for file in &mut self.files {
                file.text = eased(&file.text);
            }
        }
        self
    }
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

    fn mark(&mut self) -> Mark {
        Mark {
            terms: self.nodes.len(),
            lists: self.lists.len(),
            memory: self.memory.take(),
            work: self.work.get(),
        }
    }

    fn forget(&mut self, mark: Mark) {
        for node in self.nodes.drain(mark.terms..) {
            self.ids.remove(&node);
        }
        self.free.truncate(mark.terms);
        self.lists.truncate(mark.lists);
        self.memory.replace(mark.memory);
        self.work.set(mark.work);
    }

    fn once(&self, value: Term) -> Term {
        let Node::Mod(a, size) = self.node(value) else {
            return value;
        };
        match self.node(a) {
            Node::Mod(_, own) if own == size => self.once(a),
            _ => value,
        }
    }

    fn observe(&self, node: Node) {
        if let (Some(numbers), Node::Num(n)) = (&self.numbers, node) {
            if let Ok(n) = u16::try_from(n) {
                let word = &numbers.observed[usize::from(n / 64)];
                let bit = 1 << (n % 64);
                if word.load(std::sync::atomic::Ordering::Relaxed) & bit == 0 {
                    word.fetch_or(bit, std::sync::atomic::Ordering::Relaxed);
                }
            }
        }
    }

    fn interned(&self, node: Node) -> Option<Term> {
        self.observe(node);
        self.ids.get(&node).copied()
    }

    fn term(&mut self, node: Node) -> Term {
        self.lanes |= matches!(node, Node::Lane(..));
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
                Logic::Mirror => a.reverse_bits(),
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
        if let Some(x) = self.interned(node) {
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

    fn implicit<T>(&mut self, table: Option<usize>, run: impl FnOnce(&mut Self) -> T) -> T {
        let observed = self.numbers.take_if(|n| Some(n.table) == table);
        let found = run(self);
        if let Some(numbers) = observed {
            self.numbers = Some(numbers);
        }
        found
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
        self.replace_shared(x, with, &mut BTreeMap::new())
    }

    fn replace_shared(
        &mut self,
        x: Term,
        with: &BTreeMap<usize, Term>,
        done: &mut BTreeMap<Term, Term>,
    ) -> Term {
        if let Some(&y) = done.get(&x) {
            return y;
        }
        if let Node::Param(p) = self.node(x) {
            return with.get(&p).copied().unwrap_or(x);
        }
        if self.free[x.0].iter().all(|p| !with.contains_key(p)) {
            return x;
        }
        let y = self.children(x, &mut |flow, child| flow.replace_shared(child, with, done));
        done.insert(x, y);
        y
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

    fn ceiling(&self, x: Term) -> u64 {
        match self.node(x) {
            Node::Num(n) => n,
            Node::Load(_, _, _, size) if size.bytes() < 8 => u64::MAX >> (64 - 8 * size.bytes()),
            Node::Mod(a, m) => match self.number(m) {
                Some(m) if m > 0 => self.ceiling(a).min(m - 1),
                _ => u64::MAX,
            },
            Node::Div(a, d) => match self.number(d) {
                Some(d) if d > 0 => self.ceiling(a) / d,
                _ => self.ceiling(a),
            },
            Node::Add(a, b) => self.ceiling(a).saturating_add(self.ceiling(b)),
            Node::Mul(a, b) => self.ceiling(a).saturating_mul(self.ceiling(b)),
            Node::Sub(a, _) => self.ceiling(a),
            Node::Bits(Logic::And, a, b) => self.ceiling(a).min(self.ceiling(b)),
            Node::Bits(Logic::Or | Logic::Xor, a, b) => {
                let most = self.ceiling(a).max(self.ceiling(b));
                u64::MAX.checked_shr(most.leading_zeros()).unwrap_or(0)
            }
            _ => u64::MAX,
        }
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
}

fn ones(n: u64) -> Option<u64> {
    (n > 0 && n.trailing_ones() == n.count_ones()).then(|| u64::from(n.count_ones()))
}

fn exponent(n: u64) -> Option<u8> {
    n.is_power_of_two().then(|| n.trailing_zeros() as u8)
}

fn wide(mask: u64) -> bool {
    let low = mask.trailing_zeros();
    if mask > 0 && (mask >> low).trailing_ones() == mask.count_ones() {
        return low > 0;
    }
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
    runs > 1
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
        if self.bare {
            all.extend(self.word_row(x));
            all.extend(self.word_part(x));
            all.extend(self.borrow(x));
            all.extend(self.member(x));
        }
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
                add(
                    Some(Fact(zero, Cmp::Lt, a)),
                    Fact(x, Cmp::Lt, a),
                    format!("apply {rule}_strict {POSITIVE} {SMALL}"),
                );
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
                if let (Some(size), Node::Pow2(k)) = (self.number(a).and_then(ones), self.node(b)) {
                    let limit = self.constant(size);
                    let (guard, kept, rule) = match self.node(k) {
                        Node::Sub(most, z) if most == limit => (z, z, "ones_kept"),
                        _ => (k, self.term(Node::Sub(limit, k)), "ones_shift"),
                    };
                    let raised = self.term(Node::Pow2(kept));
                    let low = self.term(Node::Sub(raised, one));
                    let near = show(self, guard);
                    let proof = format!(
                        "have near \"{near} <= {size}\" {{ arith | {{ diffs; arith }} }}; have full \"pow2 {size} = {}\" {{ simp [pow2_num] }}; note gone {rule} \"{size}\" \"{near}\" \"{}\"; apply gone >> arith",
                        1u128 << size,
                        show(self, a)
                    );
                    add(
                        Some(Fact(guard, Cmp::Le, limit)),
                        Fact(x, Cmp::Eq, low),
                        proof,
                    );
                }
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
                if let Some((left, right)) = self.shorter(a, b) {
                    let [l, r, m] = [left, right, b].map(|x| show(self, x));
                    let proof = |rule: &str, first: &str, second: &str| {
                        format!("have one \"{first}\" {{ {CLOSE} }}; have two \"{second} < {m}\" {{ {CLOSE} }}; note round {rule} \"{m}\" \"{l}\" \"{r}\"; {{ {CLOSE} }}")
                    };
                    let whole = self.term(Node::Add(x, right));
                    let over = self.term(Node::Add(left, b));
                    add(
                        Some(Fact(left, Cmp::Lt, right)),
                        Fact(whole, Cmp::Eq, over),
                        proof("minus_short", &format!("{l} < {r}"), &r),
                    );
                    add(
                        Some(Fact(right, Cmp::Le, left)),
                        Fact(whole, Cmp::Eq, left),
                        proof("minus_level", &format!("{r} <= {l}"), &l),
                    );
                }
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
                    let proof = format!("have some \"0 < {inner}\" {POSITIVE}; have small \"{inner} < 18446744073709551616\" {{ arith | {{ diffs; arith }} }}; note bounds zeros_cover \"{inner}\"; have both \"{whole} < 18446744073709551616 /\\ 9223372036854775808 <= {whole}\" {{ apply bounds >> assumption }}; arith");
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
                    if self.known_word(a) {
                        let most = self.constant(63);
                        let proof =
                            format!("apply trailing_some \"{text}\" {{ {small} }} {POSITIVE}");
                        add(Some(Fact(zero, Cmp::Lt, a)), Fact(x, Cmp::Le, most), proof);
                    }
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
            Node::Bits(Logic::Or, a, b) if self.bare && self.number(b).is_some() => {
                let size = self.number(b).unwrap_or(0);
                if size.is_power_of_two() && self.ceiling(a) < size.saturating_mul(2) {
                    let bits = size.trailing_zeros();
                    let rest = self.term(Node::Mod(a, b));
                    let sum = self.term(Node::Add(b, rest));
                    let proof = format!(
                        "apply or_over \"{bits}\" {{ simp [pow2_num] }} {{ simp }} {{ {CLOSE} }}"
                    );
                    add(None, Fact(x, Cmp::Eq, sum), proof);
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
                if a == zero {
                    if let Node::Bits(Logic::Minus, l, r) = self.node(b) {
                        let flipped = Node::Bits(Logic::Minus, r, l);
                        let other = self.term(flipped);
                        if self.node(other) == flipped {
                            out.push(Axiom {
                                guards: vec![Fact(l, Cmp::Le, max), Fact(r, Cmp::Le, max)],
                                fact: Fact(x, Cmp::Eq, other),
                                proof: format!("apply minus_reverse >> {{ {CLOSE} }}"),
                            });
                        }
                    }
                }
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
                if let Some((fact, proof)) = self.join_sum(x, told).filter(|_| self.bare) {
                    add(None, fact, proof);
                }
                if let Some((most, proof)) = self.sized(x).filter(|_| self.bare) {
                    let most = self.constant(most);
                    add(None, Fact(x, Cmp::Le, most), format!("{proof}; arith"));
                }
                let mask = self.number(b).filter(|&n| op == Logic::And && wide(n));
                let bare = self.bare || self.tree(a, &mut None).is_none();
                if let Some(mask) = mask.filter(|_| bare) {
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
                        let proof = format!("have small \"{left} < WORD\" {{ arith | {{ rewrite [WORD_def]; arith }} }}; note bounds or_bounds \"{left}\" \"{right}\"; arith");
                        let guard = Some(Fact(a, Cmp::Le, max));
                        add(guard, Fact(a, Cmp::Le, x), proof.clone());
                        add(guard, Fact(x, Cmp::Le, sum), proof);
                        let proof = format!("have small \"{right} < WORD\" {{ arith | {{ rewrite [WORD_def]; arith }} }}; note bounds or_bounds \"{right}\" \"{left}\"; note swap bor_comm \"{left}\" \"{right}\"; arith");
                        add(Some(Fact(b, Cmp::Le, max)), Fact(b, Cmp::Le, x), proof);
                        if self.bare && self.utmost(a) < u64::MAX && self.utmost(b) < u64::MAX {
                            let none = Some(Fact(x, Cmp::Eq, zero));
                            let first = format!("have small \"{left} < WORD\" {{ {} }}; note bounds or_bounds \"{left}\" \"{right}\"; arith", self.in_word(a));
                            let last = format!("have small \"{right} < WORD\" {{ {} }}; note bounds or_bounds \"{right}\" \"{left}\"; note swap bor_comm \"{left}\" \"{right}\"; arith", self.in_word(b));
                            add(none, Fact(a, Cmp::Eq, zero), first);
                            add(none, Fact(b, Cmp::Eq, zero), last);
                        }
                    }
                    _ => {
                        add(
                            None,
                            Fact(x, Cmp::Le, sum),
                            format!("note bounds xor_bounds \"{left}\" \"{right}\"; arith"),
                        );
                        if self.bare && self.utmost(a) < u64::MAX && self.utmost(b) < u64::MAX {
                            let proof = format!(
                                "apply xor_equal {{ {} }} {{ {} }} {{ {CLOSE} }}",
                                self.in_word(a),
                                self.in_word(b)
                            );
                            add(Some(Fact(x, Cmp::Eq, zero)), Fact(a, Cmp::Eq, b), proof);
                        }
                    }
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
                    "apply power_bounds >> { arith | { diffs; arith } }".into(),
                );
                if let Node::Sub(top, z) = self.node(b) {
                    let top = self.number(top).filter(|n| (63..=65).contains(n));
                    if let (Some(top), Node::Bits(Logic::Leading, a, _)) = (top, self.node(z)) {
                        let inner = show(self, a);
                        let part = |flow: &mut Self, n: u64| match n {
                            1 => a,
                            _ => {
                                let n = flow.constant(n);
                                flow.term(Node::Mul(a, n))
                            }
                        };
                        let (high, low) = match top {
                            63 => (a, None),
                            _ => (
                                part(self, 1 << (top - 63)),
                                Some(part(self, 1 << (top - 64))),
                            ),
                        };
                        let under = match low {
                            Some(low) => Fact(low, Cmp::Lt, x),
                            None => {
                                let two = self.constant(2);
                                let twice = self.term(Node::Mul(x, two));
                                Fact(a, Cmp::Lt, twice)
                            }
                        };
                        let proof = format!("have some \"0 < {inner}\" {POSITIVE}; have small \"{inner} < 18446744073709551616\" {{ arith | {{ diffs; arith }} }}; note bounds zeros_{top} \"{inner}\"; have both \"{} <= {} /\\ {} < {}\" {{ apply bounds >> assumption }}; arith", show(self, x), show(self, high), show(self, under.0), show(self, under.2));
                        for fact in [Fact(x, Cmp::Le, high), under] {
                            add(Some(Fact(zero, Cmp::Lt, a)), fact, proof.clone());
                        }
                    }
                }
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

    fn laned(&self) -> bool {
        self.lanes || !self.wide.is_empty()
    }

    fn bitwise(&self) -> bool {
        let act = |n: &Node| {
            matches!(
                n,
                Node::Lane(act, ..) if act.reckons()
            )
        };
        self.ids.keys().any(act) || {
            self.ids.keys().any(|n| {
                matches!(
                    n,
                    Node::Div(..) | Node::Mod(..) | Node::Bits(..) | Node::Wrap(_) | Node::Pow2(_)
                )
            })
        }
    }

    fn shorter(&self, x: Term, size: Term) -> Option<(Term, Term)> {
        let Node::Bits(Logic::Minus, a, b) = self.node(x) else {
            return None;
        };
        let m = self.number(size)?;
        let near = |x: Term| match self.node(x) {
            Node::Num(n) => n < m,
            Node::Load(_, _, _, own) | Node::Lane(act::Act::At, own, _) => {
                own.limit() <= u128::from(m)
            }
            _ => false,
        };
        (near(a) && near(b) && [1 << 8, 1 << 16, 1 << 32].contains(&m)).then_some((a, b))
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
        self.ids.keys().filter(swaps).count() > 1
    }

    fn worded(&self) -> bool {
        if self
            .ids
            .keys()
            .any(|n| matches!(n, Node::Lane(act::Act::Sub, ..)))
        {
            return true;
        }
        self.ids.keys().any(|n| match n {
            Node::Bits(op, ..) => {
                !op.joins() && !matches!(op, Logic::Leading | Logic::Trailing | Logic::Mirror)
            }
            Node::Sub(a, _) => self.turned && self.number(*a) == Some(u64::MAX),
            _ => false,
        })
    }

    fn operate(&mut self, op: Op, a: Term, b: Term) -> Result<Node, String> {
        if let Some((x, y)) = self.number(a).zip(self.number(b)) {
            let found = match op {
                Op::Add => Some(x.wrapping_add(y)),
                Op::Mul => Some(x.wrapping_mul(y)),
                Op::High => Some(((u128::from(x) * u128::from(y)) >> 64) as u64),
                Op::Shl if y < 64 => Some(x << y),
                _ => None,
            };
            if let Some(n) = found {
                return Ok(Node::Num(n));
            }
        }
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
