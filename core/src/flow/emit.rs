use super::act::Act;
use super::checks;
use super::frame::argument;
use super::lane::{Form, Make, Step};
use super::merge::Turned;
use super::signed::Side;
use super::{End, Fact, Flow, Item, Logic, Node, Term};
use crate::arm::{input, Gate, Insn, Lanes, Trio, Vector, CELLS, FRAME, HIGH, SLOT};
use crate::model::{Cmp, Size, DIRECT, INPUTS, TABLES};
use std::collections::{BTreeMap, BTreeSet, HashSet};

type Reg = u16;

#[derive(Clone, Copy)]
pub(super) struct Comparison {
    pub a: Term,
    pub b: Term,
    pub wide: bool,
}

#[derive(Clone, Default)]
pub(super) struct Segment {
    pub comparison: Option<Comparison>,
    pub code: Vec<Insn>,
    pub entry: BTreeMap<Term, Reg>,
    pub offset: usize,
    pub jumped: Option<usize>,
    pub following: Option<usize>,
    pub passed: BTreeSet<usize>,
    pub hops: BTreeSet<usize>,
    pub wraps: BTreeSet<usize>,
    pub spared: BTreeMap<usize, Term>,
    pub twins: BTreeMap<usize, (Term, Term)>,
    pub turns: BTreeMap<usize, Turned>,
    pub made: BTreeMap<usize, Term>,
    pub plan: BTreeMap<usize, Vec<Term>>,
    pub step_proofs: BTreeMap<usize, Vec<(Fact, String)>>,
    pub back: BTreeMap<Term, (usize, Reg)>,
    pub chain: Option<Chain>,
    pub choice: Option<Choice>,
    pub table: Option<Table>,
    pub epilogue: Option<usize>,
    pub sure: Option<usize>,
    pub seats: BTreeMap<Reg, Term>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Choice {
    pub arms: [usize; 2],
    pub to: usize,
    pub own: Term,
    pub values: [Term; 2],
}

#[derive(Clone, Debug)]
pub(super) struct Chain {
    pub links: Vec<usize>,
    pub to: usize,
    pub out: usize,
    pub test: Joined,
}

#[derive(Clone, Debug)]
pub(super) enum Joined {
    Any(Term, Vec<u16>),
    Outside(Term, u16, u16),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Input {
    slot: usize,
    place: usize,
}

#[derive(Clone)]
pub(super) struct Code {
    pub placed: Vec<usize>,
    pub segments: BTreeMap<usize, Segment>,
    pub size: usize,
    pub own: usize,
    pub base: usize,
    pub linked: bool,
    pub touched: BTreeSet<Reg>,
    pub kept: Vec<Reg>,
    pub left: BTreeMap<usize, Reg>,
    pub inputs: Option<Vec<Input>>,
    pub frame: u16,
    pub cells: u16,
    pub spots: BTreeMap<usize, u16>,
    pub depth: Depth,
    pub flat: Vec<Insn>,
    pub raw: Vec<(usize, Reg, u8)>,
    pub dead: BTreeSet<usize>,
}

impl Code {
    fn argument(&self, index: usize) -> Reg {
        argument(
            self.inputs
                .as_ref()
                .map_or(index, |given| given[index].place),
        )
    }

    pub fn places(&self) -> BTreeSet<Reg> {
        self.touched.range(SLOT..FRAME).copied().collect()
    }
}

const STEP: u64 = 4080;
const ROOM: u64 = 36864;
const ZR: Reg = 31;
const VECTOR: Reg = SLOT + 24;
const CONSTANT: Reg = VECTOR + 3;
const ZERO: Reg = VECTOR + 7;

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Depth {
    pub unit: u64,
    pub base: u64,
}

#[derive(Clone, Copy)]
pub(super) struct Mode {
    pub private: bool,
    pub roomy: bool,
    pub recursive: bool,
    pub upper: bool,
    pub deep: bool,
}

impl Code {
    pub(super) fn again(callees: &[&Self]) -> Self {
        let mut touched = (0..15).collect::<BTreeSet<_>>();
        let far = (DIRECT..INPUTS).map(input);
        touched.extend(far.flat_map(|r| [Some(r), lost(r)]).flatten());
        for code in callees {
            touched.extend(&code.touched);
        }
        Self {
            placed: Vec::new(),
            segments: BTreeMap::new(),
            size: 0,
            own: 0,
            base: 0,
            linked: true,
            touched,
            kept: Vec::new(),
            left: BTreeMap::new(),
            inputs: None,
            frame: 0,
            cells: 0,
            spots: BTreeMap::new(),
            depth: Depth::default(),
            flat: Vec::new(),
            raw: Vec::new(),
            dead: BTreeSet::new(),
        }
    }
}

pub(super) const PLACES: usize = 48;
pub(super) const PRESSURE: &str =
    "register pressure exceeds the available registers without a stack bound";
const CROWD: &str = "too many vectors are alive at once, a function has 24 registers for them";

pub(super) fn crowded(text: &str) -> bool {
    text.contains(PRESSURE) || text.contains(CROWD)
}

const ADDRESS: f64 = 3.0;
const STRETCH: f64 = 16.0;
const CHAIN: f64 = 6.0;
const LOOP: f64 = 8.0;
const MARGIN: f64 = 1.4;
const RARE: f64 = 4.0;
pub(super) const SKIP: u32 = u32::MAX;
const NEAR: u32 = 16;
pub(super) const CODE: usize = 1 << 20;

mod dispatch;
mod packed;
mod rooms;
pub(super) use rooms::{dense, Table, LEAST};

struct Near<'a> {
    callees: &'a [&'a Code],
    next: Option<usize>,
    spots: &'a BTreeMap<usize, usize>,
}

type Early = BTreeMap<usize, BTreeMap<Term, f64>>;

fn drop(early: &mut Early, h: usize, x: Term) {
    if let Some(all) = early.get_mut(&h) {
        all.remove(&x);
    }
    early.retain(|_, all| !all.is_empty());
}

fn halve(early: &mut Early) {
    let all = early
        .iter()
        .flat_map(|(&h, all)| all.iter().map(move |(&x, &n)| (n, h, x)));
    let mut all = all.collect::<Vec<_>>();
    all.sort_by(|a, b| a.0.total_cmp(&b.0).then((a.1, a.2).cmp(&(b.1, b.2))));
    for &(_, h, x) in &all[..all.len().div_ceil(2)] {
        drop(early, h, x);
    }
}

struct Plan {
    computed: Vec<Term>,
    twins: BTreeMap<Term, Term>,
    live: BTreeSet<Term>,
}

enum Stop {
    Full(Vec<Term>),
    Astray(Term),
    Wide(BTreeSet<usize>),
    Other(String),
}

impl From<String> for Stop {
    fn from(text: String) -> Self {
        Stop::Other(text)
    }
}

impl From<&str> for Stop {
    fn from(text: &str) -> Self {
        Stop::Other(text.into())
    }
}

pub(super) fn steps(frame: u16) -> impl DoubleEndedIterator<Item = u16> {
    let size = u64::from(frame);
    (0..size.div_ceil(STEP)).map(move |i| (size - i * STEP).min(STEP) as u16)
}

fn slots(mode: Mode, reserved: Reg) -> Vec<Reg> {
    let low = (SLOT..SLOT + 8).chain(SLOT + 16..HIGH);
    let high = (HIGH..HIGH + 8).chain(HIGH + 16..HIGH + 32);
    let all = match mode.upper {
        true => high.chain(low).collect::<Vec<_>>(),
        false => low.chain(high).collect(),
    };
    let near = all.into_iter().filter(|_| !mode.recursive);
    let far = (FRAME + reserved..FRAME + CELLS).filter(|_| mode.roomy);
    match mode.deep {
        true => far.chain(near).collect(),
        false => near.chain(far).collect(),
    }
}

pub(super) fn lost(r: Reg) -> Option<Reg> {
    (SLOT..HIGH).contains(&r).then_some(r + HIGH - SLOT)
}

fn vectors(lanes: bool) -> impl Iterator<Item = Reg> {
    let top = if lanes { VECTOR } else { HIGH };
    (SLOT..SLOT + 8).chain(SLOT + 16..top)
}

struct Limits<'a> {
    file: Reg,
    lanes: bool,
    signs: bool,
    slots: &'a [Reg],
    spilled: &'a BTreeSet<Term>,
    fixed: Option<Term>,
    prefer: &'a BTreeMap<Term, BTreeSet<Reg>>,
    reuse: &'a BTreeMap<Term, BTreeSet<Reg>>,
    parked: &'a BTreeSet<(Term, usize)>,
    apart: &'a BTreeSet<usize>,
    waits: &'a BTreeSet<Term>,
    at: std::cell::Cell<usize>,
}

impl Limits<'_> {
    fn order(&self, x: Term) -> Vec<Reg> {
        let mut out = self.slots.to_vec();
        out.retain(|&r| !self.lanes || r >= FRAME || r % 32 < VECTOR % 32);
        let (prefer, reuse) = (self.prefer.get(&x), self.reuse.get(&x));
        let waits = self.waits.contains(&x);
        if prefer.is_none() && reuse.is_none() && !waits {
            return out;
        }
        let late = |r| match r {
            _ if !waits => 0,
            HIGH..FRAME => 0,
            FRAME.. => 1,
            _ => 2,
        };
        let lacks = |of: Option<&BTreeSet<Reg>>, r| of.is_none_or(|s| !s.contains(&r));
        out.sort_by_cached_key(|&r| (lacks(prefer, r), lacks(reuse, r), late(r)));
        out
    }
}

fn returned(code: &Code, args: &[Term], x: Term) -> Option<(usize, Reg)> {
    let mut own = args.iter().enumerate().filter(|a| *a.1 == x);
    own.find_map(|(j, _)| code.left.get(&j).map(|&r| (j, r)))
}

fn intact(code: &Code, args: &[Term], x: Term, r: Reg) -> bool {
    let taken = |(j, &y): (usize, &Term)| {
        let place = code.argument(j);
        place == r && y != x || lost(place) == Some(r)
    };
    !code.touched.contains(&r) && !args.iter().enumerate().any(taken)
}

type Wishes = BTreeMap<Term, BTreeSet<Reg>>;

struct Machine<'a> {
    limits: &'a Limits<'a>,
    wishes: &'a Wishes,
    first: Wishes,
    copies: BTreeMap<Term, Reg>,
    pins: BTreeSet<Reg>,
    held: BTreeMap<Term, Reg>,
    uses: BTreeMap<Term, usize>,
    keep: BTreeSet<Term>,
    avoid: BTreeMap<Term, BTreeSet<Reg>>,
    wide: &'a BTreeSet<Term>,
    seats: &'a BTreeMap<Term, Reg>,
    code: Vec<Insn>,
    wraps: BTreeSet<usize>,
    spared: BTreeMap<usize, Term>,
    twins: BTreeMap<usize, (Term, Term)>,
    turns: BTreeMap<usize, Turned>,
    made: BTreeMap<usize, Term>,
}

impl Machine<'_> {
    fn alive(&self, x: Term) -> bool {
        self.keep.contains(&x) || self.uses.get(&x).is_some_and(|&n| n > 0)
    }

    fn busy(&self) -> BTreeSet<Reg> {
        let held = self.held.iter().filter(|(&x, _)| self.alive(x));
        let both = |(x, &r): (&Term, &Reg)| [Some(r), self.other(*x, r)];
        held.flat_map(both).flatten().collect()
    }

    fn other(&self, x: Term, r: Reg) -> Option<Reg> {
        lost(r).filter(|_| self.wide.contains(&x))
    }

    fn vector(&self, x: Term, shut: &[Reg]) -> Result<Reg, Stop> {
        let busy = self.busy();
        let open = |r: &Reg| {
            let far = lost(*r).is_some_and(|h| busy.contains(&h));
            !far && !busy.contains(r) && !shut.contains(r) && !self.avoids(x, *r)
        };
        let all = vectors(self.limits.lanes).filter(open);
        all.min_by_key(|r| (self.wishes(x, *r), *r))
            .ok_or_else(|| Stop::Other(CROWD.into()))
    }

    fn full(&self, x: Term, open: impl Fn(Reg) -> bool) -> Stop {
        let blocked = self
            .held
            .iter()
            .filter(|(&y, &r)| self.alive(y) && open(r) && !self.pins.contains(&r));
        let mut out = blocked.map(|(&y, _)| y).collect::<Vec<_>>();
        let stuck = |y: &Term| self.limits.fixed == Some(*y) || self.limits.spilled.contains(y);
        if out.iter().all(stuck) {
            out.push(x);
        }
        Stop::Full(out)
    }

    fn free(&mut self, x: Term) -> Result<Reg, Stop> {
        let busy = self.busy();
        let brief = self.limits.spilled.contains(&x);
        let open = |r: Reg| r < self.limits.file && (brief || !self.avoids(x, r));
        let cached = self.copies.values().copied().collect::<BTreeSet<_>>();
        let found = (0..self.limits.file)
            .filter(|r| open(*r) && !busy.contains(r) && !self.pins.contains(r))
            .min_by_key(|r| (cached.contains(r), self.wishes(x, *r), *r));
        let r = found.ok_or_else(|| self.full(x, open))?;
        self.copies.retain(|_, c| *c != r);
        Ok(r)
    }

    fn slot(&self, x: Term) -> Result<Reg, Stop> {
        let busy = self.busy();
        let open = |r: &Reg| {
            let clear = lost(*r).is_none_or(|h| !busy.contains(&h));
            clear && !busy.contains(r) && !self.avoids(x, *r)
        };
        let order = self.limits.order(x).into_iter();
        let mut order = order.filter(|r| *r >= SLOT);
        order.find(open).ok_or_else(|| PRESSURE.into())
    }

    fn avoids(&self, x: Term, r: Reg) -> bool {
        match self.seats.get(&x) {
            Some(&seat) if seat != r => return true,
            None if self.seats.values().any(|&seat| seat == r) => return true,
            _ => {}
        }
        let far = self.other(x, r);
        let shut = |a: &BTreeSet<Reg>| a.contains(&r) || far.is_some_and(|h| a.contains(&h));
        self.avoid.get(&x).is_some_and(shut)
    }

    fn wishes(&self, x: Term, r: Reg) -> u8 {
        let has = |of: &Wishes| of.get(&x).is_some_and(|w| w.contains(&r));
        match (has(&self.first), has(self.wishes)) {
            (true, _) => 0,
            (false, true) => 1,
            _ => 2,
        }
    }

    fn hold(&mut self, x: Term, r: Reg) {
        self.held.retain(|_, held| *held != r);
        self.held.insert(x, r);
    }

    fn stash(&mut self, x: Term, from: Reg) -> Result<Reg, Stop> {
        let to = self.slot(x)?;
        self.code.push(Insn::Stash(to, from));
        self.hold(x, to);
        self.copies.insert(x, from);
        Ok(to)
    }

    fn near(&self, x: Term) -> Option<Reg> {
        let copy = self.copies.get(&x);
        copy.or_else(|| self.held.get(&x)).copied()
    }

    fn grab(&mut self, x: Term) -> Result<Reg, Stop> {
        let r = self.near(x).ok_or("missing operand register")?;
        if self.wide.contains(&x) {
            return Ok(r);
        }
        let r = if r < SLOT {
            r
        } else {
            let d = self.free(Term(usize::MAX))?;
            self.code.push(Insn::Recall(d, r));
            self.copies.insert(x, d);
            d
        };
        self.pins.insert(r);
        Ok(r)
    }

    fn used(&mut self, x: Term) {
        if let Some(n) = self.uses.get_mut(&x) {
            *n -= 1;
        }
    }
}

pub(super) fn load_constant(code: &mut Vec<Insn>, d: Reg, n: u64) {
    if n > 0xffff && crate::arm::mask(n).is_some() {
        code.push(Insn::Fill(d, n));
        return;
    }
    code.push(Insn::Movz(d, n as u16));
    for lane in 1..4 {
        let part = (n >> (16 * lane)) as u16;
        if part != 0 {
            code.push(Insn::Movk(d, lane, part));
        }
    }
}

impl Machine<'_> {
    fn literal(&mut self, d: Reg, n: u64) {
        match u16::try_from(!n) {
            Ok(low) if self.limits.signs && crate::arm::mask(n).is_none() => {
                self.code.push(Insn::Movn(d, low));
            }
            _ => load_constant(&mut self.code, d, n),
        }
    }
}

impl Flow {
    pub(super) fn small(&self, x: Term) -> Option<u16> {
        self.number(x).filter(|&n| n < 4096).map(|n| n as u16)
    }

    pub(super) fn masked(&self, x: Term) -> Option<u64> {
        self.number(x).filter(|&n| crate::arm::mask(n).is_some())
    }

    fn doublings(&self, x: Term) -> Option<u8> {
        self.number(x).and_then(super::exponent).filter(|&n| n > 0)
    }

    fn element(&self, index: Term, size: Size) -> Option<Term> {
        match self.node(index) {
            Node::Mul(a, n)
                if !matches!(size, Size::Byte | Size::Quad)
                    && self.number(n) == Some(size.bytes()) =>
            {
                Some(a)
            }
            _ => None,
        }
    }

    pub(super) fn immediate(&self, Fact(a, op, b): Fact) -> Option<(Term, Cmp, u16)> {
        let flips = |x: Term| matches!(self.node(x), Node::Bits(Logic::Flip, ..));
        if flips(a) || flips(b) {
            return None;
        }
        let (a, op, n) = match (self.number(a), self.number(b)) {
            (None, Some(n)) => (a, op, n),
            (Some(n), None) => (b, op.reverse(), n),
            _ => return None,
        };
        let (op, n) = match op {
            Cmp::Gt => (Cmp::Ge, n.checked_add(1)?),
            Cmp::Le => (Cmp::Lt, n.checked_add(1)?),
            _ => (op, n),
        };
        (n < 4096).then_some((a, op, n as u16))
    }

    pub(super) fn carried_sum(&self, x: Term) -> Option<[Term; 3]> {
        let Node::Add(h, c) = self.node(x) else {
            return None;
        };
        match self.node(c) {
            Node::Bits(Logic::Carry, a, b) => Some([h, a, b]),
            _ => None,
        }
    }

    pub(super) fn operands(&self, x: Term) -> Vec<Term> {
        if let Some(check) = self.checks.get(&x) {
            return self.compares(check);
        }
        if let Some(step) = self.arithmetic_steps.get(&x) {
            return step.operands();
        }
        if let Some((a, b)) = self.upper(x) {
            return vec![a, b];
        }
        if let Some((a, _)) = self.spun(x) {
            return vec![a];
        }
        if let Some(joint) = self.joints.get(&x) {
            return vec![joint.plain, joint.from];
        }
        if let Some((a, ..)) = self.insert(x).or_else(|| self.middle(x)) {
            return vec![a];
        }
        if let Some(&(base, step, _)) = self.spots.get(&x) {
            return vec![base, step];
        }
        if let Some(form) = self.form(x) {
            return form.reads;
        }
        if let Some(all) = self.carried_sum(x) {
            return all.to_vec();
        }
        match self.node(x) {
            Node::Num(_)
            | Node::Arg(_)
            | Node::Param(_)
            | Node::Answer(_)
            | Node::Memory
            | Node::After
            | Node::Link
            | Node::Spec(..)
            | Node::Lane(..)
            | Node::Decide(..) => Vec::new(),
            Node::Load(_, region, index, size) => {
                let base = self.ids[&Node::Arg(region.0)];
                match self.steady(index, size) {
                    Some(_) => vec![base],
                    None => vec![base, self.element(index, size).unwrap_or(index)],
                }
            }
            Node::Store(_, region, index, value, size) => {
                if let Some(&(at, step)) = self.places.get(&x) {
                    return [step.reads(at), vec![value]].concat();
                }
                let base = self.ids[&Node::Arg(region.0)];
                let value = self.stored(value, size);
                match self.steady(index, size) {
                    Some(_) => vec![base, value],
                    None => vec![base, self.element(index, size).unwrap_or(index), value],
                }
            }
            Node::Scan(_, region, index, _, key) => {
                let base = self.ids[&Node::Arg(region.0)];
                [base, index]
                    .into_iter()
                    .chain(key.map(|k| k.wide))
                    .collect()
            }
            Node::Pow2(b) => vec![self.ids[&Node::Num(1)], self.distance(b)],
            Node::Div(a, b) => match self.node(b) {
                Node::Num(n) if super::exponent(n).is_some() => vec![a],
                Node::Pow2(b) => vec![a, self.distance(b)],
                _ => vec![a, b],
            },
            Node::Mod(a, _) => vec![a],
            Node::Bits(op, a, _) if op.single() => vec![a],
            Node::Bits(Logic::Slide, a, b) if self.number(b).is_some() => vec![a],
            Node::Bits(Logic::Minus, a, b) if self.small(b).is_some() => vec![a],
            Node::Sub(a, b) if self.turned && self.number(a) == Some(u64::MAX) => vec![b],
            Node::Bits(op, a, b) if op.joins() && self.masked(b).is_some() => vec![a],
            Node::Bits(_, a, b) => vec![a, b],
            Node::Wrap(x) => match self.node(x) {
                Node::Mul(a, b) => match self.node(b) {
                    Node::Num(n) if super::exponent(n).is_some() => vec![a],
                    Node::Pow2(b) => vec![a, self.distance(b)],
                    _ => vec![a, b],
                },
                Node::Add(a, b) if self.small(b).is_some() => vec![a],
                Node::Add(a, b) => vec![a, b],
                _ => vec![x],
            },
            Node::Add(a, b) | Node::Sub(a, b) if self.small(b).is_some() => vec![a],
            Node::Mul(a, b) if self.doublings(b).is_some() => vec![a],
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => vec![a, b],
        }
    }

    pub(super) fn roots(&self, k: usize) -> Vec<Term> {
        match &self.blocks[k].end {
            End::Open => Vec::new(),
            End::Return(_, all) => {
                let link = self.ids.get(&Node::Link).copied();
                let carry = self.carry.iter().copied();
                all.iter().copied().chain(link).chain(carry).collect()
            }
            End::Branch(fact, _, _) => {
                let mut all = match (self.ordered(*fact), self.immediate(*fact)) {
                    (Some((a, _, Side::Word(b))), _) => vec![a, b],
                    (Some((a, ..)), _) | (_, Some((a, ..))) => vec![a],
                    _ => vec![fact.0, fact.2],
                };
                let arms = self.choice(k).map(|c| self.arms(k, c.values));
                all.extend(arms.into_iter().flat_map(|a| [a.first, a.second]).flatten());
                all
            }
            End::Jump(to, args) => {
                let given = self.blocks[*to].params.iter().zip(args);
                let given = given.filter(|(p, _)| !self.idle.contains(p));
                given.map(|(_, &x)| x).collect()
            }
            End::Call(_, args, _) => args.clone(),
        }
    }

    fn part_of_term(&self, x: Term, y: Term) -> bool {
        if x == y {
            return true;
        }
        match self.node(x) {
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b) => self.part_of_term(a, y) || self.part_of_term(b, y),
            Node::Wrap(a) => self.part_of_term(a, y),
            Node::Load(_, _, at, _) => self.part_of_term(at, y),
            _ => false,
        }
    }

    fn calm(&self, k: usize, values: [Term; 2]) -> bool {
        let made = |x: Term| {
            let mut at = Some(k);
            while let Some(j) = at {
                if let End::Branch(Fact(a, _, b), ..) = self.blocks[j].end {
                    if self.part_of_term(a, x) || self.part_of_term(b, x) {
                        return true;
                    }
                }
                at = self.blocks[j].above;
            }
            false
        };
        let calm = |x: Term| match self.node(x) {
            Node::Num(_) | Node::Param(_) | Node::Arg(_) => true,
            _ => made(x) || self.fits_after(k, x),
        };
        let arms = self.arms(k, values);
        [arms.first, arms.second].into_iter().flatten().all(calm)
    }

    pub(super) fn fits_after(&self, k: usize, x: Term) -> bool {
        let mut known = self.globals.clone();
        known.extend(self.facts_after(k));
        let most = self.ids.get(&Node::Num(u64::MAX));
        most.is_some_and(|&m| self.entails(&known, Fact(x, Cmp::Le, m)))
    }

    fn choice(&self, k: usize) -> Option<Choice> {
        let block = &self.blocks[k];
        let choice = self.joined(k)?;
        (block.level || block.soft && self.calm(k, choice.values)).then_some(choice)
    }

    pub(super) fn joined(&self, k: usize) -> Option<Choice> {
        let block = &self.blocks[k];
        let End::Branch(_, yes, no) = block.end else {
            return None;
        };
        let given = |arm: usize| match &self.blocks[arm].end {
            End::Jump(to, args) if self.blocks[arm].entries.len() == 1 => {
                let bare = self.blocks[arm].params.is_empty();
                bare.then(|| (*to, args.first().copied()))
            }
            _ => None,
        };
        let ((to, a), (other, b)) = (given(yes)?, given(no)?);
        if [a, b].into_iter().flatten().any(|x| self.wide.contains(&x)) {
            return None;
        }
        let next = &self.blocks[to];
        let [p] = next.params[..] else {
            return None;
        };
        let plain = to == other && next.entries.len() == 2;
        let values = [a?, b?];
        plain.then_some(Choice {
            arms: [yes, no],
            to,
            own: *self.ids.get(&Node::Param(p))?,
            values,
        })
    }

    fn unused(&self) -> BTreeSet<usize> {
        let mut out = self.order.iter().filter(|&&k| !self.resumes(k));
        let mut out = out
            .by_ref()
            .flat_map(|&k| self.blocks[k].params.iter().copied())
            .collect::<BTreeSet<_>>();
        let mut flow = self.clone();
        loop {
            flow.idle.clone_from(&out);
            let before = out.len();
            for x in flow.wanted() {
                if let Node::Param(p) = self.node(x) {
                    out.remove(&p);
                }
            }
            if out.len() == before {
                return out;
            }
        }
    }

    fn table_at(&self, x: Term) -> Option<usize> {
        match self.node(x) {
            Node::Arg(slot) if slot >= TABLES => Some((slot - TABLES) / 2),
            _ => None,
        }
    }

    fn constant_like(&self, x: Term) -> bool {
        self.number(x).is_some() || self.table_at(x).is_some()
    }

    fn schedule(&self, x: Term, have: &BTreeSet<Term>, out: &mut Vec<Term>) {
        if out.contains(&x) || have.contains(&x) {
            return;
        }
        let given = matches!(self.node(x), Node::Arg(_) | Node::Param(_) | Node::Link);
        if given && self.table_at(x).is_none() {
            return;
        }
        for y in self.operands(x) {
            self.schedule(y, have, out);
        }
        out.push(x);
    }

    fn paired_offset(&self, x: Term, y: Term) -> Option<u16> {
        let &(ptr, Step::Fixed(off)) = self.places.get(&x)? else {
            return None;
        };
        (off.is_multiple_of(8)
            && off / 8 < 64
            && self.places.get(&y) == Some(&(ptr, Step::Fixed(off + 8))))
        .then_some(off / 8)
    }

    pub(super) fn beside(&self, x: Term, y: Term) -> Option<(Term, Term)> {
        let part = |x: Term| match self.node(x) {
            Node::Num(n) => (None, n),
            Node::Add(a, b) => match self.number(b) {
                Some(n) => (Some(a), n),
                None => (Some(x), 0),
            },
            _ => (Some(x), 0),
        };
        let (i, j, near) = match (self.node(x), self.node(y)) {
            (
                Node::Store(_, region, i, _, Size::Double),
                Node::Store(before, other, j, _, Size::Double),
            ) => (i, j, before == x && region == other),
            (
                Node::Load(memory, region, i, Size::Double),
                Node::Load(same, other, j, Size::Double),
            ) => (i, j, memory == same && region == other),
            _ => return None,
        };
        let ((a, m), (b, n)) = (part(i), part(j));
        let plain = if self.places.contains_key(&x) || self.places.contains_key(&y) {
            matches!(self.node(x), Node::Store(..)) && self.paired_offset(x, y).is_some()
        } else {
            self.element(i, Size::Double).is_none()
        };
        let plain = near && plain && !self.beyond(i);
        (plain && a == b && m.checked_add(8) == Some(n)).then_some((i, j))
    }

    fn pair(&self, k: usize, computed: &mut Vec<Term>) -> BTreeMap<Term, Term> {
        let mut twins = BTreeMap::<Term, Term>::new();
        self.pair_loads(computed, &mut twins);
        for x in computed.clone() {
            if !matches!(self.node(x), Node::Store(..)) {
                continue;
            }
            let found = computed.iter().find(|&&y| self.beside(x, y).is_some());
            let Some(&y) = found.filter(|_| !twins.values().any(|&y| y == x)) else {
                continue;
            };
            let seen = |z: &Term| match self.node(*z) {
                Node::Load(from, ..) | Node::Scan(from, ..) => from == x,
                _ => false,
            };
            if computed.iter().any(seen) {
                continue;
            }
            computed.retain(|&z| z != x);
            let at = computed.iter().position(|&z| z == y).expect("a twin");
            computed.insert(at, x);
            twins.insert(x, y);
        }
        let last = |(&x, &y): (&Term, &Term)| Some(self.beside(x, y)?.1);
        let mut old = twins.iter().filter_map(last).collect::<Vec<_>>();
        while let Some(x) = old.pop() {
            let used = self.drawn(computed, &twins).contains(&x) || self.roots(k).contains(&x);
            if !used && computed.contains(&x) && !matches!(self.node(x), Node::Load(..)) {
                computed.retain(|&z| z != x);
                old.extend(self.operands(x));
            }
        }
        twins
    }

    fn drawn(&self, computed: &[Term], twins: &BTreeMap<Term, Term>) -> Vec<Term> {
        let second = |x: &Term| twins.values().any(|y| y == x);
        let mut out = Vec::new();
        for &x in computed.iter().filter(|x| !second(x)) {
            out.extend(self.operands(x));
            if let Some(Node::Store(_, _, _, value, _)) = twins.get(&x).map(|&y| self.node(y)) {
                out.push(value);
            }
        }
        out
    }

    fn both(&self, m: &mut Machine, x: Term, y: Term) -> Result<(), Stop> {
        let operands = self.drawn(&[x, y], &BTreeMap::from([(x, y)]));
        let regs = operands.iter().map(|&z| m.grab(z));
        let regs = regs.collect::<Result<Vec<_>, _>>()?;
        let pair = self.beside(x, y).ok_or("missing pair")?;
        if matches!(self.node(x), Node::Load(..)) {
            let (from, k) = match self.steady(pair.0, Size::Double) {
                Some(k) => (regs[0], k as u8),
                None => {
                    let by = m.free(Term(usize::MAX))?;
                    m.code.push(Insn::Spot(by, regs[0], regs[1]));
                    (by, 0)
                }
            };
            m.pins.clear();
            operands.iter().for_each(|&z| m.used(z));
            let t = m.free(x)?;
            m.pins.insert(t);
            let u = m.free(y)?;
            m.pins.clear();
            m.twins.insert(m.code.len(), pair);
            m.code.push(Insn::LoadTwo(t, u, from, k));
            for (z, r) in [(x, t), (y, u)] {
                m.hold(z, r);
            }
            for (z, r) in [(x, t), (y, u)] {
                if m.limits.spilled.contains(&z) {
                    m.stash(z, r)?;
                }
            }
            return Ok(());
        }
        let offset = if self.places.contains_key(&x) {
            let off = self
                .paired_offset(x, y)
                .ok_or("inconsistent paired store")?;
            m.made.insert(m.code.len(), x);
            Some(off)
        } else {
            self.steady(pair.0, Size::Double)
        };
        if let Some(k) = offset {
            m.pins.clear();
            operands.iter().for_each(|&z| m.used(z));
            m.twins.insert(m.code.len(), pair);
            m.code
                .push(Insn::StoreTwo(regs[1], regs[2], regs[0], k as u8));
            return Ok(());
        }
        let by = m.free(Term(usize::MAX))?;
        m.pins.clear();
        operands.iter().for_each(|&z| m.used(z));
        m.code.push(Insn::Spot(by, regs[0], regs[1]));
        m.twins.insert(m.code.len(), pair);
        m.code.push(Insn::StoreTwo(regs[2], regs[3], by, 0));
        Ok(())
    }

    pub(super) fn wanted(&self) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        let mut stack = Vec::new();
        for &k in &self.order {
            stack.extend(self.roots(k));
            stack.extend(self.blocks[k].items.iter().filter_map(|item| match item {
                Item::Write(x) | Item::Test(x) => Some(*x),
                _ => None,
            }));
        }
        while let Some(x) = stack.pop() {
            if out.insert(x) {
                stack.extend(self.operands(x));
            }
        }
        out
    }

    fn ahead_of(&self, h: usize) -> Option<usize> {
        let inside = |k: &&usize| self.blocks[**k].loops.contains(&h);
        let mut outside = self.blocks[h].entries.iter().filter(|k| !inside(k));
        let from = outside.next()?;
        outside.next().is_none().then_some(*from)
    }

    fn crowded(&self, k: usize) -> String {
        format!("line {}: {PRESSURE}", self.blocks[k].line)
    }

    fn circle(&self, h: usize) -> BTreeSet<usize> {
        let within = |k: &usize| self.blocks[*k].loops.contains(&h);
        let mut out = BTreeSet::from([h]);
        let mut stack = vec![h];
        while let Some(k) = stack.pop() {
            for &from in self.blocks[k].entries.iter().filter(|k| within(k)) {
                if out.insert(from) {
                    stack.push(from);
                }
            }
        }
        out
    }

    fn early(&self) -> Early {
        let plans = self.plans(&Early::new());
        let rates = self.rates();
        let mut out = Early::new();
        let mut known = BTreeMap::new();
        for &h in &self.order {
            let Some(b) = self
                .ahead_of(h)
                .filter(|_| self.blocks[h].loops.last() == Some(&h))
            else {
                continue;
            };
            let calls = |k: &usize| matches!(self.blocks[*k].end, End::Call(..));
            if !self.circle(h).iter().any(calls) {
                known.insert(h, (b, self.formed(b, &plans)));
            }
        }
        let mut sums = BTreeMap::<(usize, Term), f64>::new();
        for (&k, plan) in &plans {
            for &x in &plan.computed {
                let fits = |h: &&usize| {
                    let found = known.get(*h);
                    found.is_some_and(|(_, known)| self.ready(x, known))
                };
                if let Some(&h) = self.blocks[k].loops.iter().find(fits) {
                    *sums.entry((h, x)).or_default() += rates[&k];
                }
            }
        }
        sums.retain(|(h, _), sum| *sum >= 2.0 * rates[&known[h].0]);
        for (&(h, x), &sum) in &sums {
            let mine = |y: &Term| sums.contains_key(&(h, *y));
            let within = |k: &&usize| self.blocks[**k].loops.contains(&h);
            let asked = self.order.iter().filter(within).any(|k| {
                let mut all = plans[k].computed.iter().filter(|y| !mine(y));
                all.any(|&y| self.operands(y).contains(&x)) || self.roots(*k).contains(&x)
            });
            if asked {
                out.entry(h).or_default().insert(x, sum * self.price(x));
            }
        }
        out
    }

    fn formed(&self, b: usize, plans: &BTreeMap<usize, Plan>) -> (BTreeSet<Term>, HashSet<Fact>) {
        let mut out = BTreeSet::new();
        let mut facts = HashSet::new();
        let mut stack = Vec::new();
        let mut at = Some(b);
        while let Some(k) = at {
            stack.extend(self.roots(k));
            stack.extend(&plans[&k].computed);
            stack.extend(self.blocks[k].items.iter().filter_map(|item| match item {
                Item::Typed(x, _) => Some(*x),
                _ => None,
            }));
            facts.extend(self.blocks[k].items.iter().filter_map(Item::fact));
            let own = self.blocks[k].params.iter();
            out.extend(own.filter_map(|&p| self.ids.get(&Node::Param(p))));
            at = self.blocks[k].above;
        }
        while let Some(x) = stack.pop() {
            if out.insert(x) {
                stack.extend(self.operands(x));
            }
        }
        (out, facts)
    }

    fn ready(&self, x: Term, formed: &(BTreeSet<Term>, HashSet<Fact>)) -> bool {
        if self
            .arithmetic_steps
            .get(&x)
            .is_some_and(|step| step.guarded())
        {
            return false;
        }
        let top = self.ids.get(&Node::Num(u64::MAX)).copied();
        let sound = match self.node(x) {
            Node::Num(_) | Node::Arg(_) => return true,
            Node::Bits(..) | Node::Wrap(_) => true,
            Node::Div(_, b) | Node::Mod(_, b) => self.number(b).is_some_and(|n| n > 0),
            Node::Add(..) | Node::Mul(..) => {
                top.is_some_and(|n| formed.1.contains(&Fact(x, Cmp::Le, n)))
            }
            Node::Sub(a, b) => formed.1.contains(&Fact(b, Cmp::Le, a)),
            _ => false,
        };
        let inputs = match self.joints.get(&x) {
            Some(joint) => vec![joint.plain, joint.shift],
            None => self.operands(x),
        };
        formed.0.contains(&x) || sound && inputs.iter().all(|&y| self.ready(y, formed))
    }

    fn price(&self, x: Term) -> f64 {
        match self.node(x) {
            Node::Num(n) => {
                let mut code = Vec::new();
                if let Some(step) = self.arithmetic_steps.get(&x) {
                    step.emit(&mut code, 0, &[]);
                } else {
                    load_constant(&mut code, 0, n);
                }
                code.len() as f64
            }
            Node::Arg(slot) if slot >= TABLES => 1.0,
            Node::Arg(_) | Node::Param(_) | Node::Link | Node::Load(..) => 0.0,
            _ => 1.0 + self.operands(x).iter().map(|&y| self.price(y)).sum::<f64>(),
        }
    }

    fn plans(&self, early: &Early) -> BTreeMap<usize, Plan> {
        let circles = early.iter().map(|(&h, all)| (self.circle(h), all));
        let circles = circles.collect::<Vec<_>>();
        let resting = |k: usize, x: &Term| {
            let mut all = circles.iter();
            all.any(|(circle, all)| circle.contains(&k) && all.contains_key(x))
        };
        let wanted = self.wanted();
        let writing = self
            .blocks
            .iter()
            .any(|b| b.fresh.is_some() || b.items.iter().any(|i| matches!(i, Item::Write(_))));
        let mut plans = BTreeMap::<usize, Plan>::new();
        for &k in &self.order {
            let mut have = BTreeSet::new();
            let mut at = self.blocks[k].above;
            while let Some(j) = at {
                have.extend(
                    plans[&j]
                        .computed
                        .iter()
                        .filter(|&&x| !self.constant_like(x) || resting(k, &x)),
                );
                at = self.blocks[j].above;
            }
            let mut computed = Vec::new();
            let tested = !self.checks.is_empty();
            for item in &self.blocks[k].items {
                match *item {
                    Item::Lane(x) if wanted.contains(&x) => {
                        self.schedule(x, &have, &mut computed);
                    }
                    _ if !writing && !tested => {}
                    Item::Write(x) | Item::Test(x) => self.schedule(x, &have, &mut computed),
                    Item::Typed(x, _)
                        if wanted.contains(&x) && matches!(self.node(x), Node::Load(..)) =>
                    {
                        self.schedule(x, &have, &mut computed);
                    }
                    _ => {}
                }
            }
            for x in self.roots(k) {
                let direct = matches!(
                    self.blocks[k].end,
                    End::Jump(..) | End::Call(..) | End::Return(..)
                );
                if direct && self.number(x).is_some() {
                    continue;
                }
                self.schedule(x, &have, &mut computed);
            }
            for (_, all) in early.iter().filter(|(&h, _)| self.ahead_of(h) == Some(k)) {
                for &x in all.keys() {
                    self.schedule(x, &have, &mut computed);
                }
            }
            let twins = self.pair(k, &mut computed);
            plans.insert(
                k,
                Plan {
                    computed,
                    twins,
                    live: BTreeSet::new(),
                },
            );
        }
        loop {
            let mut changed = false;
            for &k in self.order.iter().rev() {
                let plan = &plans[&k];
                let mut live = self.leaving(k, &plans);
                live.extend(self.roots(k));
                live.extend(self.drawn(&plan.computed, &plan.twins));
                for x in &plan.computed {
                    live.remove(x);
                }
                live.retain(|x| !self.constant_like(*x) || resting(k, x));
                if live != plan.live {
                    plans.get_mut(&k).unwrap().live = live;
                    changed = true;
                }
            }
            if !changed {
                return plans;
            }
        }
    }

    fn leaving(&self, k: usize, plans: &BTreeMap<usize, Plan>) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        for to in self.blocks[k].targets() {
            out.extend(plans[&to].live.iter().copied().filter(
                |&x| !matches!(self.node(x), Node::Param(p) if self.blocks[to].params.contains(&p)),
            ));
        }
        out
    }

    fn hazards(
        &self,
        plans: &BTreeMap<usize, Plan>,
        callees: &[&Code],
        saved: &BTreeSet<Term>,
    ) -> BTreeMap<Term, BTreeSet<Reg>> {
        let mut out = BTreeMap::<Term, BTreeSet<Reg>>::new();
        for &k in &self.order {
            let End::Call(index, args, _) = &self.blocks[k].end else {
                continue;
            };
            let code = callees[*index];
            let End::Call(_, _, to) = self.blocks[k].end else {
                continue;
            };
            for x in self.leaving(k, plans) {
                let own = out.entry(x).or_default();
                if let Some((_, back)) = returned(code, args, x) {
                    let far = |r: &Reg| (SLOT..HIGH).contains(r) && *r != back;
                    let taken = args.iter().enumerate().filter(|(_, &y)| y != x);
                    own.extend(taken.map(|(j, _)| code.argument(j)).filter(far));
                    own.extend(code.touched.iter().copied().filter(far));
                    own.extend(0..self.blocks[to].params.len() as Reg);
                    continue;
                }
                if saved.contains(&x) {
                    own.extend(0..self.blocks[to].params.len() as Reg);
                    continue;
                }
                own.extend(&code.touched);
                own.insert(30);
                own.extend((0..args.len()).filter_map(|j| lost(code.argument(j))));
                let taken = args.iter().enumerate().filter(|(_, &y)| y != x);
                let taken = taken.map(|(j, _)| code.argument(j));
                own.extend(taken.flat_map(|r| [Some(r), lost(r)]).flatten());
            }
        }
        for &x in &self.carry {
            let own = out.entry(x).or_default();
            own.extend(0..self.answers.max(1) as Reg);
        }
        out
    }

    fn waits(
        &self,
        plans: &BTreeMap<usize, Plan>,
        rates: &BTreeMap<usize, f64>,
        weights: &BTreeMap<Term, f64>,
    ) -> BTreeSet<Term> {
        let mut across = BTreeMap::<Term, f64>::new();
        for &k in &self.order {
            if matches!(self.blocks[k].end, End::Call(..)) {
                for x in self.leaving(k, plans) {
                    *across.entry(x).or_default() += rates[&k];
                }
            }
        }
        let used = |x: &Term| weights.get(x).copied().unwrap_or(0.0);
        across.retain(|x, calls| *calls * 2.0 > used(x));
        across.into_keys().collect()
    }

    fn cold(&self) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for &k in self.order.iter().rev() {
            if self.blocks[k].targets().iter().all(|to| out.contains(to)) {
                out.insert(k);
            }
        }
        out
    }

    fn brief(&self, k: usize) -> bool {
        match &self.blocks[k].end {
            End::Return(_, all) => all.iter().all(|&x| self.number(x).is_some()),
            _ => false,
        }
    }

    fn toward(&self, k: usize, to: usize) -> Option<(Term, Cmp, u16, usize)> {
        let End::Branch(fact, yes, no) = self.blocks[k].end else {
            return None;
        };
        let (fact, other) = match to {
            to if to == yes => (fact, no),
            to if to == no => (fact.invert(), yes),
            _ => return None,
        };
        let (x, op, n) = self.immediate(fact)?;
        Some((x, op, n, other))
    }

    fn chain(&self, k: usize, plans: &BTreeMap<usize, Plan>) -> Option<Chain> {
        let End::Branch(_, yes, no) = self.blocks[k].end else {
            return None;
        };
        [yes, no]
            .into_iter()
            .find_map(|to| self.linked(k, to, plans))
    }

    fn linked(&self, k: usize, to: usize, plans: &BTreeMap<usize, Plan>) -> Option<Chain> {
        let (x, first, n, mut out) = self.toward(k, to)?;
        let mut links = Vec::new();
        let mut tests = vec![(first, n)];
        loop {
            let block = &self.blocks[out];
            let hollow = plans[&out].computed.is_empty() && block.items.is_empty();
            if !hollow || block.entries.len() != 1 || !block.params.is_empty() {
                break;
            }
            let Some((y, op, n, after)) = self.toward(out, to) else {
                break;
            };
            let fits = match (first, op) {
                (Cmp::Eq, Cmp::Eq) => true,
                (Cmp::Lt, Cmp::Ge) => tests.len() == 1 && tests[0].1 < n,
                (Cmp::Ge, Cmp::Lt) => tests.len() == 1 && n < tests[0].1,
                _ => false,
            };
            if x != y || !fits || after == to {
                break;
            }
            tests.push((op, n));
            links.push(out);
            out = after;
        }
        let test = match (first, &tests[..]) {
            (_, [_]) => return None,
            (Cmp::Eq, all) => Joined::Any(x, all.iter().map(|t| t.1).collect()),
            (Cmp::Lt, [low, high]) => Joined::Outside(x, low.1, high.1),
            (_, [high, low]) => Joined::Outside(x, low.1, high.1),
            _ => return None,
        };
        Some(Chain {
            links,
            to,
            out,
            test,
        })
    }

    fn select(&self, m: &mut Machine, k: usize, choice: &Choice) -> Result<Reg, Stop> {
        let End::Branch(Fact(a, op, b), ..) = self.blocks[k].end else {
            return Err("missing test of a choice".into());
        };
        let arms = self.arms(k, choice.values);
        let mut side = |x: Option<Term>| x.map_or(Ok(ZR), |x| m.grab(x));
        let (x, y) = (side(arms.first)?, side(arms.second)?);
        let signed = self.ordered(Fact(a, op, b));
        let (compare, op) = match self.immediate(Fact(a, op, b)) {
            _ if signed.is_some() => self.contrast(m, signed.expect("a signed test"))?,
            Some((z, op, n)) => (Insn::Cmpi(m.grab(z)?, n), op),
            None => {
                let (ra, rb) = (m.grab(a)?, m.grab(b)?);
                match op {
                    Cmp::Gt => (Insn::Cmp(rb, ra), Cmp::Lt),
                    Cmp::Le => (Insn::Cmp(rb, ra), Cmp::Ge),
                    op => (Insn::Cmp(ra, rb), op),
                }
            }
        };
        let test = match op {
            Cmp::Ge if self.ordered(Fact(a, op, b)).is_some() => 10,
            Cmp::Lt if self.ordered(Fact(a, op, b)).is_some() => 11,
            Cmp::Eq => 0,
            Cmp::Ne => 1,
            Cmp::Ge => 2,
            _ => 3,
        };
        let test = test ^ u8::from(arms.turned);
        m.pins.clear();
        self.roots(k).into_iter().for_each(|z| m.used(z));
        let r = m.free(choice.own)?;
        m.code
            .extend([compare, Insn::Select(r, x, y, test, arms.next)]);
        m.hold(choice.own, r);
        match m.limits.spilled.contains(&choice.own) {
            true => m.stash(choice.own, r),
            false => Ok(r),
        }
    }

    fn contrast(
        &self,
        m: &mut Machine,
        (a, op, b): (Term, Cmp, Side),
    ) -> Result<(Insn, Cmp), Stop> {
        let ra = m.grab(a)?;
        Ok(match b {
            Side::Small(n) => (Insn::Cmpi(ra, n), op),
            Side::Word(b) => {
                let rb = m.grab(b)?;
                match op {
                    Cmp::Gt => (Insn::Cmp(rb, ra), Cmp::Lt),
                    Cmp::Le => (Insn::Cmp(rb, ra), Cmp::Ge),
                    op => (Insn::Cmp(ra, rb), op),
                }
            }
        })
    }

    fn join(&self, m: &mut Machine, chain: &Chain) -> Result<(), Stop> {
        let to = chain.to as u32;
        match &chain.test {
            Joined::Any(x, all) => {
                let r = m.grab(*x)?;
                let small = |n: &&u16| **n < 32;
                let first = all.iter().find(|n| !small(n)).unwrap_or(&all[0]);
                let mut held = Vec::new();
                for n in all.iter().filter(|n| *n != first) {
                    held.push(match small(&n) {
                        true => Insn::Orelse(r, *n as u8),
                        false => {
                            let d = m.free(Term(usize::MAX))?;
                            m.pins.insert(d);
                            m.code.push(Insn::Movz(d, *n));
                            Insn::OrelseSame(r, d)
                        }
                    });
                }
                m.code.push(Insn::Cmpi(r, *first));
                m.code.extend(held);
                m.code.push(Insn::Beq(to));
            }
            Joined::Outside(x, low, high) => {
                let r = m.grab(*x)?;
                let d = m.free(Term(usize::MAX))?;
                m.wraps.insert(m.code.len());
                let test = [
                    Insn::Subi(d, r, *low),
                    Insn::Cmpi(d, high - low),
                    Insn::Bhs(to),
                ];
                m.code.extend(test);
            }
        }
        Ok(())
    }

    fn landing(&self) -> BTreeSet<usize> {
        let ends = self.blocks.iter().map(|b| &b.end);
        ends.filter_map(|end| match end {
            End::Call(_, _, to) => Some(*to),
            _ => None,
        })
        .collect()
    }

    fn placement(&self) -> Vec<usize> {
        let cold = self.cold();
        let spots = self.order.iter().enumerate().map(|(i, &k)| (k, i));
        let spots = spots.collect::<BTreeMap<_, _>>();
        let mut placed = Vec::new();
        let mut seen = BTreeSet::new();
        let mut pending = Vec::<(bool, bool, usize, usize)>::new();
        let mut at = self.order.first().copied();
        while let Some(k) = at {
            placed.push(k);
            seen.insert(k);
            let block = &self.blocks[k];
            let slides = |to: &usize| {
                self.clean.contains(to) || self.glides.values().any(|g| g.clean == *to)
            };
            let clean = block.targets().into_iter().find(slides);
            let rare = |to: usize| match block.end {
                End::Branch(..) if clean.is_some() => clean != Some(to),
                End::Branch(_, yes, no) if self.brief(yes) != self.brief(no) => self.brief(to),
                End::Branch(Fact(_, op, _), yes, no) => {
                    op == Cmp::Eq && to == yes || op == Cmp::Ne && to == no
                }
                _ => false,
            };
            let mut ahead = block
                .targets()
                .into_iter()
                .filter(|to| !seen.contains(to))
                .map(|to| {
                    let leaves = self.blocks[to].loops.len() < block.loops.len();
                    (cold.contains(&to), leaves || rare(to), spots[&to], to)
                })
                .collect::<Vec<_>>();
            ahead.sort_unstable();
            let follow = ahead.first().copied();
            pending.extend(ahead);
            pending.retain(|p| !seen.contains(&p.3));
            let wait = pending.iter().min().copied();
            at = match follow {
                Some(f) if !f.0 || cold.contains(&k) || matches!(block.end, End::Call(..)) => {
                    Some(f.3)
                }
                _ => wait.map(|w| w.3),
            };
        }
        if !self.dispatch_exits.is_empty() {
            placed.sort_by_key(|k| self.dispatch_exits.contains(k));
        }
        let landing = self.landing();
        for k in placed.clone() {
            let End::Jump(to, args) = &self.blocks[k].end else {
                continue;
            };
            if landing.contains(&k) || landing.contains(to) {
                continue;
            }
            let plain = args.iter().all(|&x| self.number(x).is_none());
            let spot = |k: usize| placed.iter().position(|&x| x == k);
            let (Some(from), Some(at)) = (spot(k), spot(*to)) else {
                continue;
            };
            if plain && from > at && !self.blocks[k].loops.contains(to) && at > 0 {
                let hollow = |item: &Item| !matches!(item, Item::Write(_));
                if self.blocks[k].items.iter().all(hollow) {
                    placed.remove(from);
                    placed.insert(at, k);
                }
            }
        }
        placed
    }

    pub(super) fn emit(&mut self, callees: &[&Code], mode: Mode) -> Result<Code, String> {
        if self.laned() {
            self.settle_places();
            self.settle_tables();
        }
        let mut again = Code::again(callees);
        if !self.glides.is_empty() {
            again.touched.extend(VECTOR..HIGH);
            again.touched.extend((VECTOR..HIGH).filter_map(lost));
        }
        let more = [&again];
        let more = more.iter().filter(|_| mode.recursive);
        let callees = &callees.iter().chain(more).copied().collect::<Vec<_>>();
        let mut original = Vec::new();
        let mut largest = 0;
        for (k, block) in self.blocks.iter_mut().enumerate() {
            let End::Call(index, args, _) = &mut block.end else {
                continue;
            };
            let words = match &callees[*index].inputs {
                None => args.len(),
                Some(inputs) => {
                    let passed = inputs.iter().map(|word| args[word.slot]).collect();
                    original.push((k, std::mem::replace(args, passed)));
                    inputs.last().map_or(0, |word| word.place + 1)
                }
            };
            largest = largest.max(words);
        }
        let found = self.emit_calls(callees, mode, largest);
        for (k, saved) in original {
            if let End::Call(_, args, _) = &mut self.blocks[k].end {
                *args = saved;
            }
        }
        found
    }

    fn emit_calls(
        &mut self,
        callees: &[&Code],
        mode: Mode,
        largest: usize,
    ) -> Result<Code, String> {
        self.resources.plan(largest)?;
        for slot in 0..self.entry_slots {
            self.term(Node::Arg(slot));
        }
        for slot in self.fixed.clone().into_keys().filter(|&j| j >= TABLES) {
            self.term(Node::Arg(slot));
        }
        let linked = self.blocks.iter().any(|b| matches!(b.end, End::Call(..)));
        if linked {
            self.term(Node::Link);
        }
        self.carry.clear();
        self.idle.clear();
        self.idle = self.unused();
        let split = |k: &&usize| self.blocks[**k].level && self.choice(**k).is_none();
        if self.order.iter().any(|k| split(&k)) {
            return Err("choose would need a branch here".into());
        }
        if mode.private && linked && !mode.recursive {
            self.carry = self.carried(callees);
        }
        if super::scale::wanted() && self.nodes.iter().any(|&n| self.can_scale(n)) {
            let mut trial = self.clone();
            trial.settle_joints();
            let plans = trial.plans(&Early::new());
            let sites = plans
                .into_iter()
                .flat_map(|(k, plan)| plan.computed.into_iter().map(move |x| (k, x)));
            trial.settle_scales(sites);
            if !trial.arithmetic_steps.is_empty() {
                let base = self.place_calls(callees, mode)?;
                if let Ok(candidate) = trial.place_calls(callees, mode) {
                    if self.prefer_scales(&base, &candidate) {
                        *self = trial;
                        return Ok(candidate);
                    }
                }
                return Ok(base);
            }
        }
        self.place_calls(callees, mode)
    }

    fn place_calls(&mut self, callees: &[&Code], mode: Mode) -> Result<Code, String> {
        match self.allocate(callees, mode) {
            Err(_) if !self.carry.is_empty() => {
                self.carry.clear();
                self.allocate(callees, mode)
            }
            found => found,
        }
    }

    fn carried(&self, callees: &[&Code]) -> BTreeSet<Term> {
        let plans = self.plans(&Early::new());
        let mut out = BTreeSet::new();
        for &k in &self.order {
            let End::Call(index, args, _) = &self.blocks[k].end else {
                continue;
            };
            let past = self.leaving(k, &plans);
            let kept = |x: &Term| past.contains(x) || returned(callees[*index], args, *x).is_some();
            let own =
                |x: &Term| matches!(self.node(*x), Node::Arg(_)) && self.table_at(*x).is_none();
            out.extend(
                past.iter()
                    .chain(args)
                    .copied()
                    .filter(|x| own(x) && kept(x)),
            );
        }
        out
    }

    fn stack_inputs(
        &self,
        mode: Mode,
        live: &BTreeSet<Term>,
        avoid: &BTreeMap<Term, BTreeSet<Reg>>,
        spilled: &BTreeSet<Term>,
    ) -> Option<Vec<Input>> {
        let count = usize::from(self.resources.inputs);
        if count <= INPUTS || !mode.private || mode.recursive || self.resources.wrapped() {
            return None;
        }
        let mut words = Vec::with_capacity(count);
        let mut place = 0;
        for slot in 0..count {
            let x = self.ids[&Node::Arg(slot)];
            if !live.contains(&x) {
                continue;
            }
            if place < INPUTS
                && slot >= INPUTS
                && (spilled.contains(&x)
                    || avoid.get(&x).is_some_and(|set| set.contains(&input(place))))
            {
                place = INPUTS;
            }
            words.push(Input { slot, place });
            place += 1;
        }
        (words.len() < count).then_some(words)
    }

    fn allocate(&mut self, callees: &[&Code], mode: Mode) -> Result<Code, String> {
        let private = mode.private;
        let slots = slots(mode, self.resources.words());
        self.settle_joints();
        let mut early = self.early();
        let mut plans = self.plans(&early);
        let mut prefer = BTreeMap::<Term, BTreeSet<Reg>>::new();
        let mut reuse = BTreeMap::<Term, BTreeSet<Reg>>::new();
        for &k in &self.order {
            if let End::Call(index, args, _) = &self.blocks[k].end {
                for &x in args {
                    let found = returned(callees[*index], args, x);
                    if let Some((_, back)) = found {
                        prefer.entry(x).or_default().insert(back);
                        let high = callees[*index].touched.range(HIGH..);
                        reuse.entry(x).or_default().extend(high);
                    }
                }
            }
        }
        let (mut costs, mut weights) = self.costs(&plans, private);
        let mut saved = self.saved(&plans, callees);
        let mut spilled = BTreeSet::new();
        let mut parked = BTreeSet::new();
        let mut astray = BTreeSet::new();
        let mut apart = BTreeSet::new();
        let rates = self.rates();
        loop {
            let avoid = self.hazards(&plans, callees, &saved);
            let waits = match mode.deep {
                true => self.waits(&plans, &rates, &weights),
                false => BTreeSet::new(),
            };
            let limits = Limits {
                signs: self.signs(),
                file: if private { 15 } else { 16 },
                lanes: !self.glides.is_empty(),
                slots: &slots,
                spilled: &spilled,
                fixed: self.ids.get(&Node::Link).copied().filter(|_| !private),
                prefer: &prefer,
                reuse: &reuse,
                parked: &parked,
                apart: &apart,
                waits: &waits,
                at: std::cell::Cell::new(self.order[0]),
            };
            let inputs = self.stack_inputs(mode, &plans[&self.order[0]].live, &avoid, &spilled);
            let found = match self.assign(callees, &plans, &avoid, &limits, inputs) {
                Ok(code) => return Ok(code),
                Err(Stop::Other(text)) if text != PRESSURE => return Err(text),
                Err(Stop::Other(_)) if !early.is_empty() => {
                    halve(&mut early);
                    plans = self.plans(&early);
                    (costs, weights) = self.costs(&plans, private);
                    spilled.clear();
                    parked.clear();
                    astray.clear();
                    continue;
                }
                Err(Stop::Other(_)) if saved.is_empty() => {
                    return Err(self.crowded(limits.at.get()));
                }
                Err(Stop::Other(_)) => {
                    saved.clear();
                    spilled.clear();
                    continue;
                }
                Err(Stop::Wide(found)) => {
                    apart.extend(found);
                    continue;
                }
                Err(Stop::Astray(x)) => {
                    parked.retain(|p| p.0 != x);
                    if !astray.insert(x) {
                        return Err("a value has two places at a branch".into());
                    }
                    continue;
                }
                Err(Stop::Full(found)) => found,
            };
            let near = self.around(limits.at.get());
            let firm = |x: &Term| spilled.contains(x) || astray.contains(x);
            let rest = found
                .iter()
                .copied()
                .filter(|x| !firm(x) && !self.wide.contains(x));
            let idle = rest.filter_map(|x| {
                let open = |h: &&usize| {
                    let rare = self
                        .outside(**h)
                        .is_some_and(|o| RARE * rates[*h] / LOOP <= rates[&o]);
                    rare && !parked.contains(&(x, **h)) && self.idles(x, **h, &plans)
                };
                let h = *near.iter().find(open)?;
                Some((2.0 * rates[&h] / LOOP, x, h))
            });
            let late = early
                .iter()
                .flat_map(|(&h, all)| all.iter().map(move |(&x, &n)| (n, h, x)));
            let late = late.filter(|(_, _, x)| found.contains(x));
            let late = late.min_by(|a, b| a.0.total_cmp(&b.0).then((a.1, a.2).cmp(&(b.1, b.2))));
            let idle = idle.min_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
            let victim = found
                .iter()
                .copied()
                .filter(|x| !spilled.contains(x) && costs.contains_key(x))
                .min_by(|x, y| costs[x].total_cmp(&costs[y]).then(x.cmp(y)));
            let loss = victim.and_then(|x| weights.get(&x)).copied();
            let known = |x: Term| x.0 < self.nodes.len() && self.constant_like(x);
            let fixed = |x: &&Term| !spilled.contains(x) && known(**x);
            let fixed = found.iter().find(fixed).filter(|_| self.tested);
            let victim = victim.or(fixed.copied());
            if let Some((_, h, x)) = late {
                drop(&mut early, h, x);
                plans = self.plans(&early);
                (costs, weights) = self.costs(&plans, private);
                continue;
            }
            if let Some((cost, x, h)) = idle {
                if loss.is_none_or(|loss| cost < loss) {
                    parked.insert((x, h));
                    continue;
                }
            }
            let Some(victim) = victim else {
                if !early.is_empty() {
                    halve(&mut early);
                    plans = self.plans(&early);
                    (costs, weights) = self.costs(&plans, private);
                    spilled.clear();
                    parked.clear();
                    astray.clear();
                    continue;
                }
                if saved.is_empty() {
                    return Err(self.crowded(limits.at.get()));
                }
                saved.clear();
                spilled.clear();
                continue;
            };
            saved.remove(&victim);
            spilled.insert(victim);
        }
    }

    fn saved(&self, plans: &BTreeMap<usize, Plan>, callees: &[&Code]) -> BTreeSet<Term> {
        let mut circled = BTreeSet::new();
        let rates = self.rates();
        let mut crossed = BTreeMap::<Term, f64>::new();
        let mut used = BTreeMap::<Term, f64>::new();
        for (&k, plan) in plans {
            if let End::Call(index, args, _) = &self.blocks[k].end {
                for x in self.leaving(k, plans) {
                    if returned(callees[*index], args, x).is_none() {
                        *crossed.entry(x).or_default() += 2.0 * rates[&k];
                        if !self.blocks[k].loops.is_empty() {
                            circled.insert(x);
                        }
                    }
                }
            }
            let read = self.drawn(&plan.computed, &plan.twins).into_iter();
            let mut own = read.chain(self.roots(k)).collect::<BTreeSet<_>>();
            own.extend(&plan.computed);
            for x in own {
                *used.entry(x).or_default() += rates[&k];
            }
        }
        let gains = |x: &Term, cost: f64| used.get(x).is_some_and(|&n| n > MARGIN * cost);
        let own = |x: &Term| self.carry.contains(x) || self.wide.contains(x);
        let plain = |x: &Term| self.node(*x) != Node::Link && !own(x);
        crossed
            .into_iter()
            .filter(|(x, cost)| circled.contains(x) && gains(x, *cost) && plain(x))
            .map(|(x, _)| x)
            .collect()
    }

    fn refuge(&self, m: &Machine, code: &Code, args: usize, x: Term) -> Result<Reg, Stop> {
        let mut shut = m.busy();
        shut.extend(code.touched.iter().copied());
        shut.extend(
            (0..args)
                .map(|j| code.argument(j))
                .flat_map(|r| [Some(r), lost(r)])
                .flatten(),
        );
        let clear = |r: &Reg| !shut.contains(r) && lost(*r).is_none_or(|h| !shut.contains(&h));
        let mut order = m.limits.order(x).into_iter().filter(|r| *r >= SLOT);
        order.find(clear).ok_or_else(|| PRESSURE.into())
    }

    fn ahead(&self, k: usize, homes: &BTreeMap<usize, Reg>, callees: &[&Code]) -> Wishes {
        let mut out = Wishes::new();
        let mut add = |x: Term, r: Reg| out.entry(x).or_default().insert(r);
        match &self.blocks[k].end {
            End::Call(index, args, _) => {
                for (j, &x) in args.iter().enumerate().take(DIRECT) {
                    let place = callees[*index].argument(j);
                    if place < SLOT {
                        add(x, place);
                    }
                }
            }
            End::Return(_, all) => {
                for (j, &x) in all.iter().enumerate() {
                    add(x, j as Reg);
                }
            }
            End::Jump(to, args) => {
                for (p, &x) in self.blocks[*to].params.iter().zip(args) {
                    let own = |r: &&Reg| **r < SLOT || self.wide.contains(&x);
                    if let Some(&r) = homes.get(p).filter(own) {
                        add(x, r);
                    }
                }
            }
            _ => {}
        }
        out
    }

    fn wishes(&self, callees: &[&Code]) -> Wishes {
        let mut out = Wishes::new();
        for &k in &self.order {
            for (x, all) in self.ahead(k, &BTreeMap::new(), callees) {
                out.entry(x).or_default().extend(all);
            }
        }
        out
    }

    fn origin(&self, x: Term) -> Term {
        match self.node(x) {
            Node::Add(a, b) if self.number(b).is_some() => a,
            _ => x,
        }
    }

    fn rates(&self) -> BTreeMap<usize, f64> {
        let cold = self.cold();
        let depth = |k: usize| self.blocks[k].loops.len() as i32;
        let mut rates = BTreeMap::<usize, f64>::new();
        for &k in &self.order {
            let share = |&from: &usize| {
                let rate = rates.get(&from)?;
                let part = match self.blocks[from].end {
                    End::Branch(_, yes, no) => match (cold.contains(&yes), cold.contains(&no)) {
                        (true, false) | (false, true) if cold.contains(&k) => 0.01,
                        (true, false) | (false, true) => 1.0,
                        _ => 0.5,
                    },
                    _ => 1.0,
                };
                let left = (depth(from) - depth(k)).max(0);
                Some(rate * part * LOOP.powi(-left) * 2f64.powi(left))
            };
            let given = self.blocks[k].entries.iter().filter_map(share).sum::<f64>();
            let given = if self.blocks[k].entries.is_empty() {
                1.0
            } else {
                given
            };
            let heads = self.blocks[k].loops.last() == Some(&k);
            rates.insert(k, if heads { given * LOOP } else { given });
        }
        rates
    }

    fn around(&self, k: usize) -> Vec<usize> {
        let mut out = self.blocks[k].loops.clone();
        if let End::Jump(to, _) = self.blocks[k].end {
            if self.blocks[to].loops.last() == Some(&to) && !out.contains(&to) {
                out.push(to);
            }
        }
        out
    }

    fn outside(&self, h: usize) -> Option<usize> {
        self.blocks[h].loops.iter().rev().copied().find(|&o| o != h)
    }

    fn idles(&self, x: Term, h: usize, plans: &BTreeMap<usize, Plan>) -> bool {
        let own = |p: &usize| self.node(x) == Node::Param(*p);
        let calls = |k: usize| matches!(self.blocks[k].end, End::Call(..));
        let uses = |k: usize| {
            let plan = &plans[&k];
            let read = self.drawn(&plan.computed, &plan.twins).contains(&x);
            read || plan.computed.contains(&x) || self.roots(k).contains(&x)
        };
        let inside = |k: &&usize| self.blocks[**k].loops.contains(&h);
        let plain = !self.carry.contains(&x) && self.node(x) != Node::Link;
        plain
            && plans[&h].live.contains(&x)
            && !self.blocks[h].params.iter().any(own)
            && !self
                .order
                .iter()
                .filter(inside)
                .any(|&k| calls(k) || uses(k))
    }

    fn lengths(&self, k: usize, plan: &Plan) -> BTreeMap<Term, usize> {
        let mut first = BTreeMap::<Term, usize>::new();
        let mut out = BTreeMap::<Term, usize>::new();
        for (i, &x) in plan.computed.iter().enumerate() {
            first.entry(x).or_insert(i);
            for y in self.operands(x) {
                out.insert(y, i - first.get(&y).copied().unwrap_or(0));
            }
        }
        for x in self.roots(k) {
            let from = first.get(&x).copied().unwrap_or(0);
            out.insert(x, plan.computed.len() - from);
        }
        out
    }

    fn costs(
        &self,
        plans: &BTreeMap<usize, Plan>,
        private: bool,
    ) -> (BTreeMap<Term, f64>, BTreeMap<Term, f64>) {
        let rates = self.rates();
        let mut uses = BTreeMap::<Term, f64>::new();
        let mut spans = BTreeMap::<Term, f64>::new();
        for (&k, plan) in plans {
            let weight = rates[&k];
            if self.blocks[k].loops.last() == Some(&k) {
                for &p in &self.blocks[k].params {
                    if let Some(&x) = self.ids.get(&Node::Param(p)) {
                        *uses.entry(x).or_default() += CHAIN * weight;
                    }
                }
            }
            let made = plan.computed.iter().copied();
            let read = self.drawn(&plan.computed, &plan.twins).into_iter();
            for x in made.chain(read).chain(self.roots(k)) {
                *uses.entry(x).or_default() += weight;
            }
            for &x in &plan.computed {
                if let Node::Load(_, _, index, size) = self.node(x) {
                    let at = self.element(index, size).unwrap_or(index);
                    *uses.entry(self.origin(at)).or_default() += ADDRESS * weight;
                }
            }
            for &x in &plan.live {
                *spans.entry(x).or_default() += weight;
                uses.entry(x).or_default();
            }
            for (x, length) in self.lengths(k, plan) {
                *spans.entry(x).or_default() += weight * length as f64 / STRETCH;
            }
        }
        let costs = uses
            .iter()
            .filter(|(&x, _)| {
                !self.constant_like(x)
                    && !self.wide.contains(&x)
                    && (private || self.node(x) != Node::Link)
            })
            .map(|(&x, n)| (x, (n + 1.0) / (1.0 + spans.get(&x).copied().unwrap_or(0.0))));
        (costs.collect(), uses)
    }

    fn assign(
        &self,
        callees: &[&Code],
        plans: &BTreeMap<usize, Plan>,
        avoid: &BTreeMap<Term, BTreeSet<Reg>>,
        limits: &Limits,
        inputs: Option<Vec<Input>>,
    ) -> Result<Code, Stop> {
        let linked = self.ids.contains_key(&Node::Link);
        let landing = self.landing();
        let mut ends = BTreeMap::<usize, BTreeMap<Term, Reg>>::new();
        let mut homes = BTreeMap::<usize, Reg>::new();
        let mut segments = BTreeMap::new();
        let placed = self.placement();
        let mut left = BTreeMap::<usize, Reg>::new();
        let mut stored = BTreeMap::<usize, BTreeMap<Term, Reg>>::new();
        let mut chains = BTreeMap::new();
        let mut fused = BTreeSet::new();
        let mut wishes = self.wishes(callees);
        let mut jumps = BTreeMap::<usize, Vec<&Vec<Term>>>::new();
        for &k in &self.order {
            if let End::Jump(to, args) = &self.blocks[k].end {
                jumps.entry(*to).or_default().push(args);
            }
        }
        let mut choices = BTreeMap::new();
        let mut tables = BTreeMap::new();
        if rooms::wanted() {
            for &k in &self.order {
                if fused.contains(&k) {
                    continue;
                }
                if let Some(table) = self.table(k, plans, &fused) {
                    fused.extend(table.links.iter().copied());
                    tables.insert(k, table);
                }
            }
        }
        let spots = placed.iter().enumerate().map(|(i, &k)| (k, i));
        let mut spots = spots.collect::<BTreeMap<_, _>>();
        for &k in &self.order {
            let tabled = |(j, t): (&usize, &Table)| *j == k || t.links.contains(&k);
            if tables.iter().any(tabled) {
                continue;
            }
            if let Some(choice) = self.choice(k) {
                fused.extend(choice.arms);
                choices.insert(k, choice);
                continue;
            }
            let chain = self.chain(k, plans).filter(|_| !fused.contains(&k));
            if let Some(chain) = chain.filter(|c| spots[&c.to] > spots[&k]) {
                fused.extend(chain.links.iter().copied());
                chains.insert(k, chain);
            }
        }
        let order = self.arrange(placed, &tables, &fused, limits.apart);
        let placed = &order.placed;
        spots.extend(placed.iter().enumerate().map(|(i, &k)| (k, i)));
        chains.retain(|k, c: &mut Chain| {
            let kept = spots[&c.to] > spots[k];
            if !kept {
                c.links.iter().for_each(|j| {
                    fused.remove(j);
                });
            }
            kept
        });
        let mut origin = BTreeMap::<Term, Reg>::new();
        for &k in &self.order {
            limits.at.set(k);
            let choice = choices.get(&k).copied();
            let above = self.blocks[k].above;
            if let Some(j) = above.filter(|j| choices.get(j).is_some_and(|c| c.arms.contains(&k))) {
                ends.insert(k, ends[&j].clone());
                segments.insert(k, Segment::default());
                continue;
            }
            let mut entry = BTreeMap::new();
            let mut back = BTreeMap::new();
            let mut restore = Vec::new();
            let above = self.blocks[k].above.map(|j| &self.blocks[j].end);
            for &x in &plans[&k].live {
                let reg = match self.node(x) {
                    Node::Param(p) if self.blocks[k].params.contains(&p) => homes.get(&p),
                    Node::Arg(slot) if self.blocks[k].above.is_none() => {
                        let at = match &inputs {
                            Some(words) if slot < usize::from(self.resources.inputs) => {
                                let j = words
                                    .binary_search_by_key(&slot, |w| w.slot)
                                    .map_err(|_| "missing live input")?;
                                words[j].place
                            }
                            _ => slot,
                        };
                        entry.insert(x, self.resources.input(at));
                        continue;
                    }
                    Node::Link if self.blocks[k].above.is_none() => {
                        entry.insert(x, 30);
                        continue;
                    }
                    _ => self.blocks[k].above.and_then(|j| ends[&j].get(&x)),
                };
                let reg = *reg.ok_or("missing register for a live value")?;
                let mut at = reg;
                let kept = self.blocks[k].above.and_then(|j| stored.get(&j)?.get(&x));
                if let Some(&r) = kept.filter(|_| landing.contains(&k)) {
                    at = r;
                    restore.push((x, reg, r));
                } else if let Some(End::Call(index, args, to)) = above {
                    let code = callees[*index];
                    let own = *to == k && !intact(code, args, x, reg);
                    let own = own && args.contains(&x);
                    if let Some((j, r)) = returned(code, args, x).filter(|_| own) {
                        back.insert(x, (j, r));
                        at = r;
                        if r != reg {
                            restore.push((x, reg, r));
                        }
                    }
                }
                entry.insert(x, at);
            }
            let mut m = Machine {
                wishes: &wishes,
                first: self.ahead(k, &homes, callees),
                held: entry.clone(),
                uses: BTreeMap::new(),
                limits,
                copies: BTreeMap::new(),
                pins: BTreeSet::new(),
                keep: match choice {
                    Some(c) => {
                        let mut live = plans[&c.to].live.clone();
                        live.remove(&c.own);
                        live
                    }
                    None => self.leaving(k, plans),
                },
                avoid: avoid.clone(),
                wide: &self.wide,
                seats: &self.seats,
                code: Vec::new(),
                wraps: BTreeSet::new(),
                spared: BTreeMap::new(),
                twins: BTreeMap::new(),
                turns: BTreeMap::new(),
                made: BTreeMap::new(),
            };
            let plan = &plans[&k];
            let read = self.drawn(&plan.computed, &plan.twins);
            for x in read.into_iter().chain(self.roots(k)) {
                *m.uses.entry(x).or_default() += 1;
            }
            let mut homed = entry.clone();
            if !restore.is_empty() {
                let mut taken = entry.values().copied().collect::<BTreeSet<_>>();
                taken.extend(restore.iter().map(|r| r.1));
                let pending = restore.iter().map(|r| (r.1, r.2)).collect();
                for &(x, to, _) in &restore {
                    m.held.remove(&x);
                    homed.insert(x, to);
                }
                m.held.extend(restore.iter().map(|r| (r.0, r.1)));
                shuffle(&mut m, pending, Vec::new(), &taken)?;
            }
            let from = self.blocks[k].above.map(|j| &self.blocks[j].loops);
            for &(x, h) in limits.parked {
                let leaves =
                    from.is_some_and(|l| l.contains(&h)) && !self.blocks[k].loops.contains(&h);
                let Some(r) = homed.get(&x).copied().filter(|&r| leaves && r >= SLOT) else {
                    continue;
                };
                if self.tested && limits.spilled.contains(&x) {
                    continue;
                }
                let busy = m.busy();
                let old = origin.get(&x).copied();
                let old = old.filter(|o| !busy.contains(o) && !m.avoids(x, *o));
                if let Some(d) = old.map(Ok).or_else(|| Some(m.free(x))).and_then(Result::ok) {
                    m.code.push(Insn::Recall(d, r));
                    m.hold(x, d);
                    homed.insert(x, d);
                }
            }
            let first = self.blocks[k].above.is_none();
            if first || landing.contains(&k) {
                for (&x, r) in &mut homed {
                    if *r < SLOT && limits.spilled.contains(&x) {
                        *r = m.stash(x, *r)?;
                    }
                }
                for (&x, r) in &mut homed {
                    if self.wide.contains(&x) && m.avoids(x, *r) {
                        let d = m.vector(x, &[])?;
                        m.code.push(Insn::Vector(Vector::copy(d, *r)));
                        m.hold(x, d);
                        *r = d;
                    }
                }
                for (&x, r) in &mut homed {
                    if *r >= SLOT && !self.wide.contains(&x) && m.avoids(x, *r) {
                        let d = m.free(Term(usize::MAX))?;
                        m.code.push(Insn::Recall(d, *r));
                        *r = m.stash(x, d)?;
                    }
                }
                for (&x, r) in &mut homed {
                    if *r < SLOT && m.avoids(x, *r) {
                        let d = m.free(x)?;
                        m.code.push(Insn::Mov(d, *r));
                        m.hold(x, d);
                        *r = d;
                    }
                }
            }
            for &x in &plan.computed {
                match plan.twins.get(&x) {
                    Some(&y) => self.both(&mut m, x, y)?,
                    None if plan.twins.values().any(|&y| y == x) => {}
                    None => self.compute(&mut m, x)?,
                }
            }
            let mut rest = placed[spots[&k] + 1..].iter();
            let near = Near {
                callees,
                next: rest
                    .find(|k| !fused.contains(k))
                    .copied()
                    .filter(|j| order.run[j] == order.run[&k]),
                spots: &spots,
            };
            if matches!(self.blocks[k].end, End::Return(..)) {
                for &x in &self.carry {
                    let Node::Arg(j) = self.node(x) else {
                        return Err("unexpected carried value".into());
                    };
                    let r = *m.held.get(&x).ok_or("missing carried value")?;
                    if left.insert(j, r).is_some_and(|old| old != r) {
                        return Err("a carried value moved".into());
                    }
                }
            }
            let mut resting = Vec::new();
            if let End::Jump(to, _) = &self.blocks[k].end {
                for &(x, h) in limits.parked {
                    let enters = h == *to && !self.blocks[k].loops.contains(&h);
                    let Some(r) = m.held.get(&x).copied().filter(|&r| enters && r < SLOT) else {
                        continue;
                    };
                    let by = m.slot(x)?;
                    m.code.push(Insn::Stash(by, r));
                    m.held.insert(x, by);
                    m.copies.insert(x, r);
                    origin.insert(x, r);
                    resting.push((x, by));
                }
            }
            let chain = chains.get(&k).cloned();
            let table = tables.get(&k).cloned();
            let jumped = match &chain {
                _ if fused.contains(&k) => None,
                _ if table.is_some() => {
                    self.leap(&mut m, k, table.as_ref().expect("a table"))?;
                    None
                }
                _ if choice.is_some() => {
                    let choice = choice.expect("a choice");
                    let r = self.select(&mut m, k, &choice)?;
                    let Node::Param(p) = self.node(choice.own) else {
                        return Err("missing variable of a choice".into());
                    };
                    homes.insert(p, r);
                    if near.next != Some(choice.to) {
                        m.code.push(Insn::Jump(choice.to as u32));
                    }
                    Some(choice.to)
                }
                Some(chain) => {
                    self.join(&mut m, chain)?;
                    if near.next != Some(chain.out) {
                        m.code.push(Insn::Jump(chain.out as u32));
                    }
                    Some(chain.to)
                }
                None => {
                    if let End::Call(index, args, _) = &self.blocks[k].end {
                        let own = m.keep.iter().copied();
                        let own = own.filter(|x| {
                            let code = callees[*index];
                            let r = m.held.get(x).copied().unwrap_or(SLOT);
                            let lost = r < SLOT && !intact(code, args, *x, r);
                            lost && returned(code, args, *x).is_none()
                        });
                        for x in own.collect::<Vec<_>>() {
                            let from = m.held[&x];
                            let to = self.refuge(&m, callees[*index], args.len(), x)?;
                            m.code.push(Insn::Stash(to, from));
                            stored.entry(k).or_default().insert(x, to);
                            m.held.insert(x, to);
                            m.copies.insert(x, from);
                        }
                    }
                    self.leave(&mut m, k, &near, plans, &mut homes, &ends)?
                }
            };
            let mut after = m.held;
            after.retain(|x, _| m.keep.contains(x));
            for (&x, &r) in &homed {
                if m.keep.contains(&x) {
                    after.insert(x, r);
                }
            }
            for x in stored.get(&k).into_iter().flat_map(BTreeMap::keys) {
                after.insert(*x, m.copies[x]);
            }
            after.extend(resting);
            if let End::Branch(_, yes, no) = self.blocks[k].end {
                for to in [yes, no] {
                    let Some(above) = self.blocks[to].above.filter(|&j| j != k) else {
                        continue;
                    };
                    let strayed =
                        |x: &&Term| after.contains_key(x) && ends[&above].get(x) != after.get(x);
                    if let Some(&x) = plans[&to].live.iter().find(strayed) {
                        return Err(Stop::Astray(x));
                    }
                }
            }
            ends.insert(k, after);
            segments.insert(
                k,
                Segment {
                    plan: BTreeMap::new(),
                    step_proofs: BTreeMap::new(),
                    sure: None,
                    comparison: None,
                    seats: BTreeMap::new(),
                    code: m.code,
                    entry,
                    offset: 0,
                    jumped,
                    following: None,
                    passed: BTreeSet::new(),
                    hops: BTreeSet::new(),
                    wraps: m.wraps,
                    spared: m.spared,
                    twins: m.twins,
                    turns: m.turns,
                    made: m.made,
                    back,
                    chain,
                    choice,
                    table,
                    epilogue: None,
                },
            );
            if let End::Jump(to, _) = self.blocks[k].end {
                for args in jumps.get(&to).into_iter().flatten() {
                    for (p, &x) in self.blocks[to].params.iter().zip(*args) {
                        let own = |r: &&Reg| **r < SLOT || self.wide.contains(&x);
                        if let Some(&r) = homes.get(p).filter(own) {
                            wishes.entry(x).or_default().insert(r);
                        }
                    }
                }
            }
        }
        for (i, k) in placed.iter().enumerate().rev() {
            let Some(&Insn::Jump(to)) = segments[k].code.last() else {
                continue;
            };
            let near = placed[i + 1..].iter().position(|&x| x == to as usize);
            let near = near.filter(|_| order.run[k] == order.run[&(to as usize)]);
            let empty = |k: &usize| segments[k].code.is_empty();
            if near.is_some_and(|n| placed[i + 1..=i + n].iter().all(empty))
                && matches!(self.blocks[*k].end, End::Jump(..))
            {
                segments.get_mut(k).unwrap().code.pop();
            }
        }
        let mut spills = BTreeMap::new();
        let (frame, cells) = self.lower(&mut segments, &mut spills)?;
        if !self.dispatch_exits.is_empty() {
            self.forward_comparisons(placed, &mut segments);
        }
        if self.carry.is_empty() {
            for (&k, table) in &tables {
                self.pack_table(k, spots[&k], table, &order, &mut segments);
            }
        }
        rooms::furnish(&order, &mut segments).map_err(Stop::Wide)?;
        left.retain(|j, r| *r < FRAME && (!self.fixed.contains_key(j) || self.known.contains(j)));
        let traps = placed.iter().flat_map(|k| &segments[k].code);
        let traps = traps.filter_map(checks::trapped).collect::<BTreeSet<_>>();
        if let Some(last) = placed.last().and_then(|k| segments.get_mut(k)) {
            for &text in &traps {
                last.code.extend([Insn::Stop, Insn::Word(text)]);
            }
        }
        let mut size = 0;
        for k in placed {
            let segment = segments.get_mut(k).unwrap();
            segment.offset = size;
            size += 4 * segment.code.len();
        }
        if size > CODE {
            return Err("too many machine instructions".into());
        }
        let first = size - 8 * traps.len();
        let traps = traps.iter().enumerate();
        let traps = traps.map(|(i, &text)| (checks::TRAP | text, first + 8 * i));
        let traps = traps.collect::<BTreeMap<_, _>>();
        let starts = segments
            .iter()
            .map(|(&k, s)| (k, s.offset))
            .collect::<BTreeMap<_, _>>();
        for segment in segments.values_mut() {
            for (i, op) in segment.code.iter_mut().enumerate() {
                let at = segment.offset + 4 * i;
                let resolve = |to: u32| {
                    let to = match to {
                        to if to > SKIP - NEAR => at + 8 + 4 * (SKIP - to) as usize,
                        to => match traps.get(&to) {
                            Some(&place) => place,
                            None => starts[&(to as usize)],
                        },
                    };
                    if to > at {
                        Ok((to - at) as u32)
                    } else {
                        Err((at - to) as u32)
                    }
                };
                *op = match *op {
                    Insn::Jump(to) => resolve(to).map_or_else(Insn::Back, Insn::Jump),
                    Insn::Blo(to) => resolve(to).map_or_else(Insn::Repeat, Insn::Blo),
                    Insn::Bhs(to) => resolve(to).map_or_else(Insn::RepeatHs, Insn::Bhs),
                    Insn::Bge(to) => Insn::Bge(resolve(to).map_err(|_| "unsupported loop test")?),
                    Insn::Blt(to) => Insn::Blt(resolve(to).map_err(|_| "unsupported loop test")?),
                    Insn::Bne(to) => Insn::Bne(resolve(to).map_err(|_| "unsupported loop test")?),
                    Insn::Beq(to) => Insn::Beq(resolve(to).map_err(|_| "unsupported loop test")?),
                    Insn::Empty(r, to) => {
                        Insn::Empty(r, resolve(to).map_err(|_| "unsupported loop test")?)
                    }
                    Insn::Filled(r, to) => {
                        Insn::Filled(r, resolve(to).map_err(|_| "unsupported loop test")?)
                    }
                    Insn::Base(d, _) => {
                        let table = segment.table.as_ref().ok_or("missing rooms")?;
                        Insn::Base(d, (table.base - at) as u32)
                    }
                    op => op,
                };
            }
        }
        let results = self.order.iter().map(|&k| match &self.blocks[k].end {
            End::Return(_, all) => all.len() as Reg,
            _ => 1,
        });
        let mut touched = (0..results.max().unwrap_or(1)).collect::<BTreeSet<_>>();
        for segment in segments.values() {
            let written = segment.code.iter().flat_map(|op| op.written());
            touched.extend(written.flat_map(|r| [Some(r), lost(r)]).flatten());
        }
        for block in &self.blocks {
            if let End::Call(index, ..) = block.end {
                touched.extend(&callees[index].touched);
            }
        }
        touched.extend(self.arrays().map(|(slot, _)| self.resources.input(slot)));
        if !self.glides.is_empty() {
            touched.extend(VECTOR..HIGH);
            touched.extend((VECTOR..HIGH).filter_map(lost));
        }
        touched.retain(|&r| r < FRAME && !(16..SLOT).contains(&r));
        Ok(Code {
            placed: order.placed,
            segments,
            size,
            own: 0,
            base: 0,
            linked,
            touched,
            kept: Vec::new(),
            left: match &inputs {
                Some(words) => words
                    .iter()
                    .enumerate()
                    .filter_map(|(j, w)| Some((j, *left.get(&w.slot)?)))
                    .collect(),
                None => left,
            },
            inputs,
            frame,
            cells,
            spots: spills,
            depth: Depth::default(),
            flat: Vec::new(),
            raw: Vec::new(),
            dead: BTreeSet::new(),
        })
    }

    fn lower(
        &self,
        segments: &mut BTreeMap<usize, Segment>,
        spots: &mut BTreeMap<usize, u16>,
    ) -> Result<(u16, u16), String> {
        let codes = segments.values().flat_map(|s| &s.code);
        let used = codes.flat_map(|op| op.written()).max();
        let cells = used
            .map_or(0, |r| (r + 1).saturating_sub(FRAME))
            .max(self.resources.words());
        let mut size = (8 * u64::from(cells)).next_multiple_of(16);
        let own = size;
        let segment = segments.get_mut(&self.order[0]).unwrap();
        let mut open = Vec::new();
        let bytes = |slot: usize, count: u64| {
            let bytes = count * self.unit(crate::model::Region(slot)).stride;
            bytes.next_multiple_of(16)
        };
        let mut arrays = self
            .arrays()
            .map(|(k, n)| (bytes(k, n), k))
            .collect::<Vec<_>>();
        if arrays.iter().map(|x| x.0).sum::<u64>() + size > STEP {
            arrays.sort_unstable();
        }
        for (bytes, slot) in arrays {
            if size > STEP {
                return Err("the arrays before the largest one hold more than 4080 bytes".into());
            }
            spots.insert(slot, size as u16);
            let base = self.ids.get(&Node::Arg(slot));
            if base.is_some_and(|x| segment.entry.contains_key(x)) {
                let place = self.resources.input(slot);
                if place >= FRAME {
                    let scratch = DIRECT as Reg;
                    open.extend([
                        Insn::Near(scratch, size as u16),
                        Insn::Stash(place, scratch),
                    ]);
                } else {
                    open.push(Insn::Near(place, size as u16));
                }
            }
            size += bytes;
        }
        if size == 0 {
            for segment in segments.values_mut() {
                self.resources.resolve(&mut segment.code, 0, false)?;
            }
            return Ok((0, 0));
        }
        if size > ROOM {
            return Err(format!("a frame of {size} bytes exceeds {ROOM}"));
        }
        let frame = size as u16;
        let steps = if self.resources.wrapped() {
            Vec::new()
        } else {
            steps(frame).collect::<Vec<_>>()
        };
        open.splice(0..0, steps.iter().map(|&n| Insn::Lower(n)));
        let shift = open.len();
        segment.wraps = segment.wraps.iter().map(|i| i + shift).collect();
        let spared = std::mem::take(&mut segment.spared).into_iter();
        segment.spared = spared.map(|(i, x)| (i + shift, x)).collect();
        let twins = std::mem::take(&mut segment.twins).into_iter();
        segment.twins = twins.map(|(i, pair)| (i + shift, pair)).collect();
        let turns = std::mem::take(&mut segment.turns).into_iter();
        segment.turns = turns.map(|(i, turned)| (i + shift, turned)).collect();
        let made = std::mem::take(&mut segment.made).into_iter();
        segment.made = made.map(|(i, x)| (i + shift, x)).collect();
        segment.code.splice(0..0, open);
        for segment in segments.values_mut() {
            self.resources.resolve(&mut segment.code, frame, false)?;
            if segment.code.last() == Some(&Insn::Ret) {
                let end = segment.code.len() - 1;
                let up = steps.iter().rev().map(|&n| Insn::Raise(n));
                segment.code.splice(end..end, up);
            }
        }
        Ok((frame, own as u16))
    }

    fn compute(&self, m: &mut Machine, x: Term) -> Result<(), Stop> {
        if m.held.contains_key(&x) {
            return Ok(());
        }
        let operands = self.operands(x);
        let regs = operands
            .iter()
            .map(|&y| m.grab(y))
            .collect::<Result<Vec<_>, _>>()?;
        m.pins.clear();
        for &y in &operands {
            m.used(y);
        }
        if let Some(check) = self.checks.get(&x) {
            m.code.extend(self.stop(check, &regs)?);
            return Ok(());
        }
        if let Node::Store(.., Size::Quad) = self.node(x) {
            let op = match self.places[&x].1 {
                Step::Fixed(off) => Vector::Write(regs[1], regs[0], off),
                Step::Far(_) => Vector::Put(regs[2], regs[0], regs[1]),
            };
            m.made.insert(m.code.len(), x);
            m.code.push(Insn::Vector(op));
            return Ok(());
        }
        if let Some(form) = self.form(x) {
            return self.lanes(m, x, form, &regs);
        }
        if let Node::Store(_, _, index, value, size) = self.node(x) {
            if self.places.contains_key(&x) {
                return Err("missing paired store".into());
            }
            if self.stored(value, size) != value {
                m.spared.insert(m.code.len(), value);
            }
            if let Some(k) = self.steady(index, size) {
                m.code.push(Insn::Give(regs[1], regs[0], k, size));
                return Ok(());
            }
            m.code.push(match self.element(index, size) {
                Some(_) => Insn::Place(regs[2], regs[0], regs[1], size),
                None => Insn::Store(regs[2], regs[0], regs[1], size),
            });
            return Ok(());
        }
        let d = m.free(x)?;
        if let Some(&(_, _, by)) = self.spots.get(&x) {
            m.made.insert(m.code.len(), x);
            m.code.push(Insn::Along(d, regs[0], regs[1], by));
            m.hold(x, d);
            if m.limits.spilled.contains(&x) {
                m.stash(x, d)?;
            }
            return Ok(());
        }
        if self.carried_sum(x).is_some() {
            m.code.push(Insn::Cmn(regs[1], regs[2]));
            m.code.push(Insn::Carry(d, regs[0]));
            m.hold(x, d);
            if m.limits.spilled.contains(&x) {
                m.stash(x, d)?;
            }
            return Ok(());
        }
        match self.node(x) {
            _ if self.arithmetic_steps.contains_key(&x) => {
                m.made.insert(m.code.len(), x);
                self.arithmetic_steps[&x].emit(&mut m.code, d, &regs);
            }
            _ if self.upper(x).is_some() => m.code.push(Insn::High(d, regs[0], regs[1])),
            _ if self.spun(x).is_some() => {
                let (_, by) = self.spun(x).expect("a rotation");
                m.code.push(Insn::Spin(d, regs[0], by));
            }
            _ if self.joints.contains_key(&x) => {
                let joint = self.joints[&x];
                let Turned { right, by, .. } = joint.turned;
                if joint.wraps {
                    m.wraps.insert(m.code.len());
                }
                m.turns.insert(m.code.len(), joint.turned);
                m.code
                    .push(Insn::Blend(joint.mesh, d, regs[0], regs[1], right, by));
            }
            _ if self.insert(x).or_else(|| self.middle(x)).is_some() => {
                let found = self.insert(x).or_else(|| self.middle(x));
                let (_, low, last) = found.expect("a field");
                if matches!(self.node(x), Node::Wrap(_)) {
                    m.wraps.insert(m.code.len());
                }
                m.code.push(Insn::Field(d, regs[0], low, last));
            }
            Node::Num(n) => m.literal(d, n),
            Node::Load(_, _, index, size) if self.steady(index, size).is_some() => {
                let k = self.steady(index, size).expect("a fixed place");
                m.code.push(Insn::Take(d, regs[0], k, size));
            }
            Node::Load(_, _, index, size) => m.code.push(match self.element(index, size) {
                Some(_) => Insn::Fetch(d, regs[0], regs[1], size),
                None => Insn::Load(d, regs[0], regs[1], size),
            }),
            Node::Add(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Addi(d, regs[0], n),
                None => Insn::Add(d, regs[0], regs[1]),
            }),
            Node::Sub(a, _) if self.turned && self.number(a) == Some(u64::MAX) => {
                m.code.push(Insn::Not(d, regs[0]));
            }
            Node::Sub(_, b) => m.code.push(match self.small(b) {
                Some(n) => Insn::Subi(d, regs[0], n),
                None => Insn::Sub(d, regs[0], regs[1]),
            }),
            Node::Mul(_, b) => m.code.push(match self.doublings(b) {
                Some(n) => Insn::Field(d, regs[0], 64 - n, 63 - n),
                None => Insn::Mul(d, regs[0], regs[1]),
            }),
            Node::Div(_, b) => m.code.push(match self.node(b) {
                Node::Num(n) if super::exponent(n).is_some() => {
                    Insn::Field(d, regs[0], super::exponent(n).unwrap(), 63)
                }
                Node::Pow2(b) => {
                    if self.distance(b) != b {
                        m.spared.insert(m.code.len(), b);
                    }
                    Insn::Lsrv(d, regs[0], regs[1])
                }
                _ => Insn::Div(d, regs[0], regs[1]),
            }),
            Node::Mod(_, b) => {
                let n = self.number(b).and_then(super::exponent);
                let n = n.ok_or("unsupported remainder")?;
                m.code.push(Insn::Field(d, regs[0], 0, n - 1));
            }
            Node::Bits(op, _, b) => {
                let code = match op {
                    Logic::And | Logic::Or | Logic::Xor if self.masked(b).is_some() => {
                        let gate = match op {
                            Logic::And => Gate::And,
                            Logic::Or => Gate::Or,
                            _ => Gate::Xor,
                        };
                        let value = self.masked(b).expect("a mask");
                        Insn::Masked(gate, d, regs[0], value)
                    }
                    Logic::And => Insn::And(d, regs[0], regs[1]),
                    Logic::Or => Insn::Or(d, regs[0], regs[1]),
                    Logic::Xor => Insn::Xor(d, regs[0], regs[1]),
                    Logic::Minus => {
                        m.wraps.insert(m.code.len());
                        match self.small(b) {
                            Some(n) => Insn::Subi(d, regs[0], n),
                            None => Insn::Sub(d, regs[0], regs[1]),
                        }
                    }
                    Logic::Swap => Insn::Reverse(d, regs[0]),
                    Logic::Flip if !self.checks.is_empty() => {
                        Insn::Masked(Gate::Xor, d, regs[0], 1 << 63)
                    }
                    Logic::Flip => return Err("a signed order has no value".into()),
                    Logic::Extend => {
                        let bits = self.number(b).ok_or("missing size of a number")?;
                        Insn::Spread(d, regs[0], 0, bits as u8 - 1)
                    }
                    Logic::Slide => match self.number(b) {
                        Some(k) => Insn::Spread(d, regs[0], k as u8, 63),
                        None => Insn::Slide(d, regs[0], regs[1]),
                    },
                    Logic::Share => Insn::Share(d, regs[0], regs[1]),
                    Logic::Carry => {
                        m.code.push(Insn::Cmn(regs[0], regs[1]));
                        Insn::Carry(d, 31)
                    }
                    Logic::Leading => Insn::Zeros(d, regs[0]),
                    Logic::Mirror => Insn::Mirror(d, regs[0]),
                    Logic::Trailing => {
                        m.code.push(Insn::Mirror(d, regs[0]));
                        Insn::Zeros(d, d)
                    }
                };
                m.code.push(code);
            }
            Node::Wrap(x) => {
                let op = match self.node(x) {
                    Node::Mul(_, b) => match self.node(b) {
                        Node::Num(n) if super::exponent(n).is_some() => {
                            let n = n.trailing_zeros() as u8;
                            Insn::Field(d, regs[0], 64 - n, 63 - n)
                        }
                        Node::Pow2(b) => {
                            if self.distance(b) != b {
                                m.spared.insert(m.code.len(), b);
                            }
                            Insn::Lslv(d, regs[0], regs[1])
                        }
                        _ => Insn::Mul(d, regs[0], regs[1]),
                    },
                    Node::Add(_, b) => match self.small(b) {
                        Some(n) => Insn::Addi(d, regs[0], n),
                        None => Insn::Add(d, regs[0], regs[1]),
                    },
                    _ => return Err("unsupported wrapping operation".into()),
                };
                m.wraps.insert(m.code.len());
                m.code.push(op);
            }
            Node::Pow2(b) => {
                if self.distance(b) != b {
                    m.spared.insert(m.code.len(), b);
                }
                m.code.push(Insn::Lslv(d, regs[0], regs[1]));
            }
            Node::Scan(_, _, _, class, _) => {
                self.sift(&mut m.code, d, &regs, class);
            }
            Node::Arg(slot) if slot >= TABLES => {
                m.code.push(Insn::Table(d, ((slot - TABLES) / 2) as u16, 0));
                if self.tested {
                    m.code.push(Insn::Word(0));
                }
            }
            Node::Arg(_) | Node::Param(_) => return Err("missing register for an input".into()),
            Node::Store(..) | Node::Memory | Node::After | Node::Link => {
                return Err("memory has no register".into())
            }
            Node::Answer(_) | Node::Spec(..) | Node::Decide(..) | Node::Lane(..) => {
                return Err("a specification function has no machine code".into())
            }
        }
        m.hold(x, d);
        if m.limits.spilled.contains(&x) {
            m.stash(x, d)?;
        }
        Ok(())
    }

    fn lanes(&self, m: &mut Machine, x: Term, form: Form, regs: &[Reg]) -> Result<(), Stop> {
        if !self.wide.contains(&x) {
            let Make::Plain(
                act @ (Act::Sum | Act::SumSigned | Act::Largest | Act::First | Act::Bits),
                size,
            ) = form.make
            else {
                let d = m.free(x)?;
                m.made.insert(m.code.len(), x);
                m.code.push(Insn::Vector(form.make.code(d, regs)));
                m.hold(x, d);
                if m.limits.spilled.contains(&x) {
                    m.stash(x, d)?;
                }
                return Ok(());
            };
            let given = act == Act::First && !self.wide.contains(&form.reads[0]);
            let d = match given {
                true => {
                    let d = m.free(x)?;
                    m.made.insert(m.code.len(), x);
                    d
                }
                false => {
                    let by = m.vector(Term(usize::MAX), &[])?;
                    m.made.insert(m.code.len(), x);
                    m.code.push(match act {
                        Act::First | Act::Bits => Insn::Lanes(Lanes::Narrow(by, regs[0])),
                        _ => Insn::Vector(form.make.code(by, regs)),
                    });
                    let d = m.free(x)?;
                    m.code
                        .push(Insn::Vector(Vector::Take(Size::Double, d, by, 0)));
                    d
                }
            };
            if act == Act::First {
                let step = 2 + size as u8;
                let from = if given { regs[0] } else { d };
                m.code.extend([
                    Insn::Mirror(d, from),
                    Insn::Zeros(d, d),
                    Insn::Field(d, d, step, 63),
                ]);
            }
            m.hold(x, d);
            if m.limits.spilled.contains(&x) {
                m.stash(x, d)?;
            }
            return Ok(());
        }
        let own = form.reads[0];
        let d = match form.make.tied() {
            true if !m.alive(own) => regs[0],
            true => {
                let d = m.vector(x, &regs[1..])?;
                m.code.push(Insn::Vector(Vector::copy(d, regs[0])));
                d
            }
            false => m.vector(x, &[])?,
        };
        m.made.insert(m.code.len(), x);
        if let Make::Plain(Act::Join, _) = form.make {
            m.code.extend(match *regs {
                [a, b] => [
                    Insn::Vector(Vector::Spread(Size::Double, d, a)),
                    Insn::Stash(d + HIGH - SLOT, b),
                ],
                _ => [
                    Insn::Vector(Vector::zero(d)),
                    Insn::Vector(Vector::Set(d, regs[0])),
                ],
            });
        } else {
            m.code.push(Insn::Vector(form.make.code(d, regs)));
        }
        m.hold(x, d);
        Ok(())
    }

    fn leave(
        &self,
        m: &mut Machine,
        k: usize,
        near: &Near,
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
        ends: &BTreeMap<usize, BTreeMap<Term, Reg>>,
    ) -> Result<Option<usize>, Stop> {
        let next = near.next;
        match &self.blocks[k].end {
            End::Open => return Err("missing return on this path".into()),
            End::Call(index, args, to) => {
                let kept = m.keep.iter().filter_map(|x| Some((*x, *m.held.get(x)?)));
                let kept = kept.flat_map(|(x, r)| [Some(r), m.other(x, r)]);
                let mut taken = kept.flatten().collect::<BTreeSet<_>>();
                let mut pending = Vec::new();
                let mut constants = Vec::new();
                for (j, &x) in args.iter().enumerate() {
                    let j = near.callees[*index].argument(j);
                    taken.insert(j);
                    match self.number(x) {
                        Some(n) => constants.push((j, n)),
                        None => {
                            let r = m.near(x).ok_or("missing operand register")?;
                            if r != j {
                                pending.push((j, r));
                            }
                        }
                    }
                }
                shuffle(m, pending, constants, &taken)?;
                let params = self.blocks[*to].params.iter();
                homes.extend(params.enumerate().map(|(j, &p)| (p, j as Reg)));
                m.code.push(Insn::Call(*index as u32));
                if Some(*to) != next {
                    return Err("a call must continue in the next block".into());
                }
            }
            End::Return(_, all) => {
                if let Some(link) = self.ids.get(&Node::Link) {
                    let r = m.near(*link).ok_or("missing return address")?;
                    if r != 30 {
                        m.code.push(transfer(30, r));
                    }
                }
                let carried = self.carry.iter().filter_map(|x| m.held.get(x).copied());
                let taken = (0..all.len() as Reg).chain(carried).collect();
                let mut pending = Vec::new();
                let mut constants = Vec::new();
                for (j, &x) in all.iter().enumerate() {
                    let j = j as Reg;
                    match self.number(x) {
                        Some(n) => constants.push((j, n)),
                        None => {
                            let r = m.near(x).ok_or("missing operand register")?;
                            if r != j {
                                pending.push((j, r));
                            }
                        }
                    }
                }
                shuffle(m, pending, constants, &taken)?;
                m.code.push(Insn::Ret);
            }
            End::Branch(Fact(a, op, b), yes, no) => {
                let forward = |to: usize| near.spots[&to] > near.spots[&k];
                let (yes, no) = (*yes, *no);
                let flip = match next {
                    Some(n) if n == yes && forward(no) => true,
                    Some(n) if n == no && forward(yes) => false,
                    _ => !forward(yes) && forward(no),
                };
                let (yes, no, op) = match flip {
                    true => (no, yes, op.invert()),
                    false => (yes, no, *op),
                };
                let direct = forward(yes);
                let to = if direct { yes as u32 } else { SKIP };
                let signed = self.ordered(Fact(*a, op, *b));
                let order = signed.is_some();
                let (compare, op) = match self.immediate(Fact(*a, op, *b)) {
                    _ if signed.is_some() => self.contrast(m, signed.expect("a signed test"))?,
                    Some((x, op @ (Cmp::Eq | Cmp::Lt), n)) if n == u16::from(op == Cmp::Lt) => {
                        (Insn::Empty(m.grab(x)?, to), op)
                    }
                    Some((x, op @ (Cmp::Ne | Cmp::Ge), n)) if n == u16::from(op == Cmp::Ge) => {
                        (Insn::Filled(m.grab(x)?, to), op)
                    }
                    Some((x, op, n)) => (Insn::Cmpi(m.grab(x)?, n), op),
                    None => {
                        let (ra, rb) = (m.grab(*a)?, m.grab(*b)?);
                        match op {
                            Cmp::Gt => (Insn::Cmp(rb, ra), Cmp::Lt),
                            Cmp::Le => (Insn::Cmp(rb, ra), Cmp::Ge),
                            op => (Insn::Cmp(ra, rb), op),
                        }
                    }
                };
                let jump = match op {
                    Cmp::Lt if order => Insn::Blt(to),
                    Cmp::Ge if order => Insn::Bge(to),
                    Cmp::Lt => Insn::Blo(to),
                    Cmp::Ge => Insn::Bhs(to),
                    Cmp::Eq => Insn::Beq(to),
                    _ => Insn::Bne(to),
                };
                m.code.push(compare);
                if !matches!(compare, Insn::Empty(..) | Insn::Filled(..)) {
                    m.code.push(jump);
                }
                if Some(no) != next || !direct {
                    m.code.push(Insn::Jump(no as u32));
                }
                if !direct {
                    m.code.push(Insn::Jump(yes as u32));
                }
                return Ok(Some(yes));
            }
            End::Jump(to, args) => {
                let above = self.blocks[*to].above.filter(|&j| j != k);
                let above = above.and_then(|j| ends.get(&j));
                self.moves(m, *to, args, plans, homes, above)?;
                if self.glides.get(to).is_some_and(|g| g.clean != k) {
                    let mut taken = homes.values().copied().collect::<BTreeSet<_>>();
                    taken.extend(m.keep.iter().filter_map(|x| m.held.get(x)));
                    let by = (0..m.limits.file).find(|r| !taken.contains(r));
                    self.prime(m, by.ok_or("no register for a lane constant")?);
                }
                if Some(*to) != next {
                    m.code.push(Insn::Jump(*to as u32));
                }
            }
        }
        Ok(None)
    }

    fn moves(
        &self,
        m: &mut Machine,
        to: usize,
        args: &[Term],
        plans: &BTreeMap<usize, Plan>,
        homes: &mut BTreeMap<usize, Reg>,
        above: Option<&BTreeMap<Term, Reg>>,
    ) -> Result<(), Stop> {
        let own = |x: &Term| matches!(self.node(*x), Node::Param(p) if self.blocks[to].params.contains(&p));
        let strays = plans[&to].live.iter().filter(|x| !own(x)).filter_map(|&x| {
            let (now, then) = (*m.held.get(&x)?, *above?.get(&x)?);
            (now != then).then_some((x, then))
        });
        let strays = strays.collect::<BTreeMap<_, _>>();
        let target = &self.blocks[to];
        let wanted = |p: usize| {
            self.ids
                .get(&Node::Param(p))
                .is_some_and(|x| plans[&to].live.contains(x))
        };
        let clash = |taken: &BTreeSet<Reg>, homes: &BTreeMap<usize, Reg>, r: Reg| match r {
            HIGH.. => {
                let mut own = target.params.iter().filter_map(|p| homes.get(p));
                own.any(|&h| lost(h) == Some(r))
            }
            _ => lost(r).is_some_and(|h| taken.contains(&h)),
        };
        let mut taken = m
            .keep
            .iter()
            .filter_map(|x| Some((*x, *strays.get(x).or_else(|| m.held.get(x))?)))
            .flat_map(|(x, r)| [Some(r), m.other(x, r)])
            .flatten()
            .collect::<BTreeSet<_>>();
        let homed = target
            .params
            .iter()
            .filter_map(|p| Some((*p, *homes.get(p)?)));
        let homed = homed.collect::<Vec<_>>();
        for (p, r) in homed {
            taken.insert(r);
            taken.extend(self.ids.get(&Node::Param(p)).and_then(|&x| m.other(x, r)));
        }
        for (&p, x) in target.params.iter().zip(args) {
            if homes.contains_key(&p) || !wanted(p) {
                continue;
            }
            let own = self.ids[&Node::Param(p)];
            let wide = self.wide.contains(&own);
            let slot = m.limits.spilled.contains(&own) || wide;
            let held = if slot {
                m.held.get(x).copied()
            } else {
                m.near(*x)
            };
            let mine =
                held.filter(|&r| slot == (r >= SLOT) && !taken.contains(&r) && !m.avoids(own, r));
            let mine = mine.filter(|&r| r < FRAME || m.limits.slots.contains(&r));
            let mine = mine.filter(|&r| !slot || !clash(&taken, homes, r));
            let mine = mine.filter(|&r| !wide || vectors(m.limits.lanes).any(|v| v == r));
            if let Some(r) = mine {
                homes.insert(p, r);
                taken.insert(r);
                taken.extend(m.other(own, r));
            }
        }
        for (&p, _) in target.params.iter().zip(args) {
            if homes.contains_key(&p) || !wanted(p) {
                continue;
            }
            let busy = args
                .iter()
                .filter_map(|x| m.held.get(x).copied())
                .collect::<BTreeSet<_>>();
            let own = self.ids[&Node::Param(p)];
            let open = |r: &Reg| !taken.contains(r) && !m.avoids(own, *r);
            let order = |r: &Reg| (busy.contains(r), m.wishes(own, *r), *r);
            let r = match m.limits.spilled.contains(&own) {
                _ if self.wide.contains(&own) => {
                    let free = |r: &Reg| open(r) && !clash(&taken, homes, *r);
                    let all = vectors(m.limits.lanes).filter(free);
                    let r = all.min_by_key(|r| (busy.contains(r), *r));
                    Some(r.ok_or_else(|| Stop::Other(CROWD.into()))?)
                }
                true => {
                    let order = m.limits.order(own).into_iter().enumerate();
                    order
                        .filter(|(_, r)| open(r) && !clash(&taken, homes, *r))
                        .min_by_key(|(i, r)| (busy.contains(r), *i))
                        .map(|(_, r)| r)
                }
                false => (0..m.limits.file).filter(open).min_by_key(order),
            };
            let r = r.ok_or_else(|| {
                let kept = m.keep.iter().filter(|x| m.held[x] < SLOT).copied();
                let params = target.params.iter().filter(|p| homes.contains_key(p));
                let homed = params.map(|p| self.ids[&Node::Param(*p)]);
                Stop::Full(kept.chain(homed).chain([own]).collect())
            })?;
            homes.insert(p, r);
            taken.insert(r);
            taken.extend(m.other(own, r));
        }
        let mut pending = Vec::new();
        let mut constants = Vec::new();
        for (x, &then) in &strays {
            pending.push((then, m.near(*x).ok_or("missing operand register")?));
        }
        pending.retain(|(d, s)| d != s);
        for (&p, &x) in target.params.iter().zip(args) {
            if !wanted(p) {
                continue;
            }
            match self.number(x) {
                Some(n) => constants.push((homes[&p], n)),
                None => {
                    let r = m.near(x).ok_or("missing operand register")?;
                    if r != homes[&p] {
                        pending.push((homes[&p], r));
                    }
                }
            }
        }
        shuffle(m, pending, constants, &taken).map_err(|stop| match stop {
            Stop::Full(mut out) => {
                let near = target
                    .params
                    .iter()
                    .filter(|p| homes.get(p).is_some_and(|&r| r < SLOT));
                out.extend(near.map(|p| self.ids[&Node::Param(*p)]));
                Stop::Full(out)
            }
            stop => stop,
        })
    }
}

impl Flow {
    pub(super) fn splats(&self) -> Vec<(Reg, u8)> {
        let all = self.classes.iter().flat_map(|c| c.constants());
        let own = all.filter(|&n| n > 0).collect::<BTreeSet<_>>();
        (CONSTANT..).zip(own).chain([(ZERO, 0)]).collect()
    }

    fn prime(&self, m: &mut Machine, by: Reg) {
        for (d, n) in self.splats() {
            load_constant(&mut m.code, by, u64::from(n) * (u64::MAX / 255));
            m.code.push(Insn::Stash(d, by));
            m.code.push(Insn::Stash(d + HIGH - SLOT, by));
        }
    }

    fn sift(&self, code: &mut Vec<Insn>, d: Reg, regs: &[Reg], class: usize) {
        let (bytes, part, all) = (VECTOR, VECTOR + 1, VECTOR + 2);
        let splats = self.splats();
        let held = |n: u8| splats.iter().find(|s| s.1 == n).expect("placed").0;
        code.push(Insn::Lanes(Lanes::Quad(bytes, regs[0], regs[1])));
        if let Some(&key) = regs.get(2) {
            code.push(Insn::Stash(part, key));
            code.push(Insn::Stash(part + HIGH - SLOT, key));
            code.push(Insn::Lanes(Lanes::Differ(all, bytes, part)));
        }
        let first = regs.len() == 2;
        let mut lane = |op| code.push(Insn::Lanes(op));
        for (i, &(op, n)) in self.classes[class].tests.iter().enumerate() {
            let first = first && i == 0;
            let to = if first { all } else { part };
            let edge = held(super::scan::limit((op, n)));
            lane(match op {
                Cmp::Ne => Lanes::Differ(to, bytes, edge),
                Cmp::Ge => Lanes::Above(to, bytes, edge),
                _ => Lanes::Above(to, edge, bytes),
            });
            if !first {
                lane(Lanes::Least(all, all, part));
            }
        }
        lane(Lanes::Same(all, all, ZERO));
        lane(Lanes::Narrow(all, all));
        code.extend([
            Insn::Recall(d, all),
            Insn::Mirror(d, d),
            Insn::Zeros(d, d),
            Insn::Field(d, d, 2, 63),
        ]);
    }
}

fn transfer(d: Reg, s: Reg) -> Insn {
    match (d >= SLOT, s >= SLOT) {
        (false, false) => Insn::Mov(d, s),
        (true, _) => Insn::Stash(d, s),
        (false, true) => Insn::Recall(d, s),
    }
}

fn shuffle(
    m: &mut Machine,
    mut pending: Vec<(Reg, Reg)>,
    constants: Vec<(Reg, u64)>,
    taken: &BTreeSet<Reg>,
) -> Result<(), Stop> {
    let mut wide = m
        .held
        .iter()
        .filter(|h| m.wide.contains(h.0))
        .map(|h| *h.1)
        .collect::<BTreeSet<_>>();
    let file = m.limits.file;
    let full = |m: &Machine| {
        let kept = m.keep.iter().copied();
        Stop::Full(
            kept.filter(|x| m.held.get(x).is_some_and(|&r| r < SLOT))
                .collect(),
        )
    };
    let spare = |pending: &[(Reg, Reg)]| {
        let used = |r: Reg| pending.iter().any(|&(d, s)| d == r || s == r);
        (0..file).find(|&r| !taken.contains(&r) && !used(r))
    };
    while !pending.is_empty() {
        let far = |s: Reg| lost(s).filter(|_| wide.contains(&s));
        let open = |&(d, _): &(Reg, Reg)| {
            let mut rest = pending.iter().map(|p| p.1);
            !rest.any(|s| s == d || Some(s) == lost(d) || far(s) == Some(d))
        };
        let near = |&(d, s): &(Reg, Reg)| d < SLOT || s < SLOT || wide.contains(&s);
        let ready = pending.iter().position(|p| open(p) && near(p));
        let ready = ready.or_else(|| pending.iter().position(open));
        if let Some(i) = ready {
            let (d, s) = pending[i];
            if near(&(d, s)) {
                pending.swap_remove(i);
                m.code.push(match wide.contains(&s) {
                    true => Insn::Vector(Vector::copy(d, s)),
                    false => transfer(d, s),
                });
            } else {
                let by = spare(&pending).ok_or_else(|| full(m))?;
                pending.swap_remove(i);
                m.code.extend([Insn::Recall(by, s), Insn::Stash(d, by)]);
            }
        } else if let Some(i) = pending.iter().position(|p| wide.contains(&p.1)) {
            let (d, s) = pending.swap_remove(i);
            let swap = |a, b| Insn::Vector(Vector::Three(Trio::Xor, Size::Byte, a, a, b));
            m.code.extend([swap(d, s), swap(s, d), swap(d, s)]);
            for (_, from) in &mut pending {
                *from = match *from {
                    r if r == d => s,
                    r if r == s => d,
                    r if Some(r) == lost(d) => s + HIGH - SLOT,
                    r => r,
                };
            }
            if !wide.contains(&d) {
                wide.remove(&s);
            }
            wide.insert(d);
            pending.retain(|(d, s)| d != s);
        } else {
            let from = pending[0].1;
            let by = spare(&pending).ok_or_else(|| full(m))?;
            m.code.push(transfer(by, from));
            for (_, s) in &mut pending {
                if *s == from {
                    *s = by;
                }
            }
        }
    }
    let (far, direct): (Vec<_>, Vec<_>) = constants.into_iter().partition(|c| c.0 >= SLOT);
    for (d, n) in far {
        let by = spare(&[]).ok_or_else(|| full(m))?;
        m.literal(by, n);
        m.code.push(Insn::Stash(d, by));
    }
    for (d, n) in direct {
        m.literal(d, n);
    }
    Ok(())
}

pub(super) fn layout(parts: &mut [super::Part], lead: usize, most: usize) -> Result<(), String> {
    let mut size = lead;
    let mut bases = vec![0; parts.len()];
    for (index, part) in parts.iter().enumerate().rev() {
        bases[index] = size;
        size += part.code.size;
    }
    if size > most {
        return Err("too many machine instructions".into());
    }
    let codes = parts.iter().flat_map(|p| p.code.segments.values());
    let high = |op: &Insn| matches!(op, Insn::Stash(HIGH..FRAME, _));
    if !codes.flat_map(|s| &s.code).any(high) {
        for part in parts.iter_mut() {
            part.code.touched.retain(|&r| r < HIGH);
        }
    }
    let mut wanted = (0..16).collect::<BTreeSet<_>>();
    for part in parts.iter_mut().rev() {
        let kept = wanted.difference(&part.code.touched);
        part.code.kept = kept.copied().collect();
        let used = part.code.touched.iter();
        wanted.extend(used.filter(|&&r| r >= SLOT));
        let held = part.code.segments.values().flat_map(|s| s.entry.values());
        wanted.extend(held.filter(|&r| (SLOT..FRAME).contains(r)));
    }
    for (index, part) in parts.iter_mut().enumerate() {
        part.code.base = bases[index];
        part.code.own = part.code.size;
        part.code.size = size;
        for segment in part.code.segments.values_mut() {
            for (i, op) in segment.code.iter_mut().enumerate() {
                if let Insn::Call(to) = *op {
                    let at = bases[index] + segment.offset + 4 * i;
                    let to = bases[to as usize];
                    *op = match to.checked_sub(at) {
                        Some(off) => Insn::Call(off as u32),
                        None => Insn::Again((at - to) as u32),
                    };
                }
                if let Insn::Outer(k) = *op {
                    let at = bases[index] + segment.offset + 4 * i;
                    *op = Insn::Again((at + 8 - 4 * usize::from(k)) as u32);
                }
            }
        }
    }
    Ok(())
}
