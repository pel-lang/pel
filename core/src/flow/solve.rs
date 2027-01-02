use super::act::Act;
use super::alone::Asked;
use super::bytes::{Shape, Single};
use super::rounds::{Board, Found, Halt, ROUNDS};
use super::spec::{Actual, Tree, View};
use super::{plain, Claim, Fact, Flow, Logic, Names, Node, Path, Slot, Term};
use crate::heap;
use crate::model::{Cmp, Region, Size, Width, LONGEST};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const STEPS: usize = 2000;
const CUT: usize = 60;
const WORK: usize = 100_000_000;
pub(super) const STOPPED: &str = "\u{6}";
pub(super) const FULL: &str = "\u{6}memory";

fn full() -> Option<String> {
    heap::over().then(|| FULL.to_string())
}

pub(super) fn told(text: &String) -> bool {
    text != STOPPED && text != FULL
}
const LIGHT: usize = 30_000;
const FAIR: usize = 1_000_000;
const NARROW: usize = 4_000_000;
const STEP: usize = 5000;

thread_local! {
    pub(super) static PURSE: std::cell::Cell<usize> = const { std::cell::Cell::new(usize::MAX) };
    static SPENT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn counted<T>(purse: usize, work: impl FnOnce() -> T) -> (T, usize) {
    heap::begin();
    PURSE.with(|p| p.set(purse));
    SPENT.with(|s| s.set(0));
    let found = work();
    PURSE.with(|p| p.set(usize::MAX));
    (found, SPENT.with(|s| s.take()))
}

fn pay(cost: usize) {
    PURSE.with(|p| p.set(p.get().saturating_sub(cost)));
    SPENT.with(|s| s.set(s.get().saturating_add(cost)));
}

const BRIEF: usize = 400;
const NEED: usize = 1_000_000;
const VAIN: usize = 2;
const STAIRS: u64 = 64;
const STAIR: usize = 240;
const UNLIKE: usize = 3;
const DOMAIN: u64 = 64;
pub(super) const SPLITS: usize = 24;
const WRITTEN: usize = 72;
const DEPTH: usize = 3;
const LAYERS: usize = 64;

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct Known {
    pub claims: Vec<Claim>,
    pub late: Vec<Claim>,
    pub cases: Vec<Vec<Path>>,
    pub live: Vec<Term>,
    pub mask: String,
    pub fixed: Vec<(Region, String)>,
}

mod byte_test;
mod digits;
mod joined;
pub(super) mod lane;
mod modular;
mod sum;
mod zip;

pub(super) use joined::TRY;

impl Known {
    pub fn texts(&self, flow: &Flow, names: super::Names) -> Vec<String> {
        let mut out = self
            .claims
            .iter()
            .map(|c| flow.announce(c, names))
            .collect::<Vec<_>>();
        out.extend(self.cases.iter().map(|c| choice(flow, c, names)));
        out.extend(
            self.live
                .iter()
                .map(|&m| format!("live {} h {}", self.mask, flow.show(m, names))),
        );
        out
    }

    pub fn facts(&self) -> Vec<Fact> {
        self.claims
            .iter()
            .filter(|c| c.is_plain())
            .map(|c| c.goal)
            .collect()
    }
}

fn leading(a: u64) -> String {
    let zeros = u64::from(a.leading_zeros());
    if a == 0 {
        return "note none length_none \"64\"; simp [aone_def, aclz_def, abits_def, none]".into();
    }
    let k = 63 - zeros;
    format!("have low \"pow2 {k} = {}\" {{ simp [pow2_num] }}; apply zeros_exact \"{a}\" \"{k}\" \"{zeros}\" >> arith", 1u64 << k)
}

pub(super) fn conjunction(flow: &Flow, path: &Path, names: super::Names) -> String {
    let facts = path.facts.iter().map(|&f| flow.state(f, names));
    let inner = path.inner.iter().map(|c| choice(flow, c, names));
    let claims = path.claims.iter().map(|c| flow.announce(c, names));
    let parts = facts.chain(claims).chain(inner).collect::<Vec<_>>();
    format!("({})", parts.join(" /\\ "))
}

pub(super) fn touched(mask: &str) -> String {
    match mask
        .strip_prefix("(\\x. ")
        .and_then(|m| m.strip_suffix(')'))
    {
        Some(inner) => inner.to_string(),
        None => format!("{mask} x"),
    }
}

pub(super) fn choice(flow: &Flow, paths: &[Path], names: super::Names) -> String {
    let parts = paths
        .iter()
        .map(|p| conjunction(flow, p, names))
        .collect::<Vec<_>>();
    format!("({})", parts.join(" \\/ "))
}

#[derive(Clone)]
struct State {
    facts: Vec<Fact>,
    rules: Vec<(String, Claim)>,
    cases: Vec<(String, Vec<Path>)>,
    opened: BTreeSet<Term>,
    reduced: BTreeSet<(Term, u64)>,
    aims: BTreeSet<Term>,
    own: usize,
    used: BTreeSet<(usize, Term)>,
    depth: BTreeMap<Term, usize>,
    tried: Vec<Fact>,
    paired: BTreeSet<(Term, Term, usize)>,
    equal: BTreeSet<(Term, Term)>,
    inside: bool,
    nested: bool,
    deep: bool,
    woken: BTreeSet<Term>,
    copied: BTreeSet<Term>,
    turned: BTreeSet<(Term, Term)>,
    spaced: BTreeSet<(Term, Term)>,
    placed: BTreeSet<Term>,
}

enum Focus {
    Terms(BTreeSet<Term>),
    Names(BTreeSet<usize>),
}

pub(super) struct Solver<'a> {
    flow: &'a mut Flow,
    out: String,
    count: usize,
    steps: usize,
    lead: bool,
    sight: Option<(BTreeSet<usize>, BTreeSet<Term>)>,
    limit: usize,
    purse: usize,
    most: usize,
    vain: std::collections::HashMap<Fact, usize>,
    open: bool,
    focus: Option<Focus>,
    live: Vec<Term>,
    mask: String,
    fixed: Vec<(Region, String)>,
    later: Vec<Fact>,
    spot: Option<(Term, Term, u64)>,
    direct: Vec<Fact>,
    asleep: Vec<(bool, Term)>,
    near: bool,
    level: bool,
    marks: Vec<Term>,
}

pub(super) const ARITH: &str =
    "{ assumption | arith | { apply word_top >> assumption } | { diffs; arith } | close | absurd | simp }";

pub(super) const READ_LIMIT: &str = "{ rewrite [read_limits]; { arith | { diffs; arith } } }";

#[derive(Clone, Copy, Debug)]
pub(super) enum ReadBack {
    Same,
    Below,
    Above,
    Apart,
    Separate,
}

impl ReadBack {
    fn name(self) -> &'static str {
        match self {
            Self::Same => "same",
            Self::Below => "below",
            Self::Above => "above",
            Self::Apart => "else",
            Self::Separate => "left",
        }
    }
}

fn store_kind(wrote: Size, read: Size) -> &'static str {
    if wrote == Size::Byte && read == Size::Byte {
        "put_put"
    } else if wrote == Size::Byte {
        "put_load"
    } else if read == Size::Byte {
        "store_put"
    } else {
        "store_load"
    }
}

impl Flow {
    pub(super) fn read_back(
        &self,
        block: usize,
        i: Term,
        wrote: Size,
        j: Term,
        read: Size,
    ) -> Option<ReadBack> {
        if i == j {
            return (wrote == read).then_some(ReadBack::Same);
        }
        if let Some(gap) = self.gain(i, j) {
            let (n, k) = (i128::from(wrote.bytes()), i128::from(read.bytes()));
            let length = 1i128 << 64;
            return if (n..=length - k).contains(&gap) {
                Some(ReadBack::Above)
            } else if (n - length..=-k).contains(&gap) {
                Some(ReadBack::Below)
            } else {
                None
            };
        }
        let block = &self.blocks[block];
        let Fact(a, op, b) = block.via?;
        if wrote != read || !matches!(self.blocks[block.above?].end, super::End::Branch(..)) {
            return None;
        }
        let index = |x| match self.node(x) {
            _ if read == Size::Byte => Some(x),
            Node::Mul(base, stride) if self.number(stride) == Some(read.bytes()) => Some(base),
            _ => None,
        };
        let pair = (index(i)?, index(j)?);
        let order = if (a, b) == pair {
            op
        } else if (b, a) == pair {
            op.reverse()
        } else {
            return None;
        };
        match order {
            Cmp::Eq => Some(ReadBack::Same),
            Cmp::Lt => Some(ReadBack::Above),
            Cmp::Gt => Some(ReadBack::Below),
            Cmp::Ne if read == Size::Byte => Some(ReadBack::Apart),
            _ => None,
        }
    }

    pub(super) fn read_rule(
        &mut self,
        x: Term,
        position: ReadBack,
        between: Option<String>,
        name: &str,
    ) -> Vec<String> {
        let Node::Load(memory, to, j, read) = self.node(x) else {
            unreachable!()
        };
        let Node::Store(before, at, i, value, wrote) = self.node(memory) else {
            unreachable!()
        };
        let kind = store_kind(wrote, read);
        let side = position.name();
        let [base, from, heap, i, j, value] = [
            plain(Slot::Arg(at.0)),
            plain(Slot::Arg(to.0)),
            self.show(before, &plain),
            self.show(i, &plain),
            self.show(j, &plain),
            self.show(value, &plain),
        ];
        let sizes = match kind {
            "put_put" => String::new(),
            "put_load" => format!(" \"{}\"", read.bytes()),
            "store_put" => format!(" \"{}\"", wrote.bytes()),
            _ if side == "same" => format!(" \"{}\"", read.bytes()),
            _ => format!(" \"{}\" \"{}\"", wrote.bytes(), read.bytes()),
        };
        let mut close = match between {
            Some(few) => format!(" {{ {ARITH} | {few} }}"),
            None => format!(" {ARITH}").repeat(if side == "left" { 2 } else { 1 }),
        };
        if side == "same" && kind == "store_load" {
            close.push(' ');
            close.push_str(READ_LIMIT);
        }
        let rule = if side == "left" {
            let [room, limit] = [at, to].map(|r| {
                let room = self.extent(r);
                self.show(room, &plain)
            });
            let more = match kind {
                "put_put" => 0,
                "store_load" => 2,
                _ => 1,
            };
            close.push_str(&" { arith }".repeat(more));
            let call = |side: &str| {
                format!("apply {kind}_{side} \"{base}\" \"{room}\" \"{from}\" \"{limit}\" \"{heap}\" \"{i}\" \"{j}\" \"{value}\"{sizes} {{ assumption }}{close}")
            };
            format!("{{ {} }} | {{ {} }}", call("left"), call("right"))
        } else {
            format!("apply {kind}_{side} \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{value}\"{sizes}{close}")
        };
        let spot = |base: &str, k: &str| format!("({base} + {k})");
        let write = |i: &str| match wrote {
            Size::Byte => format!("(put {heap} {i} {value})"),
            _ => format!("(store {} {heap} {i} {value})", wrote.bytes()),
        };
        let load = |heap: &str, j: &str| match read {
            Size::Byte => format!("({heap} {j})"),
            _ => format!("(load {} {heap} {j})", read.bytes()),
        };
        let left = load(&write(&spot(&base, &i)), &spot(&from, &j));
        let right = if side == "same" {
            value.clone()
        } else {
            load(&heap, &spot(&from, &j))
        };
        let mut lines = vec![format!("have {name} \"{left} = {right}\" {{ {rule} }}")];
        if i == "0" || j == "0" {
            lines.push(format!("unfold_at {name} [add_zero]"));
        }
        lines
    }
}

fn sources(tree: &Tree, out: &mut Vec<Term>) {
    match tree {
        Tree::Leaf(x) => out.push(*x),
        Tree::Test(fact, yes, no) => {
            out.extend([fact.0, fact.2]);
            sources(yes, out);
            sources(no, out);
        }
    }
}

impl<'a> Solver<'a> {
    pub fn new(flow: &'a mut Flow) -> Self {
        flow.work.set(0);
        let most = flow.most.get().map_or(WORK, |most| most.min(WORK));
        Self {
            flow,
            out: String::new(),
            count: 0,
            steps: 0,
            lead: false,
            sight: None,
            limit: STEPS,
            most,
            purse: PURSE.with(|p| p.get()),
            vain: std::collections::HashMap::new(),
            open: false,
            focus: None,
            live: Vec::new(),
            mask: String::new(),
            fixed: Vec::new(),
            later: Vec::new(),
            spot: None,
            direct: Vec::new(),
            asleep: Vec::new(),
            near: false,
            level: false,
            marks: Vec::new(),
        }
    }

    pub fn briefly(mut self, known: &Known, goal: &Claim) -> Option<String> {
        self.limit = 160;
        self.prove(known, &[], goal)
    }

    pub fn round(
        flow: &Flow,
        halt: Option<Halt>,
        (known, base, goal): (&Known, &[Fact], &Claim),
        at: usize,
    ) -> Found {
        let mut flow = flow.clone();
        flow.halt = halt;
        let mut solver = Solver::new(&mut flow);
        if at == 0 {
            let found = solver.directly(known, base, goal);
            return (found.or_else(full), false, 0);
        }
        solver.open = at == 2;
        solver.near = at == 3;
        let mut wider = None;
        if at == 2 {
            let known = wider.insert(known.clone());
            known.claims.append(&mut known.late);
        }
        let found = solver.proved(wider.as_ref().unwrap_or(known), base, goal);
        let stopped = at < 3 && found.is_none() && solver.stopped();
        (found.or_else(full), stopped, 0)
    }

    pub fn helped(flow: &Flow, halt: Halt, asked: Asked, at: usize) -> Found {
        let round = || Self::round(flow, Some(halt), asked, at);
        let ((found, stopped, _), cost) = counted(usize::MAX, round);
        (found, stopped, cost)
    }

    pub fn climbs(
        flow: &Flow,
        (known, base, goal): (&Known, &[Fact], &Claim),
        purse: usize,
    ) -> (Option<String>, usize) {
        counted(purse, || {
            if Self::opposed(flow, known, base, goal) {
                return None;
            }
            super::climb::climb(flow, known, base, goal)
        })
    }

    pub fn first(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        shared: Option<(&Board, (usize, usize))>,
    ) -> Option<String> {
        heap::begin();
        Self::fully(flow, known, base, goal, shared)
    }

    pub(super) fn fully(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        shared: Option<(&Board, (usize, usize))>,
    ) -> Option<String> {
        if let Some(near) = Self::thinned(flow, known, goal) {
            if let Some(found) = Self::fully(flow, &near, base, goal, None).filter(told) {
                return Some(found);
            }
        }
        if let Some(found) = Self::levelled(flow, known, base, goal) {
            return Some(found);
        }
        if let Some(found) = Self::led(flow, known, base, goal) {
            return Some(found);
        }
        if let Some(found) = Self::bare(flow, known, base, goal) {
            return Some(found);
        }
        if Self::opposed(flow, known, base, goal) {
            return None;
        }
        let mut stopped = false;
        let task = shared.map(|(board, job)| (board, board.post(job)));
        let found = (0..ROUNDS).find_map(|at| {
            let work = || Self::round(flow, None, (known, base, goal), at);
            let (found, spent, cost) = match &task {
                Some((_, task)) => task.round(at, work),
                None => work(),
            };
            pay(cost);
            stopped |= spent;
            found
        });
        if let Some((board, task)) = &task {
            board.close(task);
        }
        if heap::over() {
            return found.or_else(full);
        }
        found
            .or_else(|| Self::ended(flow, known, base, goal))
            .or_else(|| Self::roomy(flow, known, base, goal))
            .or_else(|| stopped.then(|| Self::halved(flow, known, base, goal))?)
            .or_else(full)
            .or_else(|| stopped.then(|| STOPPED.to_string()))
    }

    pub(super) fn lightly(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
    ) -> Option<String> {
        Self::led(flow, known, base, goal)
            .or_else(|| Solver::new(&mut flow.clone()).directly(known, base, goal))
            .or_else(|| Solver::new(&mut flow.clone()).proved(known, base, goal))
    }

    fn halved(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        Self::by_parts(flow, known, base, goal, &|flow, claim| {
            Self::fully(flow, known, base, claim, None).filter(told)
        })
    }

    pub(super) fn by_parts(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        shown: &dyn Fn(&Flow, &Claim) -> Option<String>,
    ) -> Option<String> {
        let (p, low, high) = goal.bound?;
        let mut facts = base.to_vec();
        facts.extend(known.facts());
        let within = |x: Term| {
            let inside = [Fact(low, Cmp::Le, x), Fact(x, Cmp::Le, high)];
            let ends = [Fact(x, Cmp::Le, low), Fact(high, Cmp::Le, x)];
            inside.iter().all(|&f| flow.entails(&facts, f))
                && !ends.iter().any(|&f| flow.entails(&facts, f))
        };
        let ends = known.claims.iter().filter_map(|c| c.bound);
        let ends = ends.filter(|b| b.1 == low).map(|b| b.2);
        let mut middles = Vec::new();
        for x in ends.filter(|&x| within(x)) {
            if !middles.contains(&x) {
                middles.push(x);
            }
        }
        let mut flow = flow.clone();
        flow.halved = true;
        let var = flow.term(Node::Param(p));
        let part = |low: Term, high: Term| {
            let claim = Claim {
                bound: Some((p, low, high)),
                ..goal.clone()
            };
            shown(&flow, &claim)
        };
        middles.into_iter().take(2).find_map(|x| {
            let first = part(low, x)?;
            let second = part(x, high)?;
            let [below, above] = [Fact(var, Cmp::Lt, x), Fact(x, Cmp::Le, var)];
            let [below, above] = [below, above].map(|f| flow.state(f, &plain));
            Some(format!("  by_cases \"{below}\"\n  {{\n  have before \"{below}\" {{ assumption }}\n{first}  }}\n  {{\n  have after \"{above}\" {ARITH}\n{second}  }}"))
        })
    }

    fn opposed(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> bool {
        if flow.bare
            || goal.bound.is_some()
            || !known.cases.is_empty()
            || !known.late.is_empty()
            || !known.claims.iter().all(Claim::is_plain)
            || matches!(goal.goal.1, Cmp::Eq | Cmp::Ne)
        {
            return false;
        }
        let mut flow = flow.clone();
        let mut facts = known.facts();
        facts.extend_from_slice(base);
        facts.extend_from_slice(&goal.guards);
        facts.push(goal.goal.invert());
        let limit = flow.constant(LONGEST);
        for region in std::mem::take(&mut flow.rooms) {
            facts.push(Fact(flow.extent(region), Cmp::Lt, limit));
        }
        flow.work.set(0);
        let budget = flow.most.get().unwrap_or(LIGHT).min(LIGHT);
        flow.most.set(Some(budget.min(PURSE.with(|p| p.get()))));
        let found = flow.arithmetic_example(&facts);
        pay(flow.work.get());
        found
    }

    fn roomy(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let ends = [goal.goal.0, goal.goal.2];
        let far = |x: Term| flow.number(x).is_some_and(|n| n >= LONGEST - 1);
        if !ends.into_iter().any(far) {
            return None;
        }
        let mut flow = flow.clone();
        let rooms = std::mem::take(&mut flow.rooms);
        let (max, most) = (flow.constant(u64::MAX), flow.constant(LONGEST - 1));
        let mut facts = base.to_vec();
        for region in rooms {
            let size = flow.extent(region);
            if base.contains(&Fact(size, Cmp::Le, max)) {
                facts.push(Fact(size, Cmp::Le, most));
            }
        }
        if facts.len() == base.len() {
            return None;
        }
        Self::fully(&flow, known, &facts, goal, None).filter(told)
    }

    pub(super) fn narrowly(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
    ) -> Option<String> {
        let mut flow = flow.clone();
        flow.most.set(Some(NARROW));
        let mut near = known.clone();
        near.claims
            .retain(|c| c.bound.is_none() || goal.bound.is_some());
        let mut all = Vec::new();
        flow.subterms(goal.goal.0, &mut all);
        flow.subterms(goal.goal.2, &mut all);
        let mut reach = BTreeSet::new();
        for &x in &all {
            flow.reached(x, &mut reach);
        }
        let lists = all.iter().filter_map(|&x| match flow.node(x) {
            Node::Spec(_, list) => Some(list),
            _ => None,
        });
        let parts = lists.flat_map(|list| flow.lists[list].iter());
        let sight = parts.filter_map(|x| match x {
            Actual::Scalar(x) => Some(*x),
            _ => None,
        });
        let sight = sight.collect::<BTreeSet<_>>();
        let mut far = sight.clone();
        let one = flow.constant(1);
        for &x in &sight {
            let below = match flow.node(x) {
                Node::Param(_) | Node::Arg(_) => Some(flow.term(Node::Sub(x, one))),
                _ => flow.lowered(x),
            };
            far.extend(below);
        }
        let mut named = Vec::new();
        let mut given = BTreeSet::new();
        for f in base.iter().copied().chain(near.facts()) {
            if f.1 == Cmp::Eq {
                given.extend([f.0, f.2]);
            }
            flow.subterms(f.0, &mut named);
            flow.subterms(f.2, &mut named);
        }
        let places = named.into_iter().filter_map(|x| match flow.node(x) {
            Node::Spec(k, list) if reach.contains(&k) => {
                Some((x, flow.actual_word(list, flow.specs[k].descent?)?))
            }
            _ => None,
        });
        let places = places.collect::<Vec<_>>();
        let mut heard = far.clone();
        heard.extend(places.iter().map(|p| p.1));
        let ends = places.iter().filter(|p| !given.contains(&p.0));
        let ends = ends.map(|p| p.1).collect::<BTreeSet<_>>();
        let mut ways = vec![BTreeSet::new(), sight, far];
        for way in [ends, heard] {
            if !ways.contains(&way) {
                ways.push(way);
            }
        }
        ways.into_iter().find_map(|sight| {
            let solver = Solver {
                limit: 400,
                sight: Some((reach.clone(), sight)),
                ..Solver::new(&mut flow)
            };
            solver.prove(&near, base, goal).filter(told)
        })
    }

    pub(super) fn against(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        whole: bool,
    ) -> Option<String> {
        let mut flow = flow.clone();
        let mut shut = BTreeMap::new();
        let mut open = |f: &Fact| {
            let mut all = Vec::new();
            flow.subterms(f.0, &mut all);
            flow.subterms(f.2, &mut all);
            all.iter().all(|&x| flow.opens(x, &mut shut))
        };
        let mut near = known.clone();
        near.claims
            .retain(|c| c.bound.is_none() && c.guards.iter().chain([&c.goal]).all(&mut open));
        let facts = base.iter().copied().filter(&mut open).collect::<Vec<_>>();
        let mut aim = goal.clone();
        aim.guards.retain(&mut open);
        aim.goal = Fact(flow.constant(1), Cmp::Le, flow.constant(0));
        let aims = [Some(&aim), whole.then_some(goal)];
        let found = aims.into_iter().flatten().find_map(|aim| {
            let solver = Solver {
                limit: 400,
                ..Solver::new(&mut flow)
            };
            solver.prove(&near, &facts, aim).filter(told)
        });
        found
    }

    fn bare(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let mut flow = flow.clone();
        let mut plain = |claim: &Claim| {
            let mut all = Vec::new();
            for Fact(a, _, b) in claim.guards.iter().chain([&claim.goal]) {
                flow.subterms(*a, &mut all);
                flow.subterms(*b, &mut all);
            }
            let named = |x: &Term| matches!(flow.node(*x), Node::Spec(..));
            claim.bound.is_none() && !all.iter().any(named)
        };
        if !plain(goal) {
            return None;
        }
        let mut near = known.clone();
        near.claims.retain(|c| plain(c));
        if near.claims.len() == known.claims.len() || near.claims.iter().all(Claim::is_plain) {
            return None;
        }
        let solver = Solver {
            limit: 400,
            ..Solver::new(&mut flow)
        };
        solver.prove(&near, base, goal)
    }

    fn led(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let mut flow = flow.clone();
        let first = Solver {
            lead: true,
            focus: Some(Focus::Terms(BTreeSet::new())),
            limit: 80,
            ..Solver::new(&mut flow)
        };
        first.prove(known, base, goal)
    }

    fn stopped(&self) -> bool {
        self.steps > self.limit
            || self.flow.work.get() > self.most
            || self.cost() > self.purse
            || self.flow.halted()
            || heap::over()
    }

    fn ended(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let (p, low, high) = goal.bound?;
        let last = match flow.node(high) {
            Node::Add(x, one) if flow.node(one) == Node::Num(1) => x,
            Node::Add(one, x) if flow.node(one) == Node::Num(1) => x,
            _ => return None,
        };
        let mut flow = flow.clone();
        let map = BTreeMap::from([(p, last)]);
        let one = Claim {
            bound: None,
            guards: goal
                .guards
                .iter()
                .map(|&g| flow.replace_fact(g, &map))
                .collect(),
            goal: flow.replace_fact(goal.goal, &map),
        };
        let rest = Claim {
            bound: Some((p, low, last)),
            ..goal.clone()
        };
        let var = flow.term(Node::Param(p));
        let near = Fact(low, Cmp::Le, last);
        let mut facts = base.to_vec();
        facts.push(near);
        let whole = |facts: &[Fact], goal: &Claim| {
            Self::fully(&flow, known, facts, goal, None).filter(told)
        };
        let end = whole(&facts, &one)?;
        let rest = whole(base, &rest)?;
        let show = |f: Fact| flow.state(f, &plain);
        let same = show(Fact(var, Cmp::Eq, last));
        let mut out = format!("  by_cases \"{same}\"\n  {{\n  have ending \"{same}\" {{ assumption }}\n  have near \"{}\" {ARITH}\n", show(near));
        for (k, (g, new)) in goal.guards.iter().zip(&one.guards).enumerate() {
            writeln!(out, "  have now{k} \"{}\" {{ have old \"{}\" {{ assumption }}; unfold_at old [ending]; assumption }}", show(*new), show(*g)).ok()?;
        }
        let less = show(Fact(var, Cmp::Lt, last));
        if one.goal != goal.goal {
            if goal.goal.1 == Cmp::Ne {
                let equal = show(goal.goal.invert());
                writeln!(
                    out,
                    "  have concluding \"{equal}\" {{ assumption }}; unfold_at concluding [ending]"
                )
                .ok()?;
            } else {
                out.push_str("  rewrite [ending]\n");
            }
        }
        writeln!(
            out,
            "{end}  }}\n  {{\n  have before \"{less}\" {ARITH}\n{rest}  }}"
        )
        .ok()?;
        Some(out)
    }

    pub fn quickly(flow: &Flow, known: &Known, base: &[Fact], goal: &Claim) -> bool {
        let mut facts = base.to_vec();
        facts.extend(known.facts());
        if goal.is_plain() && flow.entails(&facts, goal.goal) {
            return true;
        }
        let mut flow = flow.clone();
        flow.most.set(Some(LIGHT));
        let solver = Solver {
            limit: BRIEF,
            most: LIGHT,
            ..Solver::new(&mut flow)
        };
        solver.prove(known, base, goal).is_some()
    }

    pub fn fairly(
        flow: &Flow,
        known: &Known,
        base: &[Fact],
        goal: &Claim,
        purse: usize,
    ) -> (bool, usize) {
        heap::begin();
        PURSE.with(|p| p.set(purse));
        let found = Self::quickly(flow, known, base, goal) || {
            let flow = flow.clone();
            flow.most.set(Some(FAIR.max(purse / 2)));
            Self::fully(&flow, known, base, goal, None).is_some_and(|text| told(&text))
        };
        let left = PURSE.with(|p| p.replace(usize::MAX));
        (found, purse - left)
    }

    pub fn limited(
        flow: &Flow,
        (known, base, goal): (&Known, &[Fact], &Claim),
        purse: usize,
        shared: Option<(&Board, (usize, usize))>,
    ) -> (Option<String>, usize) {
        counted(purse, || Self::fully(flow, known, base, goal, shared))
    }

    pub fn directly(mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let own = |s: &Self, facts: &[Fact]| {
            let sides = facts.iter().flat_map(|f| [f.0, f.2]);
            let found = sides.filter_map(|x| match s.flow.node(x) {
                Node::Spec(k, _) => Some((k, x)),
                _ => None,
            });
            found.collect::<BTreeSet<_>>()
        };
        let first = own(&self, &[goal.goal]);
        let given = own(&self, &goal.guards);
        let mut wide = given.clone();
        wide.extend(&first);
        let mut facts = known.facts().to_vec();
        facts.extend(&goal.guards);
        let mut told = own(&self, &facts);
        told.retain(|x| !first.contains(x));
        let holds = told.iter().any(|&(_, x)| self.holds(x, &first));
        let mut tries = vec![(&first, 1000)];
        if wide.len() > first.len() {
            tries.insert(0, (&given, 60));
            tries.push((&wide, 1000));
        }
        if holds {
            tries.insert(0, (&told, 200));
        }
        for (terms, limit) in tries {
            let near = Solver::new(&mut *self.flow);
            let near = Solver {
                focus: Some(Focus::Terms(terms.iter().map(|x| x.1).collect())),
                limit,
                ..near
            };
            if let Some(found) = near.prove(known, base, goal) {
                return Some(found);
            }
        }
        self.focus = Some(Focus::Names(first.iter().map(|x| x.0).collect()));
        self.limit = 160;
        self.prove(known, base, goal)
    }

    fn holds(&mut self, x: Term, parts: &BTreeSet<(usize, Term)>) -> bool {
        let Node::Spec(k, list) = self.flow.node(x) else {
            return false;
        };
        if self.flow.specs[k].descent.is_some() {
            return false;
        }
        let mut tests = Vec::new();
        let step = self.flow.specs[k].step.clone();
        let mut trees = vec![&step];
        while let Some(tree) = trees.pop() {
            if let Tree::Test(fact, yes, no) = tree {
                tests.extend([fact.0, fact.2]);
                trees.extend([&**yes, &**no]);
            }
        }
        tests.into_iter().any(|x| {
            let Node::Spec(j, _) = self.flow.node(x) else {
                return false;
            };
            parts.iter().any(|p| p.0 == j) && parts.contains(&(j, self.flow.rebase(x, list, None)))
        })
    }

    pub fn prove(mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        self.proved(known, base, goal)
    }

    fn cost(&self) -> usize {
        self.steps * STEP + self.flow.work.get()
    }

    fn proved(&mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let found = self.searched(known, base, goal);
        pay(self.cost());
        found
    }

    fn searched(&mut self, known: &Known, base: &[Fact], goal: &Claim) -> Option<String> {
        let mut state = State {
            facts: base.to_vec(),
            rules: Vec::new(),
            cases: Vec::new(),
            opened: BTreeSet::new(),
            woken: BTreeSet::new(),
            copied: BTreeSet::new(),
            turned: BTreeSet::new(),
            spaced: BTreeSet::new(),
            placed: BTreeSet::new(),
            reduced: BTreeSet::new(),
            aims: BTreeSet::new(),
            own: 0,
            used: BTreeSet::new(),
            depth: BTreeMap::new(),
            tried: Vec::new(),
            paired: BTreeSet::new(),
            equal: BTreeSet::new(),
            inside: false,
            nested: false,
            deep: false,
        };
        state.facts.extend(known.facts());
        self.live.clone_from(&known.live);
        self.mask.clone_from(&known.mask);
        self.fixed.clone_from(&known.fixed);
        for claim in known.claims.iter().filter(|c| !c.is_plain()) {
            let name = self.fresh("rule");
            let text = self.flow.announce(claim, &plain);
            self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
            state.rules.push((name, claim.clone()));
        }
        for paths in &known.cases {
            let name = self.fresh("path");
            let text = choice(self.flow, paths, &plain);
            self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
            state.cases.push((name, paths.clone()));
        }
        self.everywhere(&mut state);
        if self.near {
            let own = goal.bound.map(|(p, ..)| Node::Param(p));
            let less = self.gaps(&goal.goal).into_iter();
            let less = less.map(|(a, b)| Node::Sub(a, b));
            let marks = own.into_iter().chain(less).collect::<Vec<_>>();
            self.marks = marks.into_iter().map(|x| self.flow.term(x)).collect();
        }
        state.own = state.facts.len();
        if let Some((p, lo, hi)) = goal.bound {
            let x = self.flow.term(Node::Param(p));
            state.facts.push(Fact(lo, Cmp::Le, x));
            state.facts.push(Fact(x, Cmp::Lt, hi));
        }
        state.facts.extend(&goal.guards);
        self.ground(&mut state);
        let aim = goal.goal;
        if self.chain(&mut state, aim, 4) {
            self.line(ARITH);
            return Some(std::mem::take(&mut self.out));
        }
        if let Some(proof) = digits::proof(self.flow, &state.facts, aim) {
            self.line(&proof);
            return Some(std::mem::take(&mut self.out));
        }
        if self.lead {
            let k = self.leading(&state, goal)?;
            let (name, paths) = state.cases.remove(k);
            let done = self.divide(&state, &name, &paths, aim, SPLITS);
            return done.then(|| std::mem::take(&mut self.out));
        }
        let splits = if self.flow.bare { WRITTEN } else { SPLITS };
        let done = match aim.1 {
            Cmp::Ne => self.split(&state, aim.invert(), aim, splits + 1),
            _ => self.attempt(state, aim, splits),
        };
        done.then(|| std::mem::take(&mut self.out))
    }

    fn everywhere(&mut self, s: &mut State) {
        for (name, paths) in s.cases.clone() {
            let mut arms = Vec::new();
            flat(&paths, &mut arms);
            let Some((first, rest)) = arms.split_first() else {
                continue;
            };
            for &fact in &first.facts {
                let named = [fact.0, fact.2].map(|x| matches!(self.flow.node(x), Node::Spec(..)));
                let common = rest.iter().all(|p| p.facts.contains(&fact));
                if !named.contains(&true) || !common || s.facts.contains(&fact) {
                    continue;
                }
                let own = self.fresh("common");
                let text = self.state(fact);
                let sides = format!(" {{ {ARITH} }}").repeat(arms.len());
                self.line(&format!("have {own} \"{text}\" {{ cases {name}{sides} }}"));
                s.facts.push(fact);
            }
        }
    }

    fn fresh(&mut self, stem: &str) -> String {
        self.count += 1;
        format!("{stem}{}", self.count)
    }

    fn line(&mut self, text: &str) {
        self.out.push_str("  ");
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn state(&self, f: Fact) -> String {
        self.flow.state(f, &plain)
    }

    fn atoms(&self, facts: &[Fact], goal: Fact) -> Vec<Term> {
        self.seen(facts, goal, None)
    }

    fn seen(&self, facts: &[Fact], goal: Fact, shut: Option<&BTreeSet<Term>>) -> Vec<Term> {
        type Shut<'a> = Option<&'a BTreeSet<Term>>;
        fn visit(flow: &Flow, x: Term, shut: Shut, seen: &mut BTreeSet<Term>, out: &mut Vec<Term>) {
            if !seen.insert(x) {
                return;
            }
            match flow.node(x) {
                Node::Num(_)
                | Node::Arg(_)
                | Node::Param(_)
                | Node::Answer(_)
                | Node::Memory
                | Node::After
                | Node::Link => {}
                Node::Load(memory, _, index, _) => {
                    visit(flow, memory, shut, seen, out);
                    visit(flow, index, shut, seen, out);
                    out.push(x);
                }
                Node::Store(memory, _, index, value, _) => {
                    visit(flow, memory, shut, seen, out);
                    visit(flow, index, shut, seen, out);
                    visit(flow, value, shut, seen, out);
                }
                Node::Mul(a, b) if flow.number(a).or(flow.number(b)).is_none() => {
                    visit(flow, a, shut, seen, out);
                    visit(flow, b, shut, seen, out);
                    out.push(x);
                }
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                    visit(flow, a, shut, seen, out);
                    visit(flow, b, shut, seen, out);
                }
                Node::Scan(_, _, index, _, key) => {
                    visit(flow, index, shut, seen, out);
                    if let Some(key) = key {
                        visit(flow, key.byte, shut, seen, out);
                    }
                    out.push(x);
                }
                Node::Wrap(a) | Node::Pow2(a) => {
                    visit(flow, a, shut, seen, out);
                    out.push(x);
                }
                Node::Lane(..) if shut.is_some_and(|shut| shut.contains(&x)) => out.push(x),
                Node::Decide(..) if shut.is_some() => out.push(x),
                Node::Lane(_, _, all) => {
                    all.iter().for_each(|&a| visit(flow, a, shut, seen, out));
                    out.push(x);
                }
                Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) => {
                    visit(flow, a, shut, seen, out);
                    visit(flow, b, shut, seen, out);
                    out.push(x);
                }
                Node::Decide(a, _, b) => {
                    visit(flow, a, shut, seen, out);
                    visit(flow, b, shut, seen, out);
                    out.push(x);
                }
                Node::Spec(_, list) => {
                    for actual in &flow.lists[list] {
                        match *actual {
                            Actual::Slice(memory, _, a, b) => {
                                visit(flow, memory, shut, seen, out);
                                visit(flow, a, shut, seen, out);
                                visit(flow, b, shut, seen, out);
                            }
                            Actual::Scalar(a) => visit(flow, a, shut, seen, out),
                        }
                    }
                    out.push(x);
                }
            }
        }
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for f in std::iter::once(&goal).chain(facts.iter().rev()) {
            visit(self.flow, f.0, shut, &mut seen, &mut out);
            visit(self.flow, f.2, shut, &mut seen, &mut out);
        }
        out
    }

    fn vectors(&self, goal: Fact) -> BTreeSet<Term> {
        let atoms = self.atoms(&[], goal).into_iter();
        atoms.filter(|x| self.flow.wide.contains(x)).collect()
    }

    fn far(&self, goal: Fact, atoms: &[Term]) -> BTreeSet<Term> {
        if !self.flow.laned() {
            return BTreeSet::new();
        }
        let near = self.vectors(goal);
        let other = |&x: &Term| match self.flow.node(x) {
            Node::Lane(Act::At, _, [v, ..]) => !near.is_empty() && !near.contains(&v),
            _ => false,
        };
        atoms.iter().copied().filter(other).collect()
    }

    fn framed(&self, goal: Fact) -> bool {
        let Fact(x, Cmp::Eq, y) = goal else {
            return false;
        };
        match (self.flow.node(x), self.flow.node(y)) {
            (Node::Load(a, r, i, m), Node::Load(b, s, j, n)) => a != b && (r, i, m) == (s, j, n),
            _ => false,
        }
    }

    fn aside(&mut self, s: State, goal: Fact) -> bool {
        let later = std::mem::take(&mut self.later);
        let spot = self.spot;
        let direct = std::mem::take(&mut self.direct);
        let asleep = std::mem::take(&mut self.asleep);
        let found = self.attempt(s, goal, 6);
        (self.later, self.direct, self.asleep) = (later, direct, asleep);
        self.spot = spot;
        found
    }

    fn attempt(&mut self, mut s: State, goal: Fact, splits: usize) -> bool {
        if self.level {
            return self.balance(s, goal, splits);
        }
        loop {
            self.steps += 1;
            if self.stopped() {
                return false;
            }
            let closed = self.flow.entails(&s.facts, goal) || self.flow.inconsistent(&s.facts);
            if closed && s.facts.contains(&goal) {
                self.line(ARITH);
                return true;
            }
            if s.aims.is_empty() && self.flow.laned() && self.flow.signs() {
                self.flow.keys(goal.0, &mut s.aims);
                self.flow.keys(goal.2, &mut s.aims);
            }
            if self.flow.laned() && self.stepped(&mut s, goal) {
                continue;
            }
            let shut = (self.flow.laned() && !s.deep).then_some(&s.opened);
            let atoms = self.seen(&s.facts, goal, shut);
            let cases = s.cases.len();
            if self.lifted(&mut s, &atoms) {
                continue;
            }
            if self.apart(&mut s, &atoms) {
                if s.cases.len() == cases {
                    continue;
                }
                let (name, paths) = s.cases.remove(cases);
                return self.divide(&s, &name, &paths, goal, splits);
            }
            if closed {
                self.line(ARITH);
                return true;
            }
            if atoms.iter().any(|&x| self.project_bytes(&mut s, x, &atoms)) {
                continue;
            }
            if let Some(proof) = modular::proof(self.flow, &s.facts, goal) {
                self.line(&proof);
                return true;
            }
            if splits > 0 && !s.nested {
                if let Some(guard) = self.piecewise(&s, goal) {
                    return self.split(&s, guard, goal, splits);
                }
            }
            if self.neither(&mut s) {
                continue;
            }
            if self.compared(&mut s, &atoms) || self.goes_on(&mut s, &atoms) {
                continue;
            }
            let mut pending = Vec::new();
            let mut choices = Vec::new();
            let mut progress = false;
            self.later.clear();
            self.spot = None;
            self.direct.clear();
            self.asleep.clear();
            let mut sides = Vec::new();
            if goal.1 == Cmp::Eq {
                self.flow.subterms(goal.0, &mut sides);
                self.flow.subterms(goal.2, &mut sides);
            }
            for &x in &atoms {
                progress |= self.reduce(&mut s, x, sides.contains(&x));
            }
            if progress {
                continue;
            }
            if splits > 0 {
                let known = s.facts.len();
                if let Some((name, paths)) = atoms.iter().find_map(|&x| self.byte_test(&mut s, x)) {
                    return self.divide(&s, &name, &paths, goal, splits - 1);
                }
                if s.facts.len() > known {
                    continue;
                }
                if let Some((name, paths)) = atoms.iter().find_map(|&x| self.clear_bit(&mut s, x)) {
                    return self.divide(&s, &name, &paths, goal, splits - 1);
                }
            }
            let laned = self.flow.laned();
            let test = |flow: &Flow, x: Term| laned && matches!(flow.node(x), Node::Decide(..));
            let far = self.far(goal, &atoms);
            for &x in &atoms {
                if !test(self.flow, x) {
                    progress |= self.unfold(&mut s, x, &mut pending);
                }
                progress |= self.recall(&mut s, x, &mut choices);
                progress |= !far.contains(&x) && self.bound(&mut s, x);
                progress |= self.evaluate(&mut s, x) || self.scaled(&mut s, x);
                progress |= self.expanded(&mut s, x);
            }
            progress = progress || self.cleared(&mut s, &atoms, &mut choices);
            progress = progress || self.differing(&mut s, &atoms, goal);
            progress = progress || self.parted(&mut s, &atoms);
            progress = progress || self.divided(&mut s, &atoms, &mut choices);
            progress = progress || self.chosen(&mut s, &atoms, &mut choices);
            progress = progress || self.same_quotients(&mut s, &atoms);
            progress = progress || self.instantiate(&mut s, &atoms, goal, false, &mut choices);
            progress = progress || self.congruence(&mut s, &atoms);
            progress = progress || atoms.iter().any(|&x| self.shared(&mut s, x));
            progress = progress || atoms.iter().any(|&x| self.spread(&mut s, x, &atoms));
            progress = progress || atoms.iter().any(|&x| self.narrowed(&mut s, x, &atoms));
            progress = progress || atoms.iter().any(|&x| self.one_bit(&mut s, x));
            progress = progress || self.extend(&mut s, &atoms, splits);
            if progress {
                continue;
            }
            if self.continues(&mut s, &atoms, &pending) {
                continue;
            }
            for &x in &atoms {
                if test(self.flow, x) {
                    progress |= self.unfold(&mut s, x, &mut pending);
                }
                progress |= far.contains(&x) && self.bound(&mut s, x);
            }
            if progress {
                continue;
            }
            if laned && (self.clash(&mut s) || self.matched(&mut s, &atoms)) {
                continue;
            }
            if self.climbed(&mut s, goal) {
                continue;
            }
            if !s.inside && self.bound_by_spec(&mut s, goal) {
                continue;
            }
            let near = pending.iter().chain(&choices).chain([&goal]);
            let near = near.copied().collect::<Vec<_>>();
            if self.open
                && (self.grant(&mut s, &near)
                    || self.instantiate(&mut s, &atoms, goal, true, &mut Vec::new()))
            {
                continue;
            }
            if laned && self.flow.signs() && self.balanced(&mut s, goal) {
                continue;
            }
            if laned && self.signed_parts(&mut s, &atoms) {
                continue;
            }
            let near = self.bounded(&s, &atoms, goal, laned);
            if near.iter().any(|&x| self.factored(&mut s, x)) {
                continue;
            }
            if laned && near.iter().any(|&x| self.sloped(&mut s, x)) {
                continue;
            }
            let framed = s.inside && self.framed(goal);
            let whole = pending.is_empty() && choices.is_empty();
            if self.flow.laned() && !s.deep && whole && !framed {
                s.deep = true;
                continue;
            }
            if splits == 0 {
                return false;
            }
            if let Some(k) = self.forced(&s) {
                let (name, paths) = s.cases.remove(k);
                return self.divide(&s, &name, &paths, goal, splits);
            }
            let near = matches!(self.focus, Some(Focus::Terms(_)));
            if near && pending.is_empty() && !self.flow.laned() {
                pending.extend(self.later.first());
            }
            let own = near && !pending.is_empty();
            if let Some(&aim) = self.direct.first().filter(|_| splits > 0 && !own) {
                let mut deeper = Vec::new();
                for x in self.atoms(&[], aim) {
                    progress |= self.unfold(&mut s, x, &mut deeper);
                }
                let guard = deeper.first().copied().unwrap_or(aim);
                if progress || self.cut(&mut s, guard) {
                    continue;
                }
                return self.split(&s, guard, goal, splits);
            }
            for guard in choices.clone() {
                for x in self.atoms(&[], guard) {
                    if !atoms.contains(&x) {
                        progress |= self.unfold(&mut s, x, &mut pending);
                        progress |= self.recall(&mut s, x, &mut pending);
                        progress |= self.bound(&mut s, x);
                    }
                }
            }
            if progress {
                continue;
            }
            if self.flow.signs() && pending.is_empty() && choices.is_empty() {
                let near = self.atoms(&[], goal);
                if let Some(guard) = self.flow.undecided(&s.facts, &near, &atoms) {
                    return self.split(&s, guard, goal, splits);
                }
            }
            pending.sort_by_key(|&f| self.fact_keys(f).len());
            if own {
                choices.clear();
            }
            for &guard in &pending {
                let mut deeper = Vec::new();
                for x in self.atoms(&[], guard) {
                    progress |= self.unfold(&mut s, x, &mut deeper);
                    progress |= self.recall(&mut s, x, &mut deeper);
                    progress |= self.bound(&mut s, x);
                    progress |= self.evaluate(&mut s, x) || self.scaled(&mut s, x);
                }
                if progress || self.cut(&mut s, guard) {
                    progress = true;
                    break;
                }
                if choices.is_empty() {
                    choices.push(deeper.first().copied().unwrap_or(guard));
                    if !s.inside {
                        break;
                    }
                }
            }
            if progress {
                continue;
            }
            if choices.is_empty() && s.woken.len() < 8 {
                self.asleep.sort_unstable();
                let next = self.asleep.first().copied();
                if let Some((_, x)) = next.filter(|n| !n.0 || s.cases.is_empty()) {
                    s.woken.insert(x);
                    continue;
                }
            }
            let alone = !s.inside || self.flow.laned() && !framed;
            let alone = alone && !(self.flow.laned() && self.focus.is_some());
            if choices.is_empty() && s.cases.is_empty() && alone {
                choices.extend(self.later.first());
            }
            let near = choices.first().copied().unwrap_or(goal);
            let at = self.relevant(&s, near);
            let guided = s.inside && at.is_some();
            if let Some((x, last)) = self.counted(&s, &atoms).filter(|_| self.open) {
                let zero = self.flow.constant(0);
                return self.enumerate(&s, (zero, x), (0, last), goal, splits - 1);
            }
            if let Some(&guard) = choices.first().filter(|_| !guided) {
                return self.split(&s, guard, goal, splits);
            }
            if s.inside && at.is_none() {
                return false;
            }
            if s.cases.is_empty() {
                let one = self.flow.constant(1);
                let direct = goal.1 == Cmp::Eq && [goal.0, goal.2].contains(&one);
                if !direct && self.narrow(&mut s, &[goal.0, goal.2]) {
                    continue;
                }
                if let Some(guard) = self.doubt(&s, goal).filter(|_| !direct) {
                    return self.split(&s, guard, goal, splits);
                }
                let range = self.domain(&s, &atoms);
                return match range.or_else(|| self.placed(&s, goal, &atoms)) {
                    Some((from, x, last)) => {
                        self.enumerate(&s, (from, x), (0, last), goal, splits - 1)
                    }
                    None => false,
                };
            }
            let last = s.cases.len() - 1;
            let (name, paths) = s.cases.remove(at.unwrap_or(last));
            return self.divide(&s, &name, &paths, goal, splits - 1);
        }
    }

    fn neither(&mut self, s: &mut State) -> bool {
        let one = self.flow.constant(1);
        let not = |f: &Fact| match f {
            Fact(x, Cmp::Ne, y) | Fact(y, Cmp::Ne, x) if *y == one => Some(*x),
            _ => None,
        };
        let sides = s.facts.iter().filter_map(not).collect::<Vec<_>>();
        let known = |x: &Term| self.flow.entails(&s.facts, Fact(one, Cmp::Le, *x));
        let sides = sides.into_iter().filter(known).collect::<Vec<_>>();
        self.narrow(s, &sides)
    }

    fn narrow(&mut self, s: &mut State, sides: &[Term]) -> bool {
        let one = self.flow.constant(1);
        for &x in sides {
            let Node::Spec(k, list) = self.flow.node(x) else {
                continue;
            };
            let limit = Fact(x, Cmp::Le, one);
            if !self.flow.narrows(k) || self.flow.entails(&s.facts, limit) {
                continue;
            }
            let words = self.flow.words(list, &plain);
            let order = self.flow.specs[k].order().into_iter();
            let given = order
                .map(|w| format!(" \"{}\"", words[w]))
                .collect::<String>();
            let rule = format!("apply {}_bit{given}", self.flow.specs[k].name);
            self.learn(s, limit, &rule);
            return true;
        }
        false
    }

    fn doubt(&mut self, s: &State, goal: Fact) -> Option<Fact> {
        let one = self.flow.constant(1);
        [goal.0, goal.2].into_iter().find_map(|x| {
            let Node::Spec(k, _) = self.flow.node(x) else {
                return None;
            };
            let guard = Fact(x, Cmp::Eq, one);
            let open = [guard, guard.invert()];
            let open = open.iter().all(|&f| !self.flow.entails(&s.facts, f));
            (self.flow.narrows(k) && open).then_some(guard)
        })
    }

    fn forced(&self, s: &State) -> Option<usize> {
        s.cases.iter().position(|(_, paths)| {
            let dead = |p: &Path| {
                let mut facts = p.facts.iter();
                facts.any(|f| self.flow.entails(&s.facts, f.invert()))
            };
            paths.iter().filter(|p| !dead(p)).count() <= 1
        })
    }

    fn split(&mut self, s: &State, guard: Fact, goal: Fact, splits: usize) -> bool {
        let guard = match guard.1 {
            Cmp::Ne => guard.invert(),
            _ => guard,
        };
        let guard = match (self.flow.number(guard.0), guard.1, self.flow.node(guard.2)) {
            (Some(0), Cmp::Le, Node::Sub(a, b)) => Fact(b, Cmp::Le, a),
            _ => guard,
        };
        let text = self.state(guard);
        self.line(&format!("cases \"{text}\""));
        for side in [guard, guard.invert()] {
            let mut next = s.clone();
            self.line("{");
            let name = self.fresh("side");
            let text = self.state(side);
            self.line(&format!("have {name} \"{text}\" {ARITH}"));
            next.facts.push(side);
            self.sharpen(&mut next, side);
            if !self.attempt(next, goal, splits - 1) {
                return false;
            }
            self.line("}");
        }
        true
    }

    fn sharpen(&mut self, s: &mut State, side: Fact) {
        let Fact(x, Cmp::Ne, y) = side else {
            return;
        };
        let ways = [Fact(x, Cmp::Lt, y), Fact(y, Cmp::Lt, x)];
        let ways = ways.into_iter().filter(|_| self.flow.laned());
        let found = ways.into_iter().find(|&f| self.flow.entails(&s.facts, f));
        if let Some(fact) = found.filter(|f| !s.facts.contains(f)) {
            self.learn(s, fact, ARITH);
        }
    }

    fn clash(&mut self, s: &mut State) -> bool {
        let apart = s.facts.iter().filter(|f| f.1 == Cmp::Ne);
        let mut even = apart.map(|f| Fact(f.0, Cmp::Eq, f.2));
        let found = even.find(|&f| self.flow.entails(&s.facts, f));
        if let Some(fact) = found {
            self.learn(s, fact, ARITH);
        }
        found.is_some()
    }

    fn fact_keys(&self, f: Fact) -> BTreeSet<Term> {
        let mut out = BTreeSet::new();
        self.flow.keys(f.0, &mut out);
        self.flow.keys(f.2, &mut out);
        out
    }

    fn bound_by_spec(&mut self, s: &mut State, goal: Fact) -> bool {
        let x = match goal {
            Fact(x, Cmp::Lt | Cmp::Le, _) | Fact(_, Cmp::Gt | Cmp::Ge, x) => x,
            _ => return false,
        };
        let named = |t| matches!(self.flow.node(t), Node::Spec(..));
        let related = |&f: &Fact| match f {
            Fact(a, Cmp::Lt | Cmp::Le, b) | Fact(b, Cmp::Gt | Cmp::Ge, a) => a == x && named(b),
            Fact(a, Cmp::Eq, b) => a == x && named(b) || b == x && named(a),
            _ => false,
        };
        let bounds = s.facts.iter().copied().filter(related).collect::<Vec<_>>();
        !bounds.is_empty() && self.grant(s, &bounds)
    }

    fn grant(&mut self, s: &mut State, near: &[Fact]) -> bool {
        let one = self.flow.constant(1);
        let known = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let known = known.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
        let known = known.filter(|p| p.1 == one).map(|p| p.0);
        let known = known.collect::<BTreeSet<_>>();
        if known.is_empty() {
            return false;
        }
        let mut wanted = BTreeSet::new();
        for &f in near {
            wanted.extend(self.fact_keys(f));
        }
        for &f in s.facts.iter().filter(|f| f.1 == Cmp::Eq) {
            if wanted.contains(&f.0) || wanted.contains(&f.2) {
                wanted.extend(self.fact_keys(f));
            }
        }
        wanted.remove(&one);
        for x in known {
            let Node::Spec(k, list) = self.flow.node(x) else {
                continue;
            };
            let (steps, mut pairs) = self.reached(s, k, list);
            let facts = pairs.iter().map(|p| p.1);
            let facts = facts.filter(|f| !s.facts.contains(f));
            let facts = facts.collect::<Vec<_>>();
            if facts.is_empty() || !self.touches(s, facts.clone(), &wanted, 3) {
                continue;
            }
            let rule = if let Some(steps) = steps {
                pairs.retain(|p| facts.contains(&p.1));
                let shown = self.flow.show(x, &plain);
                let name = self.flow.specs[k].opened();
                Some(format!("have whole \"{shown} = 1\" {ARITH}; unfold_at whole [{name}]; {steps}conjs >> {{ assumption | arith }}"))
            } else {
                None
            };
            self.count += 1;
            let lines = self.flow.promise(&mut self.count, k, list, &pairs, rule);
            self.line(lines.trim_end().trim_end_matches(';'));
            s.facts.extend(facts);
            return true;
        }
        false
    }

    fn reached(&mut self, s: &State, k: usize, list: usize) -> (Option<String>, Vec<(Fact, Fact)>) {
        let def = self.flow.specs[k].clone();
        let mut out = Vec::new();
        if def.result != Width::Bool || def.descent.is_some() || def.least() {
            return (None, out);
        }
        let words = self.flow.words(list, &plain);
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= super::spec::FORMAL => {
                match words[k - super::spec::FORMAL].as_str() {
                    "0" => "(0)".into(),
                    word => word.to_string(),
                }
            }
            slot => plain(slot),
        };
        let mut facts = s.facts.clone();
        let (mut steps, mut plainly) = (String::new(), true);
        let mut at = &def.step;
        let mut n = 0;
        while let Tree::Test(raw, yes, no) = at {
            let real = |x: Term, flow: &mut Flow| flow.rebase(x, list, None);
            let real = Fact(real(raw.0, self.flow), raw.1, real(raw.2, self.flow));
            let zero =
                |tree: &Tree| matches!(tree, Tree::Leaf(x) if self.flow.number(*x) == Some(0));
            let (rule, side, next) = if zero(no) {
                ("if_when", Some((*raw, real)), yes)
            } else if zero(yes) {
                ("if_unless", Some((raw.invert(), real.invert())), no)
            } else if self.flow.entails(&facts, real) {
                ("if_known", None, yes)
            } else if self.flow.entails(&facts, real.invert()) {
                ("if_other", None, no)
            } else {
                break;
            };
            let rest = self.flow.formula(next, &names);
            if let Some(pair) = side {
                let text = self.flow.side(*raw, rule == "if_when", &names);
                write!(steps, "have part{n} \"{text} /\\ {rest} = 1\" {{ apply {rule}; assumption }}; cases part{n}; ").unwrap();
                facts.push(pair.1);
                out.push(pair);
            } else {
                let other = if rule == "if_known" { no } else { yes };
                let other = self.flow.formula(other, &names);
                let choice = self.flow.formula(at, &names);
                let text = self.flow.side(*raw, rule == "if_known", &names);
                write!(steps, "have part{n} \"{rest} = 1\" {{ apply {rule} \"{}\" \"{other}\" {{ have whole \"{choice} = 1\" {{ assumption }}; assumption }} {{ have side \"{text}\" {ARITH}; assumption }} }}; ", self.flow.state(*raw, &names)).unwrap();
                plainly = false;
            }
            at = next;
            n += 1;
        }
        if let Tree::Leaf(x) = at {
            let one = self.flow.constant(1);
            let raw = match self.flow.node(*x) {
                Node::Decide(a, op, b) => {
                    let text = self.flow.state(Fact(a, op, b), &names);
                    write!(steps, "have part{n} \"{text} /\\ 1 = 1\" {{ apply if_when; assumption }}; cases part{n}; ").unwrap();
                    Some(Fact(a, op, b))
                }
                Node::Num(1) => None,
                _ => {
                    plainly = false;
                    Some(Fact(*x, Cmp::Eq, one))
                }
            };
            if let Some(raw) = raw {
                let [a, b] = [raw.0, raw.2].map(|x| self.flow.rebase(x, list, None));
                out.push((raw, Fact(a, raw.1, b)));
            }
        }
        let plainly = plainly && self.flow.promised(k, list) == out;
        ((!plainly).then_some(steps), out)
    }

    fn touches(
        &mut self,
        s: &State,
        facts: Vec<Fact>,
        wanted: &BTreeSet<Term>,
        depth: usize,
    ) -> bool {
        if facts
            .iter()
            .any(|&f| !self.fact_keys(f).is_disjoint(wanted))
        {
            return true;
        }
        depth > 0
            && facts.into_iter().filter(|f| f.1 == Cmp::Eq).any(|f| {
                let Node::Spec(k, list) = self.flow.node(f.0) else {
                    return false;
                };
                let inner = self.reached(s, k, list).1;
                let inner = inner.into_iter().map(|p| p.1).collect();
                self.touches(s, inner, wanted, depth - 1)
            })
    }

    fn leading(&self, s: &State, goal: &Claim) -> Option<usize> {
        let sets = |p: &Path, x: Term| {
            let equal = |f: &Fact| f.1 == Cmp::Eq && (f.0 == x || f.2 == x);
            p.facts.iter().any(equal)
        };
        let mut own = self.flow.claim_scope(goal).into_iter();
        own.find_map(|p| {
            let x = *self.flow.ids.get(&Node::Param(p))?;
            let whole = |c: &(String, Vec<Path>)| c.1.iter().all(|p| sets(p, x));
            s.cases.iter().rposition(whole)
        })
    }

    fn relevant(&self, s: &State, near: Fact) -> Option<usize> {
        let mut wanted = self.fact_keys(near);
        for &f in s.facts.iter().filter(|f| f.1 == Cmp::Eq) {
            if wanted.contains(&f.0) || wanted.contains(&f.2) {
                wanted.extend(self.fact_keys(f));
            }
        }
        s.cases.iter().rposition(|(_, paths)| {
            paths
                .iter()
                .any(|p| p.mentions(&|f| !self.fact_keys(f).is_disjoint(&wanted)))
        })
    }

    fn beyond(&self, x: Term) -> (Term, u64) {
        match self.flow.node(x) {
            Node::Add(a, n) => match self.flow.number(n) {
                Some(n) => (a, n),
                None => (x, 0),
            },
            _ => (x, 0),
        }
    }

    fn below(&self, s: &State, k: usize, list: usize) -> Option<(usize, Term, u64, u64)> {
        let own = &self.flow.lists[list];
        let known = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let known = known.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
        let known = known.filter(|f| self.flow.number(f.1) == Some(1));
        let near = known.filter_map(|(x, _)| {
            let Node::Spec(j, other) = self.flow.node(x) else {
                return None;
            };
            if j != k {
                return None;
            }
            let pairs = own.iter().zip(&self.flow.lists[other]).enumerate();
            let mut apart = pairs.filter(|(_, (a, b))| a != b);
            let (at, (Actual::Scalar(to), Actual::Scalar(from))) = apart.next()? else {
                return None;
            };
            let ((base, high), (start, low)) = (self.beyond(*to), self.beyond(*from));
            let same = base == start && apart.next().is_none();
            (same && low + 1 < high && high - low <= STAIRS).then_some((at, base, low, high))
        });
        near.max_by_key(|x| x.2)
    }

    fn climbed(&mut self, s: &mut State, goal: Fact) -> bool {
        if s.inside || goal.1 != Cmp::Eq || s.tried.contains(&goal) {
            return false;
        }
        let one = self.flow.constant(1);
        let whole = match goal {
            Fact(x, _, y) if y == one => x,
            Fact(y, _, x) if y == one => x,
            _ => return false,
        };
        let Node::Spec(k, list) = self.flow.node(whole) else {
            return false;
        };
        let Some((at, base, low, high)) = self.below(s, k, list) else {
            return false;
        };
        s.tried.push(goal);
        let known = s.opened.clone();
        for n in low + 1..=high {
            let n = self.flow.constant(n);
            let mut words = self.flow.lists[list].clone();
            words[at] = Actual::Scalar(self.flow.term(Node::Add(base, n)));
            let words = self.flow.list(words);
            let x = self.flow.term(Node::Spec(k, words));
            let steps = self.steps;
            let found = self.shown(s, Fact(x, Cmp::Eq, one), STAIR);
            self.steps = steps;
            if !found {
                s.opened = known;
                return false;
            }
            s.opened.insert(x);
        }
        s.opened = known;
        true
    }

    fn shown(&mut self, s: &mut State, side: Fact, budget: usize) -> bool {
        let mark = self.out.len();
        let (limit, steps) = (self.limit, self.steps);
        self.limit = (steps + budget).min(limit);
        let name = self.fresh("cut");
        let text = self.state(side);
        self.line(&format!("have {name} \"{text}\""));
        self.line("{");
        let mut next = s.clone();
        next.inside = true;
        let found = self.aside(next, side);
        self.limit = limit;
        if found {
            self.line("}");
            s.facts.push(side);
            return true;
        }
        self.steps = steps;
        self.out.truncate(mark);
        false
    }

    fn cut(&mut self, s: &mut State, guard: Fact) -> bool {
        if s.inside || s.tried.contains(&guard) || self.relevant(s, guard).is_none() {
            return false;
        }
        s.tried.push(guard);
        self.shown(s, guard, CUT) || self.shown(s, guard.invert(), CUT)
    }

    fn divide(&mut self, s: &State, name: &str, paths: &[Path], goal: Fact, splits: usize) -> bool {
        self.line(&format!("cases {name}"));
        let mut arms = Vec::new();
        flat(paths, &mut arms);
        for path in arms {
            self.line("{");
            let mut next = s.clone();
            next.facts.extend(&path.facts);
            for claim in &path.claims {
                let name = self.fresh("rule");
                let text = self.flow.announce(claim, &plain);
                self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
                next.rules.push((name, claim.clone()));
            }
            for inner in &path.inner {
                let name = self.fresh("path");
                let text = choice(self.flow, inner, &plain);
                self.line(&format!("have {name} \"{text}\" {{ assumption }}"));
                next.cases.push((name, inner.clone()));
            }
            if !self.attempt(next, goal, splits) {
                return false;
            }
            self.line("}");
        }
        true
    }

    fn learn(&mut self, s: &mut State, fact: Fact, proof: &str) {
        let name = self.fresh("fact");
        let text = self.state(fact);
        self.line(&format!("have {name} \"{text}\" {{ {proof} }}"));
        s.facts.push(fact);
    }

    fn value(&self, s: &State, x: Term) -> Option<u64> {
        self.flow.number(x).or_else(|| {
            s.facts.iter().find_map(|&Fact(a, op, b)| match op {
                Cmp::Eq if a == x => self.flow.number(b),
                Cmp::Eq if b == x => self.flow.number(a),
                _ => None,
            })
        })
    }

    fn scaled(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Mul(a, b) = self.flow.node(x) else {
            return false;
        };
        let known = [(a, b), (b, a)].into_iter().find_map(|(side, other)| {
            let n = self.value(s, side)?;
            self.flow.number(side).is_none().then_some((side, n, other))
        });
        let Some((side, n, other)) = known else {
            return false;
        };
        let n = self.flow.constant(n);
        let fact = Fact(x, Cmp::Eq, self.flow.term(Node::Mul(other, n)));
        if s.facts.contains(&fact) {
            return false;
        }
        let name = self.fresh("even");
        let text = self.state(Fact(side, Cmp::Eq, n));
        self.learn(
            s,
            fact,
            &format!("have {name} \"{text}\" {{ assumption | arith }}; rewrite [{name}]; arith"),
        );
        true
    }

    fn expanded(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Mul(a, b) = self.flow.node(x) else {
            return false;
        };
        let bit = self.flow.laned() && matches!(self.flow.node(a), Node::Decide(..));
        if bit || self.flow.number(a).or(self.flow.number(b)).is_some() || s.turned.len() > 60 {
            return false;
        }
        let mut factors = BTreeSet::new();
        self.flow.factors(x, &mut factors);
        let mut names = Vec::new();
        for y in factors {
            let sides = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
            let mut sides = sides.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
            let found = sides.find(|&(from, to)| {
                if from != y {
                    return false;
                }
                let mut inner = BTreeSet::new();
                self.flow.factors(to, &mut inner);
                let composed = !matches!(self.flow.node(to), Node::Sub(..)) && !inner.contains(&to);
                let raised = self.flow.signs() && matches!(self.flow.node(to), Node::Add(_, n) if self.flow.number(n) == Some(1 << 63));
                !raised && (composed || to < y) && !inner.contains(&y)
            });
            names.extend(found.filter(|_| !s.turned.contains(&(x, y))));
        }
        let mut found = false;
        let zero = self.flow.constant(0);
        let above = |x: Term| Fact(zero, Cmp::Lt, x);
        if !s.turned.contains(&(x, zero))
            && [a, b]
                .iter()
                .all(|&y| self.flow.entails(&s.facts, above(y)))
        {
            s.turned.insert((x, zero));
            if !self.flow.entails(&s.facts, above(x)) {
                let sides = [a, b].map(|y| self.state(above(y)));
                let [l, r] = [a, b].map(|y| self.flow.show(y, &plain));
                let rule = format!(
                    "have left \"{}\" {ARITH}; have right \"{}\" {ARITH}; note step arith_le_mul \"{l}\" \"1\" \"{r}\"; have more \"{l} * 1 <= {l} * {r}\" {{ apply step; arith }}; arith",
                    sides[0], sides[1]
                );
                self.learn(s, above(x), &rule);
                found = true;
            }
        }
        if s.turned.insert((x, x)) {
            found |= self.turn(s, x, &[]);
        }
        for name in names {
            s.turned.insert((x, name.0));
            found |= self.turn(s, x, &[name]);
        }
        found
    }

    fn turn(&mut self, s: &mut State, x: Term, names: &[(Term, Term)]) -> bool {
        let Some(value) = self.flow.polynomial(x, names) else {
            return false;
        };
        let fact = Fact(x, Cmp::Eq, value);
        if value == x || s.facts.contains(&fact) {
            return false;
        }
        let mut proof = String::new();
        let mut rules = Vec::new();
        for (i, &(from, to)) in names.iter().enumerate() {
            let text = self.state(Fact(from, Cmp::Eq, to));
            write!(proof, "have name{i} \"{text}\" {{ assumption | arith }}; ").unwrap();
            rules.push(format!("name{i}"));
        }
        write!(proof, "ring [{}]", rules.join(", ")).unwrap();
        self.learn(s, fact, &proof);
        true
    }

    fn bounded(&mut self, s: &State, atoms: &[Term], goal: Fact, laned: bool) -> Vec<Term> {
        let mut turned = Vec::new();
        for &x in atoms.iter().filter(|_| laned) {
            let (inner, limit) = match self.flow.node(x) {
                Node::Mod(a, n) => (a, self.flow.number(n).map(u128::from)),
                Node::Wrap(a) => (a, Some(1 << 64)),
                _ => continue,
            };
            let mut all = Vec::new();
            self.flow.subterms(inner, &mut all);
            turned.extend(all.into_iter().zip(std::iter::repeat(limit)));
        }
        let mut asked = Vec::new();
        for x in [goal.0, goal.2] {
            self.flow.subterms(x, &mut asked);
        }
        let mut out = atoms.to_vec();
        out.retain(|&x| {
            let Node::Mul(a, b) = self.flow.node(x) else {
                return false;
            };
            let Some((m, n)) = self.highest(s, a).zip(self.highest(s, b)) else {
                return true;
            };
            let most = u128::from(m) * u128::from(n);
            let around = turned.iter().filter(|t| t.0 == x);
            let around = around.map(|t| t.1.is_none_or(|k| k > most));
            let around = around.collect::<Vec<_>>();
            let small = most <= u128::from(u64::MAX) && around.iter().all(|k| *k);
            !laned || small && (!around.is_empty() || asked.contains(&x))
        });
        out
    }

    fn factored(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Mul(a, b) = self.flow.node(x) else {
            return false;
        };
        let Some((m, n)) = self.highest(s, a).zip(self.highest(s, b)) else {
            return false;
        };
        let Some(product) = m.checked_mul(n) else {
            return false;
        };
        let [first, second, most] = [m, n, product].map(|n| self.flow.constant(n));
        let fact = Fact(x, Cmp::Le, most);
        if self.flow.entails(&s.facts, fact) {
            return false;
        }
        let texts = [Fact(a, Cmp::Le, first), Fact(b, Cmp::Le, second)].map(|f| self.state(f));
        let [l, r] = [a, b].map(|x| self.flow.show(x, &plain));
        let step = match (self.flow.laned(), self.flow.signs()) {
            (true, _) => format!("note most factors_most \"{l}\" \"{r}\" \"{m}\" \"{n}\""),
            (_, true) => format!("note most mul_most \"{l}\" \"{r}\" \"{m}\" \"{n}\""),
            _ => {
                format!("have most \"{l} * {r} <= {l} * {n}\" {{ apply arith_le_mul; assumption }}")
            }
        };
        let proof = format!(
            "have first \"{}\" {ARITH}; have second \"{}\" {ARITH}; {step}; arith",
            texts[0], texts[1]
        );
        self.learn(s, fact, &proof);
        true
    }

    fn sloped(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Mul(a, b) = self.flow.node(x) else {
            return false;
        };
        if self.flow.number(a).or(self.flow.number(b)).is_some() {
            return false;
        }
        for (a, b) in [(a, b), (b, a)] {
            let Some(m) = self.highest(s, a) else {
                continue;
            };
            let most = self.flow.constant(m);
            let most = self.flow.term(Node::Mul(b, most));
            let fact = Fact(x, Cmp::Le, most);
            if self.flow.entails(&s.facts, fact) {
                continue;
            }
            let limit = self.flow.constant(m);
            let first = self.state(Fact(a, Cmp::Le, limit));
            let [l, r] = [a, b].map(|x| self.flow.show(x, &plain));
            let proof = format!(
                "have first \"{first}\" {ARITH}; have same \"{r} <= {r}\" {ARITH}; note most factors_most \"{l}\" \"{r}\" \"{m}\" \"{r}\"; note turn arith_mult_comm \"{l}\" \"{r}\"; arith"
            );
            self.learn(s, fact, &proof);
            return true;
        }
        false
    }

    fn highest(&mut self, s: &State, x: Term) -> Option<u64> {
        if let Some(n) = self.flow.number(x) {
            return Some(n);
        }
        let numbers = s.facts.iter().flat_map(|f| [f.0, f.2]);
        let numbers = numbers.filter_map(|x| self.flow.number(x));
        let near = |n: u64| [n.wrapping_sub(1), n, n.wrapping_add(1)];
        let all = numbers
            .flat_map(|n| [n, n.abs_diff(1 << 63)])
            .flat_map(near);
        let all = all.collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>();
        let holds = |flow: &mut Flow, n: u64| {
            let limit = flow.constant(n);
            flow.entails(&s.facts, Fact(x, Cmp::Le, limit))
        };
        let (mut low, mut high) = (0, all.len());
        while low < high {
            let at = low.midpoint(high);
            match holds(self.flow, all[at]) {
                true => high = at,
                false => low = at + 1,
            }
        }
        all.get(low).copied()
    }

    fn worth(&self, s: &State, x: Term, seen: &mut BTreeSet<Term>) -> Option<u64> {
        for x in self.forms(s, x) {
            if let Some(n) = self.flow.number(x) {
                return Some(n);
            }
            if !seen.insert(x) {
                continue;
            }
            if let Node::Pow2(a) = self.flow.node(x) {
                let found = self.worth(s, a, seen).filter(|n| *n < 64);
                if found.is_some() {
                    return found.map(|n| 1 << n);
                }
                continue;
            }
            let (Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) | Node::Div(a, b)) =
                self.flow.node(x)
            else {
                continue;
            };
            let Some(a) = self.worth(s, a, seen) else {
                continue;
            };
            let Some(b) = self.worth(s, b, seen) else {
                continue;
            };
            let found = match self.flow.node(x) {
                Node::Add(..) => a.checked_add(b),
                Node::Sub(..) => a.checked_sub(b),
                Node::Div(..) => a.checked_div(b),
                _ => a.checked_mul(b),
            };
            if found.is_some() {
                return found;
            }
        }
        None
    }

    fn reduced(&mut self, s: &mut State, x: Term) -> bool {
        let (Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(Logic::And, a, b)) = self.flow.node(x)
        else {
            return false;
        };
        if self.flow.number(b).is_some() {
            return false;
        }
        let Some(n) = self.worth(s, b, &mut BTreeSet::new()) else {
            return false;
        };
        let k = self.flow.constant(n);
        let (node, proof) = match self.flow.node(x) {
            Node::Div(..) => (Node::Div(a, k), String::new()),
            Node::Mod(..) => (Node::Mod(a, k), String::new()),
            _ => {
                let Some(size) = n.checked_add(1).filter(|n| n.is_power_of_two()) else {
                    return false;
                };
                let whole = self.flow.constant(size);
                let shown = self.flow.show(a, &plain);
                let proof = format!("; apply mask_low \"{shown}\" \"{}\" \"{size}\" \"{n}\" {{ simp [pow2_num] }} {{ arith }} {{ arith }}", size.trailing_zeros());
                (Node::Mod(a, whole), proof)
            }
        };
        let result = self.flow.term(node);
        let fact = Fact(x, Cmp::Eq, result);
        if result == x || s.facts.contains(&fact) {
            return false;
        }
        let name = self.fresh("even");
        let text = self.state(Fact(b, Cmp::Eq, k));
        self.learn(
            s,
            fact,
            &format!("have {name} \"{text}\" {ARITH}; rewrite [{name}]{proof}"),
        );
        true
    }

    fn loaded_bytes(&self, m: Term, r: Region, i: Term, width: usize) -> Option<String> {
        let span = self.span(m, r)?;
        let heap = self.flow.heap(m, r, &plain);
        let start = self.flow.place(r, i, &plain);
        let at = self.flow.show(i, &plain);
        let room = self.flow.room(r);
        let rp = crate::arm::word(r.0);
        Some(format!("{span}have typed \"!j. j < {width} ==> {heap} ({start} + j) < 256\" {{ intro; have part \"{heap} ({rp} + ({at} + j)) < 256\" {{ apply typed_at \"{rp}\" \"{room}\" >> {ARITH} }}; have turn \"{rp} + ({at} + j) = {start} + j\" {{ arith }}; unfold_at part [turn]; assumption }}; "))
    }

    fn gathered(&mut self, s: &mut State, x: Term) -> bool {
        let mut load = None;
        let Some((tree, load)) = self.flow.tree(x, &mut load).zip(load) else {
            return false;
        };
        let Node::Load(m, r, i, _) = self.flow.node(load) else {
            return false;
        };
        if r.0 >= super::spec::FORMAL {
            return false;
        }
        let mut wanted = 0;
        let mut lanes = Vec::new();
        for j in 0..8 {
            let Some(lane) = self.lane(&tree, (m, r, i), j) else {
                return false;
            };
            let Some(n) = self.value(s, lane).filter(|n| *n < 256) else {
                return false;
            };
            wanted |= n << (8 * j);
            lanes.push((lane, n));
        }
        let fact = Fact(x, Cmp::Eq, self.flow.constant(wanted));
        if s.facts.contains(&fact) {
            return false;
        }
        let Some(proof) = self.assemble(&tree, (m, r, i), &lanes, wanted) else {
            return false;
        };
        self.learn(s, fact, &proof);
        true
    }

    fn assemble(
        &mut self,
        tree: &Shape,
        (m, r, i): (Term, Region, Term),
        lanes: &[(Term, u64)],
        wanted: u64,
    ) -> Option<String> {
        let mut proof = self.loaded_bytes(m, r, i, tree.width())?;
        let heap = self.flow.heap(m, r, &plain);
        let start = self.flow.place(r, i, &plain);
        for (j, &(lane, n)) in lanes.iter().enumerate() {
            let mut turns = String::new();
            let mut names = Vec::new();
            let mut spot = |k: usize| {
                let step = self.flow.constant(k as u64);
                let spot = self.flow.term(Node::Add(i, step));
                let spot = self.flow.place(r, spot, &plain);
                let own = match k {
                    0 => start.clone(),
                    k => format!("({start} + {k})"),
                };
                if own != spot {
                    write!(turns, "have turn{k} \"{spot} = {own}\" {{ arith }}; ").unwrap();
                    names.push(format!("turn{k}"));
                }
                format!("({heap} {own})")
            };
            let Single::Read(text) = tree.single(j, &mut spot) else {
                continue;
            };
            let known = Fact(lane, Cmp::Eq, self.flow.constant(n));
            let known = self.state(known);
            let turn = match names.is_empty() {
                true => String::new(),
                false => format!("unfold_at part [{}]; ", names.join(", ")),
            };
            let mask = tree
                .low_mask(j)
                .map(|rule| format!("{rule}rewrite [narrow]; "))
                .unwrap_or_default();
            write!(proof, "have lane{j} \"{text} = {n}\" {{ {turns}have part \"{known}\" {ARITH}; {turn}{mask}{{ assumption | arith }} }}; ").unwrap();
        }
        let name = tree.comparison(wanted, super::bytes::Rule::Whole);
        write!(
            proof,
            "apply {name} \"{heap}\" \"{start}\" >> {{ assumption }}"
        )
        .unwrap();
        Some(proof)
    }

    fn lane(&mut self, tree: &Shape, at: (Term, Region, Term), j: usize) -> Option<Term> {
        let node = match tree {
            Shape::Load(n) if j < *n => {
                let step = self.flow.constant(j as u64);
                let index = self.flow.term(Node::Add(at.2, step));
                Node::Load(at.0, at.1, index, Size::Byte)
            }
            Shape::Shift(q, a) if j + q < 8 => return self.lane(a, at, j + q),
            Shape::Low(n, a) if j < *n => return self.lane(a, at, j),
            Shape::Load(_) | Shape::Shift(..) | Shape::Low(..) => Node::Num(0),
            Shape::Number(n) => Node::Num(n >> (8 * j) & 255),
            Shape::Plus(a, b) => Node::Add(self.lane(a, at, j)?, self.lane(b, at, j)?),
            Shape::Join(op, a, b) => Node::Bits(*op, self.lane(a, at, j)?, self.lane(b, at, j)?),
        };
        Some(self.flow.term(node))
    }

    fn evaluate(&mut self, s: &mut State, x: Term) -> bool {
        if self.value(s, x).is_some() {
            return false;
        }
        if self.open && (self.reduced(s, x) || self.gathered(s, x)) {
            return true;
        }
        if let Node::Spec(k, list) = self.flow.node(x) {
            return self.computed(s, x, k, list);
        }
        let wrapped = match self.flow.node(x) {
            Node::Wrap(y) if self.flow.signs() => Some(self.flow.node(y)),
            _ => None,
        };
        let args = match wrapped.unwrap_or(self.flow.node(x)) {
            Node::Add(a, b) | Node::Mul(a, b) if wrapped.is_some() => vec![a, b],
            Node::Bits(Logic::Trailing | Logic::Flip, ..) => return false,
            Node::Div(a, b) | Node::Mod(a, b) | Node::Bits(_, a, b) if wrapped.is_none() => {
                vec![a, b]
            }
            Node::Pow2(a) if wrapped.is_none() => vec![a],
            _ => return false,
        };
        let mut known = Vec::new();
        for &a in &args {
            let Some(n) = self.value(s, a) else {
                return false;
            };
            known.push(self.flow.constant(n));
        }
        let total = |flow: &mut Flow, by: fn(u64, u64) -> u64| {
            let numbers = [known[0], known[1]].map(|k| flow.number(k).unwrap_or(0));
            let total = flow.constant(by(numbers[0], numbers[1]));
            flow.node(total)
        };
        let node = match wrapped.unwrap_or(self.flow.node(x)) {
            Node::Add(..) => total(self.flow, u64::wrapping_add),
            Node::Mul(..) => total(self.flow, u64::wrapping_mul),
            Node::Div(..) => Node::Div(known[0], known[1]),
            Node::Mod(..) => Node::Mod(known[0], known[1]),
            Node::Bits(op, ..) => Node::Bits(op, known[0], known[1]),
            _ => Node::Pow2(known[0]),
        };
        let result = self.flow.term(node);
        if self.flow.number(result).is_none() {
            return false;
        }
        let first = known[0];
        let mut proof = String::new();
        let (mut names, mut sizes) = (Vec::new(), Vec::new());
        for (a, n) in args.into_iter().zip(known) {
            if a != n {
                let name = self.fresh("even");
                let text = self.state(Fact(a, Cmp::Eq, n));
                write!(proof, "have {name} \"{text}\" {{ assumption | arith }}; ").unwrap();
                names.push(name);
                sizes.push(self.flow.show(a, &plain).len());
            }
        }
        if self.flow.signs() {
            if sizes.is_sorted() {
                names.reverse();
            }
            for name in names.drain(..) {
                write!(proof, "rewrite [{name}]; ").unwrap();
            }
        }
        if !names.is_empty() {
            write!(proof, "rewrite [{}]; ", names.join(", ")).unwrap();
        }
        if let Node::Bits(Logic::Leading, ..) = self.flow.node(x) {
            let a = self.flow.number(first).unwrap_or(0);
            proof.push_str(&leading(a));
            self.learn(s, Fact(x, Cmp::Eq, result), &proof);
            return true;
        }
        proof.push_str(match self.flow.node(x) {
            Node::Wrap(_) => "arith",
            Node::Bits(Logic::Minus, ..) => "simp [WSUB_def, WORD_def]",
            Node::Bits(Logic::Swap, ..) => "rewrite [swap_spread]; simp []",
            Node::Bits(Logic::Extend, ..) => "simp [asx_def, WORD_def, pow2_num]",
            Node::Bits(Logic::Slide, ..) => {
                "simp [aasr_def, aneg_def, alim_def, WORD_def, pow2_num]"
            }
            Node::Bits(Logic::Share, ..) => {
                "simp [asdiv_def, asgn_def, amag_def, aneg_def, alim_def, WORD_def]"
            }
            Node::Bits(Logic::And | Logic::Or | Logic::Xor, ..) => {
                "simp [BAND_def, BOR_def, BXOR_def, bitw_num, and_bit_def, or_bit_def, xor_bit_def]"
            }
            _ => "simp [pow2_num]",
        });
        self.learn(s, Fact(x, Cmp::Eq, result), &proof);
        true
    }

    fn computed(&mut self, s: &mut State, x: Term, k: usize, list: usize) -> bool {
        let given = self.flow.lists[list].iter().map(|a| match a {
            Actual::Scalar(x) => self.flow.number(*x),
            Actual::Slice(..) => None,
        });
        let Some(given) = given.collect::<Option<Vec<_>>>() else {
            return false;
        };
        let Some(codes) = self.flow.codes(k) else {
            return false;
        };
        let Some(n) = self.flow.closed(k, &given) else {
            return false;
        };
        let value = self.flow.constant(n);
        let rule = format!("compute [{}]", codes.join(", "));
        self.learn(s, Fact(x, Cmp::Eq, value), &rule);
        true
    }

    fn literal(&self, memory: Term) -> bool {
        match self.flow.node(memory) {
            Node::Store(_, _, _, value, _) => self.flow.number(value).is_some(),
            _ => false,
        }
    }

    fn domain(&mut self, s: &State, atoms: &[Term]) -> Option<(Term, Term, u64)> {
        let shifts = atoms.iter().filter_map(|&x| match self.flow.node(x) {
            Node::Pow2(a) | Node::Bits(_, a, _) => Some(a),
            _ => None,
        });
        let shift = self.smallest(s, shifts);
        let zero = self.flow.constant(0);
        shift.map(|(x, last)| (zero, x, last)).or(self.spot)
    }

    fn placed(&mut self, s: &State, goal: Fact, atoms: &[Term]) -> Option<(Term, Term, u64)> {
        let mut reads = self.atoms(&[], goal);
        let mut next = 0;
        while let Some(&x) = reads.get(next) {
            next += 1;
            let Node::Load(memory, region, j, size) = self.flow.node(x) else {
                continue;
            };
            for &Fact(a, op, b) in &s.facts {
                if op == Cmp::Eq && a == x && !reads.contains(&b) {
                    reads.push(b);
                }
            }
            let same = atoms.iter().filter_map(|&y| match self.flow.node(y) {
                Node::Load(m, r, i, w) if y != x && (m, r, w) == (memory, region, size) => Some(i),
                _ => None,
            });
            let places = same.collect::<Vec<_>>();
            for &from in &places {
                if !self.flow.entails(&s.facts, Fact(from, Cmp::Le, j)) {
                    continue;
                }
                let mut last = None;
                for n in 1..=DOMAIN.min(places.len() as u64) {
                    let n = self.flow.constant(n);
                    let next = self.flow.term(Node::Add(from, n));
                    if self.flow.entails(&s.facts, Fact(j, Cmp::Lt, next)) {
                        last = self.flow.number(n).map(|n| n - 1);
                        break;
                    }
                    let known = |&i: &Term| self.flow.entails(&s.facts, Fact(i, Cmp::Eq, next));
                    if !places.iter().any(known) {
                        break;
                    }
                }
                if let Some(last) = last.filter(|&n| n > 0) {
                    return Some((from, j, last));
                }
            }
        }
        None
    }

    fn counted(&self, s: &State, atoms: &[Term]) -> Option<(Term, u64)> {
        let counts = atoms.iter().filter_map(|&x| match self.flow.node(x) {
            Node::Spec(k, list) => self.flow.actual_word(list, self.flow.specs[k].descent?),
            _ => None,
        });
        self.smallest(s, counts)
    }

    fn smallest(&self, s: &State, among: impl Iterator<Item = Term>) -> Option<(Term, u64)> {
        let mut found = None;
        for inner in among {
            if self.value(s, inner).is_some() {
                continue;
            }
            let limit = s.facts.iter().filter_map(|&Fact(a, op, b)| match op {
                Cmp::Le if a == inner => self.flow.number(b),
                Cmp::Lt if a == inner => self.flow.number(b)?.checked_sub(1),
                Cmp::Ge if b == inner => self.flow.number(a),
                Cmp::Gt if b == inner => self.flow.number(a)?.checked_sub(1),
                _ => None,
            });
            let Some(limit) = limit.min().filter(|&n| n < DOMAIN) else {
                continue;
            };
            if found.is_none_or(|(_, best)| limit < best) {
                found = Some((inner, limit));
            }
        }
        found
    }

    fn enumerate(
        &mut self,
        s: &State,
        (from, x): (Term, Term),
        (low, high): (u64, u64),
        goal: Fact,
        splits: usize,
    ) -> bool {
        if low == high {
            let n = self.flow.constant(low);
            let place = self.flow.term(Node::Add(from, n));
            let mut next = s.clone();
            self.learn(&mut next, Fact(x, Cmp::Eq, place), "arith");
            return self.attempt(next, goal, splits);
        }
        let middle = low + (high - low) / 2;
        let n = self.flow.constant(middle);
        let place = self.flow.term(Node::Add(from, n));
        let below = Fact(x, Cmp::Le, place);
        let text = self.state(below);
        self.line(&format!("cases \"{text}\""));
        for (fact, range) in [(below, (low, middle)), (below.invert(), (middle + 1, high))] {
            self.line("{");
            let mut next = s.clone();
            self.learn(&mut next, fact, ARITH);
            if !self.flow.inconsistent(&next.facts) {
                if !self.enumerate(&next, (from, x), range, goal, splits) {
                    return false;
                }
            } else {
                self.line(ARITH);
            }
            self.line("}");
        }
        true
    }

    fn told(&self, s: &State, x: Term) -> bool {
        s.facts.iter().any(|f| f.0 == x && f.1 == Cmp::Le)
    }

    fn settled(&self, s: &State, x: Term) -> bool {
        self.forms(s, x).into_iter().any(|form| {
            let mut keys = BTreeSet::new();
            self.flow.keys(form, &mut keys);
            !keys
                .iter()
                .any(|&x| matches!(self.flow.node(x), Node::Spec(..)))
        })
    }

    fn forms(&self, s: &State, x: Term) -> Vec<Term> {
        let mut forms = vec![x];
        let mut at = 0;
        while let Some(&from) = forms.get(at) {
            at += 1;
            for &Fact(c, _, d) in s.facts.iter().filter(|f| f.1 == Cmp::Eq) {
                for (x, y) in [(c, d), (d, c)] {
                    if x == from && !forms.contains(&y) {
                        forms.push(y);
                    }
                }
            }
        }
        forms
    }

    fn wrapped(&mut self, s: &mut State, x: Term, a: Term) -> bool {
        if s.reduced.contains(&(x, 0)) {
            return false;
        }
        let max = self.flow.constant(u64::MAX);
        if self.flow.entails(&s.facts, Fact(a, Cmp::Le, max)) {
            return false;
        }
        for form in self.forms(s, a) {
            for (whole, rest) in self.flow.residues(form, 1 << 64, &s.facts) {
                if rest != a && rest != x && self.flow.entails(&s.facts, Fact(rest, Cmp::Le, max)) {
                    s.reduced.insert((x, 0));
                    let [a, whole, text] = [a, whole, rest].map(|x| self.flow.show(x, &plain));
                    self.learn(s, Fact(x, Cmp::Eq, rest), &format!("apply arith_mod \"{a}\" \"18446744073709551616\" \"{whole}\" \"{text}\" >> {ARITH}"));
                    return true;
                }
            }
        }
        self.cancelled(s, x, a)
    }

    fn cancelled(&mut self, s: &mut State, x: Term, a: Term) -> bool {
        if let Some(rest) = self.flow.word_residue(a, &s.facts) {
            s.reduced.insert((x, 0));
            let proof = self.flow.word_proof(x, rest);
            self.learn(s, Fact(x, Cmp::Eq, rest), &proof);
            return true;
        }
        false
    }

    fn same_quotients(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let mut found = false;
        let mut groups = BTreeMap::<_, Vec<Term>>::new();
        'terms: for &x in atoms {
            if let Some((y, proof)) = self.flow.wide_quotient(x, &s.facts) {
                let fact = Fact(x, Cmp::Eq, y);
                if !s.facts.contains(&fact) && !s.facts.contains(&Fact(y, Cmp::Eq, x)) {
                    self.learn(s, fact, &proof);
                    found = true;
                }
                continue;
            }
            let Some(profile) = self.flow.floor_profile(x, &s.facts) else {
                continue;
            };
            let candidates = groups.entry(profile).or_default();
            for &y in candidates.iter() {
                let fact = Fact(x, Cmp::Eq, y);
                if s.facts.contains(&fact) || s.facts.contains(&Fact(y, Cmp::Eq, x)) {
                    continue 'terms;
                }
                if let Some(proof) = self.flow.floor_proof(x, y, &s.facts) {
                    self.learn(s, fact, &proof);
                    found = true;
                    continue 'terms;
                }
            }
            candidates.push(x);
        }
        found
    }

    fn reduce(&mut self, s: &mut State, x: Term, asked: bool) -> bool {
        match self.flow.node(x) {
            Node::Wrap(a) => return self.wrapped(s, x, a),
            Node::Bits(Logic::Minus, a, b)
                if !s.reduced.contains(&(x, 0))
                    && !self.flow.entails(&s.facts, Fact(b, Cmp::Le, a)) =>
            {
                let whole = self.flow.term(Node::Add(x, b));
                let top = self.flow.constant(u64::MAX);
                if self.flow.entails(&s.facts, Fact(whole, Cmp::Le, top)) {
                    let [a_text, b_text] = [a, b].map(|t| self.flow.show(t, &plain));
                    let proof = format!(
                        r#"cases "{a_text} < {b_text}" {{ have high "WSUB {a_text} {b_text} + {b_text} = {a_text} + 18446744073709551615 + 1" {{ apply minus_round >> {ARITH} }}; arith }} {{ arith }}"#
                    );
                    self.learn(s, Fact(b, Cmp::Le, a), &proof);
                    return true;
                }
                return self.cancelled(s, x, x);
            }
            _ => {}
        }
        let (Node::Div(a, b) | Node::Mod(a, b)) = self.flow.node(x) else {
            return false;
        };
        let Some(n) = self.flow.number(b).filter(|n| *n > 0) else {
            return false;
        };
        if self.unnested(s, x, a, n, asked) {
            return true;
        }
        if s.reduced.contains(&(a, n)) {
            return false;
        }
        let mut parts = Vec::new();
        for form in self.forms(s, a) {
            parts.extend(self.flow.split(form, n));
            parts.extend(self.flow.pooled(form, b));
        }
        for (whole, rest) in parts {
            let quotient = self.flow.term(Node::Div(a, b));
            let left = self.flow.term(Node::Mod(a, b));
            if rest == a || whole == quotient || rest == left {
                continue;
            }
            if !self.flow.entails(&s.facts, Fact(rest, Cmp::Lt, b)) {
                continue;
            }
            s.reduced.insert((a, n));
            let [from, whole_text, rest_text] = [a, whole, rest].map(|x| self.flow.show(x, &plain));
            for (term, rule, value) in [(quotient, "div", whole), (left, "mod", rest)] {
                if term != value {
                    self.learn(s, Fact(term, Cmp::Eq, value), &format!("apply arith_{rule} \"{from}\" \"{n}\" \"{whole_text}\" \"{rest_text}\" >> {ARITH}"));
                }
            }
            return true;
        }
        false
    }

    fn lifted(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let rest = |x: Term| match self.flow.node(x) {
            Node::Mod(a, k) => Some((self.flow.node(a), k)),
            _ => None,
        };
        let plain_ones = atoms.iter().filter_map(|&x| rest(x));
        let sizes = plain_ones.filter(|(a, _)| matches!(a, Node::Sub(..)));
        let sizes = sizes.map(|(_, k)| k).collect::<BTreeSet<_>>();
        let turns = atoms.iter().filter_map(|&x| match rest(x)? {
            (Node::Bits(Logic::Minus, a, b), k) if sizes.contains(&k) => Some((x, a, b, k)),
            _ => None,
        });
        for (x, a, b, k) in turns.collect::<Vec<_>>() {
            let Some(n) = self.flow.number(k).filter(|n| n.is_power_of_two()) else {
                continue;
            };
            let high = self.flow.term(Node::Add(a, k));
            if s.reduced.contains(&(x, 0)) || !self.flow.entails(&s.facts, Fact(b, Cmp::Le, high)) {
                continue;
            }
            let value = self.flow.term(Node::Sub(high, b));
            let value = self.flow.term(Node::Mod(value, k));
            s.reduced.insert((x, 0));
            let times = (1u128 << 64) / u128::from(n);
            let [low, by, own] = [a, b, x].map(|x| self.flow.show(x, &plain));
            let proof = format!("have turn \"{own} = MOD (DIFF ({low} + {n}) {by}) {n}\" {{ apply minus_turn \"{low}\" \"{by}\" \"{n}\" \"{times}\" >> {{ {{ unfold [WORD_def]; arith }} | {ARITH} }} }}; {{ assumption | arith }}");
            self.learn(s, Fact(x, Cmp::Eq, value), &proof);
            return true;
        }
        false
    }

    fn unnested(&mut self, s: &mut State, x: Term, a: Term, n: u64, asked: bool) -> bool {
        if !matches!(self.flow.node(x), Node::Mod(..)) || s.reduced.contains(&(x, 0)) {
            return false;
        }
        if self.absorbed(s, x, n) {
            return false;
        }
        let mut sum = a;
        let mut lines = String::new();
        let mut count = 0;
        while count < LAYERS {
            let singles = self.flow.singles(sum);
            if singles.iter().any(|&(one, _)| self.waits(s, one)) {
                return false;
            }
            let next = singles.into_iter().find_map(|(one, rest)| {
                let (p, k) = self.inside(s, one, n)?;
                let sum = asked && matches!(self.flow.node(p), Node::Add(..));
                let beside = self.flow.number(rest) != Some(0);
                (beside || sum || self.flow.laned()).then_some((rest, p, k))
            });
            let Some((rest, p, k)) = next else {
                break;
            };
            let from = sum;
            sum = self.flow.term(Node::Add(rest, p));
            let [from, rest, p, to] = [from, rest, p, sum].map(|x| self.flow.show(x, &plain));
            let times = k / u128::from(n);
            write!(lines, "have layer{count} \"MOD {from} {n} = MOD {to} {n}\" {{ have inner \"MOD ({rest} + MOD {p} {k}) {n} = MOD ({rest} + {p}) {n}\" {{ apply mod_inner \"{rest}\" \"{p}\" \"{n}\" \"{times}\" \"{k}\" >> arith }}; have open \"{from} = {rest} + MOD {p} {k}\" {ARITH}; have turn \"{rest} + {p} = {to}\" {ARITH}; have last \"MOD {from} {n} = MOD ({rest} + {p}) {n}\" {{ rewrite [open, inner] | {{ unfold_at inner [open]; assumption }} | arith }}; unfold_at last [turn]; assumption }}; ").unwrap();
            count += 1;
        }
        if count == 0 {
            return false;
        }
        let limit = self.flow.constant(n);
        let result = self.flow.term(Node::Mod(sum, limit));
        s.reduced.insert((x, 0));
        self.learn(s, Fact(x, Cmp::Eq, result), &format!("{lines}arith"));
        true
    }

    fn absorbed(&self, s: &State, x: Term, n: u64) -> bool {
        let same = self.forms(s, x);
        let sides = s.facts.iter().flat_map(|f| [f.0, f.2]);
        let mut sums = sides.filter_map(|y| match self.flow.node(y) {
            Node::Mod(a, k) if y != x && self.flow.number(k) == Some(n) => Some(a),
            _ => None,
        });
        sums.any(|a| self.flow.summands(a).iter().any(|y| same.contains(y)))
    }

    fn inside(&self, s: &State, x: Term, n: u64) -> Option<(Term, u128)> {
        let same = self.forms(s, x);
        let inner = same.iter().filter_map(|&x| match self.flow.node(x) {
            Node::Wrap(p) => Some((p, 1 << 64)),
            Node::Mod(p, k) => self.flow.number(k).map(|k| (p, u128::from(k))),
            _ => None,
        });
        let mut inner = inner.filter(|i| i.1 > 0 && i.1 % u128::from(n) == 0);
        inner.find(|i| !same.contains(&i.0))
    }

    fn waits(&self, s: &State, x: Term) -> bool {
        let Node::Lane(Act::At, _, [v, ..]) = self.flow.node(x) else {
            return false;
        };
        let reckons = matches!(self.flow.node(v), Node::Lane(act, ..) if act.reckons());
        reckons && !s.opened.contains(&x)
    }

    fn exact(&self, s: &State, x: Term) -> bool {
        match self.flow.node(x) {
            Node::Add(a, b) | Node::Mul(a, b) => self.exact(s, a) && self.exact(s, b),
            Node::Sub(a, b) => {
                self.exact(s, a)
                    && self.exact(s, b)
                    && self.flow.entails(&s.facts, Fact(b, Cmp::Le, a))
            }
            _ => true,
        }
    }

    fn chunked(&mut self, s: &State, index: Term) {
        let mut all = Vec::new();
        self.flow.subterms(index, &mut all);
        for x in all {
            let Node::Sub(v, m) = self.flow.node(x) else {
                continue;
            };
            let Some((k, n)) = self.flow.multiple(m) else {
                continue;
            };
            let Ok(n) = u64::try_from(n) else {
                continue;
            };
            let n = self.flow.constant(n);
            let part = self.flow.term(Node::Div(v, n));
            let fact = Fact(part, Cmp::Eq, k);
            if part != k && !s.facts.contains(&fact) && self.flow.entails(&s.facts, fact) {
                let name = self.fresh("order");
                let text = self.state(fact);
                self.line(&format!("have {name} \"{text}\" {ARITH}"));
            }
        }
    }

    fn octets(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, index, size) = self.flow.node(x) else {
            return false;
        };
        let entry = self.flow.node(memory) == Node::Memory;
        let Ok(limit) = u64::try_from(size.limit() - 1) else {
            return false;
        };
        if region.0 >= super::spec::FORMAL || !entry && !self.live.contains(&memory) {
            return false;
        }
        let most = self.flow.constant(limit);
        let fact = Fact(x, Cmp::Le, most);
        if s.facts.contains(&fact) {
            return false;
        }
        let bounded = |y| {
            self.flow.number(y).is_some_and(|n| n <= limit)
                || s.facts.contains(&Fact(y, Cmp::Le, most))
        };
        if s.opened.contains(&x)
            && s.facts
                .iter()
                .any(|&Fact(a, op, b)| a == x && op == Cmp::Eq && bounded(b))
        {
            self.learn(s, fact, "arith");
            return true;
        }
        let width = self.flow.constant(size.bytes());
        let end = self.flow.term(Node::Add(index, width));
        let length = self.flow.extent(region);
        if !self.exact(s, index) || !self.flow.entails(&s.facts, Fact(end, Cmp::Le, length)) {
            return false;
        }
        self.chunked(s, index);
        let heap = self.flow.heap(memory, region, &plain);
        let [at, text] = [index, x].map(|x| self.flow.show(x, &plain));
        let (base, len) = (region.0, self.flow.room(region));
        let rbase = crate::arm::word(base);
        let span = if entry {
            String::new()
        } else {
            format!("have span \"ordinary ({rbase}) ({len}) {heap}\" {{ apply live_span \"{}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }}; ", self.mask)
        };
        let part = if size == Size::Byte {
            format!("have part \"{heap} ({rbase} + {at}) < 256\" {{ apply typed_at \"{rbase}\" \"{len}\" >> {ARITH} }}")
        } else {
            format!("have part \"load {} {heap} ({rbase} + {at}) < {}\" {{ apply read_bound \"{rbase}\" \"{len}\" >> {{ assumption | arith | {{ diffs; arith }} | {{ rewrite [read_limits]; simp }} }} }}", size.bytes(), size.limit())
        };
        let zero = if at == "0" {
            "; unfold_at part [add_zero]"
        } else {
            ""
        };
        self.learn(
            s,
            fact,
            &format!(
                "{span}{part}{zero}; have near \"{text} < {}\" {{ assumption }}; arith",
                size.limit()
            ),
        );
        true
    }

    fn bound(&mut self, s: &mut State, x: Term) -> bool {
        let mut progress = self.octets(s, x)
            | self.joined(s, x)
            | self.sifted(s, x)
            | self.turned(s, x)
            | self.vector(s, x);
        for (at, axiom) in self.flow.axioms(x, false).into_iter().enumerate() {
            if s.facts.contains(&axiom.fact)
                || axiom
                    .guards
                    .iter()
                    .any(|&g| !self.flow.entails(&s.facts, g))
            {
                continue;
            }
            if !axiom.guards.is_empty() && self.flow.inconsistent(&s.facts) {
                return progress;
            }
            let proof = self.flow.axioms(x, true).swap_remove(at).proof;
            let proof = self.flow.topped(x, proof);
            self.learn(s, axiom.fact, &proof);
            progress = true;
        }
        progress
    }

    fn turned(&mut self, s: &mut State, x: Term) -> bool {
        let (whole, unit) = match self.flow.node(x) {
            Node::Div(a, b) => (a, Some(b)),
            _ => (x, None),
        };
        let Node::Bits(Logic::Swap, inner, none) = self.flow.node(whole) else {
            return false;
        };
        let same = |f: &&Fact| f.0 == inner && f.1 == Cmp::Eq && f.2 != inner;
        let Some(&even) = s.facts.iter().find(same) else {
            return false;
        };
        if self.flow.number(even.2).is_some() {
            return false;
        }
        let mut other = self.flow.term(Node::Bits(Logic::Swap, even.2, none));
        if let Some(unit) = unit {
            other = self.flow.term(Node::Div(other, unit));
        }
        let fact = Fact(x, Cmp::Eq, other);
        if x == other || s.facts.contains(&fact) {
            return false;
        }
        let text = self.state(even);
        self.learn(
            s,
            fact,
            &format!("have even \"{text}\" {{ assumption }}; rewrite [even]"),
        );
        true
    }

    fn joined(&mut self, s: &mut State, x: Term) -> bool {
        let (name, a, b) = match self.flow.node(x) {
            Node::Bits(Logic::Or, a, b) => ("or", a, b),
            Node::Bits(Logic::Xor, a, b) => ("xor", a, b),
            _ => return false,
        };
        if let Some((sum, proof)) = self.flow.packed_sum(x, &s.facts) {
            self.learn(s, sum, &proof);
            return true;
        }
        if name == "or" && self.summed(s, x, a, b) {
            return true;
        }
        let fits = |flow: &mut Flow, x: Term, k: u32| {
            let limit = flow.constant((1 << k) - 1);
            flow.entails(&s.facts, Fact(x, Cmp::Le, limit))
        };
        if fits(self.flow, x, 1) {
            return false;
        }
        if !fits(self.flow, a, 63) || !fits(self.flow, b, 63) {
            return false;
        }
        let (mut low, mut high) = (0, 63);
        while low + 1 < high {
            let k = u32::midpoint(low, high);
            if fits(self.flow, a, k) && fits(self.flow, b, k) {
                high = k;
            } else {
                low = k;
            }
        }
        if fits(self.flow, x, high) {
            return false;
        }
        let limit = self.flow.constant(1 << high);
        let [a, b] = [a, b].map(|x| self.flow.show(x, &plain));
        let rule = format!("apply {name}_fits \"{high}\" \"{a}\" \"{b}\" \"{}\" {{ simp [pow2_num] }} {ARITH} {ARITH}", 1u64 << high);
        self.learn(s, Fact(x, Cmp::Lt, limit), &rule);
        true
    }

    fn summed(&mut self, s: &mut State, x: Term, a: Term, b: Term) -> bool {
        let met = [(a, b), (b, a)].into_iter().find_map(|(l, r)| {
            let both = self.flow.ids.get(&Node::Bits(Logic::And, l, r))?;
            Some((*both, l, r))
        });
        let Some((both, l, r)) = met else {
            return false;
        };
        let zero = self.flow.constant(0);
        let max = self.flow.constant(u64::MAX);
        let sum = self.flow.term(Node::Add(a, b));
        let fact = Fact(x, Cmp::Eq, sum);
        let near = [
            Fact(both, Cmp::Eq, zero),
            Fact(a, Cmp::Le, max),
            Fact(b, Cmp::Le, max),
        ];
        if s.facts.contains(&fact) || near.iter().any(|&f| !self.flow.entails(&s.facts, f)) {
            return false;
        }
        let [l, r] = [l, r].map(|x| self.flow.show(x, &plain));
        let proof = format!("have sum \"BOR {l} {r} = {l} + {r}\" {{ apply or_apart_sum >> {ARITH} }}; note same bor_comm \"{r}\" \"{l}\"; arith");
        self.learn(s, fact, &proof);
        true
    }

    fn steady(
        &mut self,
        s: &State,
        memory: Term,
        region: Region,
        index: Term,
        size: Size,
    ) -> Option<String> {
        if !self.live.contains(&memory) {
            return None;
        }
        let outside = self.fixed.iter().find(|f| f.0 == region)?.1.clone();
        let width = self.flow.constant(size.bytes());
        let end = self.flow.term(Node::Add(index, width));
        let length = self.flow.extent(region);
        if !self.flow.entails(&s.facts, Fact(end, Cmp::Le, length)) {
            return None;
        }
        let mask = &self.mask;
        Some(if size == Size::Byte {
            format!("apply live_read \"{mask}\" >> {{ assumption | {{ {outside} }} }}")
        } else {
            format!("apply live_packed_read \"{}\" \"{mask}\" {{ assumption }} {{ intro; have outside \"~({})\" {{ {outside} }}; absurd }}", size.bytes(), touched(mask))
        })
    }

    fn inherit(&self, s: &mut State, x: Term, y: Term) {
        if let Some(&depth) = s.depth.get(&x) {
            s.depth.entry(y).or_insert(depth);
        }
    }

    fn shared(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, j, Size::Byte) = self.flow.node(x) else {
            return false;
        };
        if region.0 >= super::spec::FORMAL || s.copied.contains(&x) {
            return false;
        }
        let wide = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let wide = wide.flat_map(|f| [(f.0, f.2), (f.2, f.0)]);
        let wide = wide.collect::<Vec<_>>();
        for (own, far) in wide {
            let (Node::Load(m, r, i, size), Node::Load(w, q, k, other)) =
                (self.flow.node(own), self.flow.node(far))
            else {
                continue;
            };
            let near = (m, r) == (memory, region) && size == other && size != Size::Byte;
            if !near || (q, k) == (r, i) || q.0 >= super::spec::FORMAL {
                continue;
            }
            let Some(t) = self.flow.shifted(j, i, k) else {
                continue;
            };
            let y = self.flow.term(Node::Load(w, q, t, Size::Byte));
            let fact = Fact(x, Cmp::Eq, y);
            let known = s.facts.contains(&fact) || s.facts.contains(&Fact(y, Cmp::Eq, x));
            if x == y || known {
                continue;
            }
            let n = self.flow.constant(size.bytes());
            let ends = [i, k].map(|i| self.flow.term(Node::Add(i, n)));
            let rooms = [r, q].map(|r| self.flow.extent(r));
            let inside = [
                Fact(ends[0], Cmp::Le, rooms[0]),
                Fact(ends[1], Cmp::Le, rooms[1]),
                Fact(i, Cmp::Le, j),
                Fact(j, Cmp::Lt, ends[0]),
            ];
            if !inside.iter().all(|&f| self.flow.entails(&s.facts, f)) {
                continue;
            }
            let (Some(first), Some(second)) = (self.span(m, r), self.span(w, q)) else {
                continue;
            };
            let [heap, mine] = [(m, r), (w, q)].map(|(m, r)| self.flow.heap(m, r, &plain));
            let [i, k, j, t] = [i, k, j, t].map(|x| self.flow.show(x, &plain));
            let [c, d] = [r, q].map(|r| self.flow.room(r));
            let (p, q, n) = (r.0, q.0, size.bytes());
            let rp = crate::arm::word(p);
            let rq = crate::arm::word(q);
            let proof = format!("have whole \"load {n} {heap} ({rp} + {i}) = load {n} {mine} ({rq} + {k})\" {{ assumption | {{ rewrite [add_zero]; assumption }} | arith }}; {first}have first \"ordinary ({rp}) ({c}) {heap}\" {{ assumption }}; {second}have second \"ordinary ({rq}) ({d}) {mine}\" {{ assumption }}; have part \"{heap} ({rp} + {j}) = {mine} ({rq} + {t})\" {{ apply load_bytes \"{n}\" \"{heap}\" \"{mine}\" \"{rp}\" \"{rq}\" \"{i}\" \"{k}\" \"{j}\" \"{t}\" \"{c}\" \"{d}\" >> {ARITH} }}; {{ assumption | {{ unfold_at part [add_zero]; assumption }} }}");
            self.inherit(s, x, y);
            if !s.facts.iter().any(|f| [f.0, f.2].contains(&y)) {
                s.copied.insert(y);
            }
            self.learn(s, fact, &proof);
            return true;
        }
        false
    }

    fn spread(&mut self, s: &mut State, x: Term, atoms: &[Term]) -> bool {
        let Node::Load(memory, region, i, size) = self.flow.node(x) else {
            return false;
        };
        let width = self.flow.constant(size.bytes());
        let end = self.flow.term(Node::Add(i, width));
        let sought = atoms
            .iter()
            .any(|&y| self.searches(y, (region, i, size.bytes())));
        let within = |flow: &Self, y: Term| match flow.flow.node(y) {
            Node::Load(m, r, j, Size::Byte) if (m, r) == (memory, region) => {
                let sides = [Fact(i, Cmp::Le, j), Fact(j, Cmp::Lt, end)];
                match flow.flow.gain(i, j) {
                    Some(n) => (0..i128::from(size.bytes())).contains(&n),
                    None => {
                        let mut sides = sides.iter();
                        flow.flow.laned()
                            && !sought
                            && sides.all(|&f| flow.flow.entails(&s.facts, f))
                    }
                }
            }
            _ => false,
        };
        if matches!(size, Size::Byte | Size::Quad)
            || s.reduced.contains(&(x, 0))
            || !atoms.iter().any(|&y| within(self, y))
        {
            return false;
        }
        s.reduced.insert((x, 0));
        let by = self.flow.constant(256);
        let mut sum = self.flow.constant(0);
        let (heap, at) = (
            self.flow.heap(memory, region, &plain),
            self.flow.place(region, i, &plain),
        );
        let n = size.bytes();
        let mut turns = String::new();
        let mut names = Vec::new();
        for k in (0..n).rev() {
            let step = self.flow.constant(k);
            let j = self.flow.term(Node::Add(i, step));
            let byte = self.flow.term(Node::Load(memory, region, j, Size::Byte));
            let more = self.flow.term(Node::Mul(sum, by));
            sum = self.flow.term(Node::Add(byte, more));
            if k > 0 {
                let spot = self.flow.place(region, j, &plain);
                turns += &format!("have turn{k} \"{heap} ({at} + {k}) = {heap} {spot}\" {{ have near \"{at} + {k} = {spot}\" {{ arith }}; rewrite [near] }}; ");
                names.push(format!("turn{k}"));
            }
        }
        let proof = format!(
            "{turns}note whole spread{n} \"{heap}\" \"{at}\"; unfold_at whole [{}]; arith",
            names.join(", ")
        );
        self.learn(s, Fact(x, Cmp::Eq, sum), &proof);
        true
    }

    fn clear_bit(&mut self, s: &mut State, x: Term) -> Option<(String, Vec<Path>)> {
        let Node::Bits(Logic::And, a, m) = self.flow.node(x) else {
            return None;
        };
        let mask = self.flow.number(m).filter(|&n| (!n).is_power_of_two())?;
        let bit = !mask;
        let size = bit.checked_mul(2)?;
        let max = self.flow.constant(u64::MAX);
        if s.reduced.contains(&(x, u64::MAX)) || !self.flow.entails(&s.facts, Fact(a, Cmp::Le, max))
        {
            return None;
        }
        s.reduced.insert((x, u64::MAX));
        let step = self.flow.constant(bit);
        let block = self.flow.constant(size);
        let q = self.flow.term(Node::Div(a, block));
        if let Some(last) = self.highest(s, a) {
            let start = self.flow.constant(last & !(size - 1));
            if self.flow.entails(&s.facts, Fact(start, Cmp::Le, a)) {
                let known = self.flow.constant(last / size);
                let [word, lo] = [a, start].map(|t| self.flow.show(t, &plain));
                let proof = format!("apply arith_div \"{word}\" \"{size}\" \"{}\" \"DIFF {word} {lo}\" >> {{ diffs; arith }}", last / size);
                self.learn(s, Fact(q, Cmp::Eq, known), &proof);
            }
        }
        let from = self.flow.term(Node::Mul(q, block));
        let mid = self.flow.term(Node::Add(from, step));
        let end = self.flow.term(Node::Add(from, block));
        let back = self.flow.term(Node::Add(x, step));
        let paths = [(from, mid, x), (mid, end, back)]
            .into_iter()
            .map(|(lo, hi, value)| Path {
                facts: vec![
                    Fact(lo, Cmp::Le, a),
                    Fact(a, Cmp::Lt, hi),
                    Fact(value, Cmp::Eq, a),
                ],
                ..Path::default()
            })
            .collect::<Vec<_>>();
        let name = self.fresh("path");
        let text = choice(self.flow, &paths, &plain);
        let mut cuts = Vec::new();
        self.flow.fields(a, mask, true, &mut cuts);
        let pieces = cuts.join("; ");
        let limit = u64::MAX / size + 1;
        let [word, q, start, middle] = [a, q, from, mid].map(|t| self.flow.show(t, &plain));
        self.line(&format!(
            r#"have {name} "{text}" {{
                {pieces};
                have positive "0 < {size}" {{ simp }};
                note bounds quotient_bounds "{word}" "{size}";
                have high "MOD {q} {limit} = {q}" {{ apply arith_mod "{q}" "{limit}" "0" "{q}" >> arith }};
                cases "{word} < {middle}"
                {{ left; have low "MOD {word} {bit} = DIFF {word} {start}" {{ apply arith_mod "{word}" "{bit}" "2 * {q}" >> {{ diffs; arith }} }}; conjs >> {{ diffs; arith }} }}
                {{ right; have low "MOD {word} {bit} = DIFF {word} {middle}" {{ apply arith_mod "{word}" "{bit}" "2 * {q} + 1" >> {{ diffs; arith }} }}; conjs >> {{ diffs; arith }} }}
            }}"#
        ));
        Some((name, paths))
    }

    fn one_bit(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Bits(Logic::And, a, b) = self.flow.node(x) else {
            return false;
        };
        let bit = self.flow.number(b).filter(|n| n.is_power_of_two());
        let Some(n) = bit.filter(|_| !s.reduced.contains(&(x, u64::MAX))) else {
            return false;
        };
        s.reduced.insert((x, u64::MAX));
        let two = self.flow.constant(2);
        let high = self.flow.term(Node::Div(a, b));
        let last = self.flow.term(Node::Mod(high, two));
        let value = self.flow.term(Node::Mul(last, b));
        let whole = self.flow.show(a, &plain);
        let k = n.trailing_zeros();
        let proof = format!("have power \"pow2 {k} = {n}\" {{ simp [pow2_num] }}; have bit \"BAND {whole} {n} = {n} * MOD (DIV {whole} {n}) 2\" {{ apply mask_one \"{whole}\" \"{k}\" \"{n}\" {{ assumption }} {{ arith }} }}; arith");
        self.learn(s, Fact(x, Cmp::Eq, value), &proof);
        if let Some(double) = n.checked_mul(2) {
            let double = self.flow.constant(double);
            let above = self.flow.term(Node::Div(high, two));
            let direct = self.flow.term(Node::Div(a, double));
            self.learn(s, Fact(above, Cmp::Eq, direct), ARITH);
        }
        true
    }

    fn narrowed(&mut self, s: &mut State, x: Term, atoms: &[Term]) -> bool {
        let Node::Load(memory, region, j, size) = self.flow.node(x) else {
            return false;
        };
        let field = matches!(size, Size::Half | Size::Word);
        if !field || region.0 >= super::spec::FORMAL || s.reduced.contains(&(x, u64::MAX)) {
            return false;
        }
        let around = atoms.iter().find_map(|&y| match self.flow.node(y) {
            Node::Load(m, r, i, wide) if (m, r) == (memory, region) => {
                let last = wide.bytes().checked_sub(size.bytes()).filter(|&n| n > 0)?;
                let d = u64::try_from(self.flow.gain(i, j)?).ok()?;
                (wide != Size::Quad && d <= last && d % size.bytes() == 0)
                    .then_some((y, i, wide, d))
            }
            _ => None,
        });
        let Some((y, i, wide, d)) = around else {
            return false;
        };
        let Some(span) = self.span(memory, region) else {
            return false;
        };
        s.reduced.insert((x, u64::MAX));
        let (n, k) = (wide.bytes(), size.bytes());
        let mut value = y;
        if d > 0 {
            let by = self.flow.constant(1 << (8 * d));
            value = self.flow.term(Node::Div(value, by));
        }
        if d + k < n {
            let limit = self.flow.constant(1 << (8 * k));
            value = self.flow.term(Node::Mod(value, limit));
        }
        let heap = self.flow.heap(memory, region, &plain);
        let [start, spot] = [i, j].map(|i| self.flow.place(region, i, &plain));
        let at = self.flow.show(i, &plain);
        let (rp, room) = (crate::arm::word(region.0), self.flow.room(region));
        let whole = format!("load {n} {heap} ({start})");
        let from = match d {
            0 => format!("({start})"),
            _ => format!("(({start}) + {d})"),
        };
        let held = match (d, d + k == n) {
            (0, _) => format!("MOD ({whole}) {}", 1u64 << (8 * k)),
            (_, true) => format!("DIV ({whole}) {}", 1u64 << (8 * d)),
            _ => format!(
                "MOD (DIV ({whole}) {}) {}",
                1u64 << (8 * d),
                1u64 << (8 * k)
            ),
        };
        let near = if i == j {
            String::new()
        } else {
            format!("have near \"{from} = {spot}\" {ARITH}; have same \"load {k} {heap} {from} = load {k} {heap} {spot}\" {{ simp [near] }}; ")
        };
        let proof = format!("{span}have typed \"!j. j < {n} ==> {heap} ({start} + j) < 256\" {{ intro; have one \"{heap} ({rp} + ({at} + j)) < 256\" {{ apply typed_at \"{rp}\" \"{room}\" >> {ARITH} }}; have turn \"{rp} + ({at} + j) = {start} + j\" {{ arith }}; unfold_at one [turn]; assumption }}; have part \"load {k} {heap} {from} = {held}\" {{ apply part{n}_{d}_{k}; assumption }}; {near}assumption | arith");
        self.learn(s, Fact(x, Cmp::Eq, value), &proof);
        true
    }

    fn sifted(&mut self, s: &mut State, x: Term) -> bool {
        let Node::Load(memory, region, index, Size::Byte) = self.flow.node(x) else {
            return false;
        };
        if region.0 >= super::spec::FORMAL {
            return false;
        }
        let zero = self.flow.constant(0);
        let known = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let known = known.filter_map(|f| match (self.flow.number(f.0), self.flow.number(f.2)) {
            (None, Some(n)) => Some((f.0, n)),
            (Some(n), None) => Some((f.2, n)),
            _ => None,
        });
        let mut progress = false;
        for (word, wanted) in known.collect::<Vec<_>>() {
            let mut load = None;
            let tree = self.flow.tree(word, &mut load);
            let Some(tree) = tree.filter(|t| wanted > 0 || !matches!(t, Shape::Load(_))) else {
                continue;
            };
            let Some(load) = load else { continue };
            let Node::Load(m, r, i, _) = self.flow.node(load) else {
                continue;
            };
            if (m, r) != (memory, region) {
                continue;
            }
            for group in tree.groups(wanted).unwrap_or_default() {
                let first = self.flow.constant(group.first as u64);
                let last = self.flow.constant(group.last as u64);
                let ends = [first, last].map(|n| self.flow.term(Node::Add(i, n)));
                let inside = [Fact(ends[0], Cmp::Le, index), Fact(index, Cmp::Le, ends[1])];
                if !inside.iter().all(|&f| self.flow.entails(&s.facts, f)) {
                    continue;
                }
                let mut gained = vec![
                    Fact(self.flow.constant(group.class.least), Cmp::Le, x),
                    Fact(x, Cmp::Le, self.flow.constant(group.class.most)),
                ];
                for &n in &group.class.never {
                    gained.push(Fact(x, Cmp::Ne, self.flow.constant(n)));
                }
                gained.retain(|f| !s.facts.contains(f));
                if gained.is_empty() {
                    continue;
                }
                let Some(typed) = self.loaded_bytes(m, r, i, tree.width()) else {
                    continue;
                };
                let k = self.flow.shifted(index, i, zero);
                let k = match k.and_then(|k| self.flow.number(k)) {
                    Some(n) => n.to_string(),
                    None => format!(
                        "(DIFF {} {})",
                        self.flow.show(index, &plain),
                        self.flow.show(i, &plain)
                    ),
                };
                let heap = self.flow.heap(m, r, &plain);
                let none = self.flow.show(word, &plain);
                let [start, spot] = [i, index].map(|x| self.flow.place(r, x, &plain));
                let held = group.class.text(&format!("{heap} ({start} + {k})"));
                let proof = format!("{typed}have none \"{none} = {wanted}\" {{ assumption | arith }}; have held \"{held}\" {{ apply {} \"{heap}\" \"{start}\" \"{k}\" >> {{ assumption | arith | {{ diffs; arith }} }} }}; have turn \"{start} + {k} = {spot}\" {{ arith | {{ diffs; arith }} }}; unfold_at held [turn]; arith", group.name);
                for fact in gained {
                    self.learn(s, fact, &proof);
                    progress = true;
                }
            }
        }
        progress
    }

    fn span(&self, memory: Term, region: Region) -> Option<String> {
        if self.flow.node(memory) == Node::Memory {
            return Some(String::new());
        }
        if !self.live.contains(&memory) {
            return None;
        }
        let (base, len) = (region.0, self.flow.room(region));
        let rbase = crate::arm::word(base);
        let heap = self.flow.show(memory, &plain);
        Some(format!("have span \"ordinary ({rbase}) ({len}) {heap}\" {{ apply live_span \"{}\" \"{rbase}\" \"{len}\" \"h\" >> assumption }}; ", self.mask))
    }

    fn twin(
        &mut self,
        s: &State,
        memory: Term,
        from: Region,
        j: Term,
        read: Size,
    ) -> Option<(Term, String)> {
        let pair = self.flow.twins.iter().find(|p| p.1 == from.0).copied();
        let (h, g) = pair.filter(|_| self.flow.node(memory) == Node::Memory)?;
        let [a, b] = [h, g].map(|slot| self.flow.term(Node::Arg(slot)));
        let same = Fact(b, Cmp::Eq, a);
        s.facts.contains(&same).then_some(())?;
        let y = self.flow.term(Node::Load(memory, Region(h), j, read));
        Some((y, self.state(same)))
    }

    fn recall(&mut self, s: &mut State, x: Term, pending: &mut Vec<Fact>) -> bool {
        let Node::Load(memory, to, j, read) = self.flow.node(x) else {
            return false;
        };
        if s.opened.contains(&x) {
            return false;
        }
        if let Some((y, text)) = self.twin(s, memory, to, j, read) {
            s.opened.insert(x);
            self.inherit(s, x, y);
            let proof = format!("have twin \"{text}\" {{ assumption }}; rewrite [twin]");
            self.learn(s, Fact(x, Cmp::Eq, y), &proof);
            return true;
        }
        if let Some(proof) = self.steady(s, memory, to, j, read) {
            s.opened.insert(x);
            let entry = self.flow.term(Node::Memory);
            let y = self.flow.term(Node::Load(entry, to, j, read));
            self.inherit(s, x, y);
            self.learn(s, Fact(x, Cmp::Eq, y), &proof);
            return true;
        }
        let Node::Store(before, at, i, value, wrote) = self.flow.node(memory) else {
            let other = s
                .facts
                .iter()
                .find_map(|&Fact(a, op, b)| (op == Cmp::Eq && a == memory && a != b).then_some(b));
            let Some(other) = other else {
                return false;
            };
            s.opened.insert(x);
            let y = self.flow.term(Node::Load(other, to, j, read));
            self.inherit(s, x, y);
            let text = self.state(Fact(memory, Cmp::Eq, other));
            let proof = format!("have even \"{text}\" {{ assumption }}; rewrite [even]");
            self.learn(s, Fact(x, Cmp::Eq, y), &proof);
            return true;
        };
        let (n, k) = (
            self.flow.constant(wrote.bytes()),
            self.flow.constant(read.bytes()),
        );
        let (end, stop) = (
            self.flow.term(Node::Add(i, n)),
            self.flow.term(Node::Add(j, k)),
        );
        let kind = store_kind(wrote, read);
        if at == to && read.bytes() < wrote.bytes() && self.pieced(s, x) {
            return true;
        }
        if kind == "store_put" && at == to && !matches!(self.flow.node(value), Node::Load(..)) {
            if let Some(d) = self.within(s, i, j, wrote) {
                return self.byte(s, x, d);
            }
        }
        if wrote == Size::Quad && read != Size::Quad && at == to && self.covered(s, x) {
            return true;
        }
        let carried = matches!(self.flow.node(value), Node::Load(.., own) if own == wrote);
        let part = carried && at == to && read != Size::Byte && read.bytes() < wrote.bytes();
        let moved = carried && at == to && read.bytes() < wrote.bytes();
        if moved && wrote != Size::Quad && self.flow.laned() && self.carried_over(s, x) {
            return true;
        }
        let same = Fact(i, Cmp::Eq, j);
        let old = self.flow.term(Node::Load(before, to, j, read));
        let (side, facts, result) = if at != to {
            let formal = super::spec::FORMAL;
            if at.0 >= formal || to.0 >= formal {
                return false;
            }
            let (room, limit) = (self.flow.extent(at), self.flow.extent(to));
            let facts = vec![Fact(end, Cmp::Le, room), Fact(stop, Cmp::Le, limit)];
            (ReadBack::Separate, facts, old)
        } else if self.flow.entails(&s.facts, same) {
            if wrote != read {
                return false;
            }
            (ReadBack::Same, vec![same], value)
        } else if self.flow.entails(&s.facts, Fact(stop, Cmp::Le, i)) {
            (ReadBack::Below, vec![Fact(stop, Cmp::Le, i)], old)
        } else if self.flow.entails(&s.facts, Fact(end, Cmp::Le, j)) {
            (ReadBack::Above, vec![Fact(end, Cmp::Le, j)], old)
        } else if kind == "put_put" && self.flow.entails(&s.facts, same.invert()) {
            (ReadBack::Apart, vec![same.invert()], old)
        } else if part || wrote == Size::Quad && read != Size::Quad {
            let sides = [Fact(stop, Cmp::Le, i), Fact(end, Cmp::Le, j)];
            let open = |f: &&Fact| !self.flow.entails(&s.facts, f.invert());
            if let Some(&side) = sides.iter().find(open) {
                pending.push(side);
            }
            return false;
        } else if kind == "store_put" && matches!(self.flow.node(value), Node::Load(..)) {
            let whole = self.flow.term(Node::Load(memory, at, i, wrote));
            let [below, above] = [Fact(stop, Cmp::Le, i), Fact(end, Cmp::Le, j)];
            if !self.flow.entails(&s.facts, below.invert()) {
                pending.push(below);
            } else if !self.flow.entails(&s.facts, above.invert()) {
                pending.push(above);
            } else if !s.opened.contains(&whole) {
                return self.recall(s, whole, pending);
            }
            return false;
        } else if kind == "store_put" && self.literal(memory) {
            let sides = [Fact(stop, Cmp::Le, i), Fact(end, Cmp::Le, j)];
            let open = |f: &&Fact| !self.flow.entails(&s.facts, f.invert());
            match sides.iter().find(open) {
                Some(&side) => pending.push(side),
                None => self.spot = Some((i, j, wrote.bytes() - 1)),
            }
            return false;
        } else if !self.flow.entails(&s.facts, same.invert()) {
            pending.push(same);
            return false;
        } else {
            let [below, above] = [Fact(stop, Cmp::Le, i), Fact(end, Cmp::Le, j)];
            if kind != "store_put" || !self.flow.entails(&s.facts, below.invert()) {
                pending.push(below);
            } else if !self.flow.entails(&s.facts, above.invert()) {
                pending.push(above);
            } else {
                self.spot = Some((i, j, wrote.bytes() - 1));
            }
            return false;
        };
        if at != to {
            if let Some(&f) = facts.iter().find(|&&f| !self.flow.entails(&s.facts, f)) {
                pending.push(f);
                return false;
            }
        }
        s.opened.insert(x);
        self.inherit(s, x, old);
        let fact = Fact(x, Cmp::Eq, result);
        if s.facts.contains(&fact) {
            return false;
        }
        match side {
            ReadBack::Below => self.order(s, j, Cmp::Lt, i),
            ReadBack::Above => self.order(s, i, Cmp::Lt, j),
            ReadBack::Same => self.order(s, i, Cmp::Eq, j),
            _ => {}
        }
        let between = match side {
            ReadBack::Below | ReadBack::Above => self.between(s, facts[0]),
            _ => None,
        };
        let name = self.fresh("cell");
        for line in self.flow.read_rule(x, side, between, &name) {
            self.line(&line);
        }
        self.learn(s, fact, "assumption");
        true
    }

    fn between(&self, s: &State, goal: Fact) -> Option<String> {
        if self.flow.entails(&[], goal) {
            return None;
        }
        let own = self.flow.scope(goal);
        let one = |f: &&Fact| {
            let used = self.flow.scope(**f);
            let mut other = used.iter().filter(|p| !own.contains(p));
            let found = other.next().copied();
            found.filter(|_| f.1 != Cmp::Ne && other.next().is_none())
        };
        let near = s.facts.iter().filter_map(|f| Some((one(&f)?, *f)));
        let near = near.collect::<Vec<_>>();
        let found = near.iter().enumerate().find_map(|(i, &(p, a))| {
            let rest = near[i + 1..].iter().filter(|x| x.0 == p);
            let mut pairs = rest.map(|&(_, b)| [a, b]);
            pairs.find(|pair| self.flow.entails(pair, goal))
        })?;
        let [a, b] = found.map(|f| self.state(f));
        let goal = self.state(goal);
        Some(format!("{{ have few \"{a} ==> {b} ==> {goal}\" {{ only []; intro; {ARITH} }}; apply few >> assumption }}"))
    }

    fn within(&mut self, s: &State, i: Term, j: Term, wrote: Size) -> Option<u64> {
        (0..wrote.bytes()).find(|&d| {
            let step = self.flow.constant(d);
            let at = self.flow.term(Node::Add(i, step));
            self.flow.entails(&s.facts, Fact(at, Cmp::Eq, j))
        })
    }

    fn byte(&mut self, s: &mut State, x: Term, d: u64) -> bool {
        let Node::Load(memory, region, j, _) = self.flow.node(x) else {
            return false;
        };
        let Node::Store(before, _, i, value, wrote) = self.flow.node(memory) else {
            return false;
        };
        s.opened.insert(x);
        let [q, limit] = [1 << (8 * d), 256].map(|n| self.flow.constant(n));
        let high = self.flow.term(Node::Div(value, q));
        let part = self.flow.term(Node::Mod(high, limit));
        self.inherit(s, x, value);
        let base = plain(Slot::Arg(region.0));
        let [heap, i, j, value, q] = [before, i, j, value, q].map(|x| self.flow.show(x, &plain));
        let n = wrote.bytes();
        let name = self.fresh("cell");
        self.line(&format!("have {name} \"store {n} {heap} ({base} + {i}) {value} ({base} + {j}) = MOD (DIV {value} {q}) 256\" {{ apply store_part \"{base}\" \"{heap}\" \"{i}\" \"{j}\" \"{value}\" \"{n}\" \"{d}\" {ARITH} {{ arith }} {{ rewrite [octet_values] }} }}"));
        let mut rules = Vec::new();
        if d == 0 {
            let whole = self.fresh("whole");
            self.line(&format!(
                "have {whole} \"DIV {value} 1 = {value}\" {{ arith }}"
            ));
            rules.push(whole);
        }
        if i == "0" || j == "0" {
            rules.push("add_zero".into());
        }
        if !rules.is_empty() {
            self.line(&format!("unfold_at {name} [{}]", rules.join(", ")));
        }
        self.learn(s, Fact(x, Cmp::Eq, part), "assumption | arith");
        true
    }

    fn order(&mut self, s: &State, low: Term, op: Cmp, high: Term) {
        let [Some((a, n)), Some((b, m))] = [low, high].map(|x| self.flow.multiple(x)) else {
            return;
        };
        let fact = Fact(a, op, b);
        if n == m && a != b && self.flow.entails(&s.facts, fact) {
            let name = self.fresh("order");
            let text = self.state(fact);
            self.line(&format!("have {name} \"{text}\" {ARITH}"));
        }
    }

    fn quotients(&mut self, s: &State, x: Term, y: Term) {
        let part = |flow: &Flow, x: Term| match flow.node(x) {
            Node::Div(a, n) | Node::Mod(a, n) => flow.number(n).map(|_| (a, n)),
            _ => None,
        };
        let [Some((a, n)), Some((b, m))] = [x, y].map(|x| part(self.flow, x)) else {
            return;
        };
        let stated = [Fact(a, Cmp::Eq, b), Fact(b, Cmp::Eq, a)];
        if a == b || n != m || stated.iter().any(|f| s.facts.contains(f)) {
            return;
        }
        let rest = [a, b].map(|x| self.flow.term(Node::Mod(x, n)));
        if !self.flow.entails(&s.facts, Fact(rest[0], Cmp::Eq, rest[1])) {
            return;
        }
        let [left, right] = [a, b].map(|x| self.flow.term(Node::Div(x, n)));
        for (low, high) in [(left, right), (right, left)] {
            let fact = Fact(low, Cmp::Le, high);
            if low != high && self.flow.entails(&s.facts, fact) {
                let name = self.fresh("order");
                let text = self.state(fact);
                self.line(&format!("have {name} \"{text}\" {ARITH}"));
            }
        }
    }

    fn weighted(&mut self, s: &mut State, x: Term, fact: Fact) -> bool {
        let zero = self.flow.constant(0);
        let (side, rule) = if self.flow.entails(&s.facts, Fact(x, Cmp::Le, zero)) {
            (fact.invert(), "bit_off")
        } else if self.flow.entails(&s.facts, Fact(zero, Cmp::Lt, x)) {
            (fact, "bit_on")
        } else {
            return false;
        };
        let text = self.state(fact);
        let text = match rule {
            "bit_off" => format!("~({text})"),
            _ => text,
        };
        self.learn(
            s,
            side,
            &format!("have side \"{text}\" {{ apply {rule}; arith }}; {{ assumption | arith }}"),
        );
        true
    }

    fn topped(&mut self, s: &State, x: Term, k: usize) -> Option<Fact> {
        self.flow.tabled.values().find(|&&t| t == k)?;
        let top = self.flow.top(k)?;
        let top = self.flow.constant(top);
        let fact = Fact(x, Cmp::Le, top);
        (!self.flow.entails(&s.facts, fact)).then_some(fact)
    }

    fn unfold(&mut self, s: &mut State, x: Term, pending: &mut Vec<Fact>) -> bool {
        if let Node::Decide(a, op, b) = self.flow.node(x) {
            if s.opened.contains(&x) {
                return false;
            }
            let fact = Fact(a, op, b);
            let (n, rule) = if self.flow.entails(&s.facts, fact) {
                (1, "take_yes")
            } else if self.flow.entails(&s.facts, fact.invert()) {
                (0, "take_no")
            } else {
                if self.flow.laned() && self.weighted(s, x, fact) {
                    return true;
                }
                match self.flow.laned() {
                    true => self.later.push(fact),
                    false => pending.push(fact),
                }
                return false;
            };
            s.opened.insert(x);
            let value = self.flow.constant(n);
            self.learn(
                s,
                Fact(x, Cmp::Eq, value),
                &format!("apply {rule} {ARITH} {{ rewrite [reflexive] }}"),
            );
            return true;
        }
        let Node::Spec(k, list) = self.flow.node(x) else {
            return false;
        };
        if let Some((reach, sight)) = &self.sight {
            let def = &self.flow.specs[k];
            let near = |d: usize| {
                let end = self.flow.actual_word(list, d);
                let same = |x: Term, y: &Term| self.flow.entails(&s.facts, Fact(x, Cmp::Eq, *y));
                end.is_some_and(|x| sight.contains(&x) || sight.iter().any(|y| same(x, y)))
            };
            if sight.is_empty() || !def.descent.is_none_or(|d| reach.contains(&k) && near(d)) {
                return false;
            }
        }
        let plain_terms = s.opened.iter().filter(|&&x| match self.flow.node(x) {
            Node::Lane(..) => false,
            Node::Decide(..) => !self.flow.laned(),
            _ => true,
        });
        if s.opened.contains(&x) || plain_terms.count() > 60 {
            return false;
        }
        let closed = match &self.focus {
            None => false,
            Some(Focus::Terms(own)) => !own.contains(&x),
            Some(Focus::Names(own)) => !own.contains(&k),
        };
        if closed {
            return false;
        }
        let def = self.flow.specs[k].clone();
        if def.least() {
            return false;
        }
        if def.descent.is_some_and(|w| self.vast(list, w)) && self.flow.codes(k).is_some() {
            return false;
        }
        let signed = self.flow.laned() && self.flow.signs();
        let settled = !s.woken.contains(&x)
            && (self.settled(s, x) || signed && !s.aims.contains(&x) && self.told(s, x));
        if settled && def.descent.is_some() {
            self.asleep.push((def.result != Width::Bool, x));
            return false;
        }
        let mut words = self.flow.words(list, &plain);
        let (kind, tree, before) = match def.descent {
            None => ("next", def.step.clone(), None),
            Some(w) => {
                let Some(at) = self.flow.actual_word(list, w) else {
                    return false;
                };
                let zero = self.flow.constant(0);
                let form = self
                    .forms(s, at)
                    .into_iter()
                    .find(|&x| match self.flow.node(x) {
                        Node::Num(n) => n > 0,
                        Node::Add(_, c) => self.flow.number(c).is_some_and(|c| c > 0),
                        _ => false,
                    });
                match self.flow.node(form.unwrap_or(at)) {
                    Node::Num(n) if n > 0 => {
                        let less = self.flow.constant(n - 1);
                        ("next", def.step.clone(), Some((w, less)))
                    }
                    Node::Add(y, c) if self.flow.number(c).is_some_and(|c| c > 0) => {
                        let c = self.flow.number(c).unwrap();
                        let less = self.flow.constant(c - 1);
                        let less = self.flow.term(Node::Add(y, less));
                        ("next", def.step.clone(), Some((w, less)))
                    }
                    Node::Sub(..) if self.fewer(s, at).is_some() => {
                        ("next", def.step.clone(), self.fewer(s, at).map(|x| (w, x)))
                    }
                    _ if self.flow.entails(&s.facts, Fact(at, Cmp::Eq, zero)) => {
                        ("zero", def.base.clone().expect("base case"), None)
                    }
                    Node::Add(..) if self.flow.lowered(at).is_some() => (
                        "next",
                        def.step.clone(),
                        self.flow.lowered(at).map(|x| (w, x)),
                    ),
                    _ => match self.awaited(s, k, w, at) {
                        Some(less) => ("next", def.step.clone(), Some((w, less))),
                        None => return false,
                    },
                }
            }
        };
        let folded = match self.flow.adds(&def, &tree) {
            true => self.flow.folded(&tree),
            false => None,
        };
        let mut at = &tree;
        let mut index = 0;
        let mut guards = Vec::new();
        let mut whole = false;
        let leaf = loop {
            match at {
                Tree::Leaf(x) => break *x,
                Tree::Test(fact, yes, no) => {
                    let mut real = |x: Term| self.flow.rebase(x, list, before);
                    let real = Fact(real(fact.0), fact.1, real(fact.2));
                    if self.flow.entails(&s.facts, real) {
                        guards.push((*fact, true));
                        at = yes;
                    } else if self.flow.entails(&s.facts, real.invert()) {
                        guards.push((*fact, false));
                        index += yes.count();
                        at = no;
                    } else if let Some(sum) = folded.filter(|_| guards.is_empty()) {
                        whole = true;
                        break sum;
                    } else if let Some((fact, end, off)) = self.decided(s, &def, x, (yes, no), real)
                    {
                        let words = self.flow.words(list, &plain);
                        let call = self.flow.applied(k, &words);
                        let given = words
                            .iter()
                            .map(|w| format!(" \"{w}\""))
                            .collect::<String>();
                        let close = format!(" {ARITH}").repeat(guards.len() + 1);
                        let rule = format!("{}_next_{}", def.name, index + off);
                        let name = self.fresh("fact");
                        let [text, other] = [fact, fact.invert()].map(|f| self.state(f));
                        self.line(&format!("have {name} \"{text}\""));
                        self.line(&format!("{{\n  by_cases \"{text}\"\n  {{ assumption }}\n  {{\n  have other \"{other}\" {ARITH}\n  have ends \"{call} = {end}\" {{ apply {rule}{given}{close} }}\n  {ARITH}\n  }}\n  }}"));
                        s.facts.push(fact);
                        return true;
                    } else if let Some(fact) = self.topped(s, x, k) {
                        let own = self.flow.words(list, &plain);
                        let name = &self.flow.specs[k].name;
                        let given = own.iter().map(|w| format!(" \"{w}\"")).collect::<String>();
                        let proof = format!("apply {name}_top{given}");
                        self.learn(s, fact, &proof);
                        return true;
                    } else if settled {
                        self.later.push(real);
                        return false;
                    } else {
                        pending.push(real);
                        return false;
                    }
                }
            }
        };
        if self.flow.inconsistent(&s.facts) {
            return true;
        }
        s.opened.insert(x);
        let value = self.flow.rebase(leaf, list, before);
        let shown = self.flow.applied(k, &words);
        let mut args = Vec::new();
        let mut call = shown.clone();
        if let Some(w) = def.descent {
            let zero = kind == "zero";
            let whole = if zero {
                "0".to_string()
            } else {
                let less = self.flow.show(before.unwrap().1, &plain);
                args.push(less.clone());
                let whole = format!("({less} + 1)");
                words[w] = less;
                whole
            };
            let mut unfolded = words.clone();
            unfolded[w] = whole.clone();
            call = self.flow.applied(k, &unfolded);
            if call != shown {
                let old = self
                    .flow
                    .show(self.flow.actual_word(list, w).unwrap(), &plain);
                let name = self.fresh("same");
                self.line(&format!("have {name} \"{shown} = {call}\" {{ have even \"{old} = {whole}\" {ARITH}; rewrite [even] }}"));
            }
        }
        args.extend(
            words
                .iter()
                .enumerate()
                .filter(|(w, _)| Some(*w) != def.descent)
                .map(|(_, t)| t.clone()),
        );
        let names = |slot: Slot| match slot {
            Slot::Arg(k) if k >= super::spec::FORMAL => {
                match words[k - super::spec::FORMAL].as_str() {
                    "0" => "(0)".into(),
                    word => word.to_string(),
                }
            }
            slot => plain(slot),
        };
        let raw = self.flow.show(leaf, &names);
        let given = args.iter().map(|a| format!(" \"{a}\"")).collect::<String>();
        let rule = match whole {
            true => format!("{}_{kind}_sum", def.name),
            false => format!("{}_{kind}_{index}", def.name),
        };
        let close = format!(" {ARITH}").repeat(guards.len());
        let name = self.fresh("open");
        self.line(&format!(
            "have {name} \"{call} = {raw}\" {{ apply {rule}{given}{close} }}"
        ));
        let fact = Fact(x, Cmp::Eq, value);
        let text = self.state(fact);
        if text != format!("({call} = {raw})") {
            let opened = name;
            let name = self.fresh("fact");
            let mut pairs = Vec::new();
            self.differ(leaf, value, &names, &mut pairs);
            let count = def.descent.and_then(|d| {
                let n = words[d].parse::<u64>().ok()?;
                Some((format!("({n} + 1)"), (n + 1).to_string()))
            });
            if let Some((word, folded)) = count {
                for (a, b) in pairs.clone() {
                    if a.contains(&word) {
                        pairs.push((a.replace(&word, &folded), b));
                    }
                }
            }
            let evens = pairs
                .iter()
                .enumerate()
                .map(|(i, (a, b))| format!("have even{i} \"{a} = {b}\" {ARITH}; "))
                .collect::<String>();
            let shape = self.flow.show(value, &plain);
            let rules = (0..pairs.len())
                .map(|i| format!(", even{i}"))
                .collect::<String>();
            let direct = match pairs.is_empty() {
                true => String::new(),
                false => format!(" | {{ {evens}{{ have near \"{raw} = {shape}\" {{ rewrite [{}] >> arith }}; arith }} }}", rules.trim_start_matches(", ")),
            };
            let first = match raw.contains(" + (0))") {
                true => format!(" | {{ unfold_at {opened} [add_zero]; arith }}"),
                false => String::new(),
            };
            self.line(&format!(
                "have {name} \"{text}\" {{ arith | {{ simp [add_assoc] >> arith }}{direct}{first} | {{ rewrite [{opened}]; simp [add_assoc] >> arith }} }}"
            ));
        }
        s.facts.push(fact);
        true
    }

    fn decided(
        &self,
        s: &State,
        def: &super::spec::Definition,
        x: Term,
        (yes, no): (&Tree, &Tree),
        real: Fact,
    ) -> Option<(Fact, u64, usize)> {
        if self.sight.is_none() || def.descent.is_some() {
            return None;
        }
        let value = self.value(s, x)?;
        let sides = [(no, yes.count(), real), (yes, 0, real.invert())];
        sides.into_iter().find_map(|(side, off, fact)| {
            let Tree::Leaf(end) = side else {
                return None;
            };
            let end = self.flow.number(*end).filter(|&n| n != value)?;
            Some((fact, end, off))
        })
    }

    fn vast(&self, list: usize, w: usize) -> bool {
        let given = self.flow.lists[list].iter();
        let fixed = |a: &Actual| match a {
            Actual::Scalar(x) => self.flow.number(*x).is_some(),
            Actual::Slice(..) => false,
        };
        let steps = self.flow.actual_word(list, w);
        given.clone().all(fixed) && steps.and_then(|x| self.flow.number(x)) > Some(32)
    }

    fn awaited(&mut self, s: &State, k: usize, w: usize, x: Term) -> Option<Term> {
        let one = self.flow.constant(1);
        let less = self.flow.ids.get(&Node::Sub(x, one)).copied()?;
        let calls = self.flow.ids.keys().filter_map(|n| match n {
            Node::Spec(f, list) if *f == k => Some(*list),
            _ => None,
        });
        let known = |list: usize| self.flow.actual_word(list, w) == Some(less);
        if !self.flow.awake && !calls.into_iter().any(known) {
            return None;
        }
        self.least(s, x, one).then_some(less)
    }

    fn least(&self, s: &State, x: Term, one: Term) -> bool {
        let above = Fact(one, Cmp::Le, x);
        if !self.flow.entails(&s.facts, above) {
            return false;
        }
        let (loose, mut firm) = s
            .facts
            .iter()
            .partition::<Vec<_>, _>(|f| !self.gaps(f).is_empty());
        let exact = |f: &Fact| {
            let gaps = self.gaps(f);
            gaps.into_iter()
                .all(|(a, b)| self.flow.entails(&firm, Fact(b, Cmp::Le, a)))
        };
        let exact = loose.into_iter().filter(exact).collect::<Vec<_>>();
        firm.extend(exact);
        self.flow.entails(&firm, above)
    }

    fn gaps(&self, fact: &Fact) -> Vec<(Term, Term)> {
        let mut out = Vec::new();
        let mut todo = vec![fact.0, fact.2];
        while let Some(x) = todo.pop() {
            match self.flow.node(x) {
                Node::Sub(a, b) => {
                    out.push((a, b));
                    todo.extend([a, b]);
                }
                Node::Add(a, b) | Node::Mul(a, b) => todo.extend([a, b]),
                _ => {}
            }
        }
        out
    }

    fn fewer(&mut self, s: &State, x: Term) -> Option<Term> {
        let less = self.flow.below(x)?;
        let one = self.flow.constant(1);
        self.least(s, x, one).then_some(less)
    }

    fn leaves(&self, x: Term, out: &mut Vec<Term>) {
        match self.flow.node(x) {
            Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) => {
                self.leaves(a, out);
                self.leaves(b, out);
            }
            Node::Spec(..) | Node::Load(..) => out.push(x),
            _ => {}
        }
    }

    fn moved(
        &self,
        raw: (Region, Term),
        real: (Region, Term),
        names: Names,
        out: &mut Vec<(String, String)>,
    ) {
        let base = |region: Region, names: Names| names(Slot::Arg(region.0));
        if base(raw.0, names) == base(real.0, &plain) {
            return self.differ(raw.1, real.1, names, out);
        }
        let from = self.flow.place(raw.0, raw.1, names);
        let to = self.flow.place(real.0, real.1, &plain);
        if from != to && !out.contains(&(from.clone(), to.clone())) {
            out.push((from, to));
        }
    }

    pub(super) fn differ(
        &self,
        raw: Term,
        real: Term,
        names: Names,
        out: &mut Vec<(String, String)>,
    ) {
        let flow = &*self.flow;
        match (flow.node(raw), flow.node(real)) {
            (Node::Load(_, p, a, _), Node::Load(_, q, b, _)) => {
                self.moved((p, a), (q, b), names, out);
            }
            (Node::Wrap(a), Node::Wrap(b)) | (Node::Pow2(a), Node::Pow2(b)) => {
                self.differ(a, b, names, out)
            }
            (Node::Div(a, b), Node::Div(c, d))
            | (Node::Mod(a, b), Node::Mod(c, d))
            | (Node::Mul(a, b), Node::Mul(c, d))
            | (Node::Bits(_, a, b), Node::Bits(_, c, d)) => {
                self.differ(a, c, names, out);
                self.differ(b, d, names, out);
            }
            (Node::Spec(j, a), Node::Spec(k, b)) if j == k => {
                for pair in flow.lists[a].iter().zip(&flow.lists[b]) {
                    match pair {
                        (Actual::Slice(_, p, i, n), Actual::Slice(_, q, j, l)) => {
                            self.moved((*p, *i), (*q, *j), names, out);
                            self.differ(*n, *l, names, out);
                        }
                        (Actual::Scalar(x), Actual::Scalar(y)) => self.differ(*x, *y, names, out),
                        _ => {}
                    }
                }
            }
            (Node::Add(..) | Node::Sub(..), Node::Add(..) | Node::Sub(..)) => {
                let (mut own, mut far) = (Vec::new(), Vec::new());
                self.leaves(raw, &mut own);
                self.leaves(real, &mut far);
                let alike = |a: Term, b: Term| match (flow.node(a), flow.node(b)) {
                    (Node::Spec(j, _), Node::Spec(k, _)) => j == k,
                    (Node::Load(_, _, _, m), Node::Load(_, _, _, n)) => m == n,
                    _ => false,
                };
                let mut found = false;
                for a in own {
                    if let Some(at) = far.iter().position(|&b| alike(a, b)) {
                        self.differ(a, far.remove(at), names, out);
                        found = true;
                    }
                }
                let pair = (flow.show(raw, names), flow.show(real, &plain));
                if !found && pair.0 != pair.1 && !out.contains(&pair) {
                    out.push(pair);
                }
            }
            _ => {
                let pair = (flow.show(raw, names), flow.show(real, &plain));
                if pair.0 != pair.1 && !out.contains(&pair) {
                    out.push(pair);
                }
            }
        }
    }

    fn matches(&mut self, pattern: Term, p: usize, x: Term) -> Option<Term> {
        match self.flow.node(pattern) {
            Node::Param(q) if q == p => Some(x),
            Node::Add(a, b) => {
                let (inner, shift) = if self.flow.node(a) == Node::Param(p) {
                    (a, b)
                } else {
                    (b, a)
                };
                if self.flow.node(inner) != Node::Param(p) {
                    let found = self.flow.invert(pattern, p, x);
                    return found.or_else(|| self.aligned(pattern, p, x));
                }
                match self.flow.node(x) {
                    Node::Add(y, c) if c == shift => Some(y),
                    Node::Add(y, c) if y == shift => Some(c),
                    _ => self.flow.invert(pattern, p, x),
                }
            }
            Node::Sub(..) | Node::Mul(..) => {
                let found = self.flow.invert(pattern, p, x);
                found.or_else(|| self.aligned(pattern, p, x))
            }
            Node::Div(..) | Node::Mod(..) => self.aligned(pattern, p, x),
            Node::Spec(..) if self.open && self.flow.free[pattern.0].contains(&p) => {
                let y = self.fitting(pattern, p, x)?;
                let map = BTreeMap::from([(p, y)]);
                (self.flow.replace(pattern, &map) == x).then_some(y)
            }
            _ => None,
        }
    }

    fn aligned(&mut self, pattern: Term, p: usize, x: Term) -> Option<Term> {
        if !self.flow.free[pattern.0].contains(&p) {
            return None;
        }
        let y = match (self.flow.node(pattern), self.flow.node(x)) {
            (Node::Param(q), _) if q == p => return Some(x),
            (Node::Add(a, b), Node::Add(c, d))
            | (Node::Sub(a, b), Node::Sub(c, d))
            | (Node::Mul(a, b), Node::Mul(c, d))
            | (Node::Div(a, b), Node::Div(c, d))
            | (Node::Mod(a, b), Node::Mod(c, d)) => {
                let first = self.aligned(a, p, c);
                first.or_else(|| self.aligned(b, p, d))?
            }
            _ => return None,
        };
        let map = BTreeMap::from([(p, y)]);
        (self.flow.replace(pattern, &map) == x).then_some(y)
    }

    fn indices(&self, f: Fact) -> Vec<Term> {
        let mut out = Vec::new();
        for x in self.atoms(&[], f) {
            match self.flow.node(x) {
                Node::Load(_, _, index, _) => out.push(index),
                Node::Spec(_, list) => {
                    for actual in &self.flow.lists[list] {
                        match *actual {
                            Actual::Slice(_, _, start, len) => out.extend([start, len]),
                            Actual::Scalar(y) => out.push(y),
                        }
                    }
                }
                _ => {}
            }
        }
        out.sort();
        out.dedup();
        out
    }

    fn triggers(&self, claim: &Claim, p: usize) -> Vec<Term> {
        self.atoms(&claim.guards, claim.goal)
            .into_iter()
            .filter(|x| self.flow.free[x.0].contains(&p))
            .collect()
    }

    fn opened(&mut self, triggers: &[Term], p: usize) -> Vec<Term> {
        let mut all = triggers.to_vec();
        let mut at = 0;
        while let Some(&x) = all.get(at) {
            at += 1;
            let Node::Spec(k, list) = self.flow.node(x) else {
                continue;
            };
            let def = &self.flow.specs[k];
            if def.descent.is_some() || def.least() {
                continue;
            }
            let mut inner = Vec::new();
            match &def.step {
                Tree::Leaf(leaf) => inner.push(*leaf),
                step if self.open => sources(step, &mut inner),
                _ => {}
            }
            for y in inner {
                let y = self.flow.rebase(y, list, None);
                for y in self.atoms(&[], Fact(y, Cmp::Eq, y)) {
                    if all.len() < 64 && self.flow.free[y.0].contains(&p) && !all.contains(&y) {
                        all.push(y);
                    }
                }
            }
        }
        all.split_off(triggers.len())
    }

    fn fitting(&mut self, trigger: Term, p: usize, x: Term) -> Option<Term> {
        match (self.flow.node(trigger), self.flow.node(x)) {
            (Node::Load(c, a, i, m), Node::Load(d, b, j, n)) if (a, c, m) == (b, d, n) => {
                self.matches(i, p, j)
            }
            (Node::Spec(f, a), Node::Spec(g, b)) if f == g => {
                let pairs = self.flow.lists[a]
                    .clone()
                    .into_iter()
                    .zip(self.flow.lists[b].clone())
                    .collect::<Vec<_>>();
                let whole = pairs.iter().find_map(|&pair| match pair {
                    (Actual::Scalar(i), Actual::Scalar(j)) => self.matches(i, p, j),
                    _ => None,
                });
                whole.or_else(|| {
                    pairs.iter().find_map(|&pair| match pair {
                        (Actual::Slice(_, a, i, _), Actual::Slice(_, b, j, _)) if a == b => {
                            self.matches(i, p, j)
                        }
                        _ => None,
                    })
                })
            }
            _ => None,
        }
    }

    pub(super) fn instances(
        &mut self,
        claims: &[Claim],
        near: &[Fact],
        goal: Fact,
        wide: bool,
    ) -> Vec<(usize, Term, Fact)> {
        let mut out = Vec::new();
        let atoms = self.atoms(&[], goal);
        for (k, claim) in claims.iter().enumerate() {
            let Some((p, lo, hi)) = claim.bound else {
                continue;
            };
            for trigger in self.triggers(claim, p) {
                for &x in &atoms {
                    let found = match wide {
                        true => self.aligned(trigger, p, x),
                        false => self.fitting(trigger, p, x),
                    };
                    let Some(y) = found else {
                        continue;
                    };
                    let map = BTreeMap::from([(p, y)]);
                    let mut guards = vec![Fact(lo, Cmp::Le, y), Fact(y, Cmp::Lt, hi)];
                    for &g in &claim.guards {
                        guards.push(self.flow.replace_fact(g, &map));
                    }
                    let fact = self.flow.replace_fact(claim.goal, &map);
                    let fresh = !out.iter().any(|&(j, z, _)| (j, z) == (k, y));
                    if fresh && guards.iter().all(|&g| self.flow.entails(near, g)) {
                        out.push((k, y, fact));
                    }
                }
            }
        }
        out.truncate(8);
        out
    }

    fn instantiate(
        &mut self,
        s: &mut State,
        atoms: &[Term],
        goal: Fact,
        wide: bool,
        pending: &mut Vec<Fact>,
    ) -> bool {
        let joins = self.flow.lemmas.iter().any(|l| l.joins.is_some());
        let most = if joins { 120 } else { 80 };
        let mut progress = false;
        let all = atoms.to_vec();
        let near = if wide {
            let calls = all.iter().copied();
            calls
                .filter(|&x| matches!(self.flow.node(x), Node::Spec(..)))
                .collect()
        } else {
            self.atoms(&[], goal)
        };
        let strict = self.flow.laned() && !s.deep && !self.vectors(goal).is_empty();
        let own = self.atoms(&[], goal);
        for index in 0..s.rules.len() {
            let claim = s.rules[index].1.clone();
            let mut choices = BTreeMap::new();
            match claim.bound {
                None => {
                    choices.insert(self.flow.constant(0), 0);
                }
                Some((p, ..)) => {
                    let mut triggers = self.triggers(&claim, p);
                    let lane = |x: &Term| matches!(self.flow.node(*x), Node::Lane(Act::At, ..));
                    if strict && triggers.iter().any(lane) {
                        triggers.retain(lane);
                    }
                    let bare =
                        |&x: &Term| !matches!(self.flow.node(x), Node::Spec(..) | Node::Load(..));
                    if triggers.iter().all(bare) {
                        choices.extend(self.marks.iter().map(|&x| (x, 0)));
                    }
                    let opened = self.opened(&triggers, p).into_iter();
                    let opened = opened.map(|t| (t, &near, true));
                    let direct = triggers.into_iter().map(|t| (t, &all, false));
                    for (trigger, atoms, exact) in direct.chain(opened) {
                        for &x in atoms {
                            let depth = s.depth.get(&x).copied().unwrap_or(0);
                            if depth >= DEPTH {
                                continue;
                            }
                            let found = self.fitting(trigger, p, x).filter(|&y| {
                                !exact
                                    || !self.open
                                    || !matches!(self.flow.node(x), Node::Spec(..))
                                    || self.flow.replace(trigger, &BTreeMap::from([(p, y)])) == x
                            });
                            if let Some(y) = found {
                                let at = choices.entry(y).or_insert(depth);
                                *at = depth.min(*at);
                            }
                        }
                    }
                }
            }
            for (x, depth) in choices {
                if s.used.contains(&(index, x)) {
                    continue;
                }
                let map = claim
                    .bound
                    .map(|(p, ..)| BTreeMap::from([(p, x)]))
                    .unwrap_or_default();
                if s.used.len() > most {
                    let Fact(a, _, b) = self.flow.replace_fact(claim.goal, &map);
                    if !own.contains(&a) && !own.contains(&b) {
                        continue;
                    }
                }
                let mut guards = Vec::new();
                if let Some((_, lo, hi)) = claim.bound {
                    guards.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
                }
                for &g in &claim.guards {
                    guards.push(self.flow.replace_fact(g, &map));
                }
                if guards
                    .iter()
                    .any(|&g| self.flow.entails(&s.facts, g.invert()))
                {
                    s.used.insert((index, x));
                    continue;
                }
                if let Some(&g) = guards.iter().find(|&&g| !self.flow.entails(&s.facts, g)) {
                    if matches!(g.1, Cmp::Lt | Cmp::Le) && self.reversed(s, index, x, &guards) {
                        s.used.insert((index, x));
                        progress = true;
                        continue;
                    }
                    if self.flow.replace_fact(claim.goal, &map) == goal {
                        self.direct.push(g);
                        pending.insert(0, g);
                    } else {
                        pending.push(g);
                    }
                    continue;
                }
                s.used.insert((index, x));
                let fact = self.flow.replace_fact(claim.goal, &map);
                if s.facts.contains(&fact) {
                    continue;
                }
                let frame = self.open
                    && self.framed(fact)
                    && (atoms.contains(&fact.0) || atoms.contains(&fact.2));
                for y in self.atoms(&[], fact) {
                    if !atoms.contains(&y) {
                        let same = frame && (y == fact.0 || y == fact.2);
                        s.depth.entry(y).or_insert(depth + usize::from(!same));
                    }
                }
                self.invoke(s, index, x, guards.len());
                progress = true;
            }
        }
        progress
    }

    fn piecewise(&mut self, s: &State, goal: Fact) -> Option<Fact> {
        let atoms = self.atoms(&[], goal);
        let mut fits = Vec::new();
        for (_, claim) in &s.rules {
            let Some((p, lo, hi)) = claim.bound.filter(|_| claim.goal.1 == goal.1) else {
                continue;
            };
            let mut places = BTreeSet::new();
            for trigger in self.triggers(claim, p) {
                for &x in &atoms {
                    places.extend(self.fitting(trigger, p, x));
                }
            }
            for x in places {
                let map = BTreeMap::from([(p, x)]);
                if self.flow.replace_fact(claim.goal, &map) != goal {
                    continue;
                }
                let mut guards = vec![Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)];
                for &g in &claim.guards {
                    guards.push(self.flow.replace_fact(g, &map));
                }
                fits.push(guards);
            }
        }
        if fits.len() < 2 {
            return None;
        }
        let known = |g: Fact| self.flow.entails(&s.facts, g);
        let (mut found, mut count) = (None, 0);
        for guards in fits {
            if guards.iter().any(|g| known(g.invert())) {
                continue;
            }
            let open = guards.iter().find(|&&g| !known(g));
            count += 1;
            found = found.or(Some(*open?));
        }
        found.filter(|_| count > 1)
    }

    fn reversed(&mut self, s: &mut State, index: usize, x: Term, guards: &[Fact]) -> bool {
        let (name, claim) = s.rules[index].clone();
        let plain_order = |f: Fact| matches!(f.1, Cmp::Lt | Cmp::Le);
        let Some((p, ..)) = claim.bound.filter(|_| plain_order(claim.goal)) else {
            return false;
        };
        let fact = self
            .flow
            .replace_fact(claim.goal, &BTreeMap::from([(p, x)]));
        if !self.flow.entails(&s.facts, fact.invert()) {
            return false;
        }
        let open = guards.iter().filter(|&&g| !self.flow.entails(&s.facts, g));
        let open = open.copied().collect::<Vec<_>>();
        let [g] = open[..] else {
            return false;
        };
        if !plain_order(g) {
            return false;
        }
        let [guard, back] = [g, fact].map(|f| self.state(f));
        let given = self.flow.show(x, &plain);
        let close = format!(" {ARITH}").repeat(guards.len());
        self.learn(
            s,
            g.invert(),
            &format!("cases \"{guard}\" >> {{ {{ have back \"{back}\" {{ apply {name} \"{given}\"{close} }}; arith }} | arith }}"),
        );
        true
    }

    fn compared(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let Some(lemma) = self.flow.lemmas.iter().find(|l| l.locates()).cloned() else {
            return false;
        };
        let mut fresh = false;
        for &x in atoms {
            let Node::Spec(k, list) = self.flow.node(x) else {
                continue;
            };
            if !self.flow.specs[k].locates() || !s.placed.insert(x) {
                continue;
            }
            let words = self.flow.words(list, &plain);
            let given = words.iter().map(|w| format!(" \"{w}\""));
            let given = given.collect::<String>();
            let names = |slot: Slot| match slot {
                Slot::Arg(k) if k >= super::spec::FORMAL => {
                    match words[k - super::spec::FORMAL].as_str() {
                        "0" => "(0)".into(),
                        word => word.to_string(),
                    }
                }
                slot => plain(slot),
            };
            for (j, claim) in lemma.ensures.iter().enumerate() {
                let real = self.flow.rebase_claim(claim, list, None);
                let text = self.flow.announce(&real, &plain);
                let raw = self.flow.announce(claim, &names);
                let name = self.fresh("place");
                let rule = format!("apply {}_{j} \"h\"{given}", lemma.name);
                self.line(&match raw == text {
                    true => format!("have {name} \"{text}\" {{ {rule} }}"),
                    false => {
                        let turn = self.flow.align_offsets(list, real.goal);
                        format!("have {name} \"{text}\" {{ have raw \"{raw}\" {{ {rule} }}; {{ assumption | {{ simp [add_assoc] >> assumption }} | {{ simp_at raw [add_assoc] >> assumption }} | {{ simp_at raw [add_assoc]; simp [add_assoc] >> assumption }}{turn} }} }}")
                    }
                });
                match real.is_plain() {
                    true => s.facts.push(real.goal),
                    false => s.rules.push((name, real)),
                }
            }
            fresh = true;
        }
        fresh
    }

    fn alike(&mut self, s: &State, different: Vec<(Term, Term)>) -> String {
        let shared = different
            .iter()
            .any(|&(a, b)| different.iter().any(|&(c, d)| a == c && b != d));
        let mut turned = Vec::new();
        for (a, b) in different {
            let (left, right) = (self.flow.number(a), self.flow.number(b));
            let back = left.is_some() || shared && right.is_none();
            let pair = if back { (b, a) } else { (a, b) };
            if !turned.contains(&pair) {
                turned.push(pair);
            }
        }
        let mut proof = String::new();
        let mut names = Vec::new();
        for (a, b) in turned {
            self.order(s, a, Cmp::Le, b);
            self.order(s, b, Cmp::Le, a);
            let name = self.fresh("even");
            let text = self.state(Fact(a, Cmp::Eq, b));
            write!(proof, "have {name} \"{text}\" {ARITH}; ").unwrap();
            names.push((self.flow.show(a, &plain).len(), name));
        }
        names.sort_unstable();
        let single = names.iter().rev().map(|n| format!("rewrite [{}]", n.1));
        let single = single.collect::<Vec<_>>().join("; ");
        let names = names.into_iter().map(|n| n.1).collect::<Vec<_>>();
        let all = format!("rewrite [{}]", names.join(", "));
        proof.push_str(&match names.len() {
            0 => all,
            1 => format!("{{ {{ {all} }} | {{ rewrite [{}, add_zero] }} }}", names[0]),
            _ => format!("{{ {{ {all} }} | {{ {single} }} }}"),
        });
        proof
    }

    fn invoke(&mut self, s: &mut State, index: usize, x: Term, guards: usize) {
        let (name, claim) = s.rules[index].clone();
        let map = claim
            .bound
            .map(|(p, ..)| BTreeMap::from([(p, x)]))
            .unwrap_or_default();
        let fact = self.flow.replace_fact(claim.goal, &map);
        let given = match claim.bound {
            Some(_) => format!(" \"{}\"", self.flow.show(x, &plain)),
            None => String::new(),
        };
        let close = format!(" {ARITH}").repeat(guards);
        let text = match self.flow.show(x, &plain) {
            zero if zero == "0" => "(0)".to_string(),
            text => text,
        };
        let names = |slot: Slot| match (slot, claim.bound) {
            (Slot::Param(q), Some((p, ..))) if p == q => text.clone(),
            (slot, _) => plain(slot),
        };
        let raw = self.flow.state(claim.goal, &names);
        let rule = format!("apply {name}{given}{close}");
        if raw == self.state(fact) {
            self.learn(s, fact, &rule);
        } else {
            let mut evens = String::new();
            let mut names_of = Vec::new();
            for y in self.indices(claim.goal) {
                let from = self.flow.show(y, &names);
                let to = self.flow.replace(y, &map);
                let to = self.flow.show(to, &plain);
                if from != to && from != "(0)" {
                    let name = format!("even{}", names_of.len());
                    let inner = match names_of.is_empty() {
                        true => String::new(),
                        false => format!(" | {{ rewrite [{}] }}", names_of.join(", ")),
                    };
                    write!(
                        evens,
                        "have {name} \"{from} = {to}\" {{ arith | {{ diffs; arith }}{inner} }}; "
                    )
                    .unwrap();
                    names_of.push(name);
                }
            }
            names_of.push("add_zero".into());
            let evens = format!(
                "{evens}unfold_at raw [{}]; {{ assumption | arith }}",
                names_of.join(", ")
            );
            self.learn(s, fact, &format!("{{ {rule} }} | {{ have raw \"{raw}\" {{ {rule} }}; {{ assumption | arith | {{ {evens} }} | {{ simp [add_assoc] >> {ARITH} }} }} }}"));
        }
    }

    fn ground(&mut self, s: &mut State) {
        let usable = |(k, r): (usize, &(String, Claim))| (r.1.bound.is_none()).then_some(k);
        let rules = s.rules.iter().enumerate().filter_map(usable);
        let rules = rules.collect::<Vec<_>>();
        if rules.is_empty() {
            return;
        }
        let mut open = s.facts.iter().flat_map(|f| [f.0, f.2]).collect::<Vec<_>>();
        let mut pairs = BTreeSet::new();
        while let Some(x) = open.pop() {
            match self.flow.node(x) {
                Node::Sub(a, b) => {
                    pairs.insert((x, a, b));
                    open.extend([a, b]);
                }
                Node::Add(a, b) | Node::Mul(a, b) => open.extend([a, b]),
                _ => {}
            }
        }
        for (x, a, b) in pairs {
            let need = Fact(b, Cmp::Le, a);
            let free = |f: &Fact| ![f.0, f.2].iter().any(|&y| self.flow.within_sum(x, y));
            let plain = s.facts.iter().copied().filter(free).collect::<Vec<_>>();
            if self.flow.entails(&plain, need) {
                continue;
            }
            let gives = |&k: &usize| {
                let claim = &s.rules[k].1;
                self.flow.entails(&[claim.goal], need)
                    && claim.guards.iter().all(|&g| self.flow.entails(&plain, g))
            };
            if let Some(k) = rules.iter().copied().find(gives) {
                let zero = self.flow.constant(0);
                let guards = s.rules[k].1.guards.len();
                self.invoke(s, k, zero, guards);
            }
        }
    }

    fn chain(&mut self, s: &mut State, goal: Fact, depth: usize) -> bool {
        if s.facts.contains(&goal) || self.flow.entails(&s.facts, goal) {
            return true;
        }
        if depth == 0 {
            return false;
        }
        for index in 0..s.rules.len() {
            let claim = s.rules[index].1.clone();
            let Some(x) = self.aimed(&claim, goal) else {
                continue;
            };
            let mut map = BTreeMap::new();
            let mut guards = Vec::new();
            if let Some((p, lo, hi)) = claim.bound {
                map.insert(p, x);
                guards.extend([Fact(lo, Cmp::Le, x), Fact(x, Cmp::Lt, hi)]);
            }
            if self.flow.replace_fact(claim.goal, &map) != goal {
                continue;
            }
            for &g in &claim.guards {
                guards.push(self.flow.replace_fact(g, &map));
            }
            if guards.iter().all(|&g| self.chain(s, g, depth - 1)) {
                self.invoke(s, index, x, guards.len());
                return true;
            }
        }
        false
    }

    fn aimed(&mut self, claim: &Claim, goal: Fact) -> Option<Term> {
        let Some((p, ..)) = claim.bound else {
            return Some(self.flow.constant(0));
        };
        let (Node::Spec(f, a), Node::Spec(g, b)) =
            (self.flow.node(claim.goal.0), self.flow.node(goal.0))
        else {
            return None;
        };
        if f != g {
            return None;
        }
        let pairs = self.flow.lists[a]
            .clone()
            .into_iter()
            .zip(self.flow.lists[b].clone())
            .collect::<Vec<_>>();
        pairs.into_iter().find_map(|pair| match pair {
            (Actual::Scalar(i), Actual::Scalar(j)) => self.matches(i, p, j),
            _ => None,
        })
    }

    fn apart(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let rest = |x: Term| match self.flow.node(x) {
            Node::Mod(a, k) => self.flow.number(k).filter(|&n| n > 0).map(|n| (a, k, n)),
            _ => None,
        };
        let all = atoms.iter().filter_map(|&x| Some((x, rest(x)?)));
        let all = all.collect::<Vec<_>>();
        if all.len() < 2 {
            return false;
        }
        let quotient = |x: &Term| matches!(self.flow.node(*x), Node::Div(..));
        let facts = s.facts.iter().copied();
        let facts = facts.filter(|&f| !self.atoms(&[], f).iter().any(quotient));
        let facts = facts.collect::<Vec<_>>();
        for (i, &(x, (a, k, n))) in all.iter().enumerate() {
            for &(y, (b, _, m)) in &all[i + 1..] {
                let known = |f: Fact| self.flow.entails(&facts, f);
                let pair = (a.min(b), a.max(b));
                if n != m || a == b || s.spaced.contains(&pair) || !known(Fact(x, Cmp::Eq, y)) {
                    continue;
                }
                let differ = |f: &Fact| f.1 == Cmp::Ne && (f.0.min(f.2), f.0.max(f.2)) == pair;
                let mut ways = [(a, b), (b, a)].into_iter();
                let order = ways.find(|&(a, b)| known(Fact(a, Cmp::Lt, b)));
                if order.is_none() && !s.facts.iter().any(differ) {
                    continue;
                }
                if self.flow.inconsistent(&facts) {
                    return false;
                }
                s.spaced.insert(pair);
                if let Some((a, b)) = order {
                    let end = self.flow.term(Node::Add(a, k));
                    let [a, high, k] = [a, b, k].map(|x| self.flow.show(x, &plain));
                    let fact = Fact(end, Cmp::Le, b);
                    let mut rule = format!("apply mod_after \"{a}\" \"{high}\" \"{k}\" >> {ARITH}");
                    let raw = format!("(({a} + {k}) <= {high})");
                    if raw != self.state(fact) {
                        rule = format!("have part \"{raw}\" {{ {rule} }}; arith");
                    }
                    self.learn(s, fact, &rule);
                    return true;
                }
                let paths = [(a, b), (b, a)].map(|(a, b)| Path {
                    facts: vec![Fact(self.flow.term(Node::Add(a, k)), Cmp::Le, b)],
                    ..Path::default()
                });
                let paths = paths.to_vec();
                let name = self.fresh("path");
                let text = choice(self.flow, &paths, &plain);
                let [a, b, k] = [a, b, k].map(|x| self.flow.show(x, &plain));
                let mut rule = format!("apply mod_apart \"{a}\" \"{b}\" \"{k}\" >> {ARITH}");
                let (one, two) = (format!("({a} + {k}) <= {b}"), format!("({b} + {k}) <= {a}"));
                let raw = format!("((({one})) \\/ (({two})))");
                if raw != text {
                    rule = format!("have both \"{raw}\" {{ {rule} }}; cases both >> {{ {{ left; arith }} | {{ right; arith }} }}");
                }
                self.line(&format!("have {name} \"{text}\" {{ {rule} }}"));
                s.cases.push((name, paths));
                return true;
            }
        }
        false
    }

    fn same_mask(&mut self, s: &State, x: Term, y: Term) -> Option<String> {
        let mask = |t| match self.flow.node(t) {
            Node::Bits(Logic::And, a, b) => Some((a, self.flow.number(b)?)),
            _ => None,
        };
        let (a, left) = mask(x)?;
        let (b, right) = mask(y)?;
        let bits = (left ^ right).trailing_zeros();
        let limit = 1u64.checked_shl(bits)?;
        if !self.flow.entails(&s.facts, Fact(a, Cmp::Eq, b)) {
            return None;
        }
        let bound = Fact(a, Cmp::Lt, self.flow.constant(limit));
        if !self.flow.entails(&s.facts, bound) {
            return None;
        }
        let rest = 64 - bits;
        Some(format!(
            r#"have trim "!x y. x = y ==> x < {limit} ==> BAND x {left} = BAND y {right}"
  {{ intro
    have small "x < pow2 {bits}" {{ simp [pow2_num] >> arith }}
    have width "{bits} + {rest} = 64" {{ simp }}
    have cut "!m. BAND x m = bitw and_bit {bits} (MOD m (pow2 {bits})) x"
    {{ intro; note swap band_comm "x" "m"; rewrite [swap, BAND_def, bitw_low]
      note part and_wide "{rest}" "{bits}" "m" "x"; unfold_at part [width]; assumption }}
    have low "MOD {left} (pow2 {bits}) = MOD {right} (pow2 {bits})" {{ simp [pow2_num] }}
    have same "y = x" {{ arith }}
    rewrite [same, cut, low] }}
  apply trim >> {ARITH}"#
        ))
    }

    fn crossed(&mut self, s: &State, x: Term, y: Term) -> Option<String> {
        let (Node::Bits(op, a, b), Node::Bits(_, c, d)) = (self.flow.node(x), self.flow.node(y))
        else {
            return None;
        };
        let (word, rule) = match op {
            Logic::And => ("BAND", "band_comm"),
            Logic::Or => ("BOR", "bor_comm"),
            Logic::Xor => ("BXOR", "bxor_comm"),
            _ => return None,
        };
        let known = |x: Term, y: Term| x == y || self.flow.entails(&s.facts, Fact(x, Cmp::Eq, y));
        if !self.flow.bare || !known(a, d) || !known(b, c) {
            return None;
        }
        let show = |x: Term| self.flow.show(x, &plain);
        let turn = format!(
            "have turn \"{word} {0} {1} = {word} {1} {0}\" {{ apply {rule} }}; rewrite [turn]; ",
            show(c),
            show(d)
        );
        let different = [(a, d), (b, c)].into_iter().filter(|(a, b)| a != b);
        Some(turn + &self.alike(s, different.collect()))
    }

    fn congruence(&mut self, s: &mut State, atoms: &[Term]) -> bool {
        let laned = self.flow.laned();
        for (i, &x) in atoms.iter().enumerate() {
            for &y in &atoms[i + 1..] {
                let pairs = match (self.flow.node(x), self.flow.node(y)) {
                    (Node::Load(c, a, i, m), Node::Load(d, b, j, n)) if (a, c, m) == (b, d, n) => {
                        vec![(i, j)]
                    }
                    (Node::Div(a, b), Node::Div(c, d)) | (Node::Mod(a, b), Node::Mod(c, d)) => {
                        vec![(a, c), (b, d)]
                    }
                    (Node::Bits(o, a, b), Node::Bits(p, c, d)) if o == p => vec![(a, c), (b, d)],
                    (Node::Decide(a, o, b), Node::Decide(c, p, d)) if laned && o == p => {
                        let lane = |x: Term| matches!(self.flow.node(x), Node::Lane(..));
                        if [a, b, c, d].into_iter().all(lane) {
                            continue;
                        }
                        vec![(a, c), (b, d)]
                    }
                    (Node::Mul(a, b), Node::Mul(c, d)) if laned || a == c || b == d => {
                        vec![(a, c), (b, d)]
                    }
                    (Node::Wrap(a), Node::Wrap(b)) | (Node::Pow2(a), Node::Pow2(b)) => vec![(a, b)],
                    (Node::Spec(f, a), Node::Spec(g, b)) if f == g => {
                        let mut out = Vec::new();
                        let mut same = true;
                        for pair in self.flow.lists[a].iter().zip(&self.flow.lists[b]) {
                            match pair {
                                (Actual::Slice(m, p, a, b), Actual::Slice(n, q, c, d))
                                    if (m, p) == (n, q) =>
                                {
                                    out.extend([(*a, *c), (*b, *d)])
                                }
                                (Actual::Scalar(a), Actual::Scalar(b)) => {
                                    out.push((*a, *b));
                                }
                                _ => same = false,
                            }
                        }
                        if !same {
                            continue;
                        }
                        out
                    }
                    _ => continue,
                };
                let fact = Fact(x, Cmp::Eq, y);
                let back = Fact(y, Cmp::Eq, x);
                if s.facts.contains(&fact) || s.facts.contains(&back) {
                    continue;
                }
                let own = self.flow.bare.then(|| self.value(s, x)).flatten();
                if own.is_some() && own == self.value(s, y) {
                    continue;
                }
                let different = pairs
                    .into_iter()
                    .filter(|(a, b)| a != b)
                    .collect::<Vec<_>>();
                let equal = different.iter().all(|&(a, b)| {
                    let back = self.flow.laned() && s.facts.contains(&Fact(b, Cmp::Eq, a));
                    let known = back || s.equal.contains(&(a, b));
                    let found = known || self.flow.entails(&s.facts, Fact(a, Cmp::Eq, b));
                    if found && !known {
                        s.equal.insert((a, b));
                    }
                    found
                });
                if !equal {
                    if let Some(proof) = self.crossed(s, x, y).or_else(|| self.same_mask(s, x, y)) {
                        self.learn(s, fact, &proof);
                        return true;
                    }
                    continue;
                }
                self.quotients(s, x, y);
                let proof = self.alike(s, different);
                self.learn(s, fact, &proof);
                return true;
            }
        }
        false
    }

    fn extend(&mut self, s: &mut State, atoms: &[Term], splits: usize) -> bool {
        if s.nested {
            return false;
        }
        let mut seen = Vec::new();
        for &x in atoms {
            if self.carried(s, x, atoms, splits) {
                return true;
            }
            let Node::Spec(k, list) = self.flow.node(x) else {
                continue;
            };
            if !self.flow.lists[list]
                .iter()
                .any(|a| matches!(a, Actual::Slice(..)))
            {
                continue;
            }
            if self.renew(s, x, k, list) {
                return true;
            }
            for y in self.earlier(s, k, list) {
                if self.pair(s, x, y, splits) {
                    return true;
                }
            }
            seen.push((x, k));
        }
        for (i, &(x, f)) in seen.iter().enumerate() {
            for &(y, g) in &seen[i + 1..] {
                if f == g && self.pair(s, x, y, splits) {
                    return true;
                }
            }
        }
        false
    }

    fn renew(&mut self, s: &mut State, x: Term, k: usize, list: usize) -> bool {
        for (at, actual) in self.flow.lists[list].clone().into_iter().enumerate() {
            let Actual::Slice(memory, region, start, len) = actual else {
                continue;
            };
            let Some(other) = self.other(s, memory) else {
                continue;
            };
            let mut words = self.flow.lists[list].clone();
            words[at] = Actual::Slice(other, region, start, len);
            let words = self.flow.list(words);
            let y = self.flow.term(Node::Spec(k, words));
            let fact = Fact(x, Cmp::Eq, y);
            if s.facts.contains(&fact) {
                continue;
            }
            self.inherit(s, x, y);
            let text = self.state(Fact(memory, Cmp::Eq, other));
            let proof = format!("have even \"{text}\" {{ assumption }}; rewrite [even]");
            self.learn(s, fact, &proof);
            return true;
        }
        false
    }

    fn other(&self, s: &State, memory: Term) -> Option<Term> {
        s.facts
            .iter()
            .find_map(|&Fact(a, op, b)| (op == Cmp::Eq && a == memory && a != b).then_some(b))
    }

    fn kin(&self, s: &State, memory: Term, region: Region) -> Vec<(Term, Region)> {
        if let Node::Store(before, ..) = self.flow.node(memory) {
            return vec![(before, region)];
        }
        let mut out = Vec::new();
        for (_, claim) in &s.rules {
            let sides = [claim.goal.0, claim.goal.2].map(|x| self.flow.node(x));
            if let [Node::Load(a, r, i, m), Node::Load(b, q, j, n)] = sides {
                if claim.goal.1 != Cmp::Eq || (i, m) != (j, n) {
                    continue;
                }
                let own = (memory, region);
                let found = match r == q {
                    true => (a == memory && a != b).then_some((b, region)),
                    false if own == (a, r) => Some((b, q)),
                    false => (own == (b, q)).then_some((a, r)),
                };
                out.extend(found.filter(|x| !out.contains(x)));
            }
        }
        out
    }

    fn earlier(&mut self, s: &State, k: usize, list: usize) -> Vec<Term> {
        let mut out = Vec::new();
        let mut memories = BTreeSet::new();
        for word in &self.flow.lists[list] {
            if let Actual::Slice(memory, region, ..) = word {
                memories.insert((*memory, region.0));
            }
        }
        for (memory, region) in memories {
            for (before, other) in self.kin(s, memory, Region(region)) {
                if other.0 != region {
                    continue;
                }
                let mut words = self.flow.lists[list].clone();
                for word in &mut words {
                    if let Actual::Slice(m, ..) = word {
                        if *m == memory {
                            *m = before;
                        }
                    }
                }
                let words = self.flow.list(words);
                out.push(self.flow.term(Node::Spec(k, words)));
            }
        }
        out
    }

    fn carried(&mut self, s: &mut State, x: Term, atoms: &[Term], splits: usize) -> bool {
        let Node::Load(memory, region, index, size) = self.flow.node(x) else {
            return false;
        };
        if size == Size::Byte || matches!(self.flow.node(memory), Node::Store(..)) {
            return false;
        }
        for (before, other) in self.kin(s, memory, region) {
            let y = self.flow.term(Node::Load(before, other, index, size));
            let fact = Fact(x, Cmp::Eq, y);
            if s.facts.contains(&fact)
                || s.facts.contains(&Fact(y, Cmp::Eq, x))
                || other.0 != region.0 && !atoms.contains(&y)
                || !s.paired.insert((x, y, splits))
            {
                continue;
            }
            let mark = self.out.len();
            let zero = self.flow.constant(0);
            let width = self.flow.constant(size.bytes());
            let views = [(memory, region), (before, other)].map(|(m, r)| (m, r, index, width));
            if self.agree(s, views, [zero, width]).is_none() {
                self.out.truncate(mark);
                continue;
            }
            self.inherit(s, x, y);
            self.learn(s, fact, "apply load_match >> assumption");
            self.revive(s, memory, x);
            return true;
        }
        false
    }

    fn revive(&mut self, s: &mut State, memory: Term, end: Term) {
        let State { paired, facts, .. } = s;
        let mut inside = |whole: Term, part: Term| {
            let mut all = Vec::new();
            self.flow.subterms(whole, &mut all);
            all.contains(&part)
        };
        let below = facts.iter().filter(|f| matches!(f.1, Cmp::Lt | Cmp::Le));
        let below = below.filter(|f| inside(f.2, end)).map(|f| f.0);
        let mut below = below.collect::<Vec<_>>();
        below.retain(|&x| matches!(self.flow.node(x), Node::Param(_)));
        if below.is_empty() {
            return;
        }
        let known = |x: Term, y: Term| [(x, y), (y, x)].map(|(a, b)| Fact(a, Cmp::Eq, b));
        paired.retain(|&(x, y, _)| {
            let Node::Load(m, _, index, _) = self.flow.node(x) else {
                return true;
            };
            let mut parts = Vec::new();
            self.flow.subterms(index, &mut parts);
            m != memory
                || !below.iter().any(|j| parts.contains(j))
                || known(x, y).iter().any(|f| facts.contains(f))
        });
    }

    fn linked(&self, s: &State, x: Term, y: Term) -> bool {
        let spec = |x: Term| matches!(self.flow.node(x), Node::Spec(..));
        let links = s.facts.iter().filter(|f| f.1 == Cmp::Eq);
        let links = links.filter(|f| spec(f.0) && spec(f.2)).collect::<Vec<_>>();
        let mut near = BTreeSet::from([x]);
        loop {
            let ends = links.iter().map(|f| (f.0, f.2));
            let ends = ends.filter(|(a, b)| near.contains(a) != near.contains(b));
            let more = ends.flat_map(|(a, b)| [a, b]).collect::<Vec<_>>();
            if more.is_empty() {
                return near.contains(&y);
            }
            near.extend(more);
        }
    }

    fn pair(&mut self, s: &mut State, x: Term, y: Term, splits: usize) -> bool {
        let (Node::Spec(k, a), Node::Spec(_, b)) = (self.flow.node(x), self.flow.node(y)) else {
            return false;
        };
        let known = |f: &Fact| f.1 == Cmp::Eq && ((f.0, f.2) == (x, y) || (f.0, f.2) == (y, x));
        if s.facts.iter().any(known) || s.paired.contains(&(x, y, splits)) {
            return false;
        }
        if self.flow.laned() && self.linked(s, x, y) {
            return false;
        }
        let same = Fact(x, Cmp::Eq, y);
        if self.flow.halved && self.vain.get(&same).is_some_and(|&n| n >= UNLIKE) {
            return false;
        }
        let mut even = Vec::new();
        let mut moved = false;
        let mut word = 0;
        for (left, right) in self.flow.lists[a].iter().zip(&self.flow.lists[b]) {
            match (*left, *right) {
                (Actual::Slice(m, p, i, l), Actual::Slice(n, q, j, r)) => {
                    moved |= (m, p, i, l) != (n, q, j, r);
                    if self.flow.specs[k].lens.contains(&(word + 2)) {
                        even.push((l, r));
                    }
                    word += 3;
                }
                (Actual::Scalar(x), Actual::Scalar(y)) => {
                    even.push((x, y));
                    word += 1;
                }
                _ => return false,
            }
        }
        even.retain(|(a, b)| a != b);
        if !moved {
            return false;
        }
        let uneven = even
            .iter()
            .find(|&&(a, b)| !self.flow.entails(&s.facts, Fact(b, Cmp::Eq, a)));
        if uneven.is_some() {
            s.paired.insert((x, y, splits));
            return self.stays(s, k, [a, b], same);
        }
        let carry = self.flow.specs[k].carry.clone();
        let zero = self.flow.constant(0);
        let reach = self.flow.specs[k].reach.clone().unwrap_or_default();
        let reach = reach.into_iter().map(|(w, end)| (w, zero, end)).collect();
        let ends = carry.whole.map(|w| w.1).unwrap_or_default();
        s.paired.insert((x, y, splits));
        let near = carry.near.is_some() && !carry.ranges.is_empty();
        let framed = self.flow.framed_here(k, a, &s.facts) || !near && self.supplied(s, k, a);
        let ways = [
            ("near", carry.ranges, Vec::new(), carry.near.is_some()),
            ("same", reach, carry.needs, framed),
            ("whole", Vec::new(), Vec::new(), !ends.is_empty()),
        ];
        let found = ways.into_iter().find_map(|(kind, ranges, needs, ready)| {
            let mark = self.out.len();
            let ranges = match kind {
                "whole" => {
                    let ends = ends.iter().map(|(w, end)| (*w, zero, self.flow.end(end)));
                    ends.collect()
                }
                _ => ranges,
            };
            if !ready || ranges.is_empty() {
                return None;
            }
            let mut names = Vec::new();
            for (word, low, high) in ranges {
                let views = [a, b].map(|l| self.flow.formal_view(l, word).expect("slice view"));
                let span = [low, high].map(|x| self.flow.rebase(x, a, None));
                let name = self.agree(s, views, span);
                let Some(name) = name.filter(|_| self.at_zero(s, views, span)) else {
                    self.out.truncate(mark);
                    return None;
                };
                let tight = self.gaps(&Fact(low, Cmp::Le, high)).is_empty();
                names.push((name, tight));
            }
            Some((kind, names, needs))
        });
        let Some((kind, names, needs)) = found else {
            if self.stays(s, k, [a, b], same) {
                return true;
            }
            *self.vain.entry(same).or_default() += 1;
            return false;
        };
        let own = self.flow.words(a, &plain);
        let far = self.flow.words(b, &plain);
        let def = &self.flow.specs[k];
        let mut args = def
            .order()
            .into_iter()
            .map(|w| own[w].clone())
            .collect::<Vec<_>>();
        let mut mixed = own.clone();
        for w in def.moved() {
            args.push(far[w].clone());
            mixed[w] = far[w].clone();
        }
        let given = args.iter().map(|a| format!(" \"{a}\"")).collect::<String>();
        let nearby = names
            .iter()
            .map(|(n, tight)| match tight {
                true => format!(" | {{ intro; apply {n} >> arith }}"),
                false => format!(
                    " | {{ intro; apply {n} >> arith }} | {{ intro; apply {n} >> {{ diffs; arith }} }}"
                ),
            })
            .chain((!needs.is_empty()).then(|| format!(" | arith | {{ intro; {ARITH} }}")))
            .collect::<String>();
        let rule = format!(
            "apply {}_{kind}{given} >> {{ assumption{nearby} }}",
            def.name
        );
        let [left, middle, right] = [&own, &mixed, &far].map(|w| self.flow.applied(k, w));
        if middle == right {
            self.learn(s, Fact(x, Cmp::Eq, y), &rule);
            return true;
        }
        let near = self.fresh("near");
        self.line(&format!("have {near} \"{left} = {middle}\" {{ {rule} }}"));
        let step = self.fresh("step");
        let equal = self.alike(s, even.into_iter().map(|(a, b)| (b, a)).collect());
        let proof = format!(
            "have {step} \"{middle} = {right}\" {{ {equal} }}; rewrite [{near}]; assumption"
        );
        self.learn(s, Fact(x, Cmp::Eq, y), &proof);
        true
    }

    fn at_zero(&mut self, s: &State, views: [View; 2], [low, high]: [Term; 2]) -> bool {
        let gaps = self.gaps(&Fact(low, Cmp::Le, high));
        let mut loose = Vec::new();
        for (a, b) in gaps {
            let sides = [Fact(b, Cmp::Le, a), Fact(a, Cmp::Lt, b)];
            let decided = sides.iter().any(|&f| self.flow.entails(&s.facts, f));
            if !decided && !loose.contains(&(a, b)) {
                loose.push((a, b));
            }
        }
        let mark = self.out.len();
        loose.into_iter().all(|(a, b)| {
            let mut next = s.clone();
            next.facts.push(Fact(a, Cmp::Lt, b));
            if self.flow.inconsistent(&next.facts) {
                return true;
            }
            let span = [low, high].map(|x| self.gone(x, (a, b)));
            let whole = self
                .flow
                .entails(&next.facts, Fact(span[1], Cmp::Le, span[0]));
            let found = whole || self.agree(&next, views, span).is_some();
            self.out.truncate(mark);
            found
        })
    }

    fn gone(&mut self, x: Term, gap: (Term, Term)) -> Term {
        match self.flow.node(x) {
            Node::Sub(a, b) if (a, b) == gap => self.flow.constant(0),
            Node::Add(a, b) => {
                let [a, b] = [a, b].map(|x| self.gone(x, gap));
                self.flow.term(Node::Add(a, b))
            }
            Node::Mul(a, b) => {
                let [a, b] = [a, b].map(|x| self.gone(x, gap));
                self.flow.term(Node::Mul(a, b))
            }
            _ => x,
        }
    }

    fn stays(&mut self, s: &mut State, k: usize, [a, b]: [usize; 2], same: Fact) -> bool {
        if !self.flow.keeps() {
            return false;
        }
        let lemmas = self.flow.lemmas.iter().enumerate();
        let lemmas = lemmas.filter(|(_, l)| l.joins.is_none());
        let lemmas = lemmas.filter_map(|(i, l)| Some((l.keeps.filter(|w| w.0 == k)?.1, i)));
        let lemmas = lemmas.collect::<BTreeMap<_, _>>();
        let (now, far) = (self.flow.lists[a].clone(), self.flow.lists[b].clone());
        let pairs = now.iter().zip(&far).filter_map(|(a, b)| match (a, b) {
            (Actual::Scalar(a), Actual::Scalar(b)) if a != b => Some((*b, *a)),
            _ => None,
        });
        let pairs = pairs.collect::<Vec<_>>();
        let mut even = pairs.iter();
        if !even.all(|&(b, a)| self.flow.entails(&s.facts, Fact(b, Cmp::Eq, a))) {
            return false;
        }
        let differ = |i: &usize| matches!(now[*i], Actual::Slice(..)) && now[*i] != far[*i];
        let mut order = (0..now.len()).filter(differ).collect::<Vec<_>>();
        if order.iter().any(|i| !lemmas.contains_key(i)) {
            return false;
        }
        let ways = if order.len() > 1 { 2 } else { 1 };
        for _ in 0..ways {
            if self.hopped(s, (k, b), (now.clone(), &order), &lemmas, (&pairs, same)) {
                return true;
            }
            order.reverse();
        }
        false
    }

    #[allow(clippy::type_complexity)]
    fn hopped(
        &mut self,
        s: &mut State,
        (k, b): (usize, usize),
        (mut now, order): (Vec<Actual>, &[usize]),
        lemmas: &BTreeMap<usize, usize>,
        (pairs, same): (&[(Term, Term)], Fact),
    ) -> bool {
        let far = self.flow.lists[b].clone();
        let (mark, mut rules) = (self.out.len(), Vec::new());
        for &i in order {
            let (Actual::Slice(m, p, x, l), Actual::Slice(n, q, y, r)) = (now[i], far[i]) else {
                continue;
            };
            let index = lemmas[&i];
            let lemma = self.flow.lemmas[index].clone();
            let even = lemma.requires.len() < 2 || self.flow.entails(&s.facts, Fact(l, Cmp::Eq, r));
            let sides = [(now[i], far[i]), (far[i], now[i])];
            let found = sides
                .into_iter()
                .enumerate()
                .find_map(|(turned, (own, other))| {
                    let mut args = now.clone();
                    args[i] = own;
                    args.extend([other, Actual::Scalar(self.flow.constant(0))]);
                    let list = self.flow.list(args.clone());
                    let ends = lemma.ensures[0].guards.iter();
                    let ends = ends.map(|g| self.flow.rebase(g.0, list, None));
                    let ends = ends.collect::<Vec<_>>();
                    let above = |&end: &Term| {
                        let mut all = ends.iter().filter(|&&x| x != end);
                        all.all(|&x| self.flow.entails(&s.facts, Fact(x, Cmp::Le, end)))
                    };
                    let end = ends.iter().copied().find(above)?;
                    args.pop();
                    args.push(Actual::Scalar(end));
                    Some((turned == 1, end, self.flow.list(args)))
                });
            let Some((turned, end, own)) = found.filter(|_| even) else {
                s.paired.retain(|p| (p.0, p.1) != (same.0, same.2));
                self.out.truncate(mark);
                return false;
            };
            let zero = self.flow.constant(0);
            let mut views = [(m, p, x, l), (n, q, y, r)];
            if turned {
                views.reverse();
            }
            let near = match self.flow.node(lemma.requires[0].goal.0) {
                Node::Load(.., size) if size != Size::Byte => {
                    self.agreed(s, views, [zero, end], size)
                }
                _ => self.agree(s, views, [zero, end]),
            };
            let Some(near) = near else {
                self.out.truncate(mark);
                return false;
            };
            let before = self.flow.list(now.clone());
            now[i] = far[i];
            let after = self.flow.list(now.clone());
            let sides = [before, after].map(|list| {
                let words = self.flow.words(list, &plain);
                self.flow.applied(k, &words)
            });
            let given = self.flow.words(own, &plain).into_iter();
            let given = given.map(|w| format!(" \"{w}\"")).collect::<String>();
            let name = self.fresh("stay");
            let apply = format!(
                "apply {}_0 \"h\"{given} >> {{ assumption | arith | {{ intro; apply {near} >> arith }} }}",
                lemma.name
            );
            let proof = match turned {
                true => format!(
                    "have back \"{} = {}\" {{ {apply} }}; rewrite [back, reflexive]",
                    sides[1], sides[0]
                ),
                false => apply,
            };
            self.line(&format!(
                "have {name} \"{} = {}\" {{ {proof} }}",
                sides[0], sides[1]
            ));
            rules.push(name);
        }
        if !pairs.is_empty() {
            let list = self.flow.list(now);
            let sides = [list, b].map(|list| {
                let words = self.flow.words(list, &plain);
                self.flow.applied(k, &words)
            });
            let equal = self.alike(s, pairs.to_vec());
            let name = self.fresh("stay");
            let text = format!("have {name} \"{} = {}\" {{ {equal} }}", sides[0], sides[1]);
            self.line(&text);
            rules.push(name);
        }
        let rules = rules.join(", ");
        let proof = format!("rewrite [{rules}] >> {{ assumption | rewrite [reflexive] }}");
        self.learn(s, same, &proof);
        true
    }

    fn supplied(&mut self, s: &State, k: usize, list: usize) -> bool {
        if self.flow.specs[k].reach.is_none() {
            return false;
        }
        let mark = self.out.len();
        for need in self.flow.wanting(k, list, &s.facts) {
            if !self.supply(s, &need) {
                self.out.truncate(mark);
                return false;
            }
        }
        true
    }

    fn ordered(&self, s: &State, need: &Claim) -> bool {
        let ends = need.bound.map(|(_, low, high)| Fact(low, Cmp::Lt, high));
        let parts = ends.iter().chain(&need.guards).chain([&need.goal]);
        let mut gaps = parts.flat_map(|f| self.gaps(f));
        gaps.all(|(a, b)| self.flow.entails(&s.facts, Fact(b, Cmp::Le, a)))
    }

    fn supply(&mut self, s: &State, need: &Claim) -> bool {
        if !self.ordered(s, need) {
            return false;
        }
        let name = self.fresh("need");
        let text = self.flow.announce(need, &plain);
        self.line(&format!("have {name} \"{text}\""));
        self.line("{ intro");
        let part = self.fresh("part");
        let text = self.state(need.goal);
        self.line(&format!("have {part} \"{text}\""));
        self.line("{");
        let mut next = s.clone();
        next.nested = true;
        next.inside = true;
        if let Some((p, low, high)) = need.bound {
            let x = self.flow.term(Node::Param(p));
            next.facts
                .extend([Fact(low, Cmp::Le, x), Fact(x, Cmp::Lt, high)]);
        }
        next.facts.extend(&need.guards);
        let (limit, steps, mark) = (self.limit, self.steps, self.out.len());
        self.limit = (steps + CUT).min(limit);
        let few = self.about(&next, need);
        let found = self.aside(few, need.goal) || {
            self.steps = steps;
            self.out.truncate(mark);
            self.patiently(next, need.goal)
        };
        self.limit = limit;
        if !found {
            self.steps = steps;
            return false;
        }
        self.line("}");
        self.line("assumption }");
        true
    }

    fn patiently(&mut self, s: State, goal: Fact) -> bool {
        if self.vain.get(&goal).is_some_and(|&n| n >= VAIN) {
            return false;
        }
        let most = self.most;
        self.most = most.min(self.flow.work.get() + NEED);
        let found = self.aside(s, goal);
        self.most = most;
        if !found {
            *self.vain.entry(goal).or_default() += 1;
        }
        found
    }

    fn about(&mut self, s: &State, need: &Claim) -> State {
        let mut named = Vec::new();
        for f in need.guards.iter().chain([&need.goal]) {
            self.flow.subterms(f.0, &mut named);
            self.flow.subterms(f.2, &mut named);
        }
        if let Some((_, low, high)) = need.bound {
            self.flow.subterms(low, &mut named);
            self.flow.subterms(high, &mut named);
        }
        let named = named.into_iter().collect::<BTreeSet<_>>();
        let mut few = s.clone();
        few.rules.clear();
        few.cases.clear();
        few.facts.retain(|f| {
            let mut own = Vec::new();
            self.flow.subterms(f.0, &mut own);
            self.flow.subterms(f.2, &mut own);
            let plain = |&x: &Term| self.flow.number(x).is_some() || named.contains(&x);
            let leaf = |x: &Term| {
                let node = self.flow.node(*x);
                matches!(node, Node::Add(..) | Node::Mul(..) | Node::Sub(..))
            };
            own.iter().all(|x| plain(x) || leaf(x))
        });
        few
    }

    fn cleaves(
        &mut self,
        s: &State,
        views: [View; 2],
        [low, high]: [Term; 2],
    ) -> Option<Option<Vec<Fact>>> {
        let [(first, region, start, _), (last, other, begin, _)] = views;
        if (region, start) != (other, begin) {
            return None;
        }
        let mut found = None;
        for (mut at, to) in [(first, last), (last, first)] {
            let mut writes = Vec::new();
            while at != to {
                let Node::Store(before, place, index, _, size) = self.flow.node(at) else {
                    break;
                };
                if place.0 != region.0 {
                    break;
                }
                writes.push((index, size));
                at = before;
            }
            if at == to {
                found = Some(writes);
                break;
            }
        }
        let from = match self.flow.number(low) {
            Some(0) => start,
            _ => self.flow.term(Node::Add(start, low)),
        };
        let to = self.flow.term(Node::Add(start, high));
        let mut out = Vec::new();
        for (index, size) in found? {
            let width = self.flow.constant(size.bytes());
            let end = self.flow.term(Node::Add(index, width));
            let ways = [Fact(to, Cmp::Le, index), Fact(end, Cmp::Le, from)];
            match ways.into_iter().find(|&f| self.flow.entails(&s.facts, f)) {
                Some(apart) => out.push(apart),
                None => {
                    let known = [Fact(index, Cmp::Ne, from), Fact(from, Cmp::Ne, index)];
                    let known = known.iter().any(|f| s.facts.contains(f));
                    return (!known).then_some(None);
                }
            }
        }
        Some(Some(out))
    }

    fn matching(&mut self, s: &State, cells: Vec<Term>) -> bool {
        let views = cells.into_iter().map(|x| match self.flow.node(x) {
            Node::Load(memory, region, index, size) => {
                let width = self.flow.constant(size.bytes());
                (memory, region, index, width)
            }
            _ => unreachable!("an element"),
        });
        let views = views.collect::<Vec<_>>();
        let zero = self.flow.constant(0);
        let found = self.agree(s, [views[0], views[1]], [zero, views[0].3]);
        found.is_some_and(|_| {
            self.line("apply load_match >> assumption");
            true
        })
    }

    fn agree(&mut self, s: &State, views: [View; 2], [low, high]: [Term; 2]) -> Option<String> {
        if self.flow.laned() {
            if let Some(apart) = self.cleaves(s, views, [low, high]) {
                let facts = apart?;
                let mark = (self.out.len(), self.steps);
                let mut near = s.clone();
                near.facts.clear();
                near.rules.clear();
                near.cases.clear();
                for fact in facts {
                    self.learn(&mut near, fact, ARITH);
                }
                if let Some(name) = self.agreed(&near, views, [low, high], Size::Byte) {
                    return Some(name);
                }
                self.out.truncate(mark.0);
                self.steps = mark.1;
            }
        }
        self.agreed(s, views, [low, high], Size::Byte)
    }

    fn agreed(
        &mut self,
        s: &State,
        views: [View; 2],
        [low, high]: [Term; 2],
        size: Size,
    ) -> Option<String> {
        let p = self.flow.params;
        self.flow.params += 1;
        let j = self.flow.term(Node::Param(p));
        let v = self.flow.show(j, &plain);
        let mut sides = Vec::new();
        let mut cells = Vec::new();
        let mut flat = Vec::new();
        let stride = self.flow.constant(size.bytes());
        let (step, read, mark) = match size {
            Size::Byte => (j, String::new(), v.clone()),
            _ => {
                let step = self.flow.term(Node::Mul(j, stride));
                let n = size.bytes();
                (step, format!("load {n} "), format!("{v} * {n}"))
            }
        };
        for (memory, region, start, _) in views {
            let index = self.flow.term(Node::Add(start, step));
            cells.push(self.flow.term(Node::Load(memory, region, index, size)));
            let heap = self.flow.heap(memory, region, &plain);
            let from = self.flow.place(region, start, &plain);
            sides.push(format!("{read}{heap} ({from} + {mark})"));
            if self.flow.number(start) != Some(0) {
                let spot = self.flow.place(region, index, &plain);
                flat.push(format!("({from} + {mark}) = {spot}"));
            }
        }
        let name = self.fresh("agree");
        let end = self.flow.show(high, &plain);
        let from = match self.flow.number(low) {
            Some(0) => String::new(),
            _ => format!("{} <= {v} ==> ", self.flow.show(low, &plain)),
        };
        self.line(&format!(
            "have {name} \"!{v}. {from}{v} < {end} ==> {} = {}\"",
            sides[0], sides[1]
        ));
        self.line("{ intro");
        let goal = Fact(cells[0], Cmp::Eq, cells[1]);
        let part = self.fresh("part");
        let text = self.state(goal);
        self.line(&format!("have {part} \"{text}\""));
        self.line("{");
        let mut next = s.clone();
        next.nested = true;
        next.inside = true;
        if self.flow.number(low) != Some(0) {
            next.facts.push(Fact(low, Cmp::Le, j));
        }
        next.facts.push(Fact(j, Cmp::Lt, high));
        let (limit, steps) = (self.limit, self.steps);
        self.limit = (steps + CUT).min(limit);
        let mark = self.out.len();
        let found = self.aside(next.clone(), goal) || {
            self.steps = steps;
            self.out.truncate(mark);
            size != Size::Byte && self.matching(&next, cells)
        };
        self.limit = limit;
        if !found {
            self.steps = steps;
            return None;
        }
        self.line("}");
        let mut names = Vec::new();
        for text in flat {
            let name = self.fresh("flat");
            self.line(&format!("have {name} \"{text}\" {{ arith }}"));
            names.push(name);
        }
        self.line(&match names.is_empty() {
            true => "assumption }".to_string(),
            false => format!(
                "{{ assumption | {{ rewrite [{}]; assumption }} }} }}",
                names.join(", ")
            ),
        });
        Some(name)
    }
}

fn flat<'a>(paths: &'a [Path], out: &mut Vec<&'a Path>) {
    for path in paths {
        match path.inner.as_slice() {
            [only] if path.facts.is_empty() && path.claims.is_empty() => flat(only, out),
            _ => out.push(path),
        }
    }
}
