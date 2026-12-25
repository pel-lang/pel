use super::emit::{Choice, Segment};
use super::*;
use crate::arm::scalar::{At, Scalar, Second};
use crate::arm::{Insn, Reg};

use crate::parse::{Condition, Expr, Function, Guard, Line, Stmt};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::OnceLock;

const HALF: u64 = 1 << 32;

type State = BTreeMap<Reg, Term>;

static GIVEN: OnceLock<Vec<u8>> = OnceLock::new();
static TURNED: AtomicUsize = AtomicUsize::new(0);
static RAW: AtomicBool = AtomicBool::new(false);
static REACHED: AtomicUsize = AtomicUsize::new(0);

pub fn give(bytes: Vec<u8>) {
    GIVEN.get_or_init(|| bytes);
}

pub fn unreduced() {
    RAW.store(true, Ordering::Relaxed);
}

pub(crate) fn raw() -> bool {
    RAW.load(Ordering::Relaxed)
}

pub const SHAPES: usize = 3;

pub fn turn(shape: usize) {
    TURNED.store(shape, Ordering::Relaxed);
}

pub fn reached() -> usize {
    REACHED.swap(0, Ordering::Relaxed)
}

pub(super) fn turned(function: &mut Function) {
    match TURNED.load(Ordering::Relaxed) {
        0 => {}
        1 => turn_all(&mut function.body, &foot),
        _ => turn_all(&mut function.body, &ahead),
    }
}

type Shape = dyn Fn(usize, Condition, Condition, Vec<Line>, Option<Stmt>) -> Stmt;

fn turn_all(lines: &mut [Line], shape: &Shape) {
    for Line(line, stmt) in lines {
        match stmt {
            Stmt::If(_, yes, no) => {
                turn_all(yes, shape);
                turn_all(no, shape);
            }
            Stmt::While(test, body) => {
                turn_all(body, shape);
                if !leaves(body) {
                    let (test, body) = (test.clone(), std::mem::take(body));
                    *stmt = shape(*line, test.clone(), test, body, None);
                }
            }
            Stmt::For(var, low, high, body) => {
                turn_all(body, shape);
                if !leaves(body) {
                    let own = Expr::Name(var.clone());
                    let first = Condition(low.clone(), Cmp::Lt, high.clone());
                    let test = Condition(own.clone(), Cmp::Lt, high.clone());
                    let next = Expr::Plus(own.into(), Expr::Num(1).into());
                    let mut body = std::mem::take(body);
                    body.push(Line(*line, Stmt::Set(var.clone(), next)));
                    let start = Stmt::Let(var.clone(), low.clone(), true, None);
                    *stmt = shape(*line, first, test, body, Some(start));
                }
            }
            _ => {}
        }
    }
}

fn ahead(
    line: usize,
    first: Condition,
    test: Condition,
    mut body: Vec<Line>,
    start: Option<Stmt>,
) -> Stmt {
    let mut turn = crate::parse::turn::copied(&body);
    if matches!(turn.first(), Some(Line(_, Stmt::Invariant(_)))) {
        turn.remove(0);
    }
    if let (Some(_), Condition(own, Cmp::Lt, high)) = (&start, &test) {
        let most = Condition(own.clone(), Cmp::Le, high.clone());
        let most = (line, plainly(&most));
        match body.first_mut() {
            Some(Line(_, Stmt::Invariant(all))) => all.push(most),
            _ => body.insert(0, Line(line, Stmt::Invariant(vec![most]))),
        }
    }
    let start = start.into_iter().map(|s| Line(line, s));
    let inner = start.chain(turn);
    let inner = inner.chain([Line(line, Stmt::While(test, body))]);
    Stmt::If(Guard::Test(line, first), inner.collect(), Vec::new())
}

fn foot(
    line: usize,
    first: Condition,
    test: Condition,
    mut body: Vec<Line>,
    start: Option<Stmt>,
) -> Stmt {
    let mut all = match body.first() {
        Some(Line(_, Stmt::Invariant(all))) => all.clone(),
        _ => Vec::new(),
    };
    if !all.is_empty() {
        body.remove(0);
    }
    let stated = all.iter().map(|c| c.1.clone()).collect();
    all.push((line, plainly(&test)));
    body.insert(0, Line(line, Stmt::Invariant(all)));
    body.push(Line(line, Stmt::State(stated)));
    let stop = vec![Line(line, Stmt::Break)];
    let again = Guard::Test(line, test.clone());
    body.push(Line(line, Stmt::If(again, Vec::new(), stop)));
    let inner = start.into_iter().chain([Stmt::While(test, body)]);
    let inner = inner.map(|s| Line(line, s)).collect();
    Stmt::If(Guard::Test(line, first), inner, Vec::new())
}

fn plainly(test: &crate::parse::Condition) -> crate::parse::Claim {
    crate::parse::Claim {
        range: None,
        guards: Vec::new(),
        goal: test.clone(),
    }
}

fn leaves(lines: &[Line]) -> bool {
    lines.iter().any(|l| match &l.1 {
        Stmt::Continue => true,
        Stmt::If(_, yes, no) => leaves(yes) || leaves(no),
        _ => false,
    })
}

pub fn given() -> Option<&'static [u8]> {
    GIVEN.get().map(Vec::as_slice)
}

struct Walk<'a> {
    flow: &'a mut Flow,
    law: &'a Declaration,
    code: &'a [Insn],
    steps: &'a [Scalar],
    paces: &'a BTreeMap<Reg, i64>,
    live: &'a [BTreeSet<Reg>],
    heads: BTreeSet<usize>,
    raws: &'a BTreeMap<Term, (Term, u64)>,
    at: BTreeMap<usize, usize>,
    segments: BTreeMap<usize, Segment>,
    links: BTreeMap<usize, State>,
    arms: BTreeSet<usize>,
    made: BTreeMap<usize, Term>,
    passed: BTreeSet<usize>,
    plan: BTreeMap<usize, Vec<Term>>,
    known: Vec<Fact>,
    open: Vec<(usize, usize, State)>,
}

struct Stop {
    at: usize,
    state: State,
    flags: Option<Flags>,
}

#[derive(Clone, Copy)]
struct Flags {
    a: Term,
    b: Term,
    ordered: bool,
    wide: bool,
}

pub(super) fn adopt(part: &mut Part, bytes: &[u8]) -> Result<(), String> {
    let words = bytes
        .chunks(4)
        .map(|w| w.try_into().map(u32::from_le_bytes));
    let code = words
        .enumerate()
        .map(|(i, word)| {
            let word = word.map_err(|_| "the code does not end with a whole word".to_string())?;
            let op = Insn::read(word).filter(|op| op.scalar().is_some());
            op.ok_or_else(|| format!("the word {word:08x} at byte {} {}", 4 * i, kind(word)))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let steps = code.iter().map(|op| op.scalar());
    let steps = steps.collect::<Option<Vec<_>>>();
    let steps = steps.ok_or("a word has no reading here".to_string())?;
    let kept = |r: &Reg| (18..31).contains(r);
    let writes = steps
        .iter()
        .map(|step| step.written().into_iter().find(kept));
    if let Some((at, r)) = writes.enumerate().find_map(|(i, r)| Some((4 * i, r?))) {
        return Err(format!(
            "the code writes register {r} at byte {at}, and a proved function leaves registers 18 to 30 as they were"
        ));
    }
    let heads = heads(&steps);
    let paces = paces(&steps);
    let mut start = State::new();
    for (&x, &r) in &part.code.segments[&part.flow.order[0]].entry {
        start.insert(r, x);
    }
    for slot in 0..part.law.signature.slots().min(crate::model::DIRECT) {
        let own = part.flow.term(Node::Arg(slot));
        start.entry(slot as Reg).or_insert(own);
    }
    if steps.iter().any(|s| matches!(s, Scalar::Choice(..))) {
        part.flow.untangled();
    }
    let mut raws = BTreeMap::new();
    if raw() {
        for (r, bits) in crate::narrow::small(&part.law.signature) {
            let p = part.flow.params;
            part.flow.params += 1;
            let first = part.flow.order[0];
            let x = part.flow.term(Node::Param(p));
            let own = part.flow.term(Node::Arg(usize::from(r)));
            let size = part.flow.constant(1 << bits);
            let low = part.flow.term(Node::Mod(x, size));
            let most = part.flow.constant(u64::MAX);
            let block = &mut part.flow.blocks[first];
            block.params.push(p);
            block.inferred.push(Fact(low, Cmp::Eq, own));
            block.inferred.push(Fact(x, Cmp::Le, most));
            part.code.raw.push((p, r, bits));
            raws.insert(x, (own, 1 << bits));
            start.insert(r, x);
        }
    }
    let live = live(&steps);
    let mut guesses = vec![Vec::new()];
    let mut tried = 0;
    let mut last = (0, "the code has no reading".to_string());
    while let Some(guess) = guesses.pop() {
        tried += 1;
        if tried > 20_000 {
            break;
        }
        let mut walk = Walk {
            flow: &mut part.flow,
            law: &part.law,
            code: &code,
            steps: &steps,
            paces: &paces,
            live: &live,
            heads: heads.clone(),
            raws: &raws,
            at: BTreeMap::new(),
            segments: BTreeMap::new(),
            links: BTreeMap::new(),
            arms: BTreeSet::new(),
            made: BTreeMap::new(),
            passed: BTreeSet::new(),
            plan: BTreeMap::new(),
            known: Vec::new(),
            open: Vec::new(),
        };
        match walk.whole(start.clone(), &guess) {
            Ok(()) => {
                REACHED.store(usize::MAX, Ordering::Relaxed);
                let segments = walk.segments;
                let order = part.flow.order.clone();
                part.code.segments = order
                    .iter()
                    .map(|k| (*k, segments.get(k).cloned().unwrap_or_default()))
                    .collect();
                part.code.placed.clone_from(&order);
                part.code.dead = order
                    .into_iter()
                    .filter(|k| !segments.contains_key(k))
                    .collect();
                part.code
                    .touched
                    .extend(code.iter().flat_map(|op| op.written()));
                part.code.size = 4 * code.len();
                part.code.flat = code;
                return Ok(());
            }
            Err(Wrong::More(n)) => {
                for i in (0..n).rev() {
                    let mut next = guess.clone();
                    next.push(i);
                    guesses.push(next);
                }
            }
            Err(Wrong::Not(text)) => {
                let all = walk.segments.values();
                let far = all.map(|s| s.code.len()).sum::<usize>() + walk.at.len();
                if far > last.0 {
                    last = (far, text);
                }
            }
        }
    }
    REACHED.fetch_max(last.0, Ordering::Relaxed);
    Err(last.1)
}

fn kind(word: u32) -> &'static str {
    let field = |from: u32, bits: u32| word >> from & ((1 << bits) - 1);
    let memory = field(27, 1) == 1 && field(25, 1) == 0;
    let sum = field(24, 5) == 0b10001;
    let call = field(26, 6) == 0b100101 || word & 0xffff_fc1f == 0xd63f_0000;
    if call {
        "is a call"
    } else if field(24, 5) == 0b10000 {
        "takes an address outside of the code"
    } else if field(25, 3) == 0b111 || memory && field(26, 1) == 1 {
        "uses a vector or float register"
    } else if (memory || sum) && field(5, 5) == 31 || sum && field(29, 1) == 0 && field(0, 5) == 31
    {
        "uses the stack"
    } else {
        "has no reading here"
    }
}

impl Flow {
    fn untangled(&mut self) {
        for k in self.order.clone() {
            let End::Branch(fact, yes, no) = self.blocks[k].end else {
                continue;
            };
            let mut ends = [(yes, fact), (no, fact.invert())];
            for (to, via) in &mut ends {
                if self.blocks[*to].entries.len() < 2 || self.repeats(*to) {
                    continue;
                }
                let own = self.fork(Some(k), Some(*via), k);
                self.blocks[own].line = self.blocks[k].line;
                self.blocks[own].memory = self.blocks[k].left;
                self.blocks[own].left = self.blocks[k].left;
                self.blocks[own].entries = vec![k];
                self.blocks[own].end = End::Jump(*to, Vec::new());
                for from in &mut self.blocks[*to].entries {
                    if *from == k {
                        *from = own;
                    }
                }
                let at = self.order.iter().position(|b| *b == k);
                self.order.insert(at.map_or(0, |at| at + 1), own);
                *to = own;
            }
            self.blocks[k].end = End::Branch(fact, ends[0].0, ends[1].0);
        }
    }
}

enum Wrong {
    More(usize),
    Not(String),
}

impl From<String> for Wrong {
    fn from(text: String) -> Self {
        Self::Not(text)
    }
}

fn lands(steps: &[Scalar], at: usize) -> Option<(usize, bool)> {
    let step = steps[at];
    let inside = |&(to, always): &(usize, bool)| always || to < steps.len();
    step.lands(at).filter(|_| !step.step()).filter(inside)
}

fn nexts(steps: &[Scalar], i: usize) -> impl Iterator<Item = usize> {
    let step = steps[i];
    let (far, near) = match lands(steps, i) {
        Some((to, always)) => (Some(to), !always),
        None => (None, step != Scalar::Ret),
    };
    let size = steps.len();
    let all = far.into_iter().chain(near.then_some(i + 1));
    all.filter(move |to| *to < size)
}

fn behind(steps: &[Scalar], from: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut open = vec![from];
    while let Some(i) = open.pop() {
        open.extend(nexts(steps, i).filter(|to| seen.insert(*to)));
    }
    seen
}

fn heads(steps: &[Scalar]) -> BTreeSet<usize> {
    let all = (0..steps.len()).map(|i| behind(steps, i));
    let all = all.collect::<Vec<_>>();
    let mut out = BTreeSet::new();
    for i in 0..steps.len() {
        out.extend(nexts(steps, i).filter(|to| all[*to].contains(to) && !all[*to].contains(&i)));
    }
    out
}

fn paces(steps: &[Scalar]) -> BTreeMap<Reg, i64> {
    let mut all = BTreeMap::<Reg, Vec<Option<i64>>>::new();
    for step in steps {
        let pace = step.pace();
        for r in step.written() {
            let own = pace.filter(|p| p.0 == r).map(|p| p.1);
            all.entry(r).or_default().push(own);
        }
    }
    let all = all.into_iter().filter_map(|(r, ways)| {
        let mut ways = ways.into_iter().flatten();
        let first = ways.next()?;
        ways.all(|k| k == first).then_some((r, first))
    });
    all.collect()
}

fn live(steps: &[Scalar]) -> Vec<BTreeSet<Reg>> {
    let mut out = vec![BTreeSet::new(); steps.len()];
    loop {
        let mut altered = false;
        for i in (0..steps.len()).rev() {
            let step = steps[i];
            let mut now = BTreeSet::new();
            let mut nexts = Vec::new();
            match lands(steps, i) {
                _ if step == Scalar::Ret => {
                    now.insert(0);
                }
                Some((to, always)) => {
                    nexts.push(to);
                    if !always {
                        nexts.push(i + 1);
                    }
                }
                None => nexts.push(i + 1),
            }
            for to in nexts.into_iter().filter(|&to| to < steps.len()) {
                now.extend(out[to].iter().copied());
            }
            for r in step.written() {
                now.remove(&r);
            }
            now.extend(step.used());
            if now != out[i] {
                out[i] = now;
                altered = true;
            }
        }
        if !altered {
            return out;
        }
    }
}

impl Walk<'_> {
    fn whole(&mut self, start: State, guess: &[usize]) -> Result<(), Wrong> {
        let mut left = guess.iter().copied();
        self.open.push((self.flow.order[0], 0, start));
        while let Some((k, at, state)) = self.open.pop() {
            let Some(needed) = self.live.get(at) else {
                return Err(Wrong::Not("the code runs over its end".into()));
            };
            let state = state.into_iter().filter(|e| needed.contains(&e.0));
            self.block(k, at, state.collect(), &mut left)?;
        }
        Ok(())
    }

    fn block(
        &mut self,
        k: usize,
        at: usize,
        state: State,
        guess: &mut impl Iterator<Item = usize>,
    ) -> Result<(), Wrong> {
        if let Some(&old) = self.at.get(&k) {
            return match old == at {
                true => Err(Wrong::Not(
                    "the code joins two ways that the source keeps apart".into(),
                )),
                false => Err(Wrong::Not(
                    "the code has one step of the source at two places".into(),
                )),
            };
        }
        self.at.insert(k, at);
        let mut segment = Segment {
            offset: 4 * at,
            ..Segment::default()
        };
        let end = self.flow.blocks[k].end.clone();
        let choice = self.flow.joined(k);
        let memory = self.flow.blocks[k].memory;
        self.known = self.flow.globals.clone();
        self.known.extend(self.flow.facts_after(k));
        let most = self.flow.constant(u64::MAX);
        for i in 0..self.law.signature.slots() {
            let own = self.flow.term(Node::Arg(i));
            self.known.push(Fact(own, Cmp::Le, most));
        }
        let mut terms = Vec::new();
        for Fact(a, _, b) in self.known.clone() {
            self.flow.subterms(a, &mut terms);
            self.flow.subterms(b, &mut terms);
        }
        terms.retain(|x| matches!(self.flow.node(*x), Node::Div(..) | Node::Mod(..)));
        terms.sort_unstable();
        terms.dedup();
        for x in terms {
            let all = self.flow.axioms(x, false).into_iter();
            let all = all.filter(|a| a.guards.is_empty()).map(|a| a.fact);
            self.known.extend(all);
        }
        let mut state = state;
        for x in state.values_mut() {
            *x = self.settled(*x);
        }
        segment.entry = state.iter().map(|(&r, &x)| (x, r)).collect();
        segment.seats = state.iter().map(|(&r, &x)| (r, x)).collect();
        match end {
            End::Return(..) => {
                let stop = self.run(at, state, memory, |i, step| i > at && step == Scalar::Ret)?;
                if self.code.get(stop.at) != Some(&Insn::Ret) {
                    return Err(Wrong::Not("a branch before the return".into()));
                }
                segment.code = self.code[at..=stop.at].to_vec();
            }
            End::Jump(to, _) => {
                let placed = self.at.get(&to).copied();
                let header = self.flow.repeats(to);
                let heads = self.heads.clone();
                let joints = match placed.is_none() && !header && self.arms.contains(&k) {
                    true => self.joints(at),
                    false => Vec::new(),
                };
                let joint = match joints.len() {
                    0 | 1 => joints.first().copied(),
                    n => Some(joints[guess.next().ok_or(Wrong::More(n))?]),
                };
                let mut stop = self.run(at, state, memory, |i, _| match placed.or(joint) {
                    Some(to) => i == to,
                    None => !header || heads.contains(&i),
                })?;
                segment.code = self.code[at..stop.at].to_vec();
                if let Some((next, true)) =
                    lands(self.steps, stop.at).filter(|_| placed != Some(stop.at))
                {
                    segment.code.push(self.code[stop.at]);
                    stop.at = next;
                }
                self.cross(k, to, stop, guess)?;
            }
            End::Branch(fact, yes, no) => {
                let known = self.known.clone();
                let sure = [(fact, yes), (fact.invert(), no)];
                let sure = sure.into_iter().find(|s| self.flow.entails(&known, s.0));
                if let Some((_, to)) = sure {
                    segment.sure = Some(to);
                    self.open.push((to, at, state));
                } else {
                    let before = segment.clone();
                    let ways = (fact, yes, no);
                    match self.taken(at, &state, memory, ways, choice, &mut segment) {
                        Ok(all) => self.open.extend(all),
                        Err(_) if self.chooses(at) => {
                            segment = before;
                            self.arms.extend([yes, no]);
                            self.open.push((no, at, state.clone()));
                            self.open.push((yes, at, state));
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
            _ => return Err(Wrong::Not("a call has no reading here".into())),
        }
        let own = at..at + segment.code.len();
        let made = self.made.iter().filter(|e| own.contains(e.0));
        segment.made = made.map(|(&i, &x)| (i - at, x)).collect();
        let around = |x: Term| {
            matches!(
                self.flow.node(x),
                Node::Wrap(_) | Node::Mod(..) | Node::Bits(Logic::Minus, ..)
            )
        };
        let sums = segment.made.iter().filter(|(&i, &x)| {
            use Insn::{Add, Addi, Mul, Sub, Subi};
            let op = segment.code.get(i);
            matches!(op, Some(Add(..) | Addi(..) | Mul(..) | Sub(..) | Subi(..))) && around(x)
        });
        segment.wraps = sums.map(|(&i, _)| i).collect();
        let passed = self.passed.iter().filter(|i| own.contains(i));
        segment.passed = passed.map(|i| i - at).collect();
        let plan = self.plan.iter().filter(|e| own.contains(e.0));
        segment.plan = plan.map(|(&i, all)| (i - at, all.clone())).collect();
        self.segments.insert(k, segment);
        Ok(())
    }

    fn chooses(&self, at: usize) -> bool {
        let straight = (at..self.steps.len())
            .take_while(|&i| self.steps[i] != Scalar::Ret && lands(self.steps, i).is_none());
        let mut straight = straight.map(|i| self.steps[i]);
        straight.any(|step| matches!(step, Scalar::Choice(..)))
    }

    fn joints(&self, at: usize) -> Vec<usize> {
        let straight = (at..self.steps.len())
            .take_while(|&i| self.steps[i] != Scalar::Ret && lands(self.steps, i).is_none());
        let chosen = straight.filter(|&i| matches!(self.steps[i], Scalar::Choice(..)));
        let mut out = chosen.map(|i| i + 1).collect::<Vec<_>>();
        out.reverse();
        out
    }

    fn taken(
        &mut self,
        at: usize,
        state: &State,
        memory: Option<Term>,
        (fact, yes, no): (Fact, usize, usize),
        choice: Option<Choice>,
        segment: &mut Segment,
    ) -> Result<Vec<(usize, usize, State)>, Wrong> {
        let known = self.known.clone();
        if let Some(choice) = choice.filter(|_| self.offers(at)) {
            let choices = |_, step| matches!(step, Scalar::Choice(..));
            let stop = self.run(at, state.clone(), memory, choices)?;
            let Some(&step @ Scalar::Choice(.., d, _, _)) = self.steps.get(stop.at) else {
                return Err(Wrong::Not("a branch before a choice".into()));
            };
            self.elected(step, &stop, fact, choice.values)?;
            segment.code = self.code[at..=stop.at].to_vec();
            segment.choice = Some(choice);
            segment.jumped = Some(choice.to);
            let mut state = stop.state;
            state.insert(d, choice.own);
            for arm in choice.arms {
                self.segments.insert(
                    arm,
                    Segment {
                        offset: 4 * (stop.at + 1),
                        ..Segment::default()
                    },
                );
            }
            Ok(vec![(choice.to, stop.at + 1, state)])
        } else {
            let stop = self.run(at, state.clone(), memory, |_, _| false)?;
            let step = self.steps[stop.at];
            let (to, always) =
                lands(self.steps, stop.at).ok_or("a return before a branch".to_string())?;
            if always {
                return Err(Wrong::Not("a jump before a branch".into()));
            }
            segment.code = self.code[at..=stop.at].to_vec();
            let test = self.test(step, &stop)?;
            let holds = |a: Fact, b: Fact| {
                let mut all = known.clone();
                all.push(a);
                self.flow.entails(&all, b)
            };
            let (far, near) = if holds(test, fact) && holds(test.invert(), fact.invert()) {
                (yes, no)
            } else if holds(test, fact.invert()) && holds(test.invert(), fact) {
                (no, yes)
            } else {
                return Err(Wrong::Not(format!(
                    "the branch at byte {} does not test what the source tests there",
                    4 * stop.at
                )));
            };
            segment.jumped = Some(far);
            let next = (near, stop.at + 1, stop.state.clone());
            Ok(vec![next, (far, to, stop.state)])
        }
    }

    fn offered(&mut self, step: Scalar, stop: &Stop) -> Result<[Term; 3], String> {
        let Scalar::Choice(wide, not, more, _, pair, _) = step else {
            return Err("a branch before a choice".into());
        };
        let zero = self.flow.constant(0);
        let mut both = [zero; 2];
        for (x, r) in both.iter_mut().zip(pair) {
            if r != 31 {
                *x = self.held(&stop.state, r, stop.at)?;
            }
            *x = self.low(wide, *x);
        }
        let [x, y] = both;
        let one = self.flow.constant(1);
        let other = match (not, more) {
            (false, false) => y,
            (false, true) => {
                let next = self.flow.term(Node::Add(y, one));
                match self.fits(y, u64::MAX - 1) {
                    true if wide => next,
                    _ => self.cut(wide, next),
                }
            }
            (true, false) => {
                let most = self.flow.constant(if wide { u64::MAX } else { HALF - 1 });
                self.flow.term(Node::Sub(most, y))
            }
            _ => return Err("a choice that changes the sign has no reading here".into()),
        };
        Ok([x, y, other])
    }

    fn elected(
        &mut self,
        step: Scalar,
        stop: &Stop,
        fact: Fact,
        values: [Term; 2],
    ) -> Result<(), Wrong> {
        let Scalar::Choice(.., cond) = step else {
            return Err(Wrong::Not("a branch before a choice".into()));
        };
        let test = self.test(Scalar::Test(cond, 4), stop)?;
        let known = self.known.clone();
        let with = |fact| known.iter().copied().chain([fact]).collect::<Vec<_>>();
        let holds = |a: Fact, b: Fact| self.flow.entails(&with(a), b);
        let mut turned = None;
        if holds(test, fact) && holds(test.invert(), fact.invert()) {
            turned = Some(false);
        } else if holds(test, fact.invert()) && holds(test.invert(), fact) {
            turned = Some(true);
        }
        let [x, y, other] = self.offered(step, stop)?;
        let fits = |turned: bool| {
            let [first, second] = values;
            let (yes, no) = if turned {
                (second, first)
            } else {
                (first, second)
            };
            let mut all = [(x, yes, test), (other, no, test.invert())].into_iter();
            all.all(|(have, want, fact)| {
                have == want || self.flow.entails(&with(fact), Fact(have, Cmp::Eq, want))
            })
        };
        let mut ways = turned.map_or(vec![false, true], |turned| vec![turned]);
        ways.retain(|&turned| fits(turned));
        let Some(&turned) = ways.first() else {
            return Err(Wrong::Not(format!(
                "the choice at byte {} takes other values than the source",
                4 * stop.at
            )));
        };
        let turned = self.flow.constant(turned.into());
        self.plan.insert(stop.at, vec![x, y, other, turned]);
        Ok(())
    }

    fn offers(&self, at: usize) -> bool {
        let mut all = self.steps[at..].iter().zip(at..);
        let first = all.find(|(step, i)| {
            matches!(step, Scalar::Choice(..) | Scalar::Ret) || lands(self.steps, *i).is_some()
        });
        matches!(first, Some((Scalar::Choice(..), _)))
    }

    fn test(&mut self, step: Scalar, stop: &Stop) -> Result<Fact, String> {
        let zero = self.flow.constant(0);
        let flags = || stop.flags.ok_or("a branch without a compare".to_string());
        Ok(match step {
            Scalar::Zero(wide, not, t, _) => {
                let x = self.held(&stop.state, t, stop.at)?;
                let x = self.low(wide, x);
                self.plan.insert(stop.at, vec![x]);
                Fact(x, if not { Cmp::Ne } else { Cmp::Eq }, zero)
            }
            Scalar::Bit(set, t, bit, _) => {
                let x = self.held(&stop.state, t, stop.at)?;
                let x = self.part(x, bit, 1);
                self.plan.insert(stop.at, vec![x]);
                Fact(x, if set { Cmp::Ne } else { Cmp::Eq }, zero)
            }
            Scalar::Test(cond, _) => {
                let Flags {
                    a,
                    b,
                    ordered,
                    wide,
                } = flags()?;
                let up = |flow: &mut Flow, x| flow.term(Node::Bits(Logic::Flip, x, zero));
                match cond {
                    0 => Fact(a, Cmp::Eq, b),
                    1 => Fact(a, Cmp::Ne, b),
                    2 if ordered => Fact(b, Cmp::Le, a),
                    3 if ordered => Fact(a, Cmp::Lt, b),
                    8 if ordered => Fact(b, Cmp::Lt, a),
                    9 if ordered => Fact(a, Cmp::Le, b),
                    10..14 if ordered && wide => {
                        let (a, b) = (up(self.flow, a), up(self.flow, b));
                        match cond {
                            10 => Fact(b, Cmp::Le, a),
                            11 => Fact(a, Cmp::Lt, b),
                            12 => Fact(b, Cmp::Lt, a),
                            _ => Fact(a, Cmp::Le, b),
                        }
                    }
                    _ => return Err(format!("a test of condition {cond} has no reading here")),
                }
            }
            _ => return Err("an unknown branch".into()),
        })
    }

    fn held(&self, state: &State, r: Reg, at: usize) -> Result<Term, String> {
        let x = state.get(&r).copied();
        x.ok_or(format!(
            "byte {} reads register {r}, which holds no known value",
            4 * at
        ))
    }

    fn top(&self, x: Term) -> u64 {
        match self.flow.node(x) {
            Node::Num(n) => n,
            Node::Load(_, _, _, size) if size.bytes() < 8 => u64::MAX >> (64 - 8 * size.bytes()),
            Node::Mod(a, m) => match self.flow.number(m) {
                Some(m) if m > 0 => self.top(a).min(m - 1),
                _ => u64::MAX,
            },
            Node::Div(a, d) => match self.flow.number(d) {
                Some(d) if d > 0 => self.top(a) / d,
                _ => self.top(a),
            },
            Node::Add(a, b) => self.top(a).saturating_add(self.top(b)),
            Node::Mul(a, b) => self.top(a).saturating_mul(self.top(b)),
            Node::Sub(a, _) => self.top(a),
            Node::Bits(Logic::And, a, b) => self.top(a).min(self.top(b)),
            Node::Bits(Logic::Or | Logic::Xor, a, b) => {
                let most = self.top(a).max(self.top(b));
                u64::MAX.checked_shr(most.leading_zeros()).unwrap_or(0)
            }
            _ => u64::MAX,
        }
    }

    fn fits(&mut self, x: Term, most: u64) -> bool {
        self.top(x) <= most || {
            let most = self.flow.constant(most);
            self.flow.entails(&self.known, Fact(x, Cmp::Le, most))
        }
    }

    fn known_store(&mut self, node: Node) -> Term {
        let own = self.flow.term(node);
        let Node::Store(from, region, index, value, size) = node else {
            return own;
        };
        let all = (0..self.flow.nodes.len()).map(Term);
        let mut all = all.filter_map(|x| match self.flow.node(x) {
            Node::Store(a, b, i, v, s) if (a, b, s) == (from, region, size) => Some((x, i, v)),
            _ => None,
        });
        let twin = all.find(|&(x, i, v)| x != own && self.alike(i, index) && self.alike(v, value));
        twin.map_or(own, |twin| twin.0)
    }

    fn alike(&self, x: Term, y: Term) -> bool {
        x == y
            || self.flow.entails(&self.known, Fact(x, Cmp::Eq, y))
            || match (self.flow.node(x), self.flow.node(y)) {
                (Node::Div(a, m), Node::Div(b, n)) | (Node::Mod(a, m), Node::Mod(b, n)) => {
                    m == n && self.alike(a, b)
                }
                (Node::Wrap(a), Node::Wrap(b)) => self.alike(a, b),
                _ => false,
            }
    }

    fn low(&mut self, wide: bool, x: Term) -> Term {
        if wide || self.fits(x, HALF - 1) {
            return x;
        }
        self.rest(x, HALF)
    }

    fn rest(&mut self, x: Term, size: u64) -> Term {
        let x = match self.flow.node(x) {
            Node::Mod(a, m) if self.flow.number(m).is_some_and(|m| m % size == 0) => a,
            _ => x,
        };
        let x = match self.raws.get(&x) {
            Some(&(own, all)) if size == all => return own,
            Some(&(own, all)) if size < all => own,
            _ => x,
        };
        let x = match self.flow.node(x) {
            Node::Add(a, c) if self.flow.number(c).is_some_and(|c| c >= size) => {
                let c = self.flow.number(c).unwrap_or(0) % size;
                let c = self.flow.constant(c);
                self.flow.term(Node::Add(a, c))
            }
            _ => x,
        };
        if self.fits(x, size - 1) {
            return x;
        }
        let size = self.flow.constant(size);
        self.flow.term(Node::Mod(x, size))
    }

    fn paired(&mut self, node: fn(Term, Term) -> Node, x: Term, y: Term) -> Term {
        let turned = !self.flow.ids.contains_key(&node(x, y));
        match turned && self.flow.ids.contains_key(&node(y, x)) {
            true => self.flow.term(node(y, x)),
            false => self.flow.term(node(x, y)),
        }
    }

    fn cut(&mut self, wide: bool, x: Term) -> Term {
        match wide {
            true if self.fits(x, u64::MAX) && self.top(x) < u64::MAX => x,
            true if self.exact(x) => x,
            true => self.flow.term(Node::Wrap(x)),
            false => self.low(false, x),
        }
    }

    fn exact(&mut self, x: Term) -> bool {
        let max = self.flow.constant(u64::MAX);
        match self.flow.node(x) {
            Node::Add(a, b) => {
                let rest = self.flow.term(Node::Sub(max, b));
                self.flow.entails(&self.known, Fact(a, Cmp::Le, rest)) || self.inside(x)
            }
            Node::Mul(a, b) => {
                let Some(b) = self.flow.number(b).filter(|b| *b > 0) else {
                    return false;
                };
                let rest = self.flow.constant(u64::MAX / b);
                self.flow.entails(&self.known, Fact(a, Cmp::Le, rest))
            }
            _ => true,
        }
    }

    fn inside(&mut self, x: Term) -> bool {
        let Ok((region, index)) = self.spot(x) else {
            return false;
        };
        let mut placed = self.law.signature.placed();
        let Some(stride) = placed.find(|b| b.region == region).map(|b| b.unit.stride) else {
            return false;
        };
        let (count, stride) = (Node::Arg(region.0 + 1), self.flow.constant(stride));
        let count = self.flow.term(count);
        let room = self.flow.term(Node::Mul(count, stride));
        self.flow.entails(&self.known, Fact(index, Cmp::Le, room))
    }

    fn bounded(&mut self, x: Term) -> Term {
        if self.spot(x).is_err() || self.inside(x) {
            return x;
        }
        self.flow.term(Node::Wrap(x))
    }

    fn stripped(&mut self, x: Term) -> Term {
        match self.flow.node(x) {
            Node::Wrap(y) if self.spot(y).is_ok() => y,
            _ => x,
        }
    }

    fn settled(&mut self, x: Term) -> Term {
        match self.flow.node(x) {
            Node::Wrap(y) if self.inside(y) => y,
            Node::Mod(y, m) => {
                let Some(m) = self.flow.number(m).filter(|m| *m > 0) else {
                    return x;
                };
                if self.fits(y, m - 1) {
                    return y;
                }
                let Node::Add(a, c) = self.flow.node(y) else {
                    return x;
                };
                let Some(c) = self.flow.number(c).filter(|c| *c < m) else {
                    return x;
                };
                let gap = self.flow.constant(m - c);
                let over = self.flow.entails(&self.known, Fact(gap, Cmp::Le, a));
                match over && self.fits(a, m - 1) {
                    true => self.flow.term(Node::Sub(a, gap)),
                    false => x,
                }
            }
            _ => x,
        }
    }

    fn same(&mut self, x: Term, y: Term) -> bool {
        let (x, y) = (self.settled(x), self.settled(y));
        self.alike(x, y)
    }

    fn part(&mut self, x: Term, from: u8, count: u8) -> Term {
        let down = self.flow.constant(1 << from);
        let x = self.flow.term(Node::Div(x, down));
        match count {
            64.. => x,
            _ if self.fits(x, (1 << count) - 1) => x,
            _ => self.rest(x, 1 << count),
        }
    }

    fn times(&mut self, wide: bool, x: Term, by: u8) -> Term {
        let by = self.flow.constant(1 << by);
        let x = self.flow.term(Node::Mul(x, by));
        self.cut(wide, x)
    }

    fn signed(&mut self, x: Term, bits: u8) -> Term {
        if self.fits(x, (1 << (bits - 1)) - 1) {
            return x;
        }
        let bits = self.flow.constant(bits.into());
        self.flow.term(Node::Bits(Logic::Extend, x, bits))
    }

    fn slid(&mut self, wide: bool, x: Term, by: u8) -> Result<Term, String> {
        let half = if wide { 1 << 63 } else { HALF / 2 };
        if self.fits(x, half - 1) {
            return Ok(self.part(x, by, 64));
        }
        if !wide {
            return Err("a signed shift of a half word has no reading here".into());
        }
        let by = self.flow.constant(by.into());
        Ok(self.flow.term(Node::Bits(Logic::Slide, x, by)))
    }

    fn second(
        &mut self,
        wide: bool,
        second: Second,
        place: bool,
        get: &dyn Fn(&Self, Reg) -> Result<Term, String>,
    ) -> Result<Vec<Term>, String> {
        let zero = self.flow.constant(0);
        let own = |walk: &Self, m| if m == 31 { Ok(zero) } else { get(walk, m) };
        Ok(match second {
            Second::Const(k) => {
                let cut = if wide { u64::MAX } else { HALF - 1 };
                vec![self.flow.constant(k & cut)]
            }
            Second::Reg(m, kind, by) => {
                let x = own(self, m)?;
                let x = self.low(wide, x);
                let y = match kind {
                    _ if by == 0 => x,
                    0 => self.times(wide, x, by),
                    1 => self.part(x, by, 64),
                    2 => self.slid(wide, x, by)?,
                    _ => return Err("a turned operand has no reading here".into()),
                };
                vec![y, x]
            }
            Second::Wide(_, _, 1..) if !place => {
                return Err("a shifted wide operand has no reading here".into())
            }
            Second::Wide(m, kind, by) => {
                let x = own(self, m)?;
                let y = match kind {
                    0..=2 => self.part(x, 0, 8 << kind),
                    4..=6 => self.signed(x, 8 << (kind - 4)),
                    _ => x,
                };
                let size = self.flow.constant(1 << by);
                vec![self.flow.term(Node::Mul(y, size)), y, x]
            }
        })
    }

    fn cross(
        &mut self,
        from: usize,
        to: usize,
        stop: Stop,
        guess: &mut impl Iterator<Item = usize>,
    ) -> Result<(), Wrong> {
        let edges = self.flow.edges(to).into_iter();
        let map = edges.filter(|e| e.0 == from).map(|e| e.1).next();
        let map = map.unwrap_or_default();
        if self.at.get(&to).is_some_and(|&at| at != stop.at) {
            return Err(Wrong::Not(
                "the source and the code jump back at different places".into(),
            ));
        }
        if let Some(link) = self.links.get(&to).cloned() {
            for (r, x) in link {
                let want = self.flow.replace(x, &map);
                let have = stop.state.get(&r).copied();
                let same = have.is_some_and(|y| self.same(y, want));
                if !same {
                    return Err(Wrong::Not(format!(
                        "no link of register {r} fits at the head of the loop"
                    )));
                }
            }
            return Ok(());
        }
        let mut state = State::new();
        let known = self.known.clone();
        for (r, x) in stop.state {
            if !self.live.get(stop.at).is_some_and(|l| l.contains(&r)) {
                continue;
            }
            let all = self.readings(stop.at, r, x, &map, &known);
            let i = guess.next().ok_or(Wrong::More(all.len()))?;
            state.insert(r, all[i]);
        }
        self.links.insert(to, state.clone());
        self.open.push((to, stop.at, state));
        Ok(())
    }

    fn altered(&self, head: usize) -> BTreeSet<Reg> {
        let seen = behind(self.steps, head);
        let mut inside = BTreeSet::new();
        loop {
            let more = seen.iter().filter(|i| !inside.contains(*i));
            let more = more
                .filter(|i| nexts(self.steps, **i).any(|to| to == head || inside.contains(&to)));
            let more = more.copied().collect::<Vec<_>>();
            if more.is_empty() {
                let all = inside.into_iter();
                return all.flat_map(|i: usize| self.steps[i].written()).collect();
            }
            inside.extend(more);
        }
    }

    fn readings(
        &mut self,
        at: usize,
        r: Reg,
        x: Term,
        map: &BTreeMap<usize, Term>,
        known: &[Fact],
    ) -> Vec<Term> {
        let mut out = Vec::new();
        let turns = self.altered(at).contains(&r);
        let head = self.heads.contains(&at);
        if !turns && head {
            return vec![x];
        }
        for (&p, &start) in map {
            let own = self.flow.term(Node::Param(p));
            if start == x || self.flow.entails(known, Fact(start, Cmp::Eq, x)) {
                out.push(own);
            }
        }
        if !turns || !head {
            out.push(x);
            return out;
        }
        let pace = self.paces.get(&r).copied();
        for (&p, &start) in map {
            if matches!(self.flow.node(start), Node::Memory | Node::Store(..)) {
                continue;
            }
            let own = self.flow.term(Node::Param(p));
            let ways = match (self.flow.number(start), pace) {
                (Some(0), _) => vec![own],
                (_, Some(_)) => vec![self.flow.term(Node::Sub(own, start))],
                _ => vec![
                    self.flow.term(Node::Sub(start, own)),
                    self.flow.term(Node::Sub(own, start)),
                ],
            };
            for way in ways {
                let size = self.flow.constant(pace.map_or(1, i64::unsigned_abs));
                let way = self.flow.term(Node::Mul(way, size));
                if pace.is_none_or(|k| k > 0) {
                    out.push(self.flow.term(Node::Add(x, way)));
                }
                if pace.is_none_or(|k| k < 0) {
                    out.push(self.flow.term(Node::Sub(x, way)));
                }
            }
        }
        out.push(x);
        for y in out.clone() {
            if y != x && self.spot(y).is_ok() {
                out.push(self.flow.term(Node::Wrap(y)));
            }
        }
        out
    }

    fn run(
        &mut self,
        mut at: usize,
        mut state: State,
        mut memory: Option<Term>,
        done: impl Fn(usize, Scalar) -> bool,
    ) -> Result<Stop, Wrong> {
        let mut flags = None;
        loop {
            let Some(&step) = self.steps.get(at) else {
                return Err(Wrong::Not("the code runs over its end".into()));
            };
            if done(at, step) || step == Scalar::Ret {
                return Ok(Stop { at, state, flags });
            }
            if let Some((_, always)) = lands(self.steps, at) {
                let stop = Stop { at, state, flags };
                if always || !self.excluded(step, &stop) {
                    return Ok(stop);
                }
                self.passed.insert(at);
                state = stop.state;
                at += 1;
                continue;
            }
            self.act(at, step, &mut state, &mut memory, &mut flags)?;
            at += 1;
        }
    }

    fn excluded(&mut self, step: Scalar, stop: &Stop) -> bool {
        let test = self.test(step, stop);
        test.is_ok_and(|test| self.flow.entails(&self.known, test.invert()))
    }

    fn act(
        &mut self,
        at: usize,
        step: Scalar,
        state: &mut State,
        memory: &mut Option<Term>,
        flags: &mut Option<Flags>,
    ) -> Result<(), String> {
        let zero = self.flow.constant(0);
        for x in state.values_mut() {
            *x = self.settled(*x);
        }
        let own = state.clone();
        let get = move |walk: &Self, r: Reg| match r {
            31 => Ok(zero),
            _ => walk.held(&own, r, at),
        };
        let max = self.flow.constant(u64::MAX);
        let mut plan = Vec::new();
        let (d, value) = match step {
            Scalar::Jump(4) => return Ok(()),
            Scalar::Zero(..) | Scalar::Bit(..) | Scalar::Test(..) => {
                let (state, flags) = (state.clone(), *flags);
                let stop = Stop { at, state, flags };
                self.test(step, &stop)?;
                return match self.excluded(step, &stop) {
                    true => {
                        self.passed.insert(at);
                        Ok(())
                    }
                    false => Err(format!(
                        "the branch at byte {} leaves the code, and the source does not exclude it",
                        4 * at
                    )),
                };
            }
            Scalar::Jump(_) => {
                return Err(format!("the jump at byte {} leaves the code", 4 * at));
            }
            Scalar::Const(d, k) => (d, self.flow.constant(k)),
            Scalar::Insert(_, d, lane, k) => {
                let old = get(self, d)?;
                let Some(old) = self.flow.number(old) else {
                    return Err("a constant put into an unknown value has no reading here".into());
                };
                let by = 16 * u32::from(lane);
                (d, self.flow.constant(old & !(0xffff << by) | k << by))
            }
            Scalar::Sum(wide, minus, set, d, n, second) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let all = self.second(wide, second, false, &get)?;
                let y = all[0];
                plan.push(x);
                plan.extend(&all);
                if set {
                    *flags = minus.then_some(Flags {
                        a: x,
                        b: y,
                        ordered: true,
                        wide,
                    });
                }
                let value = if !minus {
                    let sum = self.paired(Node::Add, x, y);
                    self.cut(wide, sum)
                } else if y == zero || self.flow.entails(&self.known, Fact(y, Cmp::Le, x)) {
                    self.flow.term(Node::Sub(x, y))
                } else if d == 31 {
                    zero
                } else if wide {
                    self.flow.term(Node::Bits(Logic::Minus, x, y))
                } else {
                    let half = self.flow.constant(HALF);
                    let sum = self.flow.term(Node::Add(x, half));
                    let rest = self.flow.term(Node::Sub(sum, y));
                    self.low(false, rest)
                };
                (d, value)
            }
            Scalar::Logic(wide, kind, not, d, n, second) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                let all = self.second(wide, second, false, &get)?;
                plan.push(x);
                plan.extend(&all);
                let mut y = all[0];
                if not {
                    let most = if wide {
                        max
                    } else {
                        self.flow.constant(HALF - 1)
                    };
                    y = self.flow.term(Node::Sub(most, y));
                }
                let op = match kind {
                    1 => Logic::Or,
                    2 => Logic::Xor,
                    _ => Logic::And,
                };
                let low = match op {
                    Logic::And => self.flow.number(y).and_then(|m| m.checked_add(1)),
                    _ => None,
                };
                let low = low.filter(|size| size.is_power_of_two());
                let value = match (x == zero, op) {
                    (true, Logic::And) => zero,
                    _ if low.is_some_and(|size| self.fits(x, size - 1)) => x,
                    _ if low.is_some() => self.rest(x, low.expect("a size")),
                    (true, _) => y,
                    _ => {
                        let node = match op {
                            Logic::Or => |x, y| Node::Bits(Logic::Or, x, y),
                            Logic::Xor => |x, y| Node::Bits(Logic::Xor, x, y),
                            _ => |x, y| Node::Bits(Logic::And, x, y),
                        };
                        self.paired(node, x, y)
                    }
                };
                if kind == 3 {
                    *flags = Some(Flags {
                        a: value,
                        b: zero,
                        ordered: false,
                        wide,
                    });
                }
                (d, value)
            }
            Scalar::Field(wide, kind, d, n, r, s) => {
                let x = get(self, n)?;
                let x = self.low(wide, x);
                plan.push(x);
                let bits = if wide { 64 } else { 32 };
                let value = match (kind, r <= s) {
                    (2, true) => self.part(x, r, s - r + 1),
                    (2, false) if s + 1 == r => self.times(wide, x, bits - r),
                    (2, false) => {
                        let part = self.part(x, 0, s + 1);
                        self.times(wide, part, bits - r)
                    }
                    (0, true) if s + 1 == bits => self.slid(wide, x, r)?,
                    (0, true) => {
                        let part = self.part(x, r, s - r + 1);
                        if !wide && !self.fits(part, (1 << (s - r)) - 1) {
                            return Err("a signed part of a half word has no reading here".into());
                        }
                        self.signed(part, s - r + 1)
                    }
                    (1, _) => {
                        let old = get(self, d)?;
                        let old = self.low(wide, old);
                        plan.push(old);
                        let (from, to, size) = match r <= s {
                            true => (r, 0, s - r + 1),
                            false => (0, bits - r, s + 1),
                        };
                        let part = self.part(x, from, size);
                        let gone = self.part(old, to, size);
                        let gone = self.times(wide, gone, to);
                        let part = self.times(wide, part, to);
                        let kept = self.flow.term(Node::Sub(old, gone));
                        self.flow.term(Node::Add(kept, part))
                    }
                    _ => return Err("a signed field has no reading here".into()),
                };
                (d, value)
            }
            Scalar::Two(wide, kind, d, n, m) => {
                let (x, y) = (get(self, n)?, get(self, m)?);
                let (x, y) = (self.low(wide, x), self.low(wide, y));
                plan.extend([x, y]);
                let bits = if wide { 64 } else { 32 };
                let power = |walk: &mut Self| {
                    let by = walk.part(y, 0, if wide { 6 } else { 5 });
                    let by = if walk.fits(y, bits - 1) { y } else { by };
                    walk.flow.term(Node::Pow2(by))
                };
                let value = match kind {
                    2 => {
                        if !self.flow.entails(&self.known, Fact(y, Cmp::Ne, zero)) {
                            return Err("a quotient whose divisor may be 0".into());
                        }
                        self.flow.term(Node::Div(x, y))
                    }
                    8 => {
                        let by = power(self);
                        let product = self.flow.term(Node::Mul(x, by));
                        self.cut(wide, product)
                    }
                    9 => {
                        let by = power(self);
                        self.flow.term(Node::Div(x, by))
                    }
                    _ => return Err("a shift or a quotient without a reading here".into()),
                };
                (d, value)
            }
            Scalar::Product(wide, kind, minus, d, n, m, a) => {
                let (x, y, z) = (get(self, n)?, get(self, m)?, get(self, a)?);
                let half = wide && kind == 0 || kind == 6;
                let (x, y, z) = (self.low(half, x), self.low(half, y), self.low(wide, z));
                plan.extend([x, y, z]);
                let product = self.paired(Node::Mul, x, y);
                let value = match (kind, minus) {
                    (6, _) => {
                        let half = self.flow.constant(HALF);
                        let high = self.flow.term(Node::Div(product, half));
                        self.flow.term(Node::Div(high, half))
                    }
                    (0 | 5, false) => {
                        let sum = self.paired(Node::Add, z, product);
                        self.cut(wide, sum)
                    }
                    (0 | 5, true) if self.flow.entails(&self.known, Fact(product, Cmp::Le, z)) => {
                        self.flow.term(Node::Sub(z, product))
                    }
                    _ => return Err("a signed product has no reading here".into()),
                };
                (d, value)
            }
            Scalar::Memory(size, kind, t, n, place) => {
                let size = [Size::Byte, Size::Half, Size::Word, Size::Double][usize::from(size)];
                let from = self.stripped(get(self, n)?);
                let (spot, next) = match place {
                    At::Near(way, by) => {
                        let moved = self.shifted(from, by.cast_signed());
                        match way {
                            0 => (moved, None),
                            1 => (moved, Some(moved)),
                            _ => (from, Some(self.bounded(moved))),
                        }
                    }
                    At::Far(m, wide, up) => {
                        let up = up * size as u8;
                        let all = self.second(true, Second::Wide(m, wide, up), true, &get)?;
                        plan.extend(&all);
                        (self.flow.term(Node::Add(from, all[0])), None)
                    }
                };
                let (region, index) = self.spot(spot)?;
                if kind == 0 {
                    let old = memory.ok_or("a store without a memory".to_string())?;
                    let value = get(self, t)?;
                    let value = match size {
                        Size::Double => value,
                        _ => self.part(value, 0, 8 * size.bytes() as u8),
                    };
                    let node = Node::Store(old, region, index, value, size);
                    let node = self.known_store(node);
                    *memory = Some(node);
                    plan.insert(0, node);
                    if let Some(next) = next {
                        plan.push(next);
                        state.insert(n, next);
                    }
                    self.plan.insert(at, plan);
                    return Ok(());
                }
                let from = memory.filter(|_| self.law.signature.writes(region));
                let from = from.unwrap_or_else(|| self.flow.term(Node::Memory));
                let made = self.flow.term(Node::Load(from, region, index, size));
                let bits = 8 * size.bytes() as u8;
                let value = match kind {
                    1 => made,
                    2 => self.signed(made, bits),
                    _ if self.fits(made, (1 << (bits - 1)) - 1) => made,
                    _ => return Err("a signed load of a half word has no reading here".into()),
                };
                plan.insert(0, made);
                if let Some(next) = next {
                    plan.push(next);
                    state.insert(n, next);
                }
                (t, value)
            }
            Scalar::Choice(.., d, _, cond) => {
                let stop = Stop {
                    at,
                    state: state.clone(),
                    flags: *flags,
                };
                let test = self.test(Scalar::Test(cond, 4), &stop)?;
                let [x, y, other] = self.offered(step, &stop)?;
                let same = Fact(other, Cmp::Eq, x);
                let with = |fact| {
                    let all = self.known.iter().copied().chain([fact]);
                    self.flow.entails(&all.collect::<Vec<_>>(), same)
                };
                let way = if self.flow.entails(&self.known, test) {
                    1
                } else if self.flow.entails(&self.known, test.invert()) {
                    0
                } else if with(test.invert()) {
                    3
                } else if with(test) {
                    2
                } else {
                    return Err(format!(
                        "the choice at byte {} is not in the source at this place",
                        4 * at
                    ));
                };
                let mark = self.flow.constant(way);
                plan.extend([x, y, other, mark]);
                (d, if way % 2 == 1 { x } else { other })
            }
            _ => return Err(format!("the word at byte {} has no reading here", 4 * at)),
        };
        plan.push(value);
        self.made.insert(at, value);
        self.plan.insert(at, plan);
        if d != 31 {
            state.insert(d, value);
        }
        Ok(())
    }

    fn shifted(&mut self, x: Term, by: i64) -> Term {
        let size = self.flow.constant(by.unsigned_abs());
        let (node, back) = match self.flow.node(x) {
            Node::Add(a, k) => (Some(a), self.flow.number(k).map(i128::from)),
            Node::Sub(a, k) => (Some(a), self.flow.number(k).map(|k| -i128::from(k))),
            _ => (None, None),
        };
        if let Some((a, k)) = node.zip(back) {
            let all = k + i128::from(by);
            let size = self.flow.constant(all.unsigned_abs() as u64);
            return self.flow.term(match all < 0 {
                true => Node::Sub(a, size),
                false => Node::Add(a, size),
            });
        }
        self.flow.term(match by < 0 {
            true => Node::Sub(x, size),
            false => Node::Add(x, size),
        })
    }

    fn flat(&self, x: Term) -> (Option<crate::model::Region>, Vec<Term>, i128) {
        match self.flow.node(x) {
            Node::Num(n) => (None, Vec::new(), n.into()),
            Node::Arg(slot) => {
                let mut placed = self.law.signature.placed();
                match placed.find(|b| b.region.0 == slot) {
                    Some(b) => (Some(b.region), Vec::new(), 0),
                    None => (None, vec![x], 0),
                }
            }
            Node::Add(a, b) => {
                let (left, right) = (self.flat(a), self.flat(b));
                match left.0.is_some() && right.0.is_some() {
                    true => (None, vec![x], 0),
                    false => {
                        let all = left.1.into_iter().chain(right.1).collect();
                        (left.0.or(right.0), all, left.2 + right.2)
                    }
                }
            }
            Node::Sub(a, b) => {
                let (left, right) = (self.flat(a), self.flat(b));
                let mut rest = left.1.clone();
                let gone = right.1.iter().all(|y| {
                    let at = rest.iter().position(|z| z == y);
                    at.map(|i| rest.remove(i)).is_some()
                });
                match gone && right.0.is_none() {
                    true => (left.0, rest, left.2 - right.2),
                    false => (None, vec![x], 0),
                }
            }
            _ => (None, vec![x], 0),
        }
    }

    fn spot(&mut self, x: Term) -> Result<(crate::model::Region, Term), String> {
        let (Some(region), all, more) = self.flat(x) else {
            return Err("an address without a slice".into());
        };
        let mut index = self.flow.constant(0);
        for y in all {
            index = self.flow.term(Node::Add(index, y));
        }
        let by = i64::try_from(more).map_err(|_| "an address far from its slice".to_string())?;
        Ok((region, self.shifted(index, by)))
    }
}
