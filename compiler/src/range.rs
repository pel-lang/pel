mod affine;
pub(crate) mod batch;
pub(crate) mod classify;
mod context;
mod counts;
mod division;
pub(crate) use division::{Origin, Quotient, Residue};
mod exits;
mod flow;
pub(crate) mod increment;
pub(crate) mod inputs;
pub(crate) mod literals;
mod order;
mod overwrite;
pub(crate) mod pattern;
pub(crate) mod pipeline;
pub(crate) mod predicate;
mod relation;
mod results;
pub(crate) mod retain;
pub(crate) mod scan;
pub(crate) mod score;
pub(crate) mod sequence;
pub(crate) mod synthesis;
use results::{Obligations, Results};
pub(crate) mod transfer;
use self::affine::{derive, Atom, Form, Witness};
use crate::contracts::{Node, Term};
use crate::ir::*;
use crate::tree::*;
pub(crate) use flow::{Choices, Selection, SliceCheck};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

const MAX: i128 = u64::MAX as i128;

#[derive(Clone, Debug)]
struct Reason {
    goal: Form,
    proof: Option<Witness>,
}

#[derive(Clone, Debug)]
pub struct Decision {
    pub block: Label,
    pub line: usize,
    pub status: Value,
    premises: Vec<Form>,
    reasons: Vec<Reason>,
    quotient: Option<Quotient>,
}

impl Decision {
    fn proved(&self, r: &Reason) -> bool {
        r.proof
            .as_ref()
            .is_some_and(|w| w.validates(&self.premises, &r.goal))
    }

    pub fn justified(&self) -> bool {
        !self.reasons.is_empty() && self.reasons.iter().all(|r| self.proved(r))
    }
}

#[derive(Debug, Default)]
pub struct Plan {
    pub decisions: Vec<Decision>,
    pub fresh: BTreeSet<Value>,
    transfers: BTreeMap<Label, transfer::Transfer>,
    flow: flow::Flow,
    results: Obligations,
}

impl Plan {
    pub fn removable(&self) -> BTreeSet<Value> {
        self.decisions
            .iter()
            .filter(|d| d.justified())
            .map(|d| d.status)
            .collect()
    }
    pub fn report(&self, g: &Graph) -> String {
        let mut out = String::new();
        let safe = self.removable();
        writeln!(
            &mut out,
            "{} {} of {} checks",
            g.symbol(),
            safe.len(),
            self.decisions.len()
        )
        .unwrap();
        for (k, t) in &self.transfers {
            let action = match t.source {
                transfer::Source::Copy(_) => "copy",
                transfer::Source::Fill(_) => "fill",
                transfer::Source::Map(..) => "map",
            };
            writeln!(
                &mut out,
                "  block {k} guarded {action} of {}-byte elements",
                t.output.unit.width()
            )
            .unwrap();
        }
        for &id in &self.fresh {
            writeln!(&mut out, "  fresh storage at status {id}").unwrap();
        }
        for id in overwrite::select(g, &self.fresh, &safe) {
            writeln!(&mut out, "  complete overwrite after status {id}").unwrap();
        }
        for d in &self.decisions {
            writeln!(
                &mut out,
                "  {} block {} status {} {}",
                d.line,
                d.block,
                d.status,
                if d.justified() {
                    "discharged locally"
                } else {
                    "retained"
                }
            )
            .unwrap();
            if let Some(q) = d.quotient {
                match q.origin {
                    Origin::Constant(k) => writeln!(&mut out, "    quotient in {k}..={}", u128::from(k) + u128::from(q.adjacent)),
                    Origin::Product { factor, term, residue } => writeln!(&mut out, "    quotient from value {factor} plus at most {}, product {term}, residue {residue:?}", u8::from(q.adjacent)),
                }.unwrap();
            }
            for r in &d.reasons {
                writeln!(&mut out, "    {:?} >= 0 {:?}", r.goal, r.proof).unwrap();
                if let Some(w) = &r.proof {
                    for &(i, factor) in &w.parts {
                        writeln!(&mut out, "      {i} {factor} * {:?}", d.premises[i]).unwrap();
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug)]
struct Condition(Binary, Form, Form);

impl Condition {
    fn facts(&self, truth: bool) -> Vec<Form> {
        use Binary::*;
        let Self(op, a, b) = self;
        match (op, truth) {
            (Lt, true) | (Ge, false) => vec![b.greater(a)],
            (Gt, true) | (Le, false) => vec![a.greater(b)],
            (Le, true) | (Gt, false) => vec![b.minus(a)],
            (Ge, true) | (Lt, false) => vec![a.minus(b)],
            (Eq, true) | (Ne, false) => vec![a.minus(b), b.minus(a)],
            (Eq, false) | (Ne, true) if b == &Form::lit(0) => vec![a.greater(b)],
            (Eq, false) | (Ne, true) if a == &Form::lit(0) => vec![b.greater(a)],
            _ => vec![],
        }
        .into_iter()
        .flatten()
        .collect()
    }
}

fn operation(op: Binary, a: &Form, b: &Form) -> Option<Form> {
    match op {
        Binary::Sub => a.minus(b),
        Binary::Add => a.plus(b),
        Binary::Mul => a.product(b),
        _ => None,
    }
}

fn premise(g: &Graph, t: &Term, positive: bool, out: &mut Vec<Form>) {
    match &t.node {
        Node::Binary(Binary::And, a, b) if positive => {
            premise(g, a, true, out);
            premise(g, b, true, out);
        }
        Node::Binary(Binary::Or, a, b) if !positive => {
            premise(g, a, false, out);
            premise(g, b, false, out);
        }
        Node::Not(v) => premise(g, v, !positive, out),
        _ => relation::assume(g, t, positive, out),
    }
}

#[derive(Clone, Default)]
struct State {
    original: BTreeMap<Slot, Slot>,
    facts: Vec<Form>,
    regs: BTreeMap<Value, Form>,
    places: BTreeMap<Slot, Form>,
    conditions: BTreeMap<Value, (Condition, bool)>,
    products: Vec<(Value, Value, Value)>,
    summands: Vec<Value>,
}

impl State {
    fn entry(g: &Graph, phase: Phase) -> Self {
        let mut state = Self::default();
        for i in 0..g.sig.inputs.len() {
            if !g.sig.by_address[i] && !g.places[i].mutable {
                state.places.insert(i, Form::argument(Atom::Input(i)));
            }
        }
        for s in g.blocks.iter().flat_map(|b| &b.steps) {
            let Some(r) = s.value else { continue };
            let fixed = match s.op {
                Op::Constant(n) => Some(Form::lit(n as i128)),
                Op::Load(p) if !g.places[p].mutable => state.places.get(&p).cloned(),
                Op::Len(v) => state.regs.get(&v).cloned(),
                _ => None,
            };
            if let Some(term) = fixed {
                state.put(r, term);
            }
        }
        if phase == Phase::Body {
            for t in &g.contract.pre {
                premise(g, t, true, &mut state.facts);
            }
        }
        state
    }
    fn get(&self, v: Value) -> Form {
        self.regs
            .get(&v)
            .cloned()
            .unwrap_or_else(|| Form::argument(Atom::Value(v)))
    }
    fn put(&mut self, v: Value, expr: Form) {
        self.regs.insert(v, expr);
    }
    fn bound(&mut self, r: Form) {
        if self.facts.len() < 64 && !self.facts.contains(&r) {
            self.facts.push(r);
        }
    }

    fn refine(&mut self, test: Value, truth: bool) {
        if let Some((c, sign)) = self.conditions.get(&test) {
            for f in c.facts(*sign == truth) {
                self.bound(f);
            }
        }
    }
    fn simple(&mut self, s: &Step) {
        let v = || s.value.unwrap();
        match &s.op {
            Op::Constant(n) => self.put(v(), Form::lit(*n as i128)),
            Op::Load(p) => {
                let term = self
                    .places
                    .entry(*p)
                    .or_insert_with(|| Form::argument(Atom::Value(v())))
                    .clone();
                self.put(v(), term);
            }
            Op::LocalArray(p, count) => {
                self.places.insert(*p, Form::lit(*count as i128));
            }
            Op::Bind(p, r) => {
                self.places.insert(*p, self.get(*r));
            }
            Op::Project(p) | Op::Resize(p, _) => {
                self.original.remove(p);
                self.places.remove(p);
            }
            Op::Install(dest, src) => {
                self.original.remove(src);
                self.original.remove(dest);
                self.places.remove(dest);
                self.places.insert(*src, Form::lit(0));
            }
            Op::New(p) | Op::Vacant(p) | Op::Release(p) | Op::Drop(p) => {
                self.original.remove(p);
                self.places.insert(*p, Form::lit(0));
            }
            Op::Move(p, q) | Op::Take(p, q) => {
                if let Some(arg) = self.original.remove(p) {
                    self.original.insert(*q, arg);
                }
                if let Some(value) = self.places.remove(p) {
                    self.places.insert(*q, value);
                } else {
                    self.places.remove(q);
                }
                self.places.insert(*p, Form::lit(0));
            }
            Op::Call(_, args) => {
                for x in args {
                    if let Actual::Edit(p) | Actual::Out(p) | Actual::Transfer(p) = x {
                        self.original.remove(p);
                        self.places.remove(p);
                    }
                }
            }
            Op::Len(view) => self.put(v(), self.get(*view)),
            Op::Binary(Binary::Word(WordOp::Carry), _, _) => {
                if let Some(limit) = self.get(v()).fits(1) {
                    self.bound(limit);
                }
            }
            Op::Binary(Binary::Word(WordOp::High), x, y) => {
                let product = self.get(v());
                for operand in [self.get(*x), self.get(*y)] {
                    let positive = operand
                        .greater(&Form::lit(0))
                        .is_some_and(|goal| derive(&self.facts, &goal).is_some());
                    let limit = if positive {
                        operand.greater(&product)
                    } else {
                        operand.minus(&product)
                    };
                    if let Some(limit) = limit {
                        self.bound(limit);
                    }
                }
            }
            Op::Binary(op, x, y) if s.error.is_none() => {
                let cond = Condition(*op, self.get(*x), self.get(*y));
                self.conditions.insert(v(), (cond, true));
            }
            Op::Not(x) => {
                if let Some((cond, b)) = self.conditions.get(x) {
                    self.conditions.insert(v(), (cond.clone(), !*b));
                }
            }
            Op::Assert(x) | Op::Guard(x) => self.refine(*x, true),
            _ => {}
        }
    }

    fn ceiling(&self, term: &Form) -> u64 {
        if term.factors.is_empty() {
            return term.constant.try_into().unwrap_or(u64::MAX);
        }
        let Some(negative) = term.scale(-1) else {
            return u64::MAX;
        };
        self.facts
            .iter()
            .filter(|fact| fact.factors == negative.factors)
            .filter_map(|fact| fact.constant.checked_add(term.constant)?.try_into().ok())
            .min()
            .unwrap_or(u64::MAX)
    }

    fn product_limits(&self, left: &Form, right: &Form) -> Option<(u64, u64, u64)> {
        let a = self.ceiling(left);
        let b = self.ceiling(right);
        Some((a, b, a.checked_mul(b)?))
    }

    fn checks(&self, g: &Graph, s: &Step) -> Option<Vec<Form>> {
        match s.op {
            Op::Locate(a, i, access) => Some(vec![self
                .get(a)
                .minus(&self.get(i))?
                .minus(&Form::lit(access.extent as i128))?]),
            Op::Fits(v) => Some(vec![self
                .get(v)
                .fits(g.regs[s.value?].ty.maximum().into())?]),
            Op::Part(a, l, h) => Some(vec![
                self.get(a).minus(&self.get(h))?,
                self.get(h).minus(&self.get(l))?,
            ]),
            Op::Binary(op, a, b) => {
                let l = self.get(a);
                let r = self.get(b);
                match op {
                    Binary::Mul if !l.factors.is_empty() && !r.factors.is_empty() => {
                        let (a, b, _) = self.product_limits(&l, &r)?;
                        Some(vec![l.fits(a.into())?, r.fits(b.into())?])
                    }
                    Binary::Add | Binary::Mul => Some(vec![operation(op, &l, &r)?.fits(MAX)?]),
                    Binary::Sub => Some(vec![l.minus(&r)?]),
                    Binary::Div | Binary::Mod => Some(vec![r.greater(&Form::lit(0))?]),
                    Binary::Shr => Some(vec![r.fits(63)?]),
                    Binary::Shl if r.factors.is_empty() && (0..64).contains(&r.constant) => {
                        Some(vec![l.fits(MAX >> r.constant)?])
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn success(&mut self, g: &Graph, step: &Step) {
        if let Some(reqs) = self.checks(g, step) {
            for need in reqs {
                self.bound(need);
            }
        }
        let v = || step.value.unwrap();
        let expr = match step.op {
            Op::Binary(op, x, y) => operation(op, &self.get(x), &self.get(y)),
            Op::Fits(x) => Some(self.get(x)),
            Op::Part(_, l, h) => self.get(h).minus(&self.get(l)),
            Op::Resize(p, n) => {
                self.places.insert(p, self.get(n));
                None
            }
            _ => None,
        };
        if let Some(expr) = expr {
            self.put(v(), expr);
        }
        if let Some(r) = step.value {
            let value = self.get(r);
            match step.op {
                Op::Binary(Binary::Mul, x, y) => {
                    if let Some((_, _, max)) = self.product_limits(&self.get(x), &self.get(y)) {
                        if let Some(limit) = value.fits(max.into()) {
                            self.bound(limit);
                        }
                    }
                    self.products.push((r, x, y));
                }
                Op::Binary(Binary::Add, x, y) if !self.products.is_empty() => {
                    self.summands.extend([x, y])
                }
                _ => {}
            }
            if let Some(f) = value.fits(g.regs[r].ty.maximum().into()) {
                self.bound(f);
            }
            if let Op::Binary(op @ (Binary::Mod | Binary::Div), a, b) = step.op {
                if let Some(max) = self.get(a).minus(&value) {
                    self.bound(max);
                }
                if op == Binary::Div {
                    self.quotient_limit(a, b, &value);
                } else if let Some(max) = self.get(b).greater(&value) {
                    self.bound(max);
                }
            }
            self.bound(value);
        }
    }
}

fn outgoing(end: End) -> Vec<Label> {
    match end {
        End::Jump(target) => vec![target],
        End::Branch(_, a, b) => vec![a, b],
        _ => vec![],
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum Phase {
    Preconditions,
    Body,
}

pub fn plan(g: &Graph) -> Plan {
    under(g, Vec::new(), &Results::default(), Obligations::default())
}

fn under(g: &Graph, facts: Vec<Form>, known: &Results, results: Obligations) -> Plan {
    let mut plan = Plan {
        results,
        ..Plan::default()
    };
    let mut predecessors = vec![0; g.blocks.len()];
    for b in &g.blocks {
        for k in outgoing(b.end) {
            predecessors[k] += 1;
        }
    }
    let mut body = State::entry(g, Phase::Body);
    for fact in facts {
        body.bound(fact);
    }
    let incoming = order::incoming(g, &body);
    if !g.contract.pre.is_empty() {
        visit(
            g,
            &predecessors,
            &incoming,
            Phase::Preconditions,
            State::entry(g, Phase::Preconditions),
            known,
            &mut plan,
        );
    }
    visit(
        g,
        &predecessors,
        &incoming,
        Phase::Body,
        body,
        known,
        &mut plan,
    );
    if !g.iterations.is_empty() {
        let removed = plan.removable();
        plan.transfers = g
            .iterations
            .iter()
            .filter_map(|&it| Some((it.enter, transfer::analyze(g, it, &removed)?)))
            .collect();
    }
    plan
}

fn visit(
    g: &Graph,
    predecessors: &[usize],
    incoming: &[Option<order::Bounds>],
    phase: Phase,
    seed: State,
    known: &Results,
    plan: &mut Plan,
) {
    let start = match phase {
        Phase::Preconditions => (0, 0),
        Phase::Body => g.body,
    };
    let counts: BTreeMap<_, _> = g.iterations.iter().map(|it| (it.enter, it.high)).collect();
    let mut queue = vec![(start.0, seed.clone(), None)];
    let mut visited = BTreeSet::new();
    while let Some((k, mut state, count)) = queue.pop() {
        if !visited.insert(k) {
            continue;
        }
        if predecessors[k] != 1 {
            let mut joined = seed.clone();
            if let Some(bounds) = &incoming[k] {
                bounds.seed(&mut joined);
            }
            if let Some(high) = count {
                joined.counted(g, &state, high);
            }
            state = joined;
        }
        if k == 0 {
            state.inputs(g);
        }
        let block = &g.blocks[k];
        let from = if k == start.0 { start.1 } else { 0 };
        let last = phase == Phase::Preconditions && k == g.body.0;
        let through = if last { g.body.1 } else { block.steps.len() };
        for (n, s) in block.steps[from..through].iter().enumerate() {
            plan.observe(g, (k, from + n), s, &state);
            if let Some(status) = s.error {
                if matches!(
                    s.op,
                    Op::Binary(..) | Op::Locate(..) | Op::Part(..) | Op::Fits(..)
                ) {
                    let reasons = state
                        .checks(g, s)
                        .unwrap_or_default()
                        .into_iter()
                        .map(|goal| {
                            let proof = derive(&state.facts, &goal);
                            Reason { goal, proof }
                        })
                        .collect();
                    let mut decision = Decision {
                        block: k,
                        line: s.line,
                        status,
                        premises: state.facts.clone(),
                        reasons,
                        quotient: None,
                    };
                    if phase == Phase::Body {
                        decision.division(&state, s);
                    }
                    plan.decisions.push(decision);
                }
            }
            state.simple(s);
            if s.error.is_none() {
                known.apply(s, &mut state);
            }
        }
        if last {
            continue;
        }
        match block.end {
            End::Return(..) if phase == Phase::Body => plan.results.observe(&state, block),
            End::Branch(test, a, b) => {
                if !(g.blocks[b].steps.is_empty() && matches!(g.blocks[b].end, End::Fail(_))) {
                    let mut no = state.clone();
                    no.refine(test, false);
                    queue.push((b, no, None));
                }
                state.refine(test, true);
                if let Some(s) = checked_success(block, test) {
                    state.success(g, s);
                    known.apply(s, &mut state);
                }
                queue.push((a, state, None));
            }
            End::Jump(target) => queue.push((target, state, counts.get(&k).copied())),
            _ => {}
        }
    }
}
