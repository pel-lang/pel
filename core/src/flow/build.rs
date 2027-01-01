mod borrow;
mod dispatch;

use super::sieve::Clause;
use super::solve::ReadBack;
use super::spec::{tag, Actual, Env, Tag};
use super::{Block, Claim, End, Fact, Flow, Item, Node, Path, Term};
use crate::model::{
    Access, Buffer, Cmp, Part, Reason, Region, Signature, Size, Unit, Width, GHOST, WORDS,
};
use crate::parse::{Condition, Expr, Function, Guard, Lemma, Line, Op, Pace, Spec, Stmt};
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::Arc;

#[derive(Copy, Clone)]
enum Origin {
    Snapshot(borrow::Interval),
    Borrow(usize, bool),
}

#[derive(Clone)]
pub(super) struct Slot {
    pub term: Term,
    pub tag: Tag,
    mutable: bool,
    origin: Option<Origin>,
    width: Width,
}

type Window = (Region, Term, Term, bool);

#[derive(Clone)]
pub(super) struct Cursor {
    pub block: usize,
    pub names: BTreeMap<String, Slot>,
}

struct Plan<'a> {
    name: &'a str,
    test: &'a Pace,
    body: &'a [Line],
    copies: std::cell::Cell<usize>,
}

const COPIES: usize = 24;
const RECENT_WRITES: usize = 8;

struct Loop<'a> {
    header: usize,
    plan: Option<Rc<Plan<'a>>>,
    state: Option<u64>,
    waiting: BTreeMap<u64, Vec<Cursor>>,
    counter: Option<Term>,
    carried: Vec<String>,
    outside: BTreeMap<String, Slot>,
    exits: Vec<Cursor>,
    breaks: Vec<usize>,
}

type Ends = (BTreeMap<String, Slot>, Vec<Cursor>);
type Scope<'a> = (
    Vec<String>,
    Option<Term>,
    (Option<Rc<Plan<'a>>>, Option<u64>),
);

const PLAIN: (&[(usize, crate::parse::Claim)], Reason) = (&[], Reason::Assertion);

struct Frame {
    results: Vec<(String, Width)>,
    exits: Vec<Cursor>,
}

pub(super) struct Builder<'a> {
    function: &'a Function,
    helpers: &'a [Function],
    private: bool,
    signature: Signature,
    pub flow: Flow,
    loops: Vec<Loop<'a>>,
    frames: Vec<Frame>,
    views: Vec<borrow::View>,
    line: usize,
    spent: Vec<bool>,
    brief: bool,
    closing: bool,
    evaluation: Option<BTreeMap<usize, Vec<Claim>>>,
    local_reads: BTreeMap<usize, Vec<Term>>,
    stating: bool,
    tested: bool,
    given: Option<Env>,
    shown: Vec<(usize, Claim)>,
    broken: Vec<usize>,
}

fn jumps(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Continue | Stmt::Break => true,
        Stmt::If(_, a, b) => jumps(a) || jumps(b),
        _ => false,
    })
}

fn returns(lines: &[Line]) -> bool {
    let last = match lines.last() {
        Some(Line(_, Stmt::Return(_) | Stmt::Give(_))) => true,
        Some(Line(_, Stmt::If(_, a, b))) => returns(a) && returns(b),
        _ => false,
    };
    last && !jumps(lines)
}

fn repeated(arms: [&[Line]; 2]) -> impl Iterator<Item = &[Line]> {
    arms.into_iter().filter(|arm| !returns(arm))
}

fn assigned(lines: &[Line], out: &mut Vec<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Set(name, _) if !out.contains(name) => out.push(name.clone()),
            Stmt::If(_, a, b) => repeated([a, b]).for_each(|arm| assigned(arm, out)),
            Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                assigned(body, out)
            }
            _ => {}
        }
    }
}

fn stores(lines: &[Line], writes: &dyn Fn(&str) -> bool) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Write(..) => true,
        Stmt::Call(name, _) | Stmt::BindCall(_, name, ..) | Stmt::Unpack(_, name, _) => {
            writes(name)
        }
        Stmt::If(_, a, b) => repeated([a, b]).any(|arm| stores(arm, writes)),
        Stmt::For(_, _, _, body) | Stmt::While(_, body) | Stmt::Loop(body) => stores(body, writes),
        Stmt::Inline(inline) => stores(&inline.body, writes),
        _ => false,
    })
}

fn brief(rest: &[Line]) -> bool {
    rest.len() <= 3
        && matches!(rest.last(), Some(Line(_, Stmt::Return(_) | Stmt::Give(_))))
        && rest[..rest.len() - 1]
            .iter()
            .all(|line| matches!(line.1, Stmt::Let(..) | Stmt::Set(..)))
}

fn named(env: &mut Env, answers: &[Term], kinds: &[Width]) {
    for (k, (&x, &kind)) in answers.iter().zip(kinds).enumerate() {
        let name = match kinds.len() {
            1 => "result".into(),
            _ => format!("result.{k}"),
        };
        env.scalars.insert(name, (x, tag(kind)));
    }
}

#[derive(Clone, Default)]
struct Mixed {
    facts: Vec<Fact>,
    map: BTreeMap<usize, Term>,
}

#[derive(Default)]
pub(super) struct Stage {
    pub(super) watch_text: bool,
    pub(super) keep_prefix: bool,
    before_text: Option<Box<Flow>>,
    earlier: Option<(usize, Arc<[u64]>)>,
    specs: Vec<Arc<Spec>>,
    lemmas: Vec<Arc<Lemma>>,
    brief: bool,
    tested: bool,
    defined: Option<Flow>,
    proved: Option<Flow>,
}

impl Stage {
    pub(super) fn share_definitions(&mut self, earlier: &Self, f: &Function) {
        if earlier.tested || earlier.specs != f.specs || self.specs == f.specs {
            return;
        }
        self.specs.clone_from(&earlier.specs);
        self.defined.clone_from(&earlier.defined);
        self.before_text.clone_from(&earlier.before_text);
        self.proved = None;
    }

    fn resume(&mut self, f: &Function, tested: bool) {
        if self.tested == tested && f.specs.starts_with(&self.specs) {
            return;
        }
        let prefix = self.before_text.take().filter(|flow| {
            self.tested == tested && f.specs.starts_with(&self.specs[..flow.specs.len()])
        });
        self.specs
            .truncate(prefix.as_ref().map_or(0, |flow| flow.specs.len()));
        self.defined = prefix.map(|flow| *flow);
        self.tested = tested;
        self.proved = None;
        self.earlier = None;
    }

    pub(super) fn declarations(self) -> Option<Flow> {
        if self.brief || self.tested || self.lemmas.is_empty() {
            return None;
        }
        let count = super::spec::needed(&self.lemmas, self.specs.len());
        if count == self.specs.len() {
            return self.proved;
        }
        let mut flow = Flow::default();
        for (index, spec) in self.specs[..count].iter().enumerate() {
            flow.define(index, spec).ok()?;
        }
        for lemma in &self.lemmas {
            flow.prove(lemma, false).ok()?;
        }
        Some(flow)
    }
}

fn builder<'a>(
    function: &'a Function,
    helpers: &'a [Function],
    private: bool,
) -> Result<Builder<'a>, String> {
    let mut signature = function.signature.clone();
    for (name, unit, count) in &function.locals {
        signature.add_local(name.clone(), *unit, *count);
    }
    signature
        .layout()
        .map_err(|e| format!("line {}: {e}", function.line))?;
    let resources = super::frame::Frame::bind(function, &mut signature);
    let entry_slots = signature.slots();
    let own = signature.buffers.iter();
    let fixed = own.filter_map(|b| Some((b.region.0, b.fixed?))).collect();
    let own = signature.buffers.iter();
    let tabled = own.filter_map(|b| Some((b.region, function.table(b.region)?.spec)));
    let tabled = tabled.collect();
    let known = signature.buffers.iter().filter(|b| b.known);
    let known = known.map(|b| b.region.0).collect();
    let sizes = signature.buffers.iter();
    let sizes = sizes.filter_map(|b| Some((b.region.0, b.sized?))).collect();
    let units = signature.buffers.iter().map(|b| (b.region.0, b.unit));
    let units = units.collect();
    Ok(Builder {
        function,
        helpers,
        private,
        signature,
        flow: Flow {
            entry_slots,
            resources,
            units,
            fixed,
            tabled,
            known,
            sizes,
            answers: function.results().len(),
            ..Flow::default()
        },
        loops: Vec::new(),
        frames: Vec::new(),
        views: Vec::new(),
        line: function.line,
        spent: Vec::new(),
        brief: false,
        tested: false,
        closing: false,
        evaluation: None,
        local_reads: BTreeMap::new(),
        stating: false,
        given: None,
        shown: Vec::new(),
        broken: Vec::new(),
    })
}

pub(super) fn build(
    function: &Function,
    helpers: &[Function],
    private: bool,
    spent: &[bool],
    (brief, tested): (bool, bool),
    stage: &mut Stage,
) -> Result<Flow, String> {
    let b = builder(function, helpers, private)?;
    let b = Builder { brief, tested, ..b };
    built(b, spent, stage)
}

pub(super) struct Body {
    pub graph: Flow,
    pub evaluation: BTreeMap<usize, Vec<Claim>>,
    pub local_reads: BTreeMap<usize, Vec<Term>>,
    pub local_outputs: BTreeSet<usize>,
}

pub(super) fn unoptimized(
    function: &Function,
    helpers: &[Function],
    private: bool,
) -> Result<Body, String> {
    unoptimized_calls(function, helpers, private, &[])
}

pub(super) fn unoptimized_calls(
    function: &Function,
    helpers: &[Function],
    private: bool,
    spent: &[bool],
) -> Result<Body, String> {
    let mut b = builder(function, helpers, private)?;
    b.spent = spent.to_vec();
    b.evaluation = Some(BTreeMap::new());
    b.run(&mut Stage::default())
        .map_err(|e| format!("line {}: {e}", b.line))?;
    Ok(Body {
        graph: b.flow,
        evaluation: b.evaluation.unwrap(),
        local_reads: b.local_reads,
        local_outputs: BTreeSet::new(),
    })
}

pub(super) fn closed(
    function: &Function,
    helpers: &[Function],
    private: bool,
    spent: &[bool],
    stage: &mut Stage,
) -> Result<Flow, String> {
    let b = builder(function, helpers, private)?;
    let b = Builder {
        brief: private,
        closing: true,
        ..b
    };
    built(b, spent, stage)
}

fn built(mut b: Builder, spent: &[bool], stage: &mut Stage) -> Result<Flow, String> {
    let (function, tested) = (b.function, b.tested);
    b.flow.tested = tested;
    b.flow.sources.part = b.helpers.len() - usize::from(function.decreases.is_some());
    b.spent = spent.to_vec();
    b.run(stage).map_err(|e| format!("line {}: {e}", b.line))?;
    Ok(b.flow)
}

pub(super) fn contract(function: &Function, private: bool) -> Result<Flow, String> {
    prepared(function, private, &mut Stage::default())
}

pub(super) fn prepared(
    function: &Function,
    private: bool,
    stage: &mut Stage,
) -> Result<Flow, String> {
    let mut b = builder(function, &[], private)?;
    b.prepare(stage)
        .map_err(|e| format!("line {}: {e}", b.line))?;
    Ok(b.flow)
}

impl<'a> Builder<'a> {
    fn run(&mut self, stage: &mut Stage) -> Result<(), String> {
        let (cursor, post) = self.prepare(stage)?;
        self.start(cursor.block);
        if !self.lines(cursor, &self.function.body)?.is_empty() {
            return Err("missing return on this path".into());
        }
        if !self.private {
            self.search_goals(&post)?;
        }
        Ok(())
    }

    fn search_goals(&mut self, env: &Env) -> Result<(), String> {
        let plain = self.function.ensures.iter().filter(|(_, c)| !c.specified());
        for (i, (line, c)) in plain.enumerate() {
            self.line = *line;
            if let Some(pattern) = super::prefix::clauses(c) {
                let checked = pattern.parts.iter().map(|p| self.flow.claim(env, p));
                if let Ok(parts) = checked.collect::<Result<Vec<_>, _>>() {
                    self.flow.patterns.insert(
                        i,
                        super::prefix::Pattern {
                            hit: pattern.hit,
                            bytes: pattern.bytes,
                            parts,
                        },
                    );
                    self.flow.rich = true;
                }
                continue;
            }
            let Some(parts) = c.sought() else {
                continue;
            };
            let claims = parts.iter().map(|c| self.flow.claim(env, c));
            let claims = claims.collect::<Result<Vec<_>, _>>()?;
            self.flow.asked.extend(claims.last().cloned());
            self.flow.found.insert(i, claims);
            self.flow.rich = true;
        }
        Ok(())
    }

    fn stand(&mut self, stage: &mut Stage) -> Result<(), String> {
        let f = self.function;
        let fresh = || Flow {
            tested: self.tested,
            ..Flow::default()
        };
        stage.resume(f, self.tested);
        let defined = stage.defined.get_or_insert_with(fresh);
        for (index, spec) in f.specs.iter().enumerate().skip(stage.specs.len()) {
            self.line = spec.line;
            stage.proved = None;
            if spec.texts.is_some() {
                if stage.keep_prefix && index > 0 {
                    stage.before_text = Some(Box::new(defined.clone()));
                }
                if stage.watch_text {
                    stage.earlier = Some((index, super::Numbers::prior_constants(defined)));
                }
            }
            defined.define(index, spec)?;
            stage.specs.push(spec.clone());
        }
        if stage.brief != self.brief || !f.lemmas.starts_with(&stage.lemmas) {
            stage.proved = None;
        }
        stage.brief = self.brief;
        if stage.proved.is_none() {
            stage.lemmas.clear();
        }
        let proved = stage.proved.get_or_insert_with(|| defined.clone());
        for lemma in &f.lemmas[stage.lemmas.len()..] {
            self.line = lemma.line;
            proved.prove(lemma, self.brief)?;
            stage.lemmas.push(lemma.clone());
        }
        self.line = f.line;
        let own = std::mem::take(&mut self.flow);
        self.flow = Flow {
            units: own.units,
            entry_slots: own.entry_slots,
            resources: own.resources,
            fixed: own.fixed,
            tabled: own.tabled,
            known: own.known,
            sizes: own.sizes,
            answers: own.answers,
            sources: own.sources,
            numbers: stage
                .earlier
                .as_ref()
                .map(|(k, all)| super::Numbers::for_helper(*k, all.clone(), proved.nodes.len())),
            ..proved.clone()
        };
        self.flow.units.extend(&proved.units);
        Ok(())
    }

    fn prepare(&mut self, stage: &mut Stage) -> Result<(Cursor, Env), String> {
        let f = self.function;
        self.stand(stage)?;
        let max = self.flow.constant(u64::MAX);
        let mut names = BTreeMap::new();
        for buffer in self.signature.buffers.clone() {
            let n = self.flow.length(buffer.region);
            self.flow.rooms.push(buffer.region);
            if let Some(cells) = buffer.unit.record.and_then(|k| f.cells.get(k)) {
                let all = &mut self.flow.titles.cells;
                all.insert(buffer.region.0, cells.clone());
            }
            let args = &mut self.flow.titles.args;
            args.insert(buffer.region.0, buffer.name.clone());
            if let Some(length) = buffer.length() {
                args.insert(length, format!("{}.len()", buffer.name));
            }
            let given = f.table(buffer.region).is_none() && buffer.fixed.is_none() && !buffer.ghost;
            if self.tested && given {
                let line = f.body.first().map_or(0, |l| l.0);
                let most = self.flow.constant(u64::MAX / buffer.unit.stride);
                self.flow.typed.push((line, Fact(n, Cmp::Le, most)));
                self.flow.globals.push(Fact(n, Cmp::Le, most));
            }
            self.flow.globals.push(Fact(n, Cmp::Le, max));
            if buffer.unit.stride != 1 {
                let size = self.flow.extent(buffer.region);
                self.flow.globals.push(Fact(size, Cmp::Le, max));
            }
        }
        for scalar in &f.signature.scalars {
            let term = self.flow.term(Node::Arg(scalar.slot));
            self.flow
                .titles
                .args
                .insert(scalar.slot, scalar.name.clone());
            let limit = self.flow.constant(scalar.width.most(&f.enums));
            self.flow.globals.push(Fact(term, Cmp::Le, limit));
            if matches!(scalar.width, Width::Bool | Width::Enum(_)) {
                let line = f.body.first().map_or(0, |l| l.0);
                self.flow.typed.push((line, Fact(term, Cmp::Le, limit)));
            }
            names.insert(
                scalar.name.clone(),
                Slot {
                    term,
                    tag: tag(scalar.width),
                    mutable: false,
                    origin: None,
                    width: scalar.width,
                },
            );
        }
        for (name, slot) in f.signature.places() {
            let base = self.flow.term(Node::Arg(slot));
            let size = self.flow.extent(crate::model::Region(slot));
            let end = self.flow.term(Node::Add(base, size));
            self.flow.globals.push(Fact(end, Cmp::Le, max));
            let own = Slot {
                term: base,
                tag: tag(Width::Word),
                mutable: false,
                origin: None,
                width: Width::Word,
            };
            self.flow.titles.seats.insert(slot, name.clone());
            names.insert(name, own);
        }
        let entry = self.block(None, None);
        let memory = self.flow.term(Node::Memory);
        self.remember(entry, memory);
        if f.effects {
            self.flow.words = f.signature.words.len();
            for (j, name) in f.signature.words.iter().enumerate() {
                let title = format!("old({name})");
                self.flow.titles.args.insert(WORDS + j, title);
            }
            let state = (0..=self.flow.words).map(|j| self.flow.term(Node::Arg(GHOST + j)));
            self.flow.blocks[entry].state = state.collect();
        }
        let cursor = Cursor {
            block: entry,
            names,
        };
        let mut env = self.environment(&cursor);
        env.slices
            .retain(|name, _| f.signature.buffer(name).is_some());
        if let Some((line, measure)) = &f.decreases {
            self.line = *line;
            let measure = self.flow.height(&env, measure)?;
            self.flow.measure = Some(measure);
        }
        let own = self.flow.sources.part;
        for (j, (line, c)) in f.requires.iter().enumerate() {
            self.line = *line;
            let source = Clause::Requires(own, j);
            if let Some(c) = c.plain() {
                let at = self.flow.globals.len();
                self.flow.sources.globals.insert(at, source);
                let fact = self.flow.compare(&env, c)?;
                self.flow.globals.push(fact);
                self.flow.duties.push((*line, fact.into()));
            } else {
                self.flow.rich = true;
                let claim = self.flow.claim(&env, c)?;
                self.flow.duties.push((*line, claim.clone()));
                let place = (entry, self.flow.blocks[entry].stated.len());
                self.flow.sources.stated.insert(place, source);
                self.flow.blocks[entry].stated.push((*line, claim));
            }
        }
        self.given = (self.tested || self.closing).then(|| env.clone());
        let kinds = f.results();
        let answers = (0..kinds.len())
            .map(|k| self.flow.term(Node::Answer(k)))
            .collect::<Vec<_>>();
        named(&mut env, &answers, &kinds);
        for (j, name) in f.signature.words.iter().enumerate() {
            let x = self.flow.term(Node::Answer(WORDS + j));
            env.scalars.insert(name.clone(), (x, None));
        }
        let after = self.flow.term(Node::After);
        for view in env.slices.values_mut() {
            if self.signature.writes(view.1) {
                view.0 = after;
            } else {
                self.flow.titles.steady.insert(view.1 .0);
            }
        }
        let own = usize::from(!self.private);
        self.flow.rich |= answers.len() > own;
        let typed = self.answered(f, &answers).into_iter().skip(own);
        self.flow.ensures.extend(typed);
        for (line, c) in &f.ensures {
            self.line = *line;
            if self.private || c.specified() {
                let claim = self.flow.claim(&env, c)?;
                self.flow.ensures.push(claim);
            } else {
                self.flow.rich |= c.range.is_some() || !c.guards.is_empty();
                let endpoint = super::adopt::alone() && super::order::endpoint(c);
                if endpoint || c.range.is_some() && super::prefix::clauses(c).is_none() {
                    if let Ok(claim) = self.flow.claim(&env, c) {
                        self.flow.asked.push(claim);
                    }
                }
            }
        }
        if !f.releases.is_empty() {
            let mut all = |list: &[(usize, crate::parse::Claim)]| {
                let made = list
                    .iter()
                    .map(|(line, c)| Ok((*line, self.flow.claim(&env, c)?)));
                made.collect::<Result<Vec<_>, String>>()
            };
            let (released, promised) = (all(&f.releases)?, all(&f.ensures)?);
            let clash = self.flow.coherent(&released, &promised);
            clash.map_err(|(line, text)| {
                self.line = line;
                text
            })?;
            self.flow.freed = released;
        }
        self.flow.rich |=
            !f.specs.is_empty() || !f.lemmas.is_empty() || self.signature.has_writes();
        Ok((cursor, env))
    }

    fn titled(&mut self, x: Term, name: &str) {
        match name.starts_with('#') {
            true => self.flow.entitle(x, &format!("value@{}", self.line)),
            false => self.flow.entitle(x, name),
        }
    }

    fn fresh(&self, s: &Cursor, name: &str) -> Result<(), String> {
        let used = self.signature.buffer(name).is_some() || s.names.contains_key(name);
        if used || name == "result" {
            return Err(format!("reserved or repeated binding '{name}'"));
        }
        Ok(())
    }

    fn updates(&self, name: &str) -> bool {
        let found = self.helpers.iter().find(|h| h.name == name);
        found.is_some_and(|h| h.signature.has_writes())
    }

    fn call(
        &mut self,
        s: &Cursor,
        name: &str,
        args: &[Expr],
    ) -> Result<(Cursor, Vec<(Term, Tag)>), String> {
        let helpers = self.helpers;
        let index = helpers.iter().position(|h| h.name == name);
        let index = index.ok_or_else(|| match name == self.function.name {
            true => format!("'{name}' calls itself and needs a decreases clause"),
            false => format!("unknown function '{name}'"),
        })?;
        let callee = &helpers[index];
        if callee.effects && !self.function.effects {
            return Err(format!(
                "'{name}' acts on the system, so add 'with io' here"
            ));
        }
        let given = &callee.signature;
        if args.len() != given.real().count() + given.scalars.len() {
            return Err(format!("'{name}' expects another number of arguments"));
        }
        let mut slots = given
            .real()
            .map(|b| (b.region.0, None, Some(b)))
            .chain(given.scalars.iter().map(|v| (v.slot, Some(v), None)))
            .collect::<Vec<_>>();
        slots.sort_by_key(|slot| slot.0);
        let mut env = Env::default();
        let mut raw = Env::default();
        let own = self.flow.blocks[s.block].left.ok_or("missing memory")?;
        let entry = self.flow.term(Node::Memory);
        for buffer in given.buffers.iter().filter(|b| b.ghost) {
            let len = self.flow.length(buffer.region);
            let zero = self.flow.constant(0);
            for (env, memory) in [(&mut env, entry), (&mut raw, own)] {
                env.units.insert(buffer.name.clone(), buffer.unit);
                env.slices
                    .insert(buffer.name.clone(), (memory, buffer.region, zero, len));
            }
        }
        for (j, name) in given.words.iter().enumerate() {
            let x = self.flow.blocks[s.block].state[j + 1];
            for env in [&mut env, &mut raw] {
                env.scalars.insert(name.clone(), (x, None));
                env.before.insert(name.clone(), x);
            }
        }
        let mut words = Vec::new();
        let mut windows = Vec::new();
        let mut counts = BTreeMap::new();
        for slot in given.buffers.iter().filter_map(|b| Some(b.sized?.slot)) {
            let own = slots.iter().position(|s| s.0 == slot);
            let own = own.ok_or("missing length")?;
            if let Entry::Vacant(place) = counts.entry(slot) {
                place.insert(self.expr(s, &args[own])?);
            }
        }
        for ((slot, scalar, buffer), arg) in slots.into_iter().zip(args) {
            if let Some(scalar) = scalar {
                let (x, tag) = match counts.get(&slot) {
                    Some(&found) => found,
                    None => self.expr(s, arg)?,
                };
                if tag != super::spec::tag(scalar.width) {
                    return Err(format!("incompatible argument for '{}'", scalar.name));
                }
                self.fits(s.block, x, scalar.width);
                env.scalars.insert(scalar.name.clone(), (x, tag));
                raw.scalars.insert(scalar.name.clone(), (x, tag));
                words.push(x);
            }
            if let Some(buffer) = buffer {
                let count = buffer.sized.map(|size| counts[&size.slot].0);
                let (_, window) = self.window(s, arg, buffer, count)?;
                let (region, start, len, _) = window;
                if given
                    .returned
                    .iter()
                    .any(|view| view.source == buffer.region)
                    && self.function.table(region).is_some()
                {
                    return Err("cannot borrow a constant table".into());
                }
                env.units.insert(buffer.name.clone(), buffer.unit);
                raw.units.insert(buffer.name.clone(), buffer.unit);
                self.apart(s.block, &mut windows, window)?;
                let memory = self.flow.blocks[s.block].left.ok_or("missing memory")?;
                raw.slices
                    .insert(buffer.name.clone(), (memory, region, start, len));
                let memory = self.current(s.block, region);
                env.slices
                    .insert(buffer.name.clone(), (memory, region, start, len));
                let base = self.flow.term(Node::Arg(region.0));
                words.push(self.flow.term(Node::Add(base, start)));
                if !buffer.known {
                    words.push(len);
                }
            }
        }
        if let Some((line, measure)) = &callee.decreases {
            let height = self.flow.natural(&env, measure)?;
            self.flow.blocks[s.block].height = Some(height);
            if name == self.function.name {
                let own = self.flow.measure.ok_or("missing measure")?;
                let less = Fact(height, Cmp::Lt, own).into();
                self.require(s.block, *line, Reason::Progress, less);
            }
        }
        for (j, (line, c)) in callee.requires.iter().enumerate() {
            let claim = self.flow.claim(&env, c)?;
            let given = self.flow.claim(&raw, c)?;
            let given = self.rebound(given, &claim);
            let block = &mut self.flow.blocks[s.block];
            if c.plain().is_none() {
                block.posed.push(block.needs.len());
            }
            block.needs.push((given, claim.clone()));
            if self.tested && j < callee.tables.len() {
                continue;
            }
            let source = Clause::Requires(index, j);
            self.clause(s.block, *line, Reason::Precondition, claim, source);
        }
        self.flow.rich = true;
        let next = self.block(Some(s.block), None);
        let kinds = callee.results();
        let answers = kinds.iter().map(|_| self.param(next)).collect::<Vec<_>>();
        for &x in &answers {
            let title = format!("{name}@{}", self.line);
            self.flow.entitle(x, &title);
        }
        let before = self.flow.blocks[s.block].left.ok_or("missing memory")?;
        self.remember(next, before);
        if given.has_writes() {
            self.renew(next, Some(name.to_string()));
        }
        for buffer in &given.buffers {
            let view = env.slices.get_mut(&buffer.name).ok_or("missing slice")?;
            env.past.insert(buffer.name.clone(), view.0);
            let old = raw.slices.get_mut(&buffer.name).ok_or("missing slice")?;
            raw.past.insert(buffer.name.clone(), old.0);
            if buffer.access == Access::Write {
                view.0 = self.current(next, view.1);
                old.0 = view.0;
            }
        }
        named(&mut env, &answers, &kinds);
        named(&mut raw, &answers, &kinds);
        self.flow.blocks[next].state = self.flow.blocks[s.block].state.clone();
        if callee.effects {
            for j in 0..self.flow.blocks[next].state.len() {
                self.refuel(next, j);
            }
        }
        for (j, name) in given.words.iter().enumerate() {
            let x = self.flow.blocks[next].state[j + 1];
            env.scalars.insert(name.clone(), (x, None));
            raw.scalars.insert(name.clone(), (x, None));
        }
        let mut stated = self.answered(callee, &answers);
        for (_, c) in &callee.ensures {
            stated.push(self.flow.claim(&env, c)?);
        }
        let mut raised = stated[..answers.len()].to_vec();
        for (i, (_, c)) in callee.ensures.iter().enumerate() {
            let given = self.flow.claim(&raw, c)?;
            let local = &mut stated[i + answers.len()];
            let at_call = self.rebound(given, local);
            if *local != at_call && self.needs_call_memory(local) {
                *local = at_call.clone();
            }
            raised.push(at_call);
        }
        self.flow.blocks[next].raised = raised;
        if given.has_writes() {
            stated.extend(self.untouched(before, next, &windows));
        }
        let line = self.line;
        self.flow.blocks[next].stated = stated.into_iter().map(|c| (line, c)).collect();
        for i in 0..self.flow.blocks[next].stated.len() {
            let own = i.checked_sub(answers.len());
            let own = own.filter(|&j| j < callee.ensures.len());
            let source = own.map_or(Clause::Given, |j| Clause::Ensures(index, j));
            self.flow.sources.stated.insert((next, i), source);
        }
        let (before, after) = (s.block, next);
        let [before, after] = [before, after].map(|k| self.flow.blocks[k].fuel());
        if let (true, Some((before, after))) = (callee.effects, before.zip(after)) {
            let less = match self.spent.get(index) {
                Some(true) => Cmp::Lt,
                _ => Cmp::Le,
            };
            self.flow.blocks[next].via = Some(Fact(after, less, before));
        }
        self.finish(s.block, End::Call(index, words, next))?;
        self.start(next);
        let names = s.names.clone();
        let answers = answers.into_iter().zip(kinds.into_iter().map(tag));
        Ok((Cursor { block: next, names }, answers.collect()))
    }

    fn needs_call_memory(&mut self, claim: &Claim) -> bool {
        let mut terms = Vec::new();
        for Fact(left, _, right) in claim.parts() {
            self.flow.subterms(left, &mut terms);
            self.flow.subterms(right, &mut terms);
        }
        terms.into_iter().any(|x| match self.flow.node(x) {
            Node::Spec(k, list) if self.flow.specs[k].reach.is_none() => {
                let def = &self.flow.specs[k];
                let regions = self.flow.lists[list].iter().filter_map(|arg| match *arg {
                    Actual::Slice(_, region, ..) => Some(region),
                    Actual::Scalar(_) => None,
                });
                regions.zip(def.bases()).any(|(region, word)| {
                    !self.signature.writes(region) && !def.carry.moves.iter().any(|m| m.0 == word)
                })
            }
            _ => false,
        })
    }

    fn rebound(&mut self, claim: Claim, like: &Claim) -> Claim {
        let (Some((p, lo, hi)), Some((q, ..))) = (claim.bound, like.bound) else {
            return claim;
        };
        let map = BTreeMap::from([(p, self.flow.term(Node::Param(q)))]);
        let guards = claim.guards.into_iter();
        Claim {
            bound: Some((q, lo, hi)),
            guards: guards.map(|g| self.flow.replace_fact(g, &map)).collect(),
            goal: self.flow.replace_fact(claim.goal, &map),
        }
    }

    fn answered(&mut self, f: &Function, answers: &[Term]) -> Vec<Claim> {
        let limits = f.results().into_iter().map(|kind| kind.most(&f.enums));
        let pairs = answers.iter().zip(limits);
        pairs
            .map(|(&x, limit)| Fact(x, Cmp::Le, self.flow.constant(limit)).into())
            .collect()
    }

    fn returning(&mut self, line: usize, s: Cursor, values: &[Expr]) -> Result<(), String> {
        let views = match self.frames.is_empty() {
            true => self.function.signature.returned.as_slice(),
            false => &[],
        };
        if let ([], [value]) = (views, values) {
            let one = self.expr(&s, value)?;
            return self.leave(line, s, &[one]);
        }
        let mut found = Vec::with_capacity(values.len() + views.len());
        let mut lent = Vec::with_capacity(views.len());
        for e in values {
            if let Some(view) = views.iter().find(|v| v.slot == found.len()) {
                let span @ (region, lo, hi) = self.interval(&s, e)?;
                let write = view.access == Access::Write;
                self.access(&s, borrow::base(e)?, span, write)?;
                if region != view.source {
                    return Err("returned slice does not come from its declared input".into());
                }
                if self.evaluation.is_some() {
                    let length = self.count(region);
                    for fact in [Fact(lo, Cmp::Le, hi), Fact(hi, Cmp::Le, length)] {
                        self.evaluate(s.block, Reason::Range, || fact.into());
                    }
                }
                for &(base, prior, writable) in &lent {
                    if base == region && (write || writable) {
                        self.separate(s.block, (lo, hi), prior, || {
                            "two returned slices overlap and one is writable".into()
                        })?;
                    }
                }
                lent.push((region, (lo, hi), write));
                found.extend([(lo, None), (hi, None)]);
            } else {
                found.push(self.expr(&s, e)?);
            }
        }
        self.leave(line, s, &found)
    }

    fn leave(&mut self, line: usize, mut s: Cursor, found: &[(Term, Tag)]) -> Result<(), String> {
        let Some(frame) = self.frames.last() else {
            let all = self.results(s.block, self.function.results(), found)?;
            if let Some(env) = self.given.clone() {
                self.promised(s.block, env, &all)?;
            }
            return self.finish(s.block, End::Return(line, all));
        };
        let results = frame.results.clone();
        let kinds = results.iter().map(|r| r.1).collect();
        let all = self.results(s.block, kinds, found)?;
        for ((name, _), term) in results.iter().zip(all) {
            s.names.get_mut(name).ok_or("missing result")?.term = term;
        }
        self.frames.last_mut().expect("a frame").exits.push(s);
        Ok(())
    }

    fn promised(&mut self, block: usize, mut env: Env, answers: &[Term]) -> Result<(), String> {
        let f = self.function;
        named(&mut env, answers, &f.results());
        for (j, name) in f.signature.words.iter().enumerate() {
            let x = self.flow.blocks[block].state[j + 1];
            env.scalars.insert(name.clone(), (x, None));
        }
        for (name, view) in &mut env.slices {
            env.past.insert(name.clone(), view.0);
            view.0 = self.current(block, view.1);
        }
        for (j, (line, c)) in f.ensures.iter().enumerate() {
            let claim = self.flow.claim(&env, c)?;
            let source = Clause::Ensures(self.flow.sources.part, j);
            self.clause(block, *line, Reason::Postcondition, claim, source);
        }
        Ok(())
    }

    fn settled<'b>(&self, s: &Cursor, rest: &'b [Line]) -> Option<&'b [Line]> {
        let Some(Line(_, Stmt::If(guard, yes, _))) = rest.first() else {
            return None;
        };
        (returns(yes) && self.known(s, guard) == Some(true)).then_some(yes)
    }

    fn value(&self, s: &Cursor, e: &Expr) -> Option<(u64, Tag)> {
        match e {
            Expr::Num(n) => Some((*n, None)),
            Expr::Variant(width, n) => Some((*n, tag(*width))),
            Expr::Name(name) => {
                let slot = s.names.get(name).filter(|slot| slot.origin.is_none())?;
                Some((self.flow.number(slot.term)?, slot.tag))
            }
            _ => None,
        }
    }

    fn inline(
        &mut self,
        s: Cursor,
        line: usize,
        inline: &'a super::Inline,
        rest: &'a [Line],
    ) -> Result<Option<Cursor>, String> {
        let split = s.block;
        let mut outer = s.names.clone();
        let mut kept = outer.keys().cloned().collect::<BTreeSet<_>>();
        let zero = self.flow.constant(0);
        for (name, mutable, width) in &inline.results {
            self.fresh(&s, name)?;
            let slot = Slot {
                term: zero,
                tag: tag(*width),
                mutable: *mutable,
                origin: None,
                width: *width,
            };
            outer.insert(name.clone(), slot);
            if !name.contains("._") {
                kept.insert(name.clone());
            }
        }
        let inside = Cursor {
            block: split,
            names: outer,
        };
        let mut inside = self.lines(inside, &inline.head)?;
        let mut inside = inside.pop().ok_or("missing arguments")?;
        self.line = line;
        let mut windows = Vec::new();
        let mut intervals = Vec::new();
        for formal in &inline.windows {
            let count = formal
                .count
                .as_ref()
                .and_then(|n| inside.names.get(n))
                .map(|s| s.term);
            let (span, window) = self.window(&inside, &formal.part, &formal.buffer, count)?;
            self.apart(inside.block, &mut windows, window)?;
            intervals.push(span);
        }
        for (formal, span) in inline.windows.iter().zip(intervals) {
            let source = borrow::base(&formal.part)?;
            let write = formal.buffer.access == Access::Write;
            self.attach(&mut inside, &formal.binding, source, span, write)?;
            if let Some(saved) = &formal.snapshot {
                self.snapshot(&mut inside, saved, span)?;
            }
        }
        let outer = inside.names.clone();
        for (at, claim) in &inline.requires {
            let env = self.environment(&inside);
            let claim = self.flow.claim(&env, claim)?;
            let item = self.flow.blocks[inside.block].items.len();
            self.require(inside.block, *at, Reason::Precondition, claim);
            if self.flow.blocks[inside.block].items.len() > item {
                self.flow.sources.inlined.insert((inside.block, item), line);
            }
        }
        self.flow.rich = true;
        let results = inline.results.iter().map(|(n, _, k)| (n.clone(), *k));
        self.frames.push(Frame {
            results: results.collect(),
            exits: Vec::new(),
        });
        let open = self.lines(inside, &inline.body)?;
        let all = self.frames.pop().ok_or("missing frame")?.exits;
        if !open.is_empty() {
            return Err("missing return on this path".into());
        }
        let mut exits = Vec::new();
        for mut s in all {
            let Some(arm) = self.settled(&s, rest) else {
                exits.push(s);
                continue;
            };
            let env = self.environment(&s);
            for (at, claim) in &inline.ensures {
                let claim = self.flow.claim(&env, claim)?;
                self.require(s.block, *at, Reason::Postcondition, claim);
            }
            s.names.retain(|n, _| kept.contains(n));
            self.lines(s, arm)?;
        }
        let single = exits.len() == 1;
        let around = self.loops.iter().map(|l| l.header).collect::<Vec<_>>();
        if let [s] = &mut exits[..] {
            if self.flow.blocks[s.block].loops != around {
                let next = self.block(None, None);
                self.finish(s.block, End::Jump(next, Vec::new()))?;
                self.settle(next, s.block);
                self.start(next);
                s.block = next;
            }
        }
        let ends = exits.iter().map(|s| s.block).collect::<Vec<_>>();
        let split = self.nearest(&ends).unwrap_or(split);
        let ensures = (&inline.ensures[..], Reason::Postcondition);
        let mut next = self.join(split, &outer, exits, rest, ensures)?;
        if let Some(s) = next.as_mut() {
            if single {
                let env = self.environment(s);
                for (at, claim) in &inline.ensures {
                    let claim = self.flow.claim(&env, claim)?;
                    self.require(s.block, *at, Reason::Postcondition, claim);
                }
            }
            s.names.retain(|n, _| kept.contains(n));
        }
        Ok(next)
    }

    fn results(
        &mut self,
        block: usize,
        kinds: Vec<Width>,
        found: &[(Term, Tag)],
    ) -> Result<Vec<Term>, String> {
        if kinds.len() != found.len() {
            return Err("incorrect number of results".into());
        }
        for (kind, &(term, own)) in kinds.into_iter().zip(found) {
            if own != tag(kind) {
                return Err("incorrect return type".into());
            }
            self.fits(block, term, kind);
        }
        Ok(found.iter().map(|x| x.0).collect())
    }

    fn fits(&mut self, block: usize, x: Term, width: Width) {
        if let Some(size) = width.narrow() {
            let limit = self.flow.constant(width.most(&[]));
            self.need(block, size.reason(), Fact(x, Cmp::Le, limit));
        }
    }

    fn narrowed(&mut self, block: usize, slot: &Slot) {
        let named = slot
            .tag
            .filter(|w| matches!(w, Width::Bool | Width::Enum(_)));
        let width = named.unwrap_or(slot.width);
        if named.is_some() || width.narrow().is_some() {
            let limit = width.most(&self.function.enums);
            let limit = self.flow.constant(limit);
            let claim = Fact(slot.term, Cmp::Le, limit).into();
            self.flow.rich = true;
            self.flow.blocks[block].stated.push((self.line, claim));
        }
    }

    fn untouched(&mut self, before: Term, next: usize, windows: &[Window]) -> Vec<Claim> {
        let mut out = Vec::new();
        let zero = self.flow.constant(0);
        let signature = self.signature.clone();
        for buffer in signature
            .buffers
            .iter()
            .filter(|b| b.access == Access::Write)
        {
            let region = buffer.region;
            let all = self.flow.extent(region);
            let mut parts = Vec::new();
            let mut from = zero;
            for window in windows.iter().filter(|w| w.0 == region && w.3) {
                parts.push((from, window.1));
                from = self.finish_of(window);
            }
            parts.push((from, all));
            let after = self.current(next, region);
            for (lo, hi) in parts.into_iter().filter(|(lo, hi)| lo != hi) {
                let p = self.flow.params;
                self.flow.params += 1;
                let j = self.flow.term(Node::Param(p));
                let [new, old] =
                    [after, before].map(|m| self.flow.term(Node::Load(m, region, j, Size::Byte)));
                out.push(Claim {
                    bound: Some((p, lo, hi)),
                    guards: Vec::new(),
                    goal: Fact(new, Cmp::Eq, old),
                });
            }
        }
        out
    }

    fn finish_of(&mut self, window: &Window) -> Term {
        let size = self.flow.scaled(window.2, self.flow.unit(window.0));
        self.flow.term(Node::Add(window.1, size))
    }

    fn apart(
        &mut self,
        block: usize,
        windows: &mut Vec<Window>,
        new: Window,
    ) -> Result<(), String> {
        let facts = self.flow.facts_after(block);
        let mut place = 0;
        for (at, &old) in windows.iter().enumerate() {
            if old.0 != new.0 || !(old.3 || new.3) {
                continue;
            }
            let ends = [old, new].map(|w| self.finish_of(&w));
            let after = Fact(ends[0], Cmp::Le, new.1);
            let before = Fact(ends[1], Cmp::Le, old.1);
            self.flow.swaps.extend([(before, after), (after, before)]);
            let [first, second] = [before, after].map(|f| self.flow.entails(&facts, f));
            let against = [before, after].map(|f| self.flow.entails(&facts, f.invert()));
            if !first && !second && against == [true, true] {
                return Err("two slices of this call overlap, and one of them is written".into());
            }
            if !first && !second && !(old.3 && new.3) {
                let claim = Claim {
                    bound: None,
                    guards: vec![before.invert()],
                    goal: after,
                };
                self.require(block, self.line, Reason::Disjoint, claim);
            } else if first && !second {
                self.need(block, Reason::Disjoint, before);
            } else {
                self.need(block, Reason::Disjoint, after);
                if old.3 {
                    place = at + 1;
                }
            }
        }
        windows.insert(place, new);
        Ok(())
    }

    fn slice(&mut self, s: &Cursor, name: &str) -> Result<(Region, Term, Term), String> {
        if let Some(Origin::Borrow(k, _)) = s.names.get(name).and_then(|v| v.origin) {
            return Ok(self.views[k].interval);
        }
        let region = self.region(name)?;
        Ok((region, self.flow.constant(0), self.count(region)))
    }

    fn interval(&mut self, s: &Cursor, arg: &Expr) -> Result<(Region, Term, Term), String> {
        match arg {
            Expr::Name(name) => self.slice(s, name),
            Expr::Slice(name, lo, hi) => {
                let (region, base, end) = self.slice(s, name)?;
                if matches!(&**lo, Expr::Num(0)) && matches!(&**hi, Expr::Length(n) if n == name) {
                    return Ok((region, base, end));
                }
                let table = self
                    .function
                    .table(region)
                    .filter(|t| t.name == *name)
                    .map(|t| t.spec);
                let all = self
                    .flow
                    .implicit(table, |flow| flow.term(Node::Sub(end, base)));
                let (lo, hi) = (self.scalar(s, lo)?, self.scalar(s, hi)?);
                self.need(s.block, Reason::Range, Fact(lo, Cmp::Le, hi));
                self.need(s.block, Reason::Range, Fact(hi, Cmp::Le, all));
                let first = self.flow.term(Node::Add(base, lo));
                let last = self.flow.term(Node::Add(base, hi));
                Ok((region, first, last))
            }
            _ => Err("expected a slice".into()),
        }
    }

    fn window(
        &mut self,
        s: &Cursor,
        arg: &Expr,
        buffer: &Buffer,
        count: Option<Term>,
    ) -> Result<(borrow::Interval, Window), String> {
        let span @ (region, first, last) = self.interval(s, arg)?;
        if self.flow.unit(region) != buffer.unit {
            return Err(format!("'{}' has another element type", buffer.name));
        }
        let write = buffer.access == Access::Write;
        if !self.views.is_empty() {
            self.access(s, borrow::base(arg)?, span, write)?;
        }
        let start = self.flow.scaled(first, self.flow.unit(region));
        let len = self.flow.term(Node::Sub(last, first));
        if write && !self.signature.writes(region) {
            return Err(format!("'{}' needs a writable slice", buffer.name));
        }
        let len = match buffer.fixed.filter(|_| buffer.known) {
            Some(n) => {
                if let Some(m) = self.flow.number(len).filter(|&m| m != n) {
                    return Err(format!(
                        "'{}' is a slice of {n} elements and gets {m}",
                        buffer.name
                    ));
                }
                let count = self.flow.constant(n);
                self.need(s.block, Reason::Length, Fact(len, Cmp::Eq, count));
                count
            }
            None => match buffer.sized {
                Some(size) => {
                    let count = self.flow.counted(count.ok_or("missing length")?, size);
                    self.need(s.block, Reason::Length, Fact(len, Cmp::Eq, count));
                    count
                }
                None => len,
            },
        };
        Ok((span, (region, start, len, write)))
    }

    fn snapshot(
        &mut self,
        s: &mut Cursor,
        name: &str,
        span: borrow::Interval,
    ) -> Result<(), String> {
        self.fresh(s, name)?;
        let term = self.current(s.block, span.0);
        s.names.insert(
            name.to_owned(),
            Slot {
                term,
                tag: None,
                mutable: false,
                origin: Some(Origin::Snapshot(span)),
                width: Width::Word,
            },
        );
        Ok(())
    }

    fn environment(&mut self, s: &Cursor) -> Env {
        let zero = self.flow.constant(0);
        let entry = self.flow.term(Node::Memory);
        let mut env = Env::default();
        for buffer in self.signature.buffers.clone() {
            let len = self.flow.length(buffer.region);
            let memory = self.current(s.block, buffer.region);
            env.units.insert(buffer.name.clone(), buffer.unit);
            env.slices
                .insert(buffer.name.clone(), (memory, buffer.region, zero, len));
        }
        for (j, name) in self.function.signature.words.iter().enumerate() {
            let x = self.flow.blocks[s.block].state[j + 1];
            env.scalars.insert(name.clone(), (x, None));
            let old = self.flow.term(Node::Arg(WORDS + j));
            env.before.insert(name.clone(), old);
        }
        for (name, slot) in &s.names {
            let (memory, region, start, len) = match slot.origin {
                None => {
                    env.scalars.insert(name.clone(), (slot.term, slot.tag));
                    continue;
                }
                Some(origin) => {
                    let (saved, (region, lo, hi)) = match origin {
                        Origin::Snapshot(span) => (true, span),
                        Origin::Borrow(k, _) => (false, self.views[k].interval),
                    };
                    let start = self.flow.scaled(lo, self.flow.unit(region));
                    let len = self.flow.term(Node::Sub(hi, lo));
                    let memory = if !self.signature.writes(region) {
                        entry
                    } else if saved {
                        slot.term
                    } else {
                        self.current(s.block, region)
                    };
                    (memory, region, start, len)
                }
            };
            env.units.insert(name.clone(), self.flow.unit(region));
            env.slices
                .insert(name.clone(), (memory, region, start, len));
        }
        env
    }

    pub(super) fn current(&mut self, block: usize, region: Region) -> Term {
        match self.flow.blocks[block].left {
            Some(memory) if self.signature.writes(region) => memory,
            _ => self.flow.term(Node::Memory),
        }
    }

    fn remember(&mut self, block: usize, memory: Term) {
        self.flow.blocks[block].memory = Some(memory);
        self.flow.blocks[block].left = Some(memory);
    }

    fn refuel(&mut self, block: usize, j: usize) {
        let p = self.flow.params;
        self.flow.params += 1;
        self.flow.blocks[block].tanks.push((j, p));
        if let Some(name) = j.checked_sub(1) {
            let name = self.function.signature.words[name].clone();
            self.flow.titles.values.insert(p, name);
        }
        self.flow.blocks[block].state[j] = self.flow.term(Node::Param(p));
    }

    fn mixed(&mut self, block: usize, entries: &[usize]) -> Vec<Mixed> {
        let states = entries.iter().map(|&k| self.flow.blocks[k].state.clone());
        let states = states.collect::<Vec<_>>();
        let mut out = vec![Mixed::default(); entries.len()];
        let Some(first) = states.first() else {
            return out;
        };
        self.flow.blocks[block].state.clone_from(first);
        for j in 0..first.len() {
            if states.iter().all(|s| s[j] == first[j]) {
                continue;
            }
            self.refuel(block, j);
            let now = self.flow.blocks[block].state[j];
            for (mixed, state) in out.iter_mut().zip(&states).filter(|_| j > 0) {
                match self.flow.node(state[j]) {
                    Node::Param(p) if !self.flow.reaches(block, p) => {
                        mixed.map.insert(p, now);
                    }
                    _ => mixed.facts.push(Fact(now, Cmp::Eq, state[j])),
                }
            }
        }
        out
    }

    fn acts(&self, lines: &[Line]) -> bool {
        stores(lines, &|name| {
            let found = self.helpers.iter().find(|h| h.name == name);
            found.is_some_and(|h| h.effects)
        })
    }

    fn renew(&mut self, block: usize, call: Option<String>) {
        self.flow.renew_memory(block, self.line, call);
    }

    fn block(&mut self, above: Option<usize>, via: Option<Fact>) -> usize {
        let loops = self.loops.iter().map(|l| l.header).collect();
        self.flow.blocks.push(Block {
            above,
            via,
            loops,
            line: self.line,
            ..Block::default()
        });
        self.flow.blocks.len() - 1
    }

    fn start(&mut self, block: usize) {
        self.flow.order.push(block);
    }

    fn param(&mut self, block: usize) -> Term {
        let p = self.flow.params;
        self.flow.params += 1;
        self.flow.blocks[block].params.push(p);
        self.flow.term(Node::Param(p))
    }

    fn finish(&mut self, block: usize, end: End) -> Result<(), String> {
        if self.flow.blocks.len() > 4096 || self.flow.nodes.len() > 1 << 16 {
            return Err("function exceeds the control graph budget".into());
        }
        if let Some(numbers) = &mut self.flow.numbers {
            numbers.budget = numbers.budget.max(self.flow.nodes.len());
        }
        self.flow.blocks[block].end = end;
        for to in self.flow.blocks[block].targets() {
            self.flow.blocks[to].entries.push(block);
        }
        Ok(())
    }

    fn evaluate(&mut self, block: usize, why: Reason, claim: impl FnOnce() -> Claim) {
        let Some(checks) = &mut self.evaluation else {
            return;
        };
        if self.stating {
            return;
        }
        match why {
            Reason::Access
            | Reason::Range
            | Reason::Length
            | Reason::Disjoint
            | Reason::Byte
            | Reason::Narrowing
            | Reason::Addition
            | Reason::Multiplication
            | Reason::Subtraction
            | Reason::Division
            | Reason::Shift => checks.entry(block).or_default().push(claim()),
            Reason::Assertion
            | Reason::Invariant
            | Reason::Progress
            | Reason::Postcondition
            | Reason::Precondition => {}
        }
    }

    fn require(&mut self, block: usize, line: usize, why: Reason, claim: Claim) {
        if claim.is_plain() {
            let before = std::mem::replace(&mut self.line, line);
            self.need(block, why, claim.goal);
            self.line = before;
        } else {
            self.evaluate(block, why, || claim.clone());
            self.flow.blocks[block]
                .items
                .push(Item::Need(line, why, claim));
        }
    }

    fn clause(&mut self, block: usize, line: usize, why: Reason, claim: Claim, from: Clause) {
        let at = self.flow.blocks[block].items.len();
        self.require(block, line, why, claim);
        if self.flow.blocks[block].items.len() > at {
            self.flow.sources.needs.insert((block, at), from);
        }
    }

    pub(super) fn need(&mut self, block: usize, why: Reason, fact: Fact) {
        let trivial = match (self.flow.number(fact.0), self.flow.number(fact.2)) {
            (Some(a), Some(b)) => fact.1.test(a, b),
            _ => fact.0 == fact.2 && fact.1.test(0, 0),
        };
        if !trivial {
            self.evaluate(block, why, || fact.into());
        }
        let mut items = self.flow.blocks[block].items.iter();
        let holds = |i: &Item| !self.tested || matches!(i, Item::Typed(..));
        if !trivial && !items.any(|i| i.fact() == Some(fact) && holds(i)) {
            self.flow.blocks[block]
                .items
                .push(Item::Need(self.line, why, fact.into()));
        }
    }

    pub(super) fn scalar(&mut self, s: &Cursor, e: &Expr) -> Result<Term, String> {
        match self.expr(s, e)? {
            (x, None) => Ok(x),
            _ => Err("expected a number".into()),
        }
    }

    fn region(&self, name: &str) -> Result<Region, String> {
        self.signature
            .buffer(name)
            .map(|b| b.region)
            .ok_or_else(|| format!("unknown input slice '{name}'"))
    }

    pub(super) fn expr(&mut self, s: &Cursor, e: &Expr) -> Result<(Term, Tag), String> {
        let node = match e {
            Expr::Num(n) => Node::Num(*n),
            Expr::Variant(width, n) => return Ok((self.flow.constant(*n), tag(*width))),
            Expr::Name(name) => {
                let slot = s
                    .names
                    .get(name)
                    .filter(|slot| slot.origin.is_none())
                    .ok_or_else(|| format!("expected a scalar in scope, found '{name}'"))?;
                return Ok((slot.term, slot.tag));
            }
            Expr::Length(name) => {
                let (_, lo, hi) = self.slice(s, name)?;
                return Ok((self.flow.term(Node::Sub(hi, lo)), None));
            }
            Expr::Old(inner) => return self.expr(s, inner),
            Expr::Lane(op, all) => return self.laned(s, *op, all),
            Expr::At(name, index, Part::Element) if self.vector(s, name).is_some() => {
                return self.part(s, name, index);
            }
            Expr::At(name, index, part) => {
                let (region, lo, hi) = self.slice(s, name)?;
                let len = self.flow.term(Node::Sub(hi, lo));
                let start = self.flow.scaled(lo, self.flow.unit(region));
                let place = self.scalar(s, index)?;
                let (within, size) = self.reach(s.block, region, len, place, *part)?;
                self.element_access(s, name, (region, lo, place), size, false)?;
                let index = self.flow.term(Node::Add(start, within));
                let memory = self.current(s.block, region);
                let value = self.flow.term(Node::Load(memory, region, index, size));
                if self.evaluation.is_some()
                    && !self.stating
                    && self.flow.arrays().any(|(slot, _)| slot == region.0)
                {
                    self.local_reads.entry(s.block).or_default().push(value);
                }
                if let Part::Lanes(lane) = *part {
                    self.flow.wide.insert(value);
                    self.made(s.block, value);
                    return Ok((value, Some(Width::Vector(lane))));
                }
                if self.evaluation.is_none()
                    && !self.tested
                    && !self.stating
                    && self.function.table(region).is_none()
                {
                    if let Some(stored) = self.forward(s.block, value) {
                        return Ok((stored, None));
                    }
                }
                if let Ok(limit) = u64::try_from(size.limit() - 1) {
                    let limit = self.flow.constant(limit);
                    let fact = Fact(value, Cmp::Le, limit);
                    let seen = std::iter::successors(Some(s.block), |&k| self.flow.blocks[k].above)
                        .flat_map(|k| &self.flow.blocks[k].items)
                        .any(|i| matches!(i, Item::Typed(x, _) if *x == value));
                    if !seen {
                        self.flow.blocks[s.block]
                            .items
                            .push(Item::Typed(value, fact));
                    }
                }
                let table = self
                    .function
                    .table(region)
                    .filter(|t| !self.tested && t.size == size);
                if let Some(spec) = table.map(|t| t.spec) {
                    let position = self.flow.term(Node::Add(lo, place));
                    let list = self.flow.list(vec![Actual::Scalar(position)]);
                    let known = self.flow.term(Node::Spec(spec, list));
                    self.need(s.block, Reason::Assertion, Fact(known, Cmp::Eq, value));
                }
                return Ok((value, None));
            }
            Expr::Plus(a, b) | Expr::Times(a, b) => {
                let (a, b) = (self.scalar(s, a)?, self.scalar(s, b)?);
                let (node, why) = if matches!(e, Expr::Plus(..)) {
                    (Node::Add(a, b), Reason::Addition)
                } else {
                    (Node::Mul(a, b), Reason::Multiplication)
                };
                let value = self.flow.term(node);
                let max = self.flow.constant(u64::MAX);
                self.need(s.block, why, Fact(value, Cmp::Le, max));
                return Ok((value, None));
            }
            Expr::Minus(a, b) => {
                let (a, b) = (self.scalar(s, a)?, self.scalar(s, b)?);
                self.need(s.block, Reason::Subtraction, Fact(b, Cmp::Le, a));
                Node::Sub(a, b)
            }
            Expr::Binary(op, a, b) => {
                let (a, b) = (self.expr(s, a)?, self.expr(s, b)?);
                return match (a, b) {
                    ((a, None), (b, None)) => self.binary(s, *op, a, b),
                    (a, b) => self.wide(s, *op, a, b),
                };
            }
            Expr::Spec(..) => {
                return Err("a specification function has no machine code".into());
            }
            Expr::Predicate(_) => return Err("a comparison is not a number".into()),
            Expr::Record(..) => return Err("expected a scalar, found a struct".into()),
            Expr::Slice(..) | Expr::Find(..) | Expr::Matches(..) => {
                return Err("test a pattern in a condition, a return or a let".into())
            }
        };
        Ok((self.flow.term(node), None))
    }

    fn widen(&mut self, slot: &Slot) {
        if matches!(slot.tag, Some(Width::Vector(_))) {
            self.flow.wide.insert(slot.term);
        }
    }

    fn count(&mut self, region: Region) -> Term {
        match self.function.table(region) {
            Some(t) => self
                .flow
                .implicit(Some(t.spec), |flow| flow.constant(t.count)),
            None => self.flow.length(region),
        }
    }

    fn reach(
        &mut self,
        block: usize,
        region: Region,
        length: Term,
        index: Term,
        part: Part,
    ) -> Result<(Term, Size), String> {
        let unit = self.flow.unit(region);
        let (offset, size) = unit.part(part)?;
        let fact = if size == Size::Quad {
            let count = self.flow.constant(16 / unit.stride);
            let end = self.flow.term(Node::Add(index, count));
            Fact(end, Cmp::Le, length)
        } else if unit != Unit::BYTE || size == Size::Byte {
            Fact(index, Cmp::Lt, length)
        } else {
            let width = self.flow.constant(size.bytes());
            let end = self.flow.term(Node::Add(index, width));
            Fact(end, Cmp::Le, length)
        };
        if let Part::Named(k, _) = part {
            let name = self.function.fields[k].clone();
            self.flow.titles.fields.entry(fact).or_insert(name);
        }
        self.need(block, Reason::Access, fact);
        Ok((self.flow.spot(index, unit, offset), size))
    }

    fn fits_store(&self, value: Term, size: Size) -> bool {
        if size == Size::Double {
            return true;
        }
        let fits = |n| u128::from(n) < size.limit();
        match self.flow.node(value) {
            Node::Num(n) => fits(n),
            Node::Load(.., own) => own.bytes() <= size.bytes(),
            Node::Arg(slot) => self
                .signature
                .scalars
                .iter()
                .any(|s| s.slot == slot && fits(s.width.most(&self.function.enums))),
            Node::Mod(_, limit) => self
                .flow
                .number(limit)
                .is_some_and(|n| n != 0 && fits(n - 1)),
            _ => false,
        }
    }

    fn forward(&mut self, block: usize, x: Term) -> Option<Term> {
        let Node::Load(mut memory, region, j, read) = self.flow.node(x) else {
            return None;
        };
        if read == Size::Quad || !matches!(self.flow.node(memory), Node::Store(..)) {
            return None;
        }
        let items = &self.flow.blocks[block].items;
        let writes = items.iter().rev().filter_map(|item| match item {
            Item::Write(m) => Some(*m),
            _ => None,
        });
        let mut steps = Vec::new();
        let mut source = None;
        for m in writes.take(RECENT_WRITES) {
            let Node::Store(before, at, i, value, wrote) = self.flow.node(m) else {
                return None;
            };
            if m != memory || at != region || wrote == Size::Quad {
                return None;
            }
            let side = self.flow.read_back(block, i, wrote, j, read)?;
            steps.push((m, side));
            if matches!(side, ReadBack::Same) {
                source = self.fits_store(value, read).then_some(value);
                break;
            }
            memory = before;
            if self.flow.node(value) == Node::Load(memory, region, j, read) {
                source = Some(value);
                break;
            }
        }
        let source = source?;
        let mut result = source;
        for (m, side) in steps.into_iter().rev() {
            let load = self.flow.term(Node::Load(m, region, j, read));
            let fact = Fact(load, Cmp::Eq, result);
            let items = &mut self.flow.blocks[block].items;
            if !items
                .iter()
                .any(|it| matches!(it, Item::Forward(f, _) if *f == fact))
            {
                items.push(Item::Forward(fact, side));
            }
            result = load;
        }
        Some(source)
    }

    fn write(
        &mut self,
        s: &Cursor,
        name: &str,
        index: &Expr,
        value: &Expr,
        part: Part,
    ) -> Result<(), String> {
        let (region, lo, hi) = self
            .slice(s, name)
            .map_err(|_| format!("'{name}' is not a writable range"))?;
        let place = self.scalar(s, index)?;
        let length = self.flow.term(Node::Sub(hi, lo));
        let (within, size) = self.reach(s.block, region, length, place, part)?;
        self.element_access(s, name, (region, lo, place), size, true)?;
        let start = self.flow.scaled(lo, self.flow.unit(region));
        let index = self.flow.term(Node::Add(start, within));
        let value = match (self.expr(s, value)?, part) {
            ((x, None), part) if !matches!(part, Part::Lanes(_)) => x,
            ((x, Some(Width::Vector(own))), Part::Lanes(lane)) if own == lane => x,
            (_, Part::Lanes(_)) => return Err("expected a vector of this type".into()),
            _ => return Err("expected a number".into()),
        };
        let value = self.flow.once(value);
        if let Ok(limit) = u64::try_from(size.limit() - 1) {
            let limit = self.flow.constant(limit);
            self.need(s.block, size.reason(), Fact(value, Cmp::Le, limit));
        }
        let before = self.current(s.block, region);
        let memory = self
            .flow
            .term(Node::Store(before, region, index, value, size));
        let block = &mut self.flow.blocks[s.block];
        block.items.push(Item::Write(memory));
        block.left = Some(memory);
        Ok(())
    }

    pub(super) fn binary(
        &mut self,
        s: &Cursor,
        op: Op,
        a: Term,
        b: Term,
    ) -> Result<(Term, Tag), String> {
        if let Some(found) = self.signed(s.block, op, a, b)? {
            return Ok((found, None));
        }
        let zero = self.flow.constant(0);
        match op {
            Op::Div | Op::Rem => {
                self.need(s.block, Reason::Division, Fact(zero, Cmp::Lt, b));
                if self.flow.number(b) == Some(0) {
                    return Err("division by zero".into());
                }
            }
            Op::Shl | Op::Shr if self.flow.number(b).is_none() => {
                let limit = self.flow.constant(63);
                self.need(s.block, Reason::Shift, Fact(b, Cmp::Le, limit));
                self.flow.constant(1);
                let power = self.flow.term(Node::Pow2(b));
                self.typed(s.block, power);
                if op == Op::Shl && self.flow.number(a) == Some(1) {
                    return Ok((power, None));
                }
            }
            _ => {}
        }
        let node = self.flow.operate(op, a, b)?;
        let value = self.flow.term(node);
        if self.flow.number(value).is_some() {
            return Ok((value, None));
        }
        let direct = self
            .flow
            .number(b)
            .is_some_and(|n| super::exponent(n).is_some());
        if let (Op::Rem, false) = (op, direct) {
            let quotient = self.flow.term(Node::Div(a, b));
            self.typed(s.block, quotient);
            let whole = self.flow.term(Node::Mul(b, quotient));
            let rest = self.flow.term(Node::Sub(a, whole));
            self.typed(s.block, value);
            self.flow.blocks[s.block]
                .items
                .push(Item::Typed(value, Fact(rest, Cmp::Eq, value)));
            return Ok((rest, None));
        }
        self.typed(s.block, value);
        Ok((value, None))
    }

    fn signed(&mut self, block: usize, op: Op, a: Term, b: Term) -> Result<Option<Term>, String> {
        match op {
            Op::Signed | Op::Natural => return Ok(Some(a)),
            Op::Into | Op::Onto => {
                let half = self.flow.constant((1 << 63) - 1);
                self.need(block, Reason::Narrowing, Fact(a, Cmp::Le, half));
                return Ok(Some(a));
            }
            Op::Fits => {
                let bits = self.flow.number(b).ok_or("missing size of a number")?;
                let up = self.flow.flip(a);
                let room = 1u64 << (bits - 1);
                let least = self.flow.constant((1 << 63) - room);
                let most = self.flow.constant((1 << 63) + (room - 1));
                self.need(block, Reason::Narrowing, Fact(least, Cmp::Le, up));
                self.need(block, Reason::Narrowing, Fact(up, Cmp::Le, most));
                return Ok(Some(a));
            }
            Op::Flip | Op::Extend => {}
            Op::Slide => {
                let limit = self.flow.constant(63);
                self.need(block, Reason::Shift, Fact(b, Cmp::Le, limit));
            }
            Op::Share | Op::Rest => {
                let zero = self.flow.constant(0);
                self.need(block, Reason::Division, Fact(zero, Cmp::Lt, b));
                let (top, max) = (self.flow.constant(1 << 63), self.flow.constant(u64::MAX));
                let own = |flow: &Flow, x: Term, n: u64| flow.number(x).is_none_or(|k| k == n);
                if own(&self.flow, a, 1 << 63) && own(&self.flow, b, u64::MAX) {
                    let claim = Claim {
                        bound: None,
                        guards: vec![Fact(a, Cmp::Eq, top)],
                        goal: Fact(b, Cmp::Ne, max),
                    };
                    self.require(block, self.line, Reason::Division, claim);
                }
                let share = self.flow.operate(Op::Share, a, b)?;
                let share = self.flow.term(share);
                self.typed(block, share);
            }
            Op::Join | Op::Take | Op::Grow => {
                let (x, y) = (self.flow.number(a), self.flow.number(b));
                if let Some((x, y)) = x.zip(y) {
                    let (x, y) = (x.cast_signed(), y.cast_signed());
                    let found = match op {
                        Op::Join => x.checked_add(y),
                        Op::Take => x.checked_sub(y),
                        _ => x.checked_mul(y),
                    };
                    let found = found.ok_or("this constant does not fit in i64")?;
                    return Ok(Some(self.flow.constant(found.cast_unsigned())));
                }
            }
            _ => return Ok(None),
        }
        let node = self.flow.operate(op, a, b)?;
        let value = self.flow.term(node);
        if matches!(op, Op::Join | Op::Take | Op::Grow) && value != a {
            let why = match op {
                Op::Join => Reason::Addition,
                Op::Take => Reason::Subtraction,
                _ => Reason::Multiplication,
            };
            match self.flow.limits(value) {
                Some((needs, ..)) => {
                    for fact in needs {
                        self.need(block, why, fact);
                    }
                }
                None => {
                    for claim in self.flow.products(a, b) {
                        self.require(block, self.line, why, claim);
                    }
                }
            }
        }
        self.typed(block, value);
        Ok(Some(value))
    }

    fn typed(&mut self, block: usize, x: Term) {
        for axiom in self.flow.axioms(x, false) {
            let before = self.flow.facts_after(block);
            if before.contains(&axiom.fact)
                || axiom
                    .guards
                    .iter()
                    .any(|&g| !before.contains(&g) && !self.flow.entails(&before, g))
            {
                continue;
            }
            self.flow.blocks[block]
                .items
                .push(Item::Typed(x, axiom.fact));
        }
    }

    fn comparable(left: Tag, op: Cmp, right: Tag) -> Result<(), String> {
        if left != right {
            return Err("incompatible types in comparison".into());
        }
        if let Some(Width::Vector(_)) = left {
            return Err("compare vectors with eq, lt, le, gt or ge, which give a mask".into());
        }
        if left.is_some() && !matches!(op, Cmp::Eq | Cmp::Ne) {
            return Err("booleans and enum variants support only equality and inequality".into());
        }
        Ok(())
    }

    fn condition(&mut self, s: &Cursor, c: &Condition) -> Result<Fact, String> {
        let (a, left) = self.expr(s, &c.0)?;
        let (b, right) = self.expr(s, &c.2)?;
        Self::comparable(left, c.1, right)?;
        Ok(self.flow.prepared(Fact(a, c.1, b)))
    }

    fn agreed(&mut self, s: &Cursor, g: &'a Guard, take: &'a [Line]) -> Result<bool, String> {
        let (Guard::Test(line, c), [Line(_, Stmt::Set(name, value))]) = (g, take) else {
            return Ok(false);
        };
        let (first, tag) = self.expr(s, value)?;
        if s.names
            .get(name)
            .is_none_or(|slot| !slot.mutable || (slot.term, &slot.tag) != (first, &tag))
        {
            return Ok(false);
        }
        self.line = *line;
        self.condition(s, c)?;
        Ok(true)
    }

    fn guard(&mut self, s: &Cursor, g: &'a Guard, yes: usize, no: usize) -> Result<(), String> {
        match g {
            Guard::Test(line, c) => {
                self.line = *line;
                let fact = self.condition(s, c)?;
                self.finish(s.block, End::Branch(fact, yes, no))
            }
            Guard::Not(inner) => self.guard(s, inner, no, yes),
            Guard::Do(lines, inner) => {
                let ends = self.lines(s.clone(), lines)?;
                let [end] = ends.as_slice() else {
                    return Err("a condition needs one path to its test".into());
                };
                self.guard(end, inner, yes, no)
            }
            Guard::And(a, b) | Guard::Or(a, b) => {
                let next = self.block(Some(s.block), None);
                if matches!(g, Guard::And(..)) {
                    self.guard(s, a, next, no)?;
                } else {
                    self.guard(s, a, yes, next)?;
                }
                self.settle(next, s.block);
                self.start(next);
                let s = Cursor {
                    block: next,
                    names: s.names.clone(),
                };
                self.guard(&s, b, yes, no)
            }
        }
    }

    fn settle(&mut self, block: usize, split: usize) {
        let entries = self.flow.blocks[block].entries.clone();
        let split = self.nearest(&entries).unwrap_or(split);
        if let Some(memory) = entries.first().and_then(|&k| self.flow.blocks[k].left) {
            self.remember(block, memory);
        }
        self.flow.blocks[block].above = Some(split);
        let mixed = self.mixed(block, &entries);
        let taken = |flow: &Flow, from: usize| match flow.blocks[from].end {
            End::Branch(fact, yes, _) if yes == block => Some(fact),
            End::Branch(fact, ..) => Some(fact.invert()),
            _ => None,
        };
        if let [from] = entries[..] {
            if let Some(via) = taken(&self.flow, from) {
                self.flow.blocks[block].above = Some(from);
                self.flow.blocks[block].via = Some(via);
            }
            return;
        }
        let mut paths = Vec::new();
        for (from, mixed) in entries.into_iter().zip(mixed) {
            let mut route = self.route(from, split);
            if !mixed.map.is_empty() {
                route = self.renamed(&route, &mixed.map);
            }
            route.facts.extend(mixed.facts);
            let mut facts = self.visible(&route, block);
            let last = taken(&self.flow, from);
            let shown = last.filter(|&f| self.flow.shown(f, block));
            facts.facts.extend(shown);
            let notes = match self.tested {
                true => Vec::new(),
                false => self.flow.resolved(from, split, block, last),
            };
            for (claim, fact) in notes {
                if !facts.facts.contains(&fact) {
                    facts.facts.push(fact);
                    self.flow.blocks[block].notes.push((from, claim, fact));
                }
            }
            paths.push(facts);
        }
        self.flow.blocks[block].cases = settled(paths);
    }

    fn nearest(&self, entries: &[usize]) -> Option<usize> {
        let chain = |k: usize| {
            std::iter::successors(Some(k), |&k| self.flow.blocks[k].above).collect::<Vec<_>>()
        };
        let (first, rest) = entries.split_first()?;
        let rest = rest.iter().map(|&k| chain(k)).collect::<Vec<_>>();
        chain(*first)
            .into_iter()
            .find(|k| rest.iter().all(|c| c.contains(k)))
    }

    fn route(&self, from: usize, split: usize) -> Path {
        let mut path = Path::default();
        let leaving = !self.tested && self.broken.contains(&from);
        let mut at = Some(from);
        while let Some(k) = at.filter(|&k| k != split) {
            if leaving {
                for (_, claim) in self
                    .shown
                    .iter()
                    .rev()
                    .filter(|x| x.0 == k && !x.1.is_plain())
                {
                    if !path.claims.contains(claim) {
                        path.claims.push(claim.clone());
                    }
                }
            }
            path.facts.extend(self.flow.blocks[k].via);
            if !self.flow.blocks[k].cases.is_empty() {
                path.inner.push(self.flow.blocks[k].cases.clone());
            }
            let stated = self.flow.blocks[k].stated.iter().rev();
            if !self.tested {
                path.claims.extend(stated.map(|(_, claim)| claim.clone()));
            }
            at = self.flow.blocks[k].above;
        }
        path.facts.reverse();
        path.claims.reverse();
        path.inner.reverse();
        path
    }

    fn hidden(&self, path: &Path, block: usize) -> BTreeMap<usize, Term> {
        let mut out = BTreeMap::new();
        let claims = path.claims.iter().filter(|c| c.is_plain());
        for Fact(a, op, b) in claims.map(|c| c.goal).chain(path.facts.iter().copied()) {
            for (x, y) in [(a, b), (b, a)] {
                let Node::Param(p) = self.flow.node(x) else {
                    continue;
                };
                let used = self.flow.scope(Fact(y, op, y));
                let seen = used.iter().all(|&q| self.flow.reaches(block, q));
                if op == Cmp::Eq && seen && !self.flow.reaches(block, p) {
                    out.entry(p).or_insert(y);
                }
            }
        }
        out
    }

    fn divided(&mut self, inner: &mut [Vec<Path>], block: usize, (own, value): (Term, Term)) {
        for path in inner.iter_mut().flatten() {
            let told = self.hidden(path, block);
            let value = self.flow.replace(value, &told);
            let used = self.flow.scope(Fact(value, Cmp::Eq, value));
            if used.iter().all(|&p| self.flow.reaches(block, p)) {
                path.facts.push(Fact(own, Cmp::Eq, value));
            } else {
                self.divided(&mut path.inner, block, (own, value));
            }
        }
    }

    fn renamed(&mut self, path: &Path, map: &BTreeMap<usize, Term>) -> Path {
        Path {
            facts: path
                .facts
                .iter()
                .map(|&f| self.flow.replace_fact(f, map))
                .collect(),
            claims: path
                .claims
                .iter()
                .map(|c| self.flow.replace_claim(c, map))
                .collect(),
            inner: path
                .inner
                .iter()
                .map(|paths| paths.iter().map(|p| self.renamed(p, map)).collect())
                .collect(),
        }
    }

    fn visible(&self, path: &Path, block: usize) -> Path {
        let own = self.flow.blocks[block].owned().collect::<Vec<_>>();
        let mut facts = path.facts.clone();
        facts.retain(|&f| {
            let used = self.flow.scope(f);
            used.iter()
                .all(|&p| own.contains(&p) || self.flow.reaches(block, p))
        });
        let mut claims = path.claims.clone();
        claims.retain(|claim| {
            let mut used = claim
                .parts()
                .flat_map(|f| self.flow.scope(f))
                .collect::<Vec<_>>();
            used.retain(|&p| claim.bound.is_none_or(|b| b.0 != p));
            (used.iter().any(|p| own.contains(p)) || self.shown.iter().any(|x| x.1 == *claim))
                && used
                    .iter()
                    .all(|&p| own.contains(&p) || self.flow.reaches(block, p))
        });
        let (plain, claims) = claims.into_iter().partition::<Vec<_>, _>(Claim::is_plain);
        for claim in plain {
            if !facts.contains(&claim.goal) {
                facts.push(claim.goal);
            }
        }
        let inner = path.inner.iter().map(|paths| {
            let paths = paths
                .iter()
                .map(|p| self.visible(p, block))
                .collect::<Vec<_>>();
            settled(paths)
        });
        Path {
            facts,
            claims,
            inner: inner.filter(|c| !c.is_empty()).collect(),
        }
    }

    fn join(
        &mut self,
        split: usize,
        outer: &BTreeMap<String, Slot>,
        mut incoming: Vec<Cursor>,
        rest: &[Line],
        (claims, reason): (&[(usize, crate::parse::Claim)], Reason),
    ) -> Result<Option<Cursor>, String> {
        for s in &mut incoming {
            s.names.retain(|name, _| outer.contains_key(name));
        }
        if incoming.len() < 2 {
            return Ok(incoming.pop());
        }
        let sources = incoming.iter().map(|s| s.block).collect::<Vec<_>>();
        let split = self.nearest(&sources).unwrap_or(split);
        let block = self.block(Some(split), None);
        let mut paths = Vec::new();
        for s in &incoming {
            paths.push(self.route(s.block, split));
        }
        let lefts = incoming
            .iter()
            .map(|s| self.flow.blocks[s.block].left)
            .collect::<Vec<_>>();
        match lefts[0] {
            Some(memory) if lefts.iter().all(|&l| l == lefts[0]) => self.remember(block, memory),
            _ => self.renew(block, None),
        }
        let mixed = self.mixed(block, &sources);
        let mut names = outer.clone();
        let mut args = vec![Vec::new(); incoming.len()];
        let mut maps = vec![BTreeMap::new(); incoming.len()];
        let mut equal = vec![Vec::new(); incoming.len()];
        let told = paths.iter().map(|p| self.hidden(p, block));
        let told = told.collect::<Vec<_>>();
        for (name, slot) in &mut names {
            let values = incoming
                .iter()
                .map(|s| s.names[name].term)
                .collect::<Vec<_>>();
            if values.iter().all(|&v| v == values[0]) {
                slot.term = values[0];
                continue;
            }
            slot.term = self.param(block);
            self.titled(slot.term, name);
            self.widen(slot);
            self.narrowed(block, slot);
            for (at, value) in values.into_iter().enumerate() {
                args[at].push(value);
                let used = self.flow.scope(Fact(value, Cmp::Eq, value));
                if used.iter().all(|&p| self.flow.reaches(block, p)) {
                    equal[at].push(Fact(slot.term, Cmp::Eq, value));
                } else if let Node::Param(p) = self.flow.node(value) {
                    maps[at].insert(p, slot.term);
                } else {
                    let value = self.flow.replace(value, &told[at]);
                    let used = self.flow.scope(Fact(value, Cmp::Eq, value));
                    if used.iter().all(|&p| self.flow.reaches(block, p)) {
                        equal[at].push(Fact(slot.term, Cmp::Eq, value));
                    } else {
                        self.divided(&mut paths[at].inner, block, (slot.term, value));
                    }
                }
            }
        }
        for ((map, equal), mixed) in maps.iter_mut().zip(&mut equal).zip(mixed) {
            map.extend(mixed.map);
            equal.extend(mixed.facts);
        }
        if let Some(p) = self.flow.blocks[block].fresh {
            let memory = self.flow.term(Node::Param(p));
            for (at, left) in lefts.into_iter().enumerate() {
                let left = left.ok_or("missing memory at a join")?;
                match self.flow.node(left) {
                    Node::Param(q) if !self.flow.reaches(block, q) => {
                        maps[at].insert(q, memory);
                    }
                    _ => paths[at].facts.push(Fact(memory, Cmp::Eq, left)),
                }
            }
        }
        for ((path, map), equal) in paths.iter_mut().zip(&maps).zip(equal) {
            let found = self.renamed(path, map);
            *path = self.visible(&found, block);
            for &fact in &equal {
                for fact in self.flow.exact(fact) {
                    let used = self.flow.scope(fact);
                    let seen = used.iter().all(|&p| self.flow.reaches(block, p));
                    if seen && !path.facts.contains(&fact) {
                        path.facts.push(fact);
                    }
                }
            }
            path.facts.extend(equal);
        }
        self.flow.blocks[block].cases = settled(paths);
        let joined = Cursor { block, names };
        for Line(line, stmt) in rest {
            let env = self.environment(&joined);
            let claims = match stmt {
                Stmt::Assert(c) if c.sought().is_some() => {
                    let parts = c.sought().into_iter().flatten();
                    let parts = parts.map(|claim| self.flow.claim(&env, &claim));
                    parts.collect::<Result<_, _>>()?
                }
                Stmt::Assert(c) => vec![self.stated(&joined, c)?.into()],
                Stmt::State(claims) => claims
                    .iter()
                    .map(|claim| self.flow.claim(&env, claim))
                    .collect::<Result<_, _>>()?,
                _ => break,
            };
            self.flow.rich = true;
            let stated = &mut self.flow.blocks[block].stated;
            stated.extend(claims.into_iter().map(|claim| (*line, claim)));
        }
        for (line, claim) in claims {
            let env = self.environment(&joined);
            let claim = self.flow.claim(&env, claim)?;
            self.flow.blocks[block].stated.push((*line, claim));
        }
        for (s, args) in incoming.iter().zip(args) {
            self.establish(s.block, block, &args, reason);
            self.finish(s.block, End::Jump(block, args))?;
        }
        self.start(block);
        Ok(Some(joined))
    }

    fn lines(&mut self, mut s: Cursor, lines: &'a [Line]) -> Result<Vec<Cursor>, String> {
        let releases = borrow::releases(lines);
        for (at, Line(line, stmt)) in lines.iter().enumerate() {
            if let Some(names) = releases.get(&at) {
                for name in names {
                    s.release(name);
                }
            }
            self.line = *line;
            crate::heap::at(*line);
            let rest = &lines[at + 1..];
            match stmt {
                Stmt::Let(name, e @ Expr::Slice(..), writable, None) => {
                    self.borrow(&mut s, name, e, *writable)?;
                }
                Stmt::Let(name, e, mutable, width) => {
                    let (term, tag) = self.expr(&s, e)?;
                    if let Some(width) = *width {
                        if tag != super::spec::tag(width) {
                            return Err(format!("incompatible type assigned to '{name}'"));
                        }
                        self.fits(s.block, term, width);
                    }
                    if self.signature.buffer(name).is_some()
                        || s.names.contains_key(name)
                        || name == "result"
                    {
                        return Err(format!("reserved or repeated binding '{name}'"));
                    }
                    s.names.insert(
                        name.clone(),
                        Slot {
                            term,
                            tag,
                            mutable: *mutable,
                            origin: None,
                            width: width.unwrap_or(Width::Word),
                        },
                    );
                }
                Stmt::BindCall(name, function, args, mutable) => {
                    let (next, found) = self.call(&s, function, args)?;
                    let [(term, tag)] = found.as_slice() else {
                        return Err(format!("unpack the results of '{function}'"));
                    };
                    self.fresh(&s, name)?;
                    s = next;
                    self.titled(*term, name);
                    s.names.insert(
                        name.clone(),
                        Slot {
                            term: *term,
                            tag: *tag,
                            mutable: *mutable,
                            origin: None,
                            width: Width::Word,
                        },
                    );
                }
                Stmt::Unpack(names, function, args) => {
                    let (next, found) = self.call(&s, function, args)?;
                    if found.len() != names.len() {
                        return Err(format!("'{function}' returns another number of results"));
                    }
                    s = next;
                    for ((name, mutable), (term, tag)) in names.iter().zip(found) {
                        if name == "_" {
                            continue;
                        }
                        self.fresh(&s, name)?;
                        self.titled(term, name);
                        s.names.insert(
                            name.clone(),
                            Slot {
                                term,
                                tag,
                                mutable: *mutable,
                                origin: None,
                                width: Width::Word,
                            },
                        );
                    }
                }
                Stmt::Call(function, args) => {
                    let (next, found) = self.call(&s, function, args)?;
                    self.leave(*line, next, &found)?;
                    return Ok(Vec::new());
                }
                Stmt::Set(name, e) => {
                    let (term, tag) = self.expr(&s, e)?;
                    let slot = s
                        .names
                        .get_mut(name)
                        .filter(|slot| slot.mutable)
                        .ok_or_else(|| format!("expected a mutable variable, found '{name}'"))?;
                    if slot.tag != tag {
                        return Err(format!("incompatible type assigned to '{name}'"));
                    }
                    slot.term = term;
                    self.titled(term, name);
                    let width = slot.width;
                    self.fits(s.block, term, width);
                }
                Stmt::Assert(c) if c.sought().is_some() => {
                    self.flow.rich = true;
                    let env = self.environment(&s);
                    for claim in c.sought().iter().flatten() {
                        let claim = self.flow.claim(&env, claim)?;
                        self.shown.push((s.block, claim.clone()));
                        self.require(s.block, *line, Reason::Assertion, claim);
                    }
                }
                Stmt::Assert(c) => {
                    let fact = self.stated(&s, c)?;
                    self.need(s.block, Reason::Assertion, fact);
                }
                Stmt::State(claims) => {
                    self.flow.rich = true;
                    let env = self.environment(&s);
                    let why = match super::adopt::written_out() {
                        true => Reason::Invariant,
                        false => Reason::Assertion,
                    };
                    for claim in claims {
                        let claim = self.flow.claim(&env, claim)?;
                        self.shown.push((s.block, claim.clone()));
                        self.require(s.block, *line, why, claim);
                    }
                }
                Stmt::Return(e) => {
                    self.returning(*line, s, std::slice::from_ref(e))?;
                    return Ok(Vec::new());
                }
                Stmt::Inline(inline) => {
                    let Some(next) = self.inline(s, *line, inline, rest)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::Give(values) => {
                    self.returning(*line, s, values)?;
                    return Ok(Vec::new());
                }
                Stmt::If(guard, yes, no) if self.decided(&s, guard).is_some() => {
                    let taken = self.decided(&s, guard) == Some(true);
                    let mut ends = self.lines(s.clone(), if taken { yes } else { no })?;
                    for end in &mut ends {
                        end.names.retain(|name, _| s.names.contains_key(name));
                    }
                    if rest.is_empty() {
                        return Ok(ends);
                    }
                    let Some(next) = self.join(s.block, &s.names, ends, rest, PLAIN)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::If(guard, yes, no) => {
                    let split = s.block;
                    let before = at.checked_sub(1).map(|k| &lines[k].1);
                    let level = matches!(before, Some(Stmt::Level(true)));
                    let soft = matches!(before, Some(Stmt::Level(false)));
                    if self.evaluation.is_none()
                        && !level
                        && !soft
                        && self.dispatch(&s, &lines[at..])?
                    {
                        return Ok(Vec::new());
                    }
                    if self.evaluation.is_none() && level && self.agreed(&s, guard, yes)? {
                        continue;
                    }
                    self.flow.blocks[split].level = level;
                    self.flow.blocks[split].soft = soft;
                    let blocks = [self.block(None, None), self.block(None, None)];
                    self.guard(&s, guard, blocks[0], blocks[1])?;
                    let mut ends = Vec::new();
                    let copy = brief(rest) && !level && !soft;
                    for (block, body) in blocks.into_iter().zip([yes, no]) {
                        self.settle(block, split);
                        self.start(block);
                        let arm = Cursor {
                            block,
                            names: s.names.clone(),
                        };
                        for mut arm in self.lines(arm, body)? {
                            arm.names.retain(|name, _| s.names.contains_key(name));
                            if copy {
                                self.lines(arm, rest)?;
                            } else {
                                ends.push(arm);
                            }
                        }
                    }
                    if rest.is_empty() && !soft || copy {
                        return Ok(ends);
                    }
                    let Some(next) = self.join(split, &s.names, ends, rest, PLAIN)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::For(name, lo, hi, body) => {
                    let lo = self.scalar(&s, lo)?;
                    let hi = self.scalar(&s, hi)?;
                    if s.names.contains_key(name) {
                        return Err(format!("reserved or repeated binding '{name}'"));
                    }
                    let (header, carried, inside) =
                        self.enter(&s, body, Some((name.as_str(), lo)), None)?;
                    let counter = self.flow.blocks[header].params[0];
                    let counter = self.flow.term(Node::Param(counter));
                    self.flow.blocks[header].rank = Some((hi, counter));
                    let fact = Fact(counter, Cmp::Lt, hi);
                    let scope = (carried, Some(counter), (None, None));
                    let ends = self.traverse(&s, header, scope, inside, Some(fact), body)?;
                    if rest.is_empty() {
                        return Ok(ends.1);
                    }
                    let Some(next) = self.join(header, &ends.0, ends.1, rest, PLAIN)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::While(c, body) => {
                    let plan = self.plan(&s, c, body)?.map(Rc::new);
                    let (header, ends) = self.round(&s, c, body, plan, None)?;
                    self.spend(header);
                    if rest.is_empty() {
                        return Ok(ends.1);
                    }
                    let Some(next) = self.join(header, &ends.0, ends.1, rest, PLAIN)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::Loop(body) => {
                    if body.iter().take(2).any(|l| matches!(l.1, Stmt::Per(_))) {
                        return Err("'per' needs a 'while' loop".into());
                    }
                    let (header, carried, inside) = self.enter(&s, body, None, None)?;
                    self.flow.blocks[header].endless = true;
                    let ends = self.circle(&s, header, carried, inside, body)?;
                    if rest.is_empty() {
                        return Ok(ends);
                    }
                    let Some(next) = self.join(header, &s.names, ends, rest, PLAIN)? else {
                        return Ok(Vec::new());
                    };
                    s = next;
                }
                Stmt::Invariant(_) | Stmt::Per(_) | Stmt::Level(_) => {}
                Stmt::Apply(index, args, range) => {
                    let mut env = self.environment(&s);
                    let bound = match range {
                        None => None,
                        Some(range) => Some(self.flow.bind(&mut env, range)?),
                    };
                    let kinds = self.flow.lemmas[*index].kinds.clone();
                    let list = self.flow.actuals(&env, &kinds, args)?;
                    let lemma = self.flow.lemmas[*index].clone();
                    for claim in &lemma.requires {
                        let claim = self.flow.rebase_claim(claim, list, None);
                        let claim = self.flow.spread_claim(claim, bound)?;
                        self.require(s.block, *line, Reason::Precondition, claim);
                    }
                    let ensures = lemma.ensures.iter().filter(|_| !self.tested);
                    for (j, claim) in ensures.enumerate() {
                        let claim = self.flow.rebase_claim(claim, list, None);
                        let claim = self.flow.spread_result(claim, bound)?;
                        self.flow.blocks[s.block]
                            .items
                            .push(Item::Learned(claim, *index, list, j));
                    }
                }
                Stmt::Continue => {
                    self.again(&s)?;
                    return Ok(Vec::new());
                }
                Stmt::Break => {
                    self.broken.push(s.block);
                    let scope = self.loops.last_mut().ok_or("break outside a loop")?;
                    s.names.retain(|name, _| scope.outside.contains_key(name));
                    scope.exits.push(s);
                    scope.breaks.push(*line);
                    return Ok(Vec::new());
                }
                Stmt::Write(name, index, value, part) => {
                    self.write(&s, name, index, value, *part)?;
                }
                Stmt::Snapshot(name, from) => {
                    let span = self.slice(&s, from)?;
                    self.snapshot(&mut s, name, span)?;
                }
            }
        }
        Ok(vec![s])
    }

    fn stated(&mut self, s: &Cursor, c: &Condition) -> Result<Fact, String> {
        self.stating = true;
        let tested = self.condition(s, c);
        self.stating = false;
        tested.or_else(|e| {
            let env = self.environment(s);
            let fact = self.flow.compare(&env, c).map_err(|_| e)?;
            self.flow.rich = true;
            Ok(fact)
        })
    }

    fn enter(
        &mut self,
        s: &Cursor,
        body: &[Line],
        counter: Option<(&str, Term)>,
        fixed: Option<&str>,
    ) -> Result<(usize, Vec<String>, Cursor), String> {
        let header = self.block(Some(s.block), None);
        self.flow.blocks[header].loops.push(header);
        match self.flow.blocks[s.block].left {
            Some(memory) if !stores(body, &|name| self.updates(name)) => {
                self.remember(header, memory)
            }
            _ => self.renew(header, None),
        }
        self.flow.blocks[header].state = self.flow.blocks[s.block].state.clone();
        let acts = self.acts(body);
        for j in 0..self.flow.blocks[header].state.len() {
            if j == 0 || acts {
                self.refuel(header, j);
            }
        }
        let mut carried = Vec::new();
        assigned(body, &mut carried);
        carried.retain(|name| s.names.contains_key(name) && Some(name.as_str()) != fixed);
        let mut names = s.names.clone();
        let mut args = Vec::new();
        if let Some((name, start)) = counter {
            let term = self.param(header);
            self.titled(term, name);
            names.insert(
                name.into(),
                Slot {
                    term,
                    tag: None,
                    mutable: false,
                    origin: None,
                    width: Width::Word,
                },
            );
            args.push(start);
        }
        for name in &carried {
            args.push(s.names[name].term);
            let term = self.param(header);
            self.titled(term, name);
            let slot = names.get_mut(name).ok_or("missing loop variable")?;
            slot.term = term;
            self.widen(slot);
            self.narrowed(header, slot);
        }
        let inside = Cursor {
            block: header,
            names,
        };
        if let Some(Line(_, Stmt::Invariant(claims))) = body.first() {
            let env = self.environment(&inside);
            for (line, claim) in claims {
                if super::grow::marked(*line) {
                    match self.flow.claim(&env, claim) {
                        Ok(claim) => self.flow.blocks[header].stated.push((*line, claim)),
                        Err(_) => {
                            self.flow.refused.insert(*line);
                        }
                    }
                    continue;
                }
                self.line = *line;
                let claim = self.flow.claim(&env, claim)?;
                self.flow.blocks[header].stated.push((*line, claim));
            }
            self.flow.rich = true;
        }
        if fixed.is_some() {
            let outer = self.loops.last().ok_or("missing loop scope")?;
            let (above, carried) = (outer.header, &outer.carried);
            let now = carried.iter().map(|name| inside.names[name].term);
            let now = now.collect::<Vec<_>>();
            let fact = self.flow.progress(above, &now)?;
            let line = self.line;
            self.flow.blocks[header].stated.push((line, fact.into()));
        }
        self.establish(s.block, header, &args, Reason::Invariant);
        self.finish(s.block, End::Jump(header, args))?;
        self.start(header);
        Ok((header, carried, inside))
    }

    fn establish(&mut self, from: usize, header: usize, args: &[Term], reason: Reason) {
        let map = self.flow.blocks[header]
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .chain(
                self.flow.blocks[header]
                    .fresh
                    .zip(self.flow.blocks[from].left),
            )
            .chain(self.flow.blocks[header].refilled(&self.flow.blocks[from]))
            .collect();
        let stated = self.flow.blocks[header].stated.clone();
        for (j, (line, claim)) in stated.into_iter().enumerate() {
            let claim = self.flow.replace_claim(&claim, &map);
            let source = Clause::Stated(self.flow.sources.part, header, j);
            self.flow.sources.kept.insert((header, j));
            self.clause(from, line, reason, claim, source);
        }
    }

    fn plan(
        &self,
        s: &Cursor,
        test: &'a Pace,
        body: &'a [Line],
    ) -> Result<Option<Plan<'a>>, String> {
        let name = body.iter().take(2).find_map(|line| match &line.1 {
            Stmt::Per(name) => Some(name.as_str()),
            _ => None,
        });
        let Some(name) = name else {
            return Ok(None);
        };
        if !s.names.get(name).is_some_and(|slot| slot.mutable) {
            return Err(format!("expected a mutable variable, found '{name}'"));
        }
        if !self.flow.blocks[s.block].state.is_empty() {
            return Err("'per' does not work in an io function yet".into());
        }
        Ok(Some(Plan {
            name,
            test,
            body,
            copies: std::cell::Cell::new(0),
        }))
    }

    fn round(
        &mut self,
        s: &Cursor,
        test: &'a Pace,
        body: &'a [Line],
        plan: Option<Rc<Plan<'a>>>,
        state: Option<u64>,
    ) -> Result<(usize, Ends), String> {
        let fixed = plan.as_ref().map(|p| p.name).filter(|_| state.is_some());
        let (header, carried, inside) = self.enter(s, body, None, fixed)?;
        self.loops.push(Loop {
            header,
            plan: None,
            state: None,
            waiting: BTreeMap::new(),
            counter: None,
            carried: Vec::new(),
            outside: BTreeMap::new(),
            exits: Vec::new(),
            breaks: Vec::new(),
        });
        let (Pace::Test(c) | Pace::Rank(c)) = test;
        let fact = self.condition(&inside, c);
        self.loops.pop();
        let fact = fact?;
        let one = self.flow.constant(1);
        let rank = match fact.1 {
            Cmp::Lt | Cmp::Ne => (fact.2, fact.0),
            Cmp::Gt => (fact.0, fact.2),
            Cmp::Le => (self.flow.term(Node::Add(fact.2, one)), fact.0),
            Cmp::Ge => (self.flow.term(Node::Add(fact.0, one)), fact.2),
            Cmp::Eq => {
                return Err(
                    "a loop condition needs a part such as 'i < n' that shows its progress".into(),
                )
            }
        };
        self.flow.blocks[header].rank = Some(rank);
        let scope = (carried, None, (plan, state));
        let gate = matches!(test, Pace::Test(_)).then_some(fact);
        let ends = self.traverse(s, header, scope, inside, gate, body)?;
        Ok((header, ends))
    }

    fn copies(&mut self, header: usize, names: &BTreeMap<String, Slot>) -> Result<(), String> {
        loop {
            let scope = self.loops.last_mut().ok_or("missing loop scope")?;
            let (Some((value, waiting)), Some(plan)) =
                (scope.waiting.pop_first(), scope.plan.clone())
            else {
                return Ok(());
            };
            plan.copies.set(plan.copies.get() + 1);
            let claims = match plan.body.first() {
                Some(Line(_, Stmt::Invariant(claims))) => claims.as_slice(),
                _ => &[],
            };
            let told = (claims, Reason::Invariant);
            let Some(s) = self.join(header, names, waiting, &[], told)? else {
                continue;
            };
            let (test, body) = (plan.test, plan.body);
            let (_, (_, ends)) = self.round(&s, test, body, Some(plan), Some(value))?;
            let scope = self.loops.last_mut().ok_or("missing loop scope")?;
            scope.exits.extend(ends);
        }
    }

    fn decided(&self, s: &Cursor, guard: &Guard) -> Option<bool> {
        self.loops.iter().find(|l| l.plan.is_some())?;
        self.known(s, guard)
    }

    fn known(&self, s: &Cursor, guard: &Guard) -> Option<bool> {
        match guard {
            Guard::Test(_, Condition(a, op, b)) => {
                let ((a, left), (b, right)) = self.value(s, a).zip(self.value(s, b))?;
                Self::comparable(left, *op, right).ok()?;
                Some(op.test(a, b))
            }
            Guard::Or(a, b) => match (self.known(s, a), self.known(s, b)) {
                (Some(true), _) => Some(true),
                (Some(false), b) => b,
                _ => None,
            },
            Guard::And(a, b) => match (self.known(s, a), self.known(s, b)) {
                (Some(false), _) => Some(false),
                (Some(true), b) => b,
                _ => None,
            },
            Guard::Not(a) => self.known(s, a).map(|x| !x),
            Guard::Do(..) => None,
        }
    }

    fn traverse(
        &mut self,
        s: &Cursor,
        header: usize,
        (carried, counter, (plan, state)): Scope<'a>,
        inside: Cursor,
        gate: Option<Fact>,
        body: &'a [Line],
    ) -> Result<(BTreeMap<String, Slot>, Vec<Cursor>), String> {
        let after = gate.map(|_| self.block(None, None));
        self.loops.push(Loop {
            header,
            plan,
            state,
            waiting: BTreeMap::new(),
            counter,
            carried: carried.clone(),
            outside: s.names.clone(),
            exits: Vec::new(),
            breaks: Vec::new(),
        });
        let mut block = header;
        if let Some((fact, after)) = gate.zip(after) {
            block = self.block(None, None);
            self.finish(header, End::Branch(fact, block, after))?;
            self.settle(block, header);
            self.settle(after, header);
            self.start(block);
        }
        let mut outside = s.names.clone();
        for name in &carried {
            outside.insert(name.clone(), inside.names[name].clone());
        }
        let names = inside.names.clone();
        let arm = Cursor {
            block,
            names: inside.names,
        };
        for end in self.lines(arm, body)? {
            self.again(&end)?;
        }
        self.copies(header, &names)?;
        let scope = self.loops.pop().ok_or("missing loop scope")?;
        let first = self.flow.blocks[header].line;
        let own = scope.breaks.iter().filter(|&&b| b > first);
        let own = own.map(|&b| (b, self.line)).collect::<Vec<_>>();
        self.flow.titles.exits.extend(own);
        let mut ends = Vec::new();
        if let Some(after) = after {
            self.start(after);
            ends.push(Cursor {
                block: after,
                names: outside.clone(),
            });
        }
        ends.extend(scope.exits);
        for end in &mut ends {
            end.names.retain(|name, _| outside.contains_key(name));
        }
        Ok((outside, ends))
    }

    fn spend(&mut self, header: usize) {
        let Some(tank) = self.flow.blocks[header].fuel() else {
            return;
        };
        if !self.flow.passes(header, Some(header)) {
            return;
        }
        let line = self.line;
        for block in &mut self.flow.blocks {
            let back = matches!(block.end, End::Jump(to, _) if to == header);
            let (true, Some(now)) = (back && block.loops.contains(&header), block.fuel()) else {
                continue;
            };
            let progress = |i: &&mut Item| matches!(i, Item::Need(_, Reason::Progress, _));
            let claim = Fact(now, Cmp::Lt, tank).into();
            match block.items.iter_mut().find(progress) {
                Some(Item::Need(.., old)) => *old = claim,
                _ => block.items.push(Item::Need(line, Reason::Progress, claim)),
            }
        }
        self.flow.blocks[header].rank = None;
        self.flow.blocks[header].endless = true;
    }

    fn circle(
        &mut self,
        s: &Cursor,
        header: usize,
        carried: Vec<String>,
        inside: Cursor,
        body: &'a [Line],
    ) -> Result<Vec<Cursor>, String> {
        let line = self.line;
        self.loops.push(Loop {
            header,
            plan: None,
            state: None,
            waiting: BTreeMap::new(),
            counter: None,
            carried,
            outside: s.names.clone(),
            exits: Vec::new(),
            breaks: Vec::new(),
        });
        for end in self.lines(inside, body)? {
            self.again(&end)?;
        }
        if !self.flow.passes(header, Some(header)) {
            self.line = line;
            return Err("every round of 'loop' must make a system call".into());
        }
        let scope = self.loops.pop().ok_or("missing loop scope")?;
        let first = self.flow.blocks[header].line;
        let own = scope.breaks.iter().filter(|&&b| b > first);
        let own = own.map(|&b| (b, self.line)).collect::<Vec<_>>();
        self.flow.titles.exits.extend(own);
        let mut ends = scope.exits;
        for end in &mut ends {
            end.names.retain(|name, _| s.names.contains_key(name));
        }
        Ok(ends)
    }

    fn again(&mut self, s: &Cursor) -> Result<(), String> {
        let Some(at) = self.target(s)? else {
            return Ok(());
        };
        let scope = &self.loops[at];
        let header = scope.header;
        let mut args = Vec::new();
        let counter = scope.counter;
        let carried = scope
            .carried
            .iter()
            .map(|name| s.names[name].term)
            .collect::<Vec<_>>();
        if let Some(counter) = counter {
            let one = self.flow.constant(1);
            let next = self.flow.term(Node::Add(counter, one));
            let max = self.flow.constant(u64::MAX);
            self.need(s.block, Reason::Addition, Fact(next, Cmp::Le, max));
            args.push(next);
        }
        args.extend(carried);
        if self.flow.blocks[header].endless {
            let (now, tank) = (
                self.flow.blocks[s.block].fuel(),
                self.flow.blocks[header].fuel(),
            );
            let (now, tank) = now.zip(tank).ok_or("a loop outside an io function")?;
            self.need(s.block, Reason::Progress, Fact(now, Cmp::Lt, tank));
            self.establish(s.block, header, &args, Reason::Invariant);
            return self.finish(s.block, End::Jump(header, args));
        }
        let fact = self.flow.progress(header, &args)?;
        self.need(s.block, Reason::Progress, fact);
        self.establish(s.block, header, &args, Reason::Invariant);
        self.finish(s.block, End::Jump(header, args))
    }

    fn target(&mut self, s: &Cursor) -> Result<Option<usize>, String> {
        let last = self.loops.len().checked_sub(1);
        let last = last.ok_or("continue outside a loop")?;
        let Some(plan) = self.loops[last].plan.clone() else {
            return Ok(Some(last));
        };
        let same = |l: &Loop| l.plan.as_ref().is_some_and(|p| Rc::ptr_eq(p, &plan));
        let root = self.loops.iter().position(same);
        let Some(value) = self.flow.number(s.names[plan.name].term) else {
            return Ok(root);
        };
        let open = |l: &Loop| same(l) && l.state == Some(value);
        if let Some(at) = self.loops.iter().rposition(open) {
            return Ok(Some(at));
        }
        let queued = |l: &Loop| same(l) && l.waiting.contains_key(&value);
        let queued = self.loops.iter().position(queued);
        if queued.is_none() && plan.copies.get() >= COPIES {
            return Ok(root);
        }
        let scope = &mut self.loops[queued.unwrap_or(last)];
        scope.waiting.entry(value).or_default().push(s.clone());
        Ok(None)
    }
}

impl Flow {
    pub(super) fn renew_memory(&mut self, block: usize, line: usize, call: Option<String>) -> Term {
        let id = self.params;
        self.params += 1;
        self.titles.states.insert(id, (line, call));
        let memory = self.term(Node::Param(id));
        let block = &mut self.blocks[block];
        block.fresh = Some(id);
        block.memory = Some(memory);
        block.left = Some(memory);
        memory
    }

    pub(super) fn progress(&mut self, header: usize, args: &[Term]) -> Result<Fact, String> {
        let (high, low) = self.blocks[header].rank.ok_or("missing loop rank")?;
        let map = self.blocks[header]
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        let top = self.replace(high, &map);
        let next = self.replace(low, &map);
        Ok(if top == high {
            Fact(low, Cmp::Lt, next)
        } else if next == low {
            Fact(top, Cmp::Lt, high)
        } else {
            let before = self.term(Node::Add(high, next));
            let after = self.term(Node::Add(top, low));
            Fact(after, Cmp::Lt, before)
        })
    }
}

fn settled(mut paths: Vec<Path>) -> Vec<Path> {
    if paths.iter().map(Path::size).sum::<usize>() > 64 {
        paths.iter_mut().for_each(|p| p.inner.clear());
    }
    if paths.iter().any(Path::is_empty) {
        paths.clear();
    }
    paths
}
