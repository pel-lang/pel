use super::alone::{Lean, Reach};
use super::keep::Made;
use super::proof::Probe;
use super::solve::{Known, Solver};
use super::{Claim as Shown, Flow, Item};
use crate::model::{Cmp, Part, Signature};
use crate::parse::{
    Body, Claim, Condition, Expr, Function, Guard, Kind, Lemma, Line, Op, Pace, Spec, Stmt,
};
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

mod induction;

const MARK: usize = 1 << 40;
const MOST: usize = 400;
const ROUNDS: usize = 12;
const FEW: usize = 6;
const DEEP: usize = 3;
const PART: usize = 1_000_000;
const TOTAL: usize = 200_000_000;
const MOST_EACH: usize = 2_000_000;
const ONCE: usize = 20_000_000;
const CLIMBS: usize = 60_000_000;
const CLIMB: usize = 40_000_000;
const ASCENT: usize = 10_000_000;
const SPARE: usize = 40_000_000;
const AGAIN: usize = 8;
const LAST: usize = 2;
const BLANK: &str = "fn one(p: &[u8]) -> usize { return 0; }";
const HOPELESS: &str = "no invariant that follows from the contract helps here";
const STOPPED: &str = "the search for invariants stopped at its limit; `pel check --find 10` gives it ten times as much";

type Claims = Vec<(usize, Claim)>;

pub(super) fn marked(line: usize) -> bool {
    line >= MARK
}

fn key(claim: &Claim) -> String {
    format!("{claim:?}")
}

fn swap(claim: &mut Claim, from: &Expr, to: &Expr) {
    let from = format!("{from:?}");
    let mut change = |e: &mut Expr| {
        if format!("{e:?}") == from {
            *e = to.clone();
        }
    };
    claim.each(&mut change);
    if let Some((_, low, high)) = &mut claim.range {
        crate::parse::turn::visit(low, &mut change);
        crate::parse::turn::visit(high, &mut change);
    }
}

fn speaks(c: &Condition, name: &str) -> bool {
    let claim = Claim {
        range: None,
        guards: Vec::new(),
        goal: c.clone(),
    };
    claim
        .names()
        .iter()
        .any(|n| n == name || n.starts_with(&format!("{name}.")))
}

fn returned(lines: &[Line], out: &mut Vec<Vec<Expr>>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Return(e) => out.push(vec![e.clone()]),
            Stmt::Give(all) => out.push(all.clone()),
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| returned(x, out)),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => returned(body, out),
            _ => {}
        }
    }
}

fn moved(lines: &[Line], out: &mut Vec<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Set(name, _) if !out.contains(name) => out.push(name.clone()),
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| moved(x, out)),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => moved(body, out),
            _ => {}
        }
    }
}

fn ends(claim: &Claim) -> Vec<Expr> {
    let mut out = Vec::new();
    if let Some((_, _, high)) = &claim.range {
        out.push(high.clone());
    }
    claim.clone().each(&mut |e| {
        if matches!(e, Expr::Length(_)) {
            out.push(e.clone());
        }
    });
    let mut seen = BTreeSet::new();
    out.retain(|e| seen.insert(format!("{e:?}")));
    out
}

fn differences(e: &Expr, out: &mut Vec<Condition>) {
    match e {
        Expr::Minus(a, b) => {
            if !matches!(**b, Expr::Num(0)) {
                out.push(Condition((**b).clone(), Cmp::Le, (**a).clone()));
            }
            differences(a, out);
            differences(b, out);
        }
        Expr::Plus(a, b) | Expr::Times(a, b) => {
            differences(a, out);
            differences(b, out);
        }
        _ => {}
    }
}

fn gaps(claim: &Claim) -> Vec<Claim> {
    let mut out = Vec::new();
    let sides = claim.guards.iter().chain([&claim.goal]);
    for (k, Condition(a, _, b)) in sides.enumerate() {
        let mut goals = Vec::new();
        differences(a, &mut goals);
        differences(b, &mut goals);
        out.extend(goals.into_iter().map(|goal| Claim {
            range: claim.range.clone(),
            guards: claim.guards[..k].to_vec(),
            goal,
        }));
    }
    out
}

type Needs = BTreeMap<usize, Vec<usize>>;

fn without(needs: &Needs, mut gone: BTreeSet<usize>) -> BTreeSet<usize> {
    loop {
        let lost = |all: &Vec<usize>| all.iter().any(|n| gone.contains(n));
        let more = needs
            .iter()
            .filter(|(n, all)| !gone.contains(n) && lost(all));
        let more = more.map(|(n, _)| *n).collect::<Vec<_>>();
        if more.is_empty() {
            return gone;
        }
        gone.extend(more);
    }
}

type Fold = (Expr, Vec<bool>, Vec<Expr>, Option<(usize, u64, u64)>);

#[derive(Clone, Copy, Default, PartialEq)]
enum Search {
    #[default]
    Bounds,
    Clauses,
    Wide,
}

#[derive(Default)]
struct Grower {
    base: Vec<Claim>,
    inputs: Vec<(String, Kind)>,
    folds: Vec<Fold>,
    open: Vec<(Claim, String)>,
    still: Vec<Claim>,
    count: usize,
    search: Search,
    needs: Needs,
}

impl Grower {
    fn new(part: &Function, helpers: &[Function], search: Search) -> Self {
        if search == Search::Bounds {
            return Self {
                inputs: part
                    .signature
                    .real()
                    .map(|b| (b.name.clone(), Kind::Slice(b.unit)))
                    .collect(),
                ..Self::default()
            };
        }
        let mut found = Vec::new();
        returned(&part.body, &mut found);
        let mut base = Vec::new();
        let mut free_ends = Vec::new();
        for (_, claim) in part.requires.iter().chain(&part.ensures) {
            let open = |c: &Claim| {
                let own = |n: &String| n == "result" || n.starts_with("result.");
                c.names().iter().any(own)
            };
            if !open(claim) {
                base.push(claim.clone());
                continue;
            }
            let mut forms = vec![claim.clone()];
            let mut free = claim.clone();
            free.guards.retain(|g| !speaks(g, "result"));
            if free.guards.len() < claim.guards.len() {
                forms.push(free);
            }
            for form in forms {
                let names = form.names().into_iter();
                let names = names.filter(|n| n == "result" || n.starts_with("result."));
                if let [one] = &names.collect::<Vec<_>>()[..] {
                    free_ends.push((form.clone(), one.clone()));
                }
                if !open(&form) {
                    base.push(form);
                    continue;
                }
                for values in &found {
                    let mut own = form.clone();
                    match &values[..] {
                        [one] => swap(&mut own, &Expr::Name("result".into()), one),
                        all => all.iter().enumerate().for_each(|(k, e)| {
                            swap(&mut own, &Expr::Name(format!("result.{k}")), e);
                        }),
                    }
                    base.push(own);
                }
            }
        }
        base.extend(asked(part, helpers));
        posed(&part.body, &part.lemmas, &mut base);
        let mut more = opened(&part.specs, &base);
        for _ in 0..DEEP {
            let next = opened(&part.specs, &more);
            base.extend(std::mem::replace(&mut more, next));
        }
        stated(&part.body, &mut base);
        let used = held(part);
        base.iter_mut().for_each(|c| renamed(c, &used));
        let folds = folded(&part.specs, &base);
        Self {
            base,
            inputs: Vec::new(),
            folds,
            open: free_ends
                .into_iter()
                .map(|(mut claim, name)| {
                    renamed(&mut claim, &used);
                    (claim, name)
                })
                .collect(),
            still: unchanged(part),
            count: 0,
            search,
            needs: Needs::new(),
        }
    }

    fn turned(
        &self,
        outer: &[Claim],
        own: &[Claim],
        test: Option<&Condition>,
        vars: &[String],
    ) -> Vec<Claim> {
        let wide = self.search == Search::Wide;
        let mut out = Vec::new();
        out.extend(tracked(&self.folds, vars));
        out.extend(self.still.iter().cloned());
        for (claim, name) in &self.open {
            for v in vars {
                let mut own = claim.clone();
                swap(&mut own, &Expr::Name(name.clone()), &Expr::Name(v.clone()));
                out.push(own);
            }
        }
        let from = own.iter().chain(outer).chain(&self.base).chain(&self.still);
        out.extend(from.clone().cloned());
        let limit = test.and_then(|Condition(a, op, b)| match (a, op, b) {
            (Expr::Name(v), Cmp::Lt | Cmp::Ne | Cmp::Le, high) => Some((v.clone(), high.clone())),
            (low, Cmp::Gt | Cmp::Ge, Expr::Name(v)) => Some((v.clone(), low.clone())),
            _ => None,
        });
        for claim in from.filter(|_| wide) {
            if let Some((v, high)) = &limit {
                let mut own = claim.clone();
                swap(&mut own, high, &Expr::Name(v.clone()));
                out.push(own);
            }
            for v in vars {
                let now = Expr::Name(v.clone());
                for w in vars.iter().filter(|w| *w != v) {
                    let mut own = claim.clone();
                    swap(&mut own, &Expr::Name(w.clone()), &now);
                    out.push(own);
                }
                for end in ends(claim) {
                    let mut own = claim.clone();
                    swap(&mut own, &end, &now);
                    out.push(own);
                }
                if let Some((name, low, high)) = &claim.range {
                    let mut own = claim.clone();
                    own.range = Some((name.clone(), low.clone(), now.clone()));
                    out.push(own);
                    let mut own = claim.clone();
                    own.range = Some((name.clone(), now.clone(), high.clone()));
                    out.push(own);
                }
            }
        }
        for v in vars.iter().take(FEW).filter(|_| wide) {
            for w in vars.iter().take(FEW).filter(|w| *w != v) {
                let [a, b] = [v, w].map(|x| Expr::Name(x.clone()));
                out.push(Claim {
                    range: None,
                    guards: Vec::new(),
                    goal: Condition(a, Cmp::Le, b),
                });
            }
        }
        if let Some((v, _)) = limit.as_ref().filter(|_| wide) {
            out.extend(capped(&self.folds, v));
        }
        out
    }

    fn lines(&mut self, lines: &mut [Line], outer: &[Claim], mut entries: induction::Entries) {
        let bounds = self.search == Search::Bounds;
        for Line(_, stmt) in lines {
            let (test, counter, body) = match stmt {
                Stmt::Let(name, e, mutable, _) if bounds => {
                    entries.assign(name, e, *mutable, &self.inputs);
                    continue;
                }
                Stmt::Set(name, e) if bounds => {
                    entries.assign(name, e, false, &self.inputs);
                    continue;
                }
                Stmt::While(Pace::Test(test), body) => (Some(test.clone()), None, body),
                Stmt::For(name, low, high, body) => {
                    if bounds {
                        entries.assign(name, low, true, &self.inputs);
                    }
                    let test = Condition(Expr::Name(name.clone()), Cmp::Lt, high.clone());
                    (Some(test), Some(name.clone()), body)
                }
                Stmt::Loop(body) | Stmt::While(Pace::Rank(_), body) => (None, None, body),
                Stmt::If(_, a, b) => {
                    self.lines(a, outer, entries.clone());
                    self.lines(b, outer, entries.clone());
                    if !entries.is_empty() {
                        let mut changed = Vec::new();
                        moved(a, &mut changed);
                        moved(b, &mut changed);
                        for name in changed {
                            entries.forget(&name);
                        }
                    }
                    continue;
                }
                _ => continue,
            };
            let mut vars = counter.iter().cloned().collect::<Vec<_>>();
            moved(body, &mut vars);
            let own = match body.first() {
                Some(Line(_, Stmt::Invariant(own))) => own.iter().map(|c| c.1.clone()).collect(),
                _ => Vec::new(),
            };
            let all = if bounds {
                let found = induction::candidates(
                    &vars,
                    &entries,
                    test.as_ref(),
                    counter.as_ref(),
                    body,
                    &self.inputs,
                );
                for v in &vars {
                    entries.forget(v);
                }
                found
            } else {
                self.turned(outer, &own, test.as_ref(), &vars)
            };
            let mut inner = own;
            let mut told = Claims::new();
            let given = inner.iter().map(key).collect::<BTreeSet<_>>();
            let mut numbers = BTreeMap::new();
            let mut seen = given.clone();
            let mut all = all
                .into_iter()
                .filter_map(tidy)
                .filter(|c| seen.insert(key(c)))
                .take(MOST)
                .collect::<VecDeque<_>>();
            while let Some(claim) = all.pop_front() {
                let mut number = |claim: &Claim| {
                    let next = MARK + self.count;
                    let at = *numbers.entry(key(claim)).or_insert(next);
                    self.count += usize::from(at == next);
                    at
                };
                let own = number(&claim);
                let more = gaps(&claim).into_iter();
                for gap in more.filter(|c| !given.contains(&key(c))) {
                    self.needs.entry(own).or_default().push(number(&gap));
                    all.push_back(gap);
                }
                if told.iter().all(|(n, _)| *n != own) {
                    told.push((own, claim.clone()));
                    inner.push(claim);
                }
            }
            inner.extend(outer.iter().cloned());
            self.lines(body, &inner[..inner.len().min(MOST)], entries.clone());
            if let Some(condition) = test.filter(|_| bounds) {
                entries.exited(&condition);
            }
            match body.first_mut() {
                Some(Line(_, Stmt::Invariant(own))) => own.extend(told),
                _ => body.insert(0, Line(0, Stmt::Invariant(told))),
            }
        }
    }
}

fn sweep(lines: &mut Vec<Line>, gone: &BTreeSet<usize>, line: usize, last: bool) {
    let mut own = line;
    for Line(at, stmt) in lines.iter_mut() {
        own = if *at > 0 { *at } else { own };
        match stmt {
            Stmt::If(_, a, b) => {
                sweep(a, gone, own, last);
                sweep(b, gone, own, last);
            }
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                sweep(body, gone, own, last)
            }
            Stmt::Invariant(claims) => {
                claims.retain(|(n, _)| !gone.contains(n));
                if last {
                    claims
                        .iter_mut()
                        .filter(|c| marked(c.0))
                        .for_each(|c| c.0 = own);
                    *at = own;
                }
            }
            _ => {}
        }
    }
    lines.retain(|l| !matches!(&l.1, Stmt::Invariant(all) if all.is_empty()));
}

fn loops(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::For(..) | Stmt::While(..) | Stmt::Loop(..) => true,
        Stmt::If(_, a, b) => loops(a) || loops(b),
        _ => false,
    })
}

impl Flow {
    fn unshown(
        &self,
        signature: &Signature,
        asked: &dyn Fn(usize, &str) -> bool,
        (most, purse, rising): (usize, &mut usize, bool),
    ) -> Option<BTreeMap<usize, String>> {
        let mask = signature.write_set().unwrap_or_default();
        let fixed = signature.buffers.iter();
        let fixed = fixed.filter(|b| !signature.writes(b.region));
        let fixed = fixed.map(|b| (b.region, signature.excludes(b.region)));
        let fixed = fixed.collect::<Vec<_>>();
        let mut jobs = BTreeMap::<usize, Vec<(Known, &Shown, String)>>::new();
        let mut plain = 0;
        for &k in &self.order {
            let mut scope = BTreeSet::new();
            let mut at = Some(k);
            while let Some(j) = at {
                scope.extend(self.blocks[j].owned());
                at = self.blocks[j].above;
            }
            let scope = scope.into_iter().collect::<Vec<_>>();
            let mut known = self.known(k, &scope);
            known.mask.clone_from(&mask);
            known.fixed.clone_from(&fixed);
            let memory = self.blocks[k].memory.into_iter();
            known.live = memory
                .filter(|&m| self.node(m) != super::Node::Memory)
                .collect();
            for item in &self.blocks[k].items {
                match item {
                    Item::Need(n, _, claim) => {
                        let own = marked(*n);
                        let n = if own { *n } else { plain };
                        let text = match own {
                            true => String::new(),
                            false => first(&self.restated(&known, claim)),
                        };
                        if asked(n, &text) {
                            let all = jobs.entry(n).or_default();
                            all.push((known.clone(), claim, text));
                        }
                        if own {
                            continue;
                        }
                        plain += 1;
                    }
                    Item::Write(x) => known.live.push(*x),
                    _ => {}
                }
                known.claims.extend(item.claim());
            }
        }
        let jobs = jobs.into_iter().collect::<Vec<_>>();
        let next = AtomicUsize::new(0);
        let done = Mutex::new(vec![None; jobs.len()]);
        let source = Mutex::new(self.clone());
        let limit = *purse;
        let workers = super::proof::workers().min(jobs.len());
        let ascent = if rising { ASCENT } else { 0 };
        let trials = super::cache::session().and_then(|s| s.trials(self, most, ascent));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    let flow = source.lock().expect("graph").clone();
                    let mut lean = Lean::new(&flow);
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some((n, goals)) = jobs.get(at) else {
                            break;
                        };
                        lean.climbs(!marked(*n));
                        let rising = rising && !marked(*n);
                        let mut spent = 0;
                        let open = goals.iter().find(|(known, goal, _)| {
                            let base = &flow.globals;
                            let asked: super::alone::Asked = (known, base, goal);
                            let reach = Reach::of(&lean, asked);
                            let check = || {
                                let own = reach.flow(&lean);
                                let (good, cost) = Solver::fairly(&own, known, base, goal, most);
                                if good || !rising {
                                    return (good, cost);
                                }
                                let (found, more) = Solver::climbs(&own, asked, ASCENT);
                                (found.is_some(), cost + more)
                            };
                            let (good, cost) = match &trials {
                                Some(t) => t.check(&flow, &lean, &reach, asked, check),
                                None => check(),
                            };
                            spent += cost;
                            !good
                        });
                        let open = open.map(|goal| goal.2.clone());
                        let mut done = done.lock().expect("candidates");
                        done[at] = Some((spent, open));
                        let sure = done.iter().map_while(|d| d.as_ref().map(|d| d.0));
                        if sure.sum::<usize>() > limit {
                            break;
                        }
                    }
                });
            }
        });
        let done = done.into_inner().expect("candidates");
        let mut out = BTreeMap::new();
        for ((n, _), row) in jobs.iter().zip(done) {
            let (cost, open) = row?;
            *purse = purse.checked_sub(cost)?;
            if let Some(text) = open {
                out.insert(*n, text);
            }
        }
        Some(out)
    }
}

fn first(text: &str) -> String {
    let text = text.split('\u{1f}').next().unwrap_or_default();
    let ranged = text.strip_prefix("forall ").and_then(|rest| {
        let (name, rest) = rest.split_once(" in ")?;
        let (range, goal) = rest.split_once(": ")?;
        let (low, high) = range.split_once("..")?;
        Some(format!("{low} <= {name} ==> {name} < {high} ==> {goal}"))
    });
    let text = ranged.unwrap_or_else(|| text.into());
    text.replace([' ', '(', ')'], "")
}

enum Halt {
    Hopeless(usize),
    Spent,
    Off,
}

struct Grown {
    bodies: Vec<Vec<Line>>,
    lemmas: Vec<Made>,
    told: String,
    halt: Option<Halt>,
}

pub(super) struct Asked {
    lacking: Vec<(usize, String)>,
    pub(super) single: BTreeMap<usize, String>,
    pub(super) vain: bool,
    effort: usize,
    done: OnceCell<Grown>,
}

impl Asked {
    pub(super) fn new(before: &super::Unit, effort: usize) -> Self {
        let lacking = before.lacking.iter();
        let single = before.facts.lines().filter_map(|row| {
            let (line, told) = row.split_once('\t')?;
            told.starts_with("one by one\t").then_some(())?;
            Some((line.parse().ok()?, format!("{row}\n")))
        });
        Self {
            lacking: lacking.map(|(n, t)| (*n, first(t))).collect(),
            single: single.collect(),
            vain: false,
            effort,
            done: OnceCell::new(),
        }
    }

    pub(super) fn put(&self, function: &mut Function, probe: &Probe) -> Result<String, String> {
        let grown = self.done.get_or_init(|| self.grown(function, probe));
        let counted = function.specs.iter().enumerate();
        let mut counted = counted.filter(|(k, s)| super::spec::recursive(&s.body, *k));
        let none = grown.lemmas.is_empty() && (self.effort == 0 || counted.next().is_none());
        if grown.told.is_empty() && (self.vain || none) {
            return Err("no invariants".into());
        }
        let parts = function.helpers.iter_mut().map(|h| &mut h.body);
        let parts = parts.chain([&mut function.body]);
        for (body, new) in parts.zip(&grown.bodies) {
            body.clone_from(new);
        }
        joined(function, &grown.lemmas);
        Ok(grown.told.clone())
    }

    pub(super) fn share(&self) -> usize {
        (CLIMBS / self.lacking.len().max(1)).min(CLIMB)
    }

    pub(super) fn hopeless(&self) -> Option<usize> {
        match self.done.get()?.halt {
            Some(Halt::Hopeless(n)) => Some(n),
            _ => None,
        }
    }

    pub(super) fn noted(&self, reasons: &str) -> String {
        let Some(halt) = self.done.get().and_then(|g| g.halt.as_ref()) else {
            return reasons.into();
        };
        let (number, note) = match halt {
            Halt::Hopeless(n) => (Some(*n), HOPELESS),
            Halt::Spent => (None, STOPPED),
            Halt::Off => return reasons.into(),
        };
        let row = |row: &str| {
            let own = number.is_none_or(|n| row.starts_with(&format!("{n}\u{1f}")));
            match row.strip_suffix("\u{1f}open").filter(|_| own) {
                Some(rest) => format!("{rest}\u{1f}hint: {note}\u{1f}open\n"),
                None => format!("{row}\n"),
            }
        };
        reasons.lines().map(row).collect()
    }

    fn grown(&self, function: &Function, probe: &Probe) -> Grown {
        let mut out = Grown {
            lemmas: Vec::new(),
            bodies: Vec::new(),
            told: String::new(),
            halt: (self.effort == 0).then_some(Halt::Off),
        };
        if self.effort > 0 {
            out.lemmas = kept(function, probe);
            let mut own = function.clone();
            joined(&mut own, &out.lemmas);
            if own
                .ensures
                .iter()
                .any(|(_, c)| matches!(c.goal.0, Expr::Matches(..)))
            {
                for (line, claim) in std::mem::take(&mut own.ensures) {
                    match super::prefix::clauses(&claim) {
                        Some(pattern) => own
                            .ensures
                            .extend(pattern.parts.into_iter().map(|c| (line, c))),
                        None => own.ensures.push((line, claim)),
                    }
                }
            }
            if let Err(halt) = self.grow(&own, &mut out) {
                out.told.clear();
                out.bodies.clear();
                out.halt = Some(halt);
            }
        }
        out
    }

    fn own(&self, index: usize) -> Vec<&(usize, String)> {
        let own = self.lacking.iter();
        let own = own.filter(|(n, _)| (index + 1) * PART <= *n && *n < (index + 2) * PART);
        own.collect()
    }

    fn grow(&self, function: &Function, out: &mut Grown) -> Result<(), Halt> {
        let mut total = TOTAL.saturating_mul(self.effort);
        let most = MOST_EACH.saturating_mul(self.effort);
        let mut extra = total;
        let mut stage = super::build::Stage::default();
        let mut spent = Vec::new();
        let last = function.helpers.len();
        let mut open = (0..=last).filter(|&k| !self.own(k).is_empty()).count();
        for index in 0..=last {
            let private = index < last;
            let part = function.helpers.get(index).unwrap_or(function);
            out.bodies.push(part.body.clone());
            if part.system.is_some() {
                spent.push(true);
                continue;
            }
            let known = index + usize::from(part.decreases.is_some());
            let helpers = &function.helpers[..known.min(last)];
            let mut make =
                |part: &Function| super::build::closed(part, helpers, private, &spent, &mut stage);
            let Ok(flow) = make(part) else {
                return Err(Halt::Spent);
            };
            let used = flow.passes(flow.order[0], None);
            let own = self.own(index);
            let mut purse = total / open.max(1);
            open -= usize::from(!own.is_empty());
            if part.team.is_none() && !own.is_empty() && loops(&part.body) {
                let ordered = super::order::applied(part, index);
                let part = ordered.as_ref().map_or(part, |own| &own.0);
                if let Some((own, told)) = &ordered {
                    out.told.push_str(told);
                    out.bodies[index].clone_from(&own.body);
                }
                let texts = own.iter().map(|(_, text)| text.as_str());
                let texts = texts.collect::<BTreeSet<_>>();
                let met = RefCell::new(BTreeSet::new());
                let mut spare = SPARE;
                let doubt = RefCell::new(BTreeSet::<usize>::new());
                let mut check = |own: &Function, purse: &mut usize, rising: bool| {
                    let Ok(mut flow) = make(own) else {
                        return Err(Halt::Spent);
                    };
                    if !flow.refused.is_empty() {
                        let gone = flow.refused.iter().map(|&n| (n, String::new()));
                        return Ok(gone.collect());
                    }
                    flow.infer();
                    flow.keeping = true;
                    let doubt = doubt.borrow();
                    let most = match doubt.is_empty() {
                        true => most,
                        false => most * AGAIN,
                    };
                    let asked = |n: usize, text: &str| {
                        if !doubt.is_empty() {
                            return doubt.contains(&n);
                        }
                        let own = !marked(n) && texts.contains(text);
                        if own {
                            met.borrow_mut().insert(text.to_string());
                        }
                        own || marked(n)
                    };
                    let left = flow.unshown(&own.signature, &asked, (most, purse, rising));
                    left.ok_or(Halt::Spent)
                };
                total -= purse;
                if !out.lemmas.is_empty() {
                    let alone = check(part, &mut purse, false).is_ok_and(|left| left.is_empty());
                    if alone && met.borrow().len() == texts.len() {
                        total += purse;
                        spent.push(used);
                        continue;
                    }
                }
                let mut risen = false;
                let mut sieved = |search| {
                    let mut next = part.clone();
                    let mut grower = Grower::new(part, helpers, search);
                    grower.lines(&mut next.body, &[], induction::Entries::default());
                    if search == Search::Bounds && grower.count == 0 {
                        return Err(Halt::Off);
                    }
                    for _ in 0..ROUNDS {
                        let mut left = check(&next, &mut purse, false)?;
                        let few = left.keys().copied().filter(|n| marked(*n));
                        let few = few.collect::<BTreeSet<_>>();
                        if (1..=LAST).contains(&few.len()) && spare > 0 {
                            doubt.replace(few);
                            let again = check(&next, &mut spare, false);
                            let few = doubt.take();
                            match again {
                                Ok(open) => {
                                    left.retain(|n, _| !few.contains(n) || open.contains_key(n));
                                }
                                Err(_) => spare = 0,
                            }
                        }
                        if !left.is_empty() && left.keys().all(|n| !marked(*n)) {
                            left = check(&next, &mut purse, true)?;
                            risen = left.is_empty();
                        }
                        let gone = left.keys().copied().filter(|n| marked(*n));
                        let gone = gone.collect::<BTreeSet<_>>();
                        let open = left.iter().find(|(n, _)| !marked(**n));
                        if let Some((_, text)) = open.filter(|_| gone.is_empty()) {
                            let row = own.iter().find(|(_, t)| t == text);
                            return Err(row.map_or(Halt::Spent, |row| Halt::Hopeless(row.0)));
                        }
                        if gone.is_empty() {
                            return match search == Search::Wide || met.borrow().len() == texts.len()
                            {
                                true => Ok((next, grower.needs)),
                                false => Err(Halt::Spent),
                            };
                        }
                        let gone = without(&grower.needs, gone);
                        sweep(&mut next.body, &gone, part.line, false);
                    }
                    Err(Halt::Spent)
                };
                let found = sieved(Search::Bounds)
                    .or_else(|_| sieved(Search::Clauses))
                    .or_else(|_| sieved(Search::Wide));
                total += purse;
                let (mut next, needs) = match found {
                    Ok(next) => next,
                    Err(halt) => {
                        out.halt.get_or_insert(halt);
                        spent.push(used);
                        continue;
                    }
                };
                let mut test = |own: &Function| {
                    let left = check(own, &mut extra, risen);
                    left.is_ok_and(|left| left.is_empty())
                };
                if met.borrow().len() == texts.len() {
                    fewer(&mut next, &needs, &mut test);
                }
                written(&next, &next.body, part.line, &mut out.told);
                sweep(&mut next.body, &BTreeSet::new(), part.line, true);
                out.bodies[index] = next.body;
            }
            spent.push(used);
        }
        Ok(())
    }
}

fn joined(function: &mut Function, made: &[Made]) {
    let add = |part: &mut Function| {
        let own = super::keep::chosen(made, part.specs.len(), part.lemmas.len());
        part.lemmas.extend(own);
    };
    function.helpers.iter_mut().for_each(add);
    add(function);
}

fn kept(function: &Function, probe: &Probe) -> Vec<Made> {
    let Ok(blank) = crate::parse::parse(BLANK) else {
        return Vec::new();
    };
    let mut trial = Function {
        specs: function.specs.clone(),
        enums: function.enums.clone(),
        fields: function.fields.clone(),
        ..blank
    };
    let Ok(flow) = super::build::contract(&trial, false) else {
        return Vec::new();
    };
    let known = |k: usize| flow.specs[k].carried();
    let made = super::keep::made(function, &known);
    if made.is_empty() {
        return Vec::new();
    }
    let lemmas = made.iter().map(|own| Arc::new(own.lemma.clone()));
    trial.lemmas = lemmas.collect();
    let probe = Probe {
        limit: None,
        grown: None,
        purse: ONCE,
        ..*probe
    };
    let goal = super::Goal::Proof;
    let Ok(unit) = super::drive::arranged(trial, goal, (false, true), &probe) else {
        return Vec::new();
    };
    let open = unit.failed.iter().filter_map(|n| n.strip_prefix("lemma_"));
    let open = open.collect::<BTreeSet<_>>();
    super::keep::proved(made, &|name| !open.contains(name))
}

fn fewer(own: &mut Function, needs: &Needs, good: &mut dyn FnMut(&Function) -> bool) {
    let mut left = Vec::new();
    numbers(&own.body, &mut left);
    left.reverse();
    let mut size = left.len().div_ceil(2);
    while size > 0 {
        let mut at = 0;
        while at < left.len() {
            let end = left.len().min(at + size);
            let gone = without(needs, left[at..end].iter().copied().collect());
            let mut next = own.clone();
            sweep(&mut next.body, &gone, own.line, false);
            if good(&next) {
                *own = next;
                left.retain(|n| !gone.contains(n));
            } else {
                at = end;
            }
        }
        size /= 2;
    }
}

fn numbers(lines: &[Line], out: &mut Vec<usize>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| numbers(x, out)),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => numbers(body, out),
            Stmt::Invariant(all) => out.extend(all.iter().map(|c| c.0).filter(|n| marked(*n))),
            _ => {}
        }
    }
}

fn written(own: &Function, lines: &[Line], line: usize, out: &mut String) {
    let mut at = line;
    for Line(n, stmt) in lines {
        at = if *n > 0 { *n } else { at };
        match stmt {
            Stmt::If(_, a, b) => {
                written(own, a, at, out);
                written(own, b, at, out);
            }
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                written(own, body, at, out)
            }
            Stmt::Invariant(all) => {
                for (_, claim) in all.iter().filter(|c| marked(c.0)) {
                    let text = own.told(claim).unwrap_or_else(|| "?".into());
                    writeln!(out, "{at}\t{}\t{text}", own.name).unwrap();
                }
            }
            _ => {}
        }
    }
}

fn named(lines: &[Line], out: &mut BTreeSet<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Let(name, ..) | Stmt::Set(name, _) | Stmt::BindCall(name, ..) => {
                out.insert(name.clone());
            }
            Stmt::Unpack(all, ..) => out.extend(all.iter().map(|n| n.0.clone())),
            Stmt::For(name, .., body) => {
                out.insert(name.clone());
                named(body, out);
            }
            Stmt::While(_, body) | Stmt::Loop(body) => named(body, out),
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| named(x, out)),
            _ => {}
        }
    }
}

fn held(part: &Function) -> BTreeSet<String> {
    let signature = &part.signature;
    let mut out = signature.words.iter().cloned().collect::<BTreeSet<_>>();
    out.extend(signature.buffers.iter().map(|b| b.name.clone()));
    out.extend(signature.scalars.iter().map(|s| s.name.clone()));
    named(&part.body, &mut out);
    out
}

fn renamed(claim: &mut Claim, used: &BTreeSet<String>) {
    let Some((name, ..)) = claim.range.clone() else {
        return;
    };
    if !used.contains(&name) {
        return;
    }
    let inside = claim.names();
    let free = |n: &String| !used.contains(n) && !inside.contains(n);
    let letters = ('j'..='z').map(String::from);
    let more = (0..).map(|k| format!("k{k}"));
    let Some(next) = letters.chain(more).find(free) else {
        return;
    };
    let ends = claim.range.clone();
    claim.rename(&name, &next);
    if let Some((_, low, high)) = ends {
        claim.range = Some((next, low, high));
    }
}

pub(super) fn fill(e: &mut Expr, map: &BTreeMap<String, Expr>) -> bool {
    let mut good = true;
    crate::parse::turn::visit(e, &mut |e| filled(e, map, &mut good));
    good
}

fn put(claim: &mut Claim, map: &BTreeMap<String, Expr>) -> bool {
    let mut good = true;
    let mut change = |e: &mut Expr| filled(e, map, &mut good);
    claim.each(&mut change);
    if let Some((_, low, high)) = &mut claim.range {
        crate::parse::turn::visit(low, &mut change);
        crate::parse::turn::visit(high, &mut change);
    }
    good
}

fn filled(e: &mut Expr, map: &BTreeMap<String, Expr>, good: &mut bool) {
    let next = match &*e {
        Expr::Name(n) => map.get(n).cloned(),
        Expr::Length(n) => match map.get(n) {
            Some(Expr::Name(v)) => Some(Expr::Length(v.clone())),
            Some(Expr::Slice(_, a, b)) => Some(Expr::Minus(b.clone(), a.clone())),
            Some(_) => {
                *good = false;
                None
            }
            None => None,
        },
        Expr::At(n, x, part) => match map.get(n) {
            Some(Expr::Name(v)) => Some(Expr::At(v.clone(), x.clone(), *part)),
            Some(Expr::Slice(v, a, _)) => {
                let place = Expr::Plus(a.clone(), x.clone());
                Some(Expr::At(v.clone(), Box::new(place), *part))
            }
            Some(_) => {
                *good = false;
                None
            }
            None => None,
        },
        Expr::Slice(n, a, b) => match map.get(n) {
            Some(Expr::Name(v)) => Some(Expr::Slice(v.clone(), a.clone(), b.clone())),
            Some(_) => {
                *good = false;
                None
            }
            None => None,
        },
        Expr::Matches(n, ..) => {
            *good &= !map.contains_key(n);
            None
        }
        _ => None,
    };
    if let Some(next) = next {
        *e = next;
    }
}

fn tests(guard: &Guard, out: &mut Vec<Condition>) {
    match guard {
        Guard::Test(_, c) => out.push(c.clone()),
        Guard::And(a, b) | Guard::Or(a, b) => {
            tests(a, out);
            tests(b, out);
        }
        Guard::Not(a) | Guard::Do(_, a) => tests(a, out),
    }
}

fn inside(body: &Body, out: &mut Vec<Condition>) {
    match body {
        Body::Leaf(Expr::Predicate(c)) => out.push((**c).clone()),
        Body::Leaf(_) => {}
        Body::Fields(all) => all.iter().for_each(|b| inside(b, out)),
        Body::Let(_, _, rest) => inside(rest, out),
        Body::If(g, a, b) => {
            tests(g, out);
            inside(a, out);
            inside(b, out);
        }
    }
}

fn opened(specs: &[std::sync::Arc<Spec>], claims: &[Claim]) -> Vec<Claim> {
    let mut found = Vec::new();
    for claim in claims {
        claim.clone().each(&mut |e| {
            if let Expr::Spec(k, args) = e {
                found.push((*k, args.clone()));
            }
        });
    }
    let mut out = Vec::new();
    for (k, args) in found {
        let Some(spec) = specs.get(k) else { continue };
        if super::spec::recursive(&spec.body, k) || spec.params.len() != args.len() {
            continue;
        }
        let names = spec.params.iter().map(|p| p.0.clone());
        let map = names.zip(args).collect::<BTreeMap<_, _>>();
        let mut all = Vec::new();
        inside(&spec.body, &mut all);
        for goal in all {
            let mut own = Claim {
                range: None,
                guards: Vec::new(),
                goal,
            };
            if put(&mut own, &map) {
                out.push(own);
            }
        }
    }
    out
}

fn called(lines: &[Line], out: &mut Vec<(String, Vec<Expr>)>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Call(name, args)
            | Stmt::BindCall(_, name, args, _)
            | Stmt::Unpack(_, name, args) => {
                out.push((name.clone(), args.clone()));
            }
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| called(x, out)),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => called(body, out),
            _ => {}
        }
    }
}

fn asked(part: &Function, helpers: &[Function]) -> Vec<Claim> {
    let mut found = Vec::new();
    called(&part.body, &mut found);
    let mut out = Vec::new();
    for (name, args) in found {
        let Some(callee) = helpers.iter().find(|h| h.name == name) else {
            continue;
        };
        let given = &callee.signature;
        let mut slots = given.real().map(|b| (b.region.0, b.name.clone()));
        let mut slots = slots.by_ref().collect::<Vec<_>>();
        slots.extend(given.scalars.iter().map(|v| (v.slot, v.name.clone())));
        slots.sort_by_key(|s| s.0);
        if slots.len() != args.len() {
            continue;
        }
        let map = slots.into_iter().map(|s| s.1).zip(args);
        let map = map.collect::<BTreeMap<_, _>>();
        for (_, claim) in &callee.requires {
            let mut own = claim.clone();
            if put(&mut own, &map) {
                out.push(own);
            }
        }
    }
    out
}

fn constant(e: &Expr) -> Option<u64> {
    match e {
        Expr::Num(n) | Expr::Variant(_, n) => Some(*n),
        _ => None,
    }
}

fn verdict(c: &Condition) -> Option<bool> {
    if let (Some(a), Some(b)) = (constant(&c.0), constant(&c.2)) {
        return Some(c.1.test(a, b));
    }
    let same = format!("{:?}", c.0) == format!("{:?}", c.2);
    same.then_some(matches!(c.1, Cmp::Eq | Cmp::Le | Cmp::Ge))
}

fn tidy(mut claim: Claim) -> Option<Claim> {
    if claim.guards.iter().any(|g| verdict(g) == Some(false)) || verdict(&claim.goal).is_some() {
        return None;
    }
    claim.guards.retain(|g| verdict(g).is_none());
    let mut odd = false;
    let mut look = |e: &mut Expr| {
        odd |= matches!(e, Expr::Minus(a, b) if constant(a) == Some(0) && constant(b).is_none());
    };
    claim.each(&mut look);
    if let Some((_, low, high)) = &mut claim.range {
        crate::parse::turn::visit(low, &mut look);
        crate::parse::turn::visit(high, &mut look);
        if format!("{low:?}") == format!("{high:?}") {
            return None;
        }
    }
    (!odd).then_some(claim)
}

fn stated(lines: &[Line], out: &mut Vec<Claim>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Invariant(own) => out.extend(own.iter().map(|c| c.1.clone())),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => stated(body, out),
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| stated(x, out)),
            _ => {}
        }
    }
}

fn posed(lines: &[Line], lemmas: &[std::sync::Arc<Lemma>], out: &mut Vec<Claim>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Assert(goal) => out.push(Claim {
                range: None,
                guards: Vec::new(),
                goal: goal.clone(),
            }),
            Stmt::State(claims) => out.extend(claims.iter().cloned()),
            Stmt::Apply(k, args, range) => {
                let Some(lemma) = lemmas.get(*k) else {
                    continue;
                };
                if lemma.params.len() != args.len() {
                    continue;
                }
                let names = lemma.params.iter().map(|p| p.0.clone());
                let map = names.zip(args.iter().cloned()).collect::<BTreeMap<_, _>>();
                for (_, claim) in &lemma.requires {
                    let mut own = claim.clone();
                    if !put(&mut own, &map) || own.range.is_some() && range.is_some() {
                        continue;
                    }
                    if range.is_some() {
                        own.range.clone_from(range);
                    }
                    out.push(own);
                }
            }
            Stmt::If(_, a, b) => [a, b].into_iter().for_each(|x| posed(x, lemmas, out)),
            Stmt::For(.., body) | Stmt::While(_, body) | Stmt::Loop(body) => {
                posed(body, lemmas, out)
            }
            _ => {}
        }
    }
}

fn starts(body: &Body, out: &mut Vec<Expr>) {
    match body {
        Body::Leaf(e) if constant(e).is_some() => out.push(e.clone()),
        Body::Leaf(_) => {}
        Body::Fields(all) => all.iter().for_each(|b| starts(b, out)),
        Body::Let(_, _, rest) => starts(rest, out),
        Body::If(_, a, b) => {
            starts(a, out);
            starts(b, out);
        }
    }
}

fn leaves(body: &Body, out: &mut Vec<Condition>) {
    match body {
        Body::Leaf(e) => out.push(Condition(e.clone(), Cmp::Eq, Expr::Num(0))),
        Body::Fields(all) => all.iter().for_each(|b| leaves(b, out)),
        Body::Let(_, e, rest) => {
            out.push(Condition(e.clone(), Cmp::Eq, Expr::Num(0)));
            leaves(rest, out);
        }
        Body::If(g, a, b) => {
            tests(g, out);
            leaves(a, out);
            leaves(b, out);
        }
    }
}

fn ways(body: &Body, map: &BTreeMap<String, Expr>, out: &mut Vec<Expr>) {
    let own = |e: &Expr| {
        let mut claim = Claim {
            range: None,
            guards: Vec::new(),
            goal: Condition(e.clone(), Cmp::Eq, Expr::Num(0)),
        };
        put(&mut claim, map).then_some(claim.goal.0)
    };
    match body {
        Body::Leaf(e) => out.extend(own(e)),
        Body::Let(name, e, rest) => {
            let mut map = map.clone();
            if let Some(e) = own(e) {
                map.insert(name.clone(), e);
            }
            ways(rest, &map, out);
        }
        Body::If(_, a, b) => [a, b].into_iter().for_each(|x| ways(x, map, out)),
        Body::Fields(all) => all.iter().for_each(|x| ways(x, map, out)),
    }
}

type Ranges = BTreeMap<String, (i128, i128)>;

fn span(e: &Expr, params: &[(String, Kind)], locals: &Ranges) -> Option<(i128, i128)> {
    let kind = |name: &String| params.iter().find(|p| p.0 == *name).map(|p| &p.1);
    let within = |x: &Expr| span(x, params, locals);
    Some(match e {
        Expr::Num(n) => (i128::from(*n), i128::from(*n)),
        Expr::Name(name) => *locals.get(name)?,
        Expr::Predicate(_) => (0, 1),
        Expr::At(name, _, Part::Element) => match kind(name)? {
            Kind::Slice(unit) if unit.record.is_none() && unit.stride < 8 => {
                (0, (1 << (8 * unit.stride)) - 1)
            }
            _ => return None,
        },
        Expr::Plus(a, b) => {
            let ((a, b), (c, d)) = (within(a)?, within(b)?);
            (a.checked_add(c)?, b.checked_add(d)?)
        }
        Expr::Times(a, b) => {
            let ((a, b), (c, d)) = (within(a)?, within(b)?);
            if a < 0 || c < 0 {
                return None;
            }
            (a.checked_mul(c)?, b.checked_mul(d)?)
        }
        Expr::Minus(a, _) => (0, within(a)?.1),
        Expr::Binary(op, a, b) => match (op, &**b) {
            (Op::Extend, Expr::Num(bits @ 8..=63)) => (-(1 << (bits - 1)), (1 << (bits - 1)) - 1),
            (Op::Not, _) => {
                let (low, high) = within(a)?;
                (!high, !low)
            }
            (Op::Signed, _) => within(a)?,
            (Op::Natural, _) => {
                let (low, high) = within(a)?;
                (low.max(0), high.max(0))
            }
            (Op::And, _) => {
                let found = [within(a), within(b)].into_iter().flatten();
                (0, found.map(|x| x.1).min()?)
            }
            (Op::Div, Expr::Num(n @ 1..)) => (0, within(a)?.1 / i128::from(*n)),
            (Op::Shl, _) => {
                let (lo, hi) = within(a)?;
                let (min, max) = within(b)?;
                if lo < 0
                    || lo > hi
                    || min < 0
                    || min > max
                    || max > 63
                    || hi > (i128::from(u64::MAX) >> max)
                {
                    return None;
                }
                (lo << min, hi << max)
            }
            (Op::Shr, Expr::Num(n @ 0..=63)) => (0, within(a)?.1 >> n),
            (Op::Rem, Expr::Num(n @ 1..)) => (0, i128::from(n - 1)),
            _ => return None,
        },
        _ => return None,
    })
}

fn rise(spec: &Spec, own: usize) -> Option<(usize, u64, u64)> {
    if !spec.fields.is_empty() {
        return None;
    }
    let mut all = Vec::new();
    ways(&spec.body, &BTreeMap::new(), &mut all);
    let (mut at, mut most, mut first) = (None, 0, 0);
    for way in &all {
        let (mut left, mut calls, mut sum) = (vec![way], 0, 0i128);
        while let Some(e) = left.pop() {
            match e {
                Expr::Plus(a, b) => left.extend([&**a, &**b]),
                Expr::Spec(k, args) if *k == own => {
                    calls += 1;
                    let down = |(e, p): (&Expr, &(String, Kind))| match e {
                        Expr::Minus(a, b) => {
                            matches!(&**a, Expr::Name(n) if *n == p.0)
                                && matches!(**b, Expr::Num(1))
                        }
                        _ => false,
                    };
                    let j = args.iter().zip(&spec.params).position(down)?;
                    if at.replace(j).is_some_and(|before| before != j) {
                        return None;
                    }
                }
                _ => sum = sum.checked_add(span(e, &spec.params, &Ranges::new())?.1)?,
            }
        }
        match calls {
            0 => first = sum.max(first),
            1 => most = sum.max(most),
            _ => return None,
        }
    }
    let [most, first] = [most, first].map(|n| u64::try_from(n).ok());
    Some((at?, most.filter(|n| *n > 1)?, first?))
}

fn values(claim: &Claim) -> Vec<Expr> {
    let mut out = Vec::new();
    claim.clone().each(&mut |e| {
        if matches!(e, Expr::Spec(..)) {
            out.push(e.clone());
        }
    });
    out
}

fn folded(specs: &[std::sync::Arc<Spec>], base: &[Claim]) -> Vec<Fold> {
    let mut out = Vec::<Fold>::new();
    let mut seen = BTreeSet::new();
    let mut next = base.iter().flat_map(values).collect::<VecDeque<_>>();
    while let Some(e) = next.pop_front() {
        let Expr::Spec(k, args) = &e else { continue };
        let Some(spec) = specs.get(*k) else { continue };
        if !super::spec::recursive(&spec.body, *k) || !seen.insert(*k) {
            continue;
        }
        let names = spec.params.iter().map(|p| p.0.clone());
        let map = names.zip(args.iter().cloned()).collect::<BTreeMap<_, _>>();
        let mut inner = Vec::new();
        leaves(&spec.body, &mut inner);
        for goal in inner {
            let mut own = Claim {
                range: None,
                guards: Vec::new(),
                goal,
            };
            if put(&mut own, &map) {
                next.extend(values(&own));
            }
        }
        let mut first = Vec::new();
        starts(&spec.body, &mut first);
        let kinds = spec.params.iter();
        let counts = kinds.map(|p| matches!(p.1, Kind::Scalar(_))).collect();
        out.push((e.clone(), counts, first, rise(spec, *k)));
    }
    out
}

fn capped(folds: &[Fold], v: &str) -> Vec<Claim> {
    let mut out = Vec::new();
    for (value, _, _, rise) in folds {
        let (Expr::Spec(k, args), Some((j, most, first))) = (value, *rise) else {
            continue;
        };
        let mut args = args.clone();
        args[j] = Expr::Name(v.into());
        let by = Box::new(Expr::Num(most));
        let mut high = Expr::Times(Box::new(Expr::Name(v.into())), by);
        if first > 0 {
            high = Expr::Plus(Box::new(high), Box::new(Expr::Num(first)));
        }
        out.push(Claim {
            range: None,
            guards: Vec::new(),
            goal: Condition(Expr::Spec(*k, args), Cmp::Le, high),
        });
    }
    out
}

fn tracked(folds: &[Fold], vars: &[String]) -> Vec<Claim> {
    let mut out = Vec::new();
    for (value, counts, starts, _) in folds {
        let Expr::Spec(k, args) = value else { continue };
        for (j, arg) in args.iter().enumerate() {
            if !counts[j] {
                continue;
            }
            for v in vars {
                let mut args = args.clone();
                let down = Expr::Minus(Box::new(arg.clone()), Box::new(Expr::Name(v.clone())));
                args[j] = down;
                out.push(Claim {
                    range: None,
                    guards: Vec::new(),
                    goal: Condition(value.clone(), Cmp::Eq, Expr::Spec(*k, args.clone())),
                });
                args[j] = Expr::Name(v.clone());
                let now = Expr::Spec(*k, args);
                let others = vars.iter().filter(|w| *w != v);
                let others = others.map(|w| (Expr::Name(w.clone()), now.clone()));
                let first = starts.iter().map(|x| (now.clone(), x.clone()));
                for (a, b) in others.chain(first) {
                    out.push(Claim {
                        range: None,
                        guards: Vec::new(),
                        goal: Condition(a, Cmp::Eq, b),
                    });
                }
            }
        }
    }
    out
}

fn unchanged(part: &Function) -> Vec<Claim> {
    let same = |now: Expr, range: Option<(String, Expr, Expr)>| {
        let old = Expr::Old(Box::new(now.clone()));
        Claim {
            range,
            guards: Vec::new(),
            goal: Condition(now, Cmp::Eq, old),
        }
    };
    let words = part.signature.words.iter();
    let mut out = words
        .map(|w| same(Expr::Name(w.clone()), None))
        .collect::<Vec<_>>();
    let written = |b: &&crate::model::Buffer| b.access == crate::model::Access::Write;
    for buffer in part.signature.real().filter(written) {
        if buffer.unit.record.is_some() {
            continue;
        }
        let at = "place".to_string();
        let place = Box::new(Expr::Name(at.clone()));
        let now = Expr::At(buffer.name.clone(), place, crate::model::Part::Element);
        let end = Expr::Length(buffer.name.clone());
        out.push(same(now, Some((at, Expr::Num(0), end))));
    }
    out
}
