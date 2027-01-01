use super::act::Act;
use super::carry::Carry;
use super::{Claim, Fact, Flow, Logic, Names, Node, Slot, Term};
use crate::contract::comparison;
use crate::model::{Cmp, Count, Part, Region, Size, Unit, Width, LIT};
use crate::parse::{self, Body, Condition, Expr, Guard, Kind, Spec, Step};
use crate::shade;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::sync::Arc;

pub(super) type Tag = Option<Width>;
pub(super) const FORMAL: usize = LIT;

pub(super) fn tag(width: Width) -> Tag {
    match width {
        Width::Bool | Width::Enum(_) | Width::Vector(_) => Some(width),
        _ => None,
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Actual {
    Slice(Term, Region, Term, Term),
    Scalar(Term),
}

#[derive(Clone, Default)]
pub(super) struct Env {
    pub scalars: BTreeMap<String, (Term, Tag)>,
    pub slices: BTreeMap<String, View>,
    pub past: BTreeMap<String, Term>,
    pub before: BTreeMap<String, Term>,
    pub units: BTreeMap<String, Unit>,
}

impl Env {
    fn lanes(&self, name: &str) -> Option<(Term, Size)> {
        match self.scalars.get(name)? {
            (x, Some(Width::Vector(size))) => Some((*x, *size)),
            _ => None,
        }
    }

    fn unit(&self, e: &Expr) -> Unit {
        match e {
            Expr::Name(name) | Expr::Slice(name, ..) => {
                self.units.get(name).copied().unwrap_or(Unit::BYTE)
            }
            Expr::Old(inner) => self.unit(inner),
            _ => Unit::BYTE,
        }
    }
}

pub(super) type View = (Term, Region, Term, Term);

fn spare(out: &mut String, name: &str, text: &str) {
    if !text.is_empty() {
        write!(out, "\u{2}{name}\u{2}{text}\u{3}").unwrap();
    }
}

const SAME: &str = "same_bytes";

pub(super) fn prune(text: &str) -> String {
    let mut parts = Vec::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once('\u{2}') {
        let (name, after) = after.split_once('\u{2}').expect("a lemma name");
        let (lemma, after) = after.split_once('\u{3}').expect("a lemma");
        parts.push((before, Some((name, lemma))));
        rest = after;
    }
    parts.push((rest, None));
    let mut out = Vec::<&str>::new();
    let mut used = BTreeSet::new();
    let every = super::cache::refused(super::cache::FRAMES) > 0;
    let own = |w: &str| ["spec_", "lemma_", SAME].iter().any(|p| w.starts_with(p));
    for (plain, lemma) in parts.into_iter().rev() {
        let lemma = lemma
            .filter(|x| every || used.contains(x.0))
            .map_or("", |x| x.1);
        for text in [lemma, plain] {
            let word = |c: char| !c.is_ascii_alphanumeric() && c != '_';
            used.extend(text.split(word).filter(|w| own(w)));
            out.push(text);
        }
    }
    out.reverse();
    out.concat()
}

fn every(vars: &str) -> String {
    match vars.trim() {
        "" => String::new(),
        vars => format!("!{vars}. "),
    }
}

fn under(vars: &str) -> String {
    match vars.trim() {
        "" => String::new(),
        vars => format!("\\{vars}. "),
    }
}

pub(super) fn typed(kinds: &[Kind]) -> Vec<String> {
    let mut out = Vec::new();
    for kind in kinds {
        let w = out.len();
        match kind {
            Kind::Slice(_) => out.extend([
                format!("(a{w}:num -> num)"),
                format!("(a{}:num)", w + 1),
                format!("(a{}:num)", w + 2),
            ]),
            Kind::Scalar(_) => out.push(format!("(a{w}:num)")),
        }
    }
    out
}

#[derive(Clone, Debug)]
pub(super) enum Tree {
    Leaf(Term),
    Test(Fact, Box<Tree>, Box<Tree>),
}

impl super::Flow {
    pub(super) fn reached(&mut self, x: Term, out: &mut BTreeSet<usize>) {
        let Node::Spec(k, _) = self.node(x) else {
            return;
        };
        if out.insert(k) {
            let mut all = Vec::new();
            for x in self.specs[k].step.terms() {
                self.subterms(x, &mut all);
            }
            for x in all {
                self.reached(x, out);
            }
        }
    }

    pub(super) fn opens(&mut self, x: Term, shut: &mut BTreeMap<usize, bool>) -> bool {
        let Node::Spec(k, _) = self.node(x) else {
            return true;
        };
        if let Some(&known) = shut.get(&k) {
            return known;
        }
        shut.insert(k, false);
        let def = self.specs[k].clone();
        let mut all = Vec::new();
        for x in def.step.terms() {
            self.subterms(x, &mut all);
        }
        let open = def.descent.is_none() && !def.least();
        let open = open && all.iter().all(|&x| self.opens(x, shut));
        shut.insert(k, open);
        open
    }
}

impl Tree {
    pub fn terms(&self) -> Vec<Term> {
        match self {
            Self::Leaf(x) => vec![*x],
            Self::Test(Fact(a, _, b), yes, no) => {
                let mut out = vec![*a, *b];
                out.extend(yes.terms());
                out.extend(no.terms());
                out
            }
        }
    }

    pub fn count(&self) -> usize {
        match self {
            Self::Leaf(_) => 1,
            Self::Test(_, yes, no) => yes.count() + no.count(),
        }
    }

    pub fn paths(&self) -> Vec<(Vec<(Fact, bool)>, Term)> {
        match self {
            Self::Leaf(x) => vec![(Vec::new(), *x)],
            Self::Test(fact, yes, no) => {
                let mut out = Vec::new();
                for (side, tree) in [(true, yes), (false, no)] {
                    for (mut guards, x) in tree.paths() {
                        guards.insert(0, (*fact, side));
                        out.push((guards, x));
                    }
                }
                out
            }
        }
    }
}

pub(super) struct Walk<'a> {
    pub flow: &'a Flow,
    pub every: String,
    pub call: String,
    pub open: String,
}

pub(super) struct Branch<'a> {
    pub at: usize,
    pub above: Option<usize>,
    pub last: bool,
    guards: Vec<(Fact, bool)>,
    whole: &'a Tree,
    tree: &'a Tree,
}

impl Walk<'_> {
    pub fn steps<'t>(&self, tree: &'t Tree) -> Vec<Branch<'t>> {
        let mut out = Vec::new();
        let mut count = 0;
        let mut open = vec![(tree, None, Vec::new())];
        while let Some((tree, from, guards)) = open.pop() {
            let at = count;
            count += 1;
            if let Tree::Test(fact, yes, no) = tree {
                for (side, next) in [(false, no), (true, yes)] {
                    let mut guards = guards.clone();
                    guards.push((*fact, side));
                    open.push((&**next, Some((at, tree)), guards));
                }
            }
            if let Some((above, whole)) = from {
                out.push(Branch {
                    at,
                    above: Some(above).filter(|&k| k > 0),
                    last: matches!(tree, Tree::Leaf(_)),
                    guards,
                    whole,
                    tree,
                });
            }
        }
        out
    }

    pub fn theorem(&self, name: &str, above: Option<&str>, step: &Branch) -> String {
        let (flow, call, plain) = (self.flow, &self.call, &super::plain);
        let premises = step
            .guards
            .iter()
            .map(|(f, side)| flow.side(*f, *side, plain) + " ==> ")
            .collect::<String>();
        let open = match above {
            None => self.open.clone(),
            Some(above) => {
                let whole = flow.formula(step.whole, plain);
                format!(
                    "have up \"{call} = {whole}\" {{ apply {above} >> assumption }}; rewrite [up]"
                )
            }
        };
        let rule = match step.guards.last() {
            Some((_, true)) => "take_yes",
            _ => "take_no",
        };
        format!(
            "theorem {name}: {}{premises}{call} = {}\nproof intro; {open}; apply {rule} {{ assumption }}; rewrite [reflexive] qed\n",
            self.every,
            flow.formula(step.tree, plain)
        )
    }
}

#[derive(Clone, Debug)]
pub struct Definition {
    pub name: String,
    pub kinds: Vec<Kind>,
    pub result: Width,
    pub fields: Vec<(String, Width)>,
    pub words: usize,
    pub descent: Option<usize>,
    pub(super) reach: Option<Vec<(usize, Term)>>,
    pub(super) lens: BTreeSet<usize>,
    pub(super) still: BTreeSet<usize>,
    pub(super) base: Option<Tree>,
    pub(super) step: Tree,
    pub(super) carry: Carry,
    pub(super) rules: Vec<Proved>,
    pub(super) fine: bool,
    pub(super) line: usize,
}

impl Proved {
    pub(super) fn locates(&self) -> bool {
        self.name.strip_prefix("lemma_") == Some(parse::equal::RULE)
    }
}

impl Definition {
    pub(super) fn locates(&self) -> bool {
        self.name.strip_prefix("spec_") == Some(parse::equal::PLACE)
    }

    pub(super) fn equates(&self) -> bool {
        self.name == SAME
    }

    pub(super) fn opened(&self) -> String {
        match self.equates() {
            true => format!("{SAME}_place"),
            false => format!("{}_def", self.name),
        }
    }

    pub(super) fn cases(&self) -> usize {
        self.base.iter().chain([&self.step]).map(Tree::count).sum()
    }

    pub(super) fn carried(&self) -> bool {
        self.carry.near.is_some() || self.reach.is_some() && self.carry.same.is_none()
    }

    pub(super) fn bases(&self) -> Vec<usize> {
        let mut out = Vec::new();
        let mut at = 0;
        for kind in &self.kinds {
            match kind {
                Kind::Slice(_) => {
                    out.push(at);
                    at += 3;
                }
                Kind::Scalar(_) => at += 1,
            }
        }
        out
    }

    pub(super) fn moved(&self) -> BTreeSet<usize> {
        let words = self.bases().into_iter().flat_map(|w| w..w + 3);
        words
            .filter(|w| !self.lens.contains(w) && !self.still.contains(w))
            .collect()
    }

    pub(super) fn order(&self) -> Vec<usize> {
        let rest = (0..self.words).filter(|w| Some(*w) != self.descent);
        self.descent.into_iter().chain(rest).collect()
    }

    pub(super) fn formals(&self) -> Vec<String> {
        self.order().iter().map(|w| format!("a{w}")).collect()
    }

    pub(super) fn binders(&self) -> String {
        let all = typed(&self.kinds);
        self.order().iter().map(|w| all[*w].clone() + " ").collect()
    }

    pub(super) fn arrows(&self, skip: usize) -> String {
        let all = typed(&self.kinds);
        let mut out = String::new();
        for w in self.order().into_iter().skip(skip) {
            let memory = all[w].ends_with("-> num)");
            out.push_str(if memory {
                "(num -> num) -> "
            } else {
                "num -> "
            });
        }
        out + "num"
    }
}

#[derive(Clone, Debug)]
pub enum Reasoning {
    Call(usize, usize, Option<(usize, Term, Term)>),
    Case(Fact, Vec<Self>, Vec<Self>),
    State(usize, Claim),
}

impl Reasoning {
    pub(super) fn ways(steps: &[Self]) -> usize {
        steps.iter().fold(1, |all, step| match step {
            Self::Case(_, a, b) => all.saturating_mul(Self::ways(a).saturating_add(Self::ways(b))),
            _ => all,
        })
    }

    pub fn calls(&self, index: usize) -> bool {
        match self {
            Self::Call(k, ..) => *k == index,
            Self::Case(_, a, b) => a.iter().chain(b).any(|s| s.calls(index)),
            Self::State(..) => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Proved {
    pub name: String,
    pub(super) kinds: Vec<Kind>,
    pub(super) words: usize,
    pub(super) requires: Vec<Claim>,
    pub(super) ensures: Vec<Claim>,
    pub(super) induction: Option<usize>,
    pub(super) steps: Vec<Reasoning>,
    pub(super) rule: Option<(usize, usize)>,
    pub(super) keeps: Option<(usize, usize)>,
    pub(super) joins: Option<usize>,
    pub(super) line: usize,
    pub(super) titles: Vec<String>,
}

struct Scope {
    this: usize,
    descent: Option<usize>,
}

fn itself(guard: &Guard, name: usize) -> bool {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => calls(a, name) || calls(b, name),
        Guard::And(a, b) | Guard::Or(a, b) => itself(a, name) || itself(b, name),
        Guard::Not(a) | Guard::Do(_, a) => itself(a, name),
    }
}

pub(super) fn calls(e: &Expr, name: usize) -> bool {
    match e {
        Expr::Spec(k, args) => *k == name || args.iter().any(|a| calls(a, name)),
        Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_) => false,
        Expr::Record(_, all) | Expr::Lane(_, all) => all.iter().any(|a| calls(a, name)),
        Expr::Predicate(c) => calls(&c.0, name) || calls(&c.2, name),
        Expr::At(_, a, _) | Expr::Matches(_, a, _) | Expr::Old(a) => calls(a, name),
        Expr::Find(a, b)
        | Expr::Slice(_, a, b)
        | Expr::Plus(a, b)
        | Expr::Times(a, b)
        | Expr::Minus(a, b)
        | Expr::Binary(_, a, b) => calls(a, name) || calls(b, name),
    }
}

pub(super) fn recursive(body: &Body, name: usize) -> bool {
    match body {
        Body::Leaf(e) => calls(e, name),
        Body::Fields(all) => all.iter().any(|b| recursive(b, name)),
        Body::Let(_, e, rest) => calls(e, name) || recursive(rest, name),
        Body::If(g, a, b) => itself(g, name) || recursive(a, name) || recursive(b, name),
    }
}

pub(super) fn needed(lemmas: &[Arc<parse::Lemma>], count: usize) -> usize {
    fn bounds(range: &Option<(String, Expr, Expr)>, k: usize) -> bool {
        range
            .as_ref()
            .is_some_and(|(_, a, b)| calls(a, k) || calls(b, k))
    }
    fn claim(c: &parse::Claim, k: usize) -> bool {
        let mut tests = c.guards.iter().chain([&c.goal]);
        bounds(&c.range, k) || tests.any(|c| calls(&c.0, k) || calls(&c.2, k))
    }
    fn steps(all: &[Step], k: usize) -> bool {
        all.iter().any(|step| match step {
            Step::Call(_, args, range) => bounds(range, k) || args.iter().any(|a| calls(a, k)),
            Step::If(g, yes, no) => itself(g, k) || steps(yes, k) || steps(no, k),
            Step::State(_, claims) => claims.iter().any(|c| claim(c, k)),
        })
    }
    let uses = |k: usize| {
        lemmas.iter().any(|lemma| {
            let mut claims = lemma.requires.iter().chain(&lemma.ensures);
            lemma.rule.is_some_and(|r| r.0 == k)
                || lemma.keeps.is_some_and(|r| r.0 == k)
                || lemma.joins == Some(k)
                || claims.any(|(_, c)| claim(c, k))
                || steps(&lemma.steps, k)
        })
    };
    (0..count).rposition(uses).map_or(0, |k| k + 1)
}

const WRONG: &str = "incorrect return type";

struct Answer {
    width: Width,
    fields: Vec<(String, Width)>,
    place: Term,
}

enum Weight {
    Fixed(u64),
    Value(Vec<Term>),
}

impl Flow {
    pub(super) fn define(&mut self, index: usize, spec: &Spec) -> Result<(), String> {
        let found = self.definition(index, spec)?;
        self.specs.push(Arc::new(found));
        Ok(())
    }

    fn formals(&mut self, params: &[(String, Kind)]) -> (Env, usize, Vec<usize>) {
        let mut env = Env::default();
        let mut words = 0;
        let zero = self.constant(0);
        let mut places = Vec::new();
        for (name, kind) in params {
            places.push(words);
            let base = FORMAL + words;
            match kind {
                Kind::Slice(unit) => {
                    env.units.insert(name.clone(), *unit);
                    let memory = self.term(Node::Arg(base));
                    let len = self.term(Node::Arg(base + 2));
                    let view = (memory, Region(base + 1), zero, len);
                    env.slices.insert(name.clone(), view);
                    words += 3;
                }
                Kind::Scalar(width) => {
                    let x = self.term(Node::Arg(base));
                    env.scalars.insert(name.clone(), (x, tag(*width)));
                    words += 1;
                }
            }
        }
        (env, words, places)
    }

    pub(super) fn identity(&mut self, kinds: &[Kind]) -> usize {
        let zero = self.constant(0);
        let mut words = FORMAL;
        let mut list = Vec::new();
        for kind in kinds {
            match kind {
                Kind::Slice(_) => {
                    let memory = self.term(Node::Arg(words));
                    let len = self.term(Node::Arg(words + 2));
                    list.push(Actual::Slice(memory, Region(words + 1), zero, len));
                    words += 3;
                }
                Kind::Scalar(_) => {
                    list.push(Actual::Scalar(self.term(Node::Arg(words))));
                    words += 1;
                }
            }
        }
        self.list(list)
    }

    fn proposed(&mut self, lemma: &parse::Lemma) -> Result<(Proved, Env), String> {
        let (env, words, places) = self.formals(&lemma.params);
        let mut requires = Vec::new();
        for (word, (_, kind)) in places.iter().zip(&lemma.params) {
            let limit = match kind {
                Kind::Scalar(Width::Word | Width::Signed(_) | Width::Enum(_)) | Kind::Slice(_) => {
                    continue
                }
                Kind::Scalar(width) => width.most(&[]),
            };
            let x = self.term(Node::Arg(FORMAL + word));
            let limit = self.constant(limit);
            requires.push(Fact(x, Cmp::Le, limit).into());
        }
        for (_, c) in &lemma.requires {
            requires.push(self.claim(&env, c)?);
        }
        let mut ensures = Vec::new();
        for (_, c) in &lemma.ensures {
            ensures.push(self.claim(&env, c)?);
        }
        let induction = lemma.induction.as_ref().and_then(|name| {
            let at = lemma.params.iter().position(|(n, _)| n == name)?;
            Some(places[at])
        });
        let titles = lemma.params.iter().flat_map(|(name, kind)| match kind {
            Kind::Slice(_) => vec![name.clone(), name.clone(), format!("{name}.len()")],
            Kind::Scalar(_) => vec![name.clone()],
        });
        let titles = titles.collect();
        let found = Proved {
            name: format!("lemma_{}", lemma.name),
            kinds: lemma.params.iter().map(|p| p.1).collect(),
            words,
            requires,
            ensures,
            induction,
            steps: Vec::new(),
            rule: lemma.rule,
            keeps: lemma.keeps,
            joins: lemma.joins,
            line: lemma.line,
            titles,
        };
        Ok((found, env))
    }

    pub(super) fn prove(&mut self, lemma: &parse::Lemma, brief: bool) -> Result<(), String> {
        let first = self.nodes.len();
        let (found, env) = self.proposed(lemma)?;
        let own = self.lemmas.len();
        self.lemmas.push(Arc::new(found));
        if !brief {
            let steps = self.reasoning(&env, &lemma.steps)?;
            Arc::make_mut(&mut self.lemmas[own]).steps = steps;
        }
        if lemma.joins.is_some() {
            self.apart.push((first, self.nodes.len()));
        }
        Ok(())
    }

    fn reasoning(&mut self, env: &Env, steps: &[Step]) -> Result<Vec<Reasoning>, String> {
        let mut out = Vec::new();
        for step in steps {
            match step {
                Step::Call(index, args, range) => {
                    let mut env = env.clone();
                    let bound = match range {
                        None => None,
                        Some(range) => Some(self.bind(&mut env, range)?),
                    };
                    let kinds = self.lemmas[*index].kinds.clone();
                    let list = self.actuals(&env, &kinds, args)?;
                    let called = self.lemmas[*index].clone();
                    for claim in called.requires.iter().chain(&called.ensures) {
                        let claim = self.rebase_claim(claim, list, None);
                        self.spread_claim(claim, bound)?;
                    }
                    out.push(Reasoning::Call(*index, list, bound));
                }
                Step::State(line, claims) => {
                    for claim in claims {
                        out.push(Reasoning::State(*line, self.claim(env, claim)?));
                    }
                }
                Step::If(guard, yes, no) => {
                    let yes = self.reasoning(env, yes)?;
                    let no = self.reasoning(env, no)?;
                    out.extend(self.cases(env, guard, yes, no)?);
                }
            }
        }
        Ok(out)
    }

    fn cases(
        &mut self,
        env: &Env,
        guard: &Guard,
        yes: Vec<Reasoning>,
        no: Vec<Reasoning>,
    ) -> Result<Vec<Reasoning>, String> {
        match guard {
            Guard::Test(_, c) => Ok(vec![Reasoning::Case(self.compare(env, c)?, yes, no)]),
            Guard::Not(inner) => self.cases(env, inner, no, yes),
            Guard::Do(..) => Err("a specification cannot call a function".into()),
            Guard::And(a, b) => {
                let rest = self.cases(env, b, yes, no.clone())?;
                self.cases(env, a, rest, no)
            }
            Guard::Or(a, b) => {
                let rest = self.cases(env, b, yes.clone(), no)?;
                self.cases(env, a, yes, rest)
            }
        }
    }

    pub(super) fn actuals(
        &mut self,
        env: &Env,
        kinds: &[Kind],
        args: &[Expr],
    ) -> Result<usize, String> {
        let mut list = Vec::new();
        for (kind, arg) in kinds.iter().zip(args) {
            list.push(match kind {
                Kind::Slice(unit) => {
                    if env.unit(arg) != *unit {
                        return Err("a slice argument has another element type".into());
                    }
                    let (memory, region, start, len) = self.view(env, arg)?;
                    Actual::Slice(memory, region, start, len)
                }
                Kind::Scalar(width) => {
                    let (x, found) = self.translate(env, arg)?;
                    if found != tag(*width) {
                        return Err("incompatible specification argument".into());
                    }
                    Actual::Scalar(x)
                }
            });
        }
        Ok(self.list(list))
    }

    pub(super) fn rebase_claim(
        &mut self,
        claim: &Claim,
        list: usize,
        descent: Option<(usize, Term)>,
    ) -> Claim {
        let mut real = |x: Term| self.rebase(x, list, descent);
        Claim {
            bound: claim.bound.map(|(p, lo, hi)| (p, real(lo), real(hi))),
            guards: claim
                .guards
                .iter()
                .map(|g| Fact(real(g.0), g.1, real(g.2)))
                .collect(),
            goal: Fact(real(claim.goal.0), claim.goal.1, real(claim.goal.2)),
        }
    }

    pub(super) fn rebase_list(
        &mut self,
        inner: usize,
        list: usize,
        descent: Option<(usize, Term)>,
    ) -> usize {
        let mut out = Vec::new();
        for actual in self.lists[inner].clone() {
            out.push(match actual {
                Actual::Scalar(x) => Actual::Scalar(self.rebase(x, list, descent)),
                Actual::Slice(memory, region, start, len) => {
                    let memory = self.rebase(memory, list, descent);
                    let start = self.rebase(start, list, descent);
                    let len = self.rebase(len, list, descent);
                    let (region, first) = self.shift(region, list);
                    Actual::Slice(memory, region, self.sum(first, start), len)
                }
            });
        }
        self.list(out)
    }

    fn definition(&mut self, index: usize, spec: &Spec) -> Result<Definition, String> {
        let (mut env, words, places) = self.formals(&spec.params);
        let zero = self.constant(0);
        let kinds = spec.params.iter().map(|p| p.1).collect::<Vec<_>>();
        let mut found = Definition {
            name: match spec.name == parse::equal::EQUAL {
                true => SAME.into(),
                false => format!("spec_{}", spec.name),
            },
            kinds,
            result: spec.result,
            fields: spec.fields.clone(),
            words,
            descent: None,
            reach: None,
            lens: BTreeSet::new(),
            still: BTreeSet::new(),
            base: None,
            step: Tree::Leaf(zero),
            carry: Carry::default(),
            rules: Vec::new(),
            fine: spec.fine,
            line: spec.line,
        };
        if !spec.rules.is_empty() {
            self.given_by(&mut found);
            self.specs.push(Arc::new(found.clone()));
            let rules = spec.rules.iter();
            let rules = rules.map(|r| self.proposed(r).map(|r| r.0));
            let rules = rules.collect::<Result<_, String>>();
            self.specs.pop();
            found.rules = rules?;
            return Ok(found);
        }
        let place = places
            .last()
            .map_or(zero, |k| self.term(Node::Arg(FORMAL + k)));
        let answer = Answer {
            width: spec.result,
            fields: found.fields.clone(),
            place,
        };
        if !recursive(&spec.body, index) {
            found.step = self.body(&env, &spec.body, &answer, None)?;
            found.reach = self.reach(index, &found);
            found.lens = self.lens(index, &found);
            self.carry(index, &mut found);
            return Ok(found);
        }
        const SHAPE: &str = "a recursive specification function must start with 'if n == 0' and call itself with n - 1";
        let Body::If(Guard::Test(_, Condition(Expr::Name(n), Cmp::Eq, Expr::Num(0))), base, step) =
            &spec.body
        else {
            return Err(SHAPE.into());
        };
        let at = spec
            .params
            .iter()
            .position(|(name, kind)| name == n && *kind == Kind::Scalar(Width::Word))
            .ok_or(SHAPE)?;
        if recursive(base, index) {
            return Err(SHAPE.into());
        }
        let word = places[at];
        found.descent = Some(word);
        let mut first = env.clone();
        first.scalars.insert(n.clone(), (zero, None));
        found.base = Some(self.body(&first, base, &answer, None)?);
        let one = self.constant(1);
        let before = self.term(Node::Arg(FORMAL + word));
        let whole = self.term(Node::Add(before, one));
        env.scalars.insert(n.clone(), (whole, None));
        self.specs.push(Arc::new(found.clone()));
        let scope = Scope {
            this: index,
            descent: Some(at),
        };
        let step = self.body(&env, step, &answer, Some(&scope));
        self.specs.pop();
        found.step = step?;
        found.reach = self.reach(index, &found);
        found.lens = self.lens(index, &found);
        self.carry(index, &mut found);
        Ok(found)
    }

    fn reach(&mut self, index: usize, def: &Definition) -> Option<Vec<(usize, Term)>> {
        let mut found = BTreeSet::new();
        for x in def.base.iter().flat_map(Tree::terms) {
            self.reads(index, x, &mut found)?;
        }
        if !found.is_empty() {
            return None;
        }
        for x in def.step.terms() {
            self.reads(index, x, &mut found)?;
        }
        if found.iter().any(|f| self.reading(f.1)) {
            return None;
        }
        if found.iter().any(|f| self.reaches_end(index, def, f.1)) {
            return None;
        }
        let Some(word) = def.descent else {
            return Some(found.into_iter().collect());
        };
        let count = self.term(Node::Arg(FORMAL + word));
        let one = self.constant(1);
        let whole = self.term(Node::Add(count, one));
        let slices = found.iter().map(|f| f.0).collect::<BTreeSet<_>>();
        found
            .iter()
            .all(|f| self.entails(&[], Fact(f.1, Cmp::Le, whole)))
            .then(|| slices.into_iter().map(|w| (w, count)).collect())
    }

    fn lens(&self, index: usize, def: &Definition) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for x in def.base.iter().chain([&def.step]).flat_map(Tree::terms) {
            self.measures(index, x, &mut out);
        }
        let slices = Self::sliced(def);
        out.retain(|w| slices.contains(w));
        out
    }

    pub(super) fn measures(&self, this: usize, x: Term, out: &mut BTreeSet<usize>) {
        match self.node(x) {
            Node::Arg(k) if k >= FORMAL => {
                out.insert(k - FORMAL);
            }
            Node::Load(_, _, index, _) => self.measures(this, index, out),
            Node::Spec(k, list) => {
                let mut at = 0;
                for actual in &self.lists[list] {
                    match *actual {
                        Actual::Scalar(y) => {
                            self.measures(this, y, out);
                            at += 1;
                        }
                        Actual::Slice(_, _, start, len) => {
                            self.measures(this, start, out);
                            if k != this && self.specs[k].lens.contains(&(at + 2)) {
                                self.measures(this, len, out);
                            }
                            at += 3;
                        }
                    }
                }
            }
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b)
            | Node::Decide(a, _, b) => {
                self.measures(this, a, out);
                self.measures(this, b, out);
            }
            Node::Wrap(a) | Node::Pow2(a) => self.measures(this, a, out),
            Node::Lane(_, _, all) => all.iter().for_each(|&a| self.measures(this, a, out)),
            _ => {}
        }
    }

    fn reads(&mut self, this: usize, x: Term, out: &mut BTreeSet<(usize, Term)>) -> Option<()> {
        match self.node(x) {
            Node::Load(memory, _, index, size) => {
                let Node::Arg(word) = self.node(memory) else {
                    return None;
                };
                let width = self.constant(size.bytes());
                let end = self.term(Node::Add(index, width));
                out.insert((word.checked_sub(FORMAL)?, end));
                self.reads(this, index, out)
            }
            Node::Spec(k, list) => {
                for actual in self.lists[list].clone() {
                    match actual {
                        Actual::Scalar(y) => self.reads(this, y, out)?,
                        Actual::Slice(_, _, a, b) => {
                            self.reads(this, a, out)?;
                            self.reads(this, b, out)?;
                        }
                    }
                }
                if k == this {
                    let fixed = self.lists[list].clone().into_iter().all(|a| match a {
                        Actual::Slice(m, r, start, len) => {
                            let Node::Arg(m) = self.node(m) else {
                                return false;
                            };
                            r.0 == m + 1
                                && self.number(start) == Some(0)
                                && self.node(len) == Node::Arg(m + 2)
                        }
                        Actual::Scalar(_) => true,
                    });
                    return fixed.then_some(());
                }
                if !self.specs[k].carry.needs.is_empty() {
                    return None;
                }
                for (word, bound) in self.specs[k].reach.clone()? {
                    let (memory, _, start, _) = self.formal_view(list, word)?;
                    let Node::Arg(m) = self.node(memory) else {
                        return None;
                    };
                    let bound = self.rebase(bound, list, None);
                    let end = self.term(Node::Add(start, bound));
                    out.insert((m.checked_sub(FORMAL)?, end));
                }
                Some(())
            }
            _ => {
                let mut inner = Vec::new();
                self.children(x, &mut |_, y| {
                    inner.push(y);
                    y
                });
                inner.into_iter().try_for_each(|y| self.reads(this, y, out))
            }
        }
    }

    pub(super) fn formal_view(&self, list: usize, word: usize) -> Option<View> {
        let mut at = 0;
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(memory, region, start, len) if at == word => {
                    return Some((memory, region, start, len))
                }
                Actual::Slice(..) => at += 3,
                Actual::Scalar(_) => at += 1,
            }
        }
        None
    }

    fn sliced(def: &Definition) -> BTreeSet<usize> {
        def.bases().into_iter().flat_map(|w| w..w + 3).collect()
    }

    pub(super) fn reading(&self, x: Term) -> bool {
        match self.node(x) {
            Node::Load(..) => true,
            Node::Spec(_, list) => self.lists[list].iter().any(|a| match *a {
                Actual::Slice(..) => true,
                Actual::Scalar(x) => self.reading(x),
            }),
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b)
            | Node::Decide(a, _, b) => self.reading(a) || self.reading(b),
            Node::Wrap(a) | Node::Pow2(a) => self.reading(a),
            Node::Lane(_, _, all) => all.iter().any(|&a| self.reading(a)),
            _ => false,
        }
    }

    fn cells(&self, x: Term, out: &mut Vec<Term>) {
        match self.node(x) {
            Node::Load(_, _, index, _) => self.cells(index, out),
            Node::Spec(_, list) => {
                for actual in &self.lists[list] {
                    if let Actual::Scalar(y) = actual {
                        self.cells(*y, out);
                    }
                }
            }
            Node::Add(a, b)
            | Node::Sub(a, b)
            | Node::Mul(a, b)
            | Node::Div(a, b)
            | Node::Mod(a, b)
            | Node::Bits(_, a, b)
            | Node::Decide(a, _, b) => {
                self.cells(a, out);
                self.cells(b, out);
            }
            Node::Wrap(a) | Node::Pow2(a) => self.cells(a, out),
            Node::Lane(_, _, all) => all.iter().for_each(|&a| self.cells(a, out)),
            _ => {}
        }
        let own = match self.node(x) {
            Node::Load(..) => true,
            Node::Spec(_, list) => self.lists[list]
                .iter()
                .any(|a| matches!(a, Actual::Slice(..))),
            _ => false,
        };
        if own && !out.contains(&x) {
            out.push(x);
        }
    }

    fn mixed(&self, x: Term, own: Names, other: Names) -> String {
        let Node::Spec(k, list) = self.node(x) else {
            return self.show(x, own);
        };
        let left = self.words(list, own);
        let right = self.words(list, other);
        let slices = Self::sliced(&self.specs[k]);
        let words = left
            .into_iter()
            .zip(right)
            .enumerate()
            .map(|(w, (a, b))| if slices.contains(&w) { a } else { b })
            .collect::<Vec<_>>();
        self.applied(k, &words)
    }

    fn spread(&self, word: usize, start: &str, other: Names) -> String {
        let far = |w: usize| other(Slot::Arg(FORMAL + w));
        let (m, p, n, q) = (
            format!("a{word}"),
            format!("a{}", word + 1),
            far(word),
            far(word + 1),
        );
        if start == "0" {
            return format!("apply agree{word}; arith");
        }
        format!("have raw \"{m} ({p} + ({start} + j)) = {n} ({q} + ({start} + j))\" {{ apply agree{word}; arith }}; have left \"{p} + {start} + j = {p} + ({start} + j)\" {{ arith }}; have right \"{q} + {start} + j = {q} + ({start} + j)\" {{ arith }}; rewrite [left, right]; assumption")
    }

    fn matched(&self, k: usize, x: Term, other: Names) -> Option<(String, String)> {
        let own: Names = &super::plain;
        let text = format!("{} = {}", self.mixed(x, own, other), self.show(x, other));
        let proof = match self.node(x) {
            Node::Load(memory, _, index, size) => {
                let Node::Arg(word) = self.node(memory) else {
                    return None;
                };
                let word = word - FORMAL;
                let index = self.show(index, own);
                if size == Size::Byte {
                    let far = |w: usize| other(Slot::Arg(FORMAL + w));
                    format!("have raw \"a{word} (a{} + {index}) = {} ({} + {index})\" {{ apply agree{word}; arith }}; {{ assumption | {{ unfold_at raw [add_zero]; assumption }} }}", word + 1, far(word), far(word + 1))
                } else {
                    format!(
                        "apply load_match; intro; {}",
                        self.spread(word, &index, other)
                    )
                }
            }
            Node::Spec(f, list) => {
                let rule = if f == k { "before" } else { "same" };
                let rule = if f == k {
                    rule.to_string()
                } else {
                    format!("{}_{rule}", self.specs[f].name)
                };
                let reach = if f == k {
                    None
                } else {
                    self.specs[f].reach.clone()
                };
                let mut out = format!("apply {rule}");
                match reach {
                    None => {
                        for (word, _) in self.specs[k].reach.as_ref()? {
                            write!(out, " {{ intro; apply agree{word}; arith }}").unwrap();
                        }
                    }
                    Some(reach) => {
                        for (word, _) in reach {
                            let (memory, _, start, _) = self.formal_view(list, word)?;
                            let Node::Arg(m) = self.node(memory) else {
                                return None;
                            };
                            let start = self.show(start, own);
                            let proof = self.spread(m - FORMAL, &start, other);
                            write!(out, " {{ intro; {proof} }}").unwrap();
                        }
                    }
                }
                out
            }
            _ => return None,
        };
        Some((text, proof))
    }

    fn narrow(&self, k: usize, tree: &Tree) -> Option<String> {
        match tree {
            Tree::Test(_, yes, no) => {
                let (yes, no) = (self.narrow(k, yes)?, self.narrow(k, no)?);
                Some(format!("apply bit_if {{ {yes} }} {{ {no} }}"))
            }
            Tree::Leaf(x) => match self.node(*x) {
                Node::Num(0 | 1) => Some("arith".into()),
                Node::Decide(..) => Some("apply bit_if >> arith".into()),
                Node::Spec(f, _) if f == k => Some("apply before".into()),
                Node::Spec(f, _) if self.narrows(f) => {
                    Some(format!("apply {}_bit", self.specs[f].name))
                }
                _ => None,
            },
        }
    }

    pub(super) fn narrows(&self, k: usize) -> bool {
        let def = &self.specs[k];
        if def.least() {
            return true;
        }
        let trees = def.base.iter().chain([&def.step]);
        def.result == Width::Bool
            && trees.clone().map(Tree::count).sum::<usize>() <= 64
            && trees.into_iter().all(|t| self.narrow(k, t).is_some())
    }

    fn bit(&self, k: usize) -> Option<String> {
        if !self.narrows(k) {
            return None;
        }
        let def = &self.specs[k];
        let name = &def.name;
        let formals = def.formals();
        let types = typed(&def.kinds);
        let step = self.narrow(k, &def.step)?;
        let Some(d) = def.descent else {
            let all = every(&def.binders());
            return Some(format!(
                "theorem {name}_bit: {all}{name} {} <= 1\nproof intro; rewrite [{}]; {step} qed\n",
                formals.join(" "),
                def.opened()
            ));
        };
        let base = self.narrow(k, def.base.as_ref()?)?;
        let binders = def.order().into_iter().filter(|w| *w != d);
        let binders = binders.map(|w| types[w].clone() + " ").collect::<String>();
        let rest = every(&binders);
        let others = formals[1..].join(" ");
        let at = |n: &str| format!("({rest}{name} {n} {others} <= 1)");
        let (zero, now, next) = (at("0"), at(&format!("a{d}")), at(&format!("(a{d} + 1)")));
        let open = format!("rewrite [{name}_unfold]");
        Some(format!("theorem {name}_bit: !a{d}. {now}\nproof\n  have zero \"{zero}\" {{ intro; {{ {{ {open} }} | {{ {open}; {base} }} }} }}\n  have step \"!a{d}. {now} ==> {next}\"\n  {{ intro1; intro1; have before \"{now}\" {{ assumption }}; intro; {open}; {step} }}\n  apply count_up >> assumption\nqed\n"))
    }

    fn extension(&self, k: usize) -> Option<String> {
        let def = &self.specs[k];
        let reach = def.reach.as_ref().filter(|r| !r.is_empty())?;
        let bases = def.bases();
        let moved = def.moved();
        let twin = |slot: Slot| match slot {
            Slot::Arg(k) if k >= FORMAL && moved.contains(&(k - FORMAL)) => {
                format!("b{}", k - FORMAL)
            }
            slot => super::plain(slot),
        };
        let own: Names = &super::plain;
        let other: Names = &twin;
        let types = typed(&def.kinds);
        let mut binders = types
            .iter()
            .enumerate()
            .filter(|(w, _)| Some(*w) != def.descent)
            .map(|(_, t)| t.clone() + " ")
            .collect::<String>();
        for w in &moved {
            binders.push_str(&types[*w].replacen("(a", "(b", 1));
            binders.push(' ');
        }
        let call = |names: Names| {
            let words = (0..def.words)
                .map(|w| names(Slot::Arg(FORMAL + w)))
                .collect::<Vec<_>>();
            self.applied(k, &words)
        };
        let given = |bound: Option<&str>| {
            reach
                .iter()
                .map(|(w, end)| {
                    let end = bound.map_or_else(|| self.show(*end, own), str::to_string);
                    format!(
                        "(!j. j < {end} ==> a{w} (a{} + j) = b{w} (b{} + j)) ==> ",
                        w + 1,
                        w + 1
                    )
                })
                .collect::<String>()
        };
        let name = &def.name;
        let mut body = String::new();
        for (i, (w, end)) in reach.iter().enumerate() {
            let end = match def.descent {
                Some(d) => format!("(a{d} + 1)"),
                None => self.show(*end, own),
            };
            write!(body, "have near{i} \"!j. j < {end} ==> a{w} (a{} + j) = b{w} (b{} + j)\" {{ assumption }}; ", w + 1, w + 1).unwrap();
        }
        let mut cells = Vec::new();
        for x in def.step.terms() {
            self.cells(x, &mut cells);
        }
        let mut steps = String::new();
        for (i, x) in cells.into_iter().enumerate() {
            let (text, proof) = self.matched(k, x, other)?;
            write!(
                steps,
                "; have cell{i} \"{text}\" {{ {proof} }}; rewrite [cell{i}]"
            )
            .unwrap();
        }
        for w in &bases {
            let near = reach
                .iter()
                .enumerate()
                .filter(|(_, r)| r.0 == *w)
                .map(|(i, _)| format!("{{ apply near{i}; arith }}"))
                .collect::<Vec<_>>()
                .join(" | ");
            steps = steps.replace(&format!("apply agree{w}; arith"), &format!("{{ {near} }}"));
        }
        let Some(d) = def.descent else {
            let opened = def.opened();
            return Some(format!(
                "theorem {name}_same: !{binders}. {}{} = {}\nproof intro; {body}unfold [{opened}]{steps} qed\n",
                given(None),
                call(own),
                call(other)
            ));
        };
        let goal = format!("{} = {}", call(own), call(other));
        let at = |n: &str| {
            let fix = |text: String| {
                text.replacen(&format!("({name} a{d} "), &format!("({name} {n} "), 2)
            };
            format!("(!{binders}. {}{})", given(Some(n)), fix(goal.clone()))
        };
        let (zero, now, next) = (at("0"), at(&format!("a{d}")), at(&format!("(a{d} + 1)")));
        Some(format!(
            "theorem {name}_same: !a{d}. {now}\nproof\n  have zero \"{zero}\" {{ intro; rewrite [{name}_unfold] }}\n  have step \"!a{d}. {now} ==> {next}\"\n  {{ intro1; intro1; have before \"{now}\" {{ assumption }}; intro; {body}rewrite [{name}_unfold]{steps} }}\n  apply count_up >> assumption\nqed\n"
        ))
    }

    fn body(
        &mut self,
        env: &Env,
        body: &Body,
        result: &Answer,
        scope: Option<&Scope>,
    ) -> Result<Tree, String> {
        match body {
            Body::Fields(all) => {
                let mut tree = None;
                for (k, (own, (name, width))) in all.iter().zip(&result.fields).enumerate().rev() {
                    let width = *width;
                    let answer = Answer {
                        width,
                        fields: Vec::new(),
                        place: result.place,
                    };
                    let own = self.body(env, own, &answer, scope);
                    let own = own.map_err(|e| match e == WRONG {
                        true => format!("incorrect type for the field '{name}'"),
                        false => e,
                    })?;
                    let place = self.constant(k as u64);
                    tree = Some(match tree {
                        Some(rest) => {
                            let test = Fact(result.place, Cmp::Eq, place);
                            Tree::Test(test, Box::new(own), Box::new(rest))
                        }
                        None => own,
                    });
                }
                tree.ok_or_else(|| "expected a field".into())
            }
            Body::Leaf(e) => {
                self.descends(env, e, scope)?;
                let (x, found) = self.translate(env, e)?;
                if found != tag(result.width) {
                    return Err(WRONG.into());
                }
                Ok(Tree::Leaf(x))
            }
            Body::Let(name, e, rest) => {
                self.descends(env, e, scope)?;
                if env.scalars.contains_key(name) || env.slices.contains_key(name) {
                    return Err(format!("repeated binding '{name}'"));
                }
                let value = self.translate(env, e)?;
                let mut env = env.clone();
                env.scalars.insert(name.clone(), value);
                self.body(&env, rest, result, scope)
            }
            Body::If(guard, yes, no) => {
                let yes = self.body(env, yes, result, scope)?;
                let no = self.body(env, no, result, scope)?;
                let tree = self.decide(env, guard, yes, no, scope)?;
                if !result.fields.is_empty() && tree.count() > 64 {
                    return Err("a definition that returns a struct has at most 64 cases, counted for each field; give a part of it a name of its own".into());
                }
                if tree.count() > 4096 {
                    return Err("too many cases in a specification function".into());
                }
                Ok(tree)
            }
        }
    }

    fn decide(
        &mut self,
        env: &Env,
        guard: &Guard,
        yes: Tree,
        no: Tree,
        scope: Option<&Scope>,
    ) -> Result<Tree, String> {
        Ok(match guard {
            Guard::Test(_, c) => {
                self.descends(env, &c.0, scope)?;
                self.descends(env, &c.2, scope)?;
                let fact = self.compare(env, c)?;
                Tree::Test(fact, Box::new(yes), Box::new(no))
            }
            Guard::Not(inner) => self.decide(env, inner, no, yes, scope)?,
            Guard::Do(..) => return Err("a specification cannot call a function".into()),
            Guard::And(a, b) => {
                let rest = self.decide(env, b, yes, no.clone(), scope)?;
                self.decide(env, a, rest, no, scope)?
            }
            Guard::Or(a, b) => {
                let rest = self.decide(env, b, yes.clone(), no, scope)?;
                self.decide(env, a, yes, rest, scope)?
            }
        })
    }

    fn descends(&mut self, env: &Env, e: &Expr, scope: Option<&Scope>) -> Result<(), String> {
        let Some(scope) = scope else {
            return Ok(());
        };
        let Some(at) = scope.descent else {
            return Ok(());
        };
        let mut stack = vec![e];
        while let Some(e) = stack.pop() {
            match e {
                Expr::Spec(k, args) => {
                    if *k == scope.this {
                        let word = self.specs[scope.this].descent.ok_or("missing descent")?;
                        let before = self.term(Node::Arg(FORMAL + word));
                        if self.translate(env, &args[at])?.0 != before {
                            return Err("a recursive call must use n - 1".into());
                        }
                    }
                    stack.extend(args);
                }
                Expr::Predicate(c) => stack.extend([&c.0, &c.2]),
                Expr::At(_, a, _) | Expr::Old(a) | Expr::Matches(_, a, _) => stack.push(a),
                Expr::Find(a, b)
                | Expr::Slice(_, a, b)
                | Expr::Plus(a, b)
                | Expr::Times(a, b)
                | Expr::Minus(a, b)
                | Expr::Binary(_, a, b) => stack.extend([a.as_ref(), b.as_ref()]),
                Expr::Record(_, all) | Expr::Lane(_, all) => stack.extend(all),
                Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_) => {}
            }
        }
        Ok(())
    }

    pub(super) fn natural(&mut self, env: &Env, e: &Expr) -> Result<Term, String> {
        match self.translate(env, e)? {
            (x, None) => Ok(x),
            _ => Err("expected a number".into()),
        }
    }

    pub(super) fn height(&mut self, env: &Env, e: &Expr) -> Result<Term, String> {
        let x = self.natural(env, e)?;
        let mut open = vec![x];
        while let Some(x) = open.pop() {
            match self.node(x) {
                Node::Num(_) | Node::Arg(_) | Node::Param(_) => {}
                Node::Add(a, b) | Node::Sub(a, b) | Node::Mul(a, b) | Node::Div(a, b) => {
                    open.extend([a, b]);
                }
                Node::Load(..) => return Ok(x),
                _ => return Err("a measure uses only numbers and lengths".into()),
            }
        }
        Ok(x)
    }

    fn view(&mut self, env: &Env, e: &Expr) -> Result<View, String> {
        let named = |name: &String| {
            env.slices
                .get(name)
                .copied()
                .ok_or_else(|| format!("unknown input slice '{name}'"))
        };
        match e {
            Expr::Name(name) => named(name),
            Expr::Slice(name, lo, hi) => {
                let (memory, region, start, _) = named(name)?;
                let (lo, hi) = (self.natural(env, lo)?, self.natural(env, hi)?);
                let first = self.scaled(lo, env.unit(e));
                let begin = self.term(Node::Add(start, first));
                Ok((memory, region, begin, self.term(Node::Sub(hi, lo))))
            }
            Expr::Old(inner) => {
                let env = self.earlier(env);
                self.view(&env, inner)
            }
            _ => Err("expected a byte slice".into()),
        }
    }

    pub(super) fn scaled(&mut self, x: Term, unit: Unit) -> Term {
        let n = self.constant(unit.stride);
        self.term(Node::Mul(x, n))
    }

    pub(super) fn spot(&mut self, x: Term, unit: Unit, offset: u64) -> Term {
        let first = self.scaled(x, unit);
        let offset = self.constant(offset);
        self.term(Node::Add(first, offset))
    }

    pub(super) fn unit(&self, region: Region) -> Unit {
        self.units.get(&region.0).copied().unwrap_or(Unit::BYTE)
    }

    pub(super) fn arrays(&self) -> impl Iterator<Item = (usize, u64)> + '_ {
        let own = self.fixed.iter().map(|(&slot, &count)| (slot, count));
        own.filter(|(slot, _)| *slot < crate::model::TABLES && !self.known.contains(slot))
    }

    pub(super) fn length(&mut self, region: Region) -> Term {
        match self.fixed.get(&region.0) {
            Some(&n) => self.implicit(self.tabled.get(&region).copied(), |flow| flow.constant(n)),
            None => {
                let count = self.size(region);
                let own = self.term(Node::Arg(count.slot));
                self.counted(own, count)
            }
        }
    }

    pub(super) fn counted(&mut self, own: Term, count: Count) -> Term {
        let mut own = own;
        if count.times != 1 {
            let times = self.constant(count.times);
            own = self.term(Node::Mul(own, times));
        }
        if count.plus != 0 {
            let plus = self.constant(count.plus);
            own = self.term(Node::Add(own, plus));
        }
        own
    }

    pub(super) fn size(&self, region: Region) -> Count {
        let own = self.sizes.get(&region.0).copied();
        own.unwrap_or(Count::of(region.length()))
    }

    pub(super) fn extent(&mut self, region: Region) -> Term {
        let count = self.length(region);
        self.scaled(count, self.unit(region))
    }

    pub(super) fn room(&self, region: Region) -> String {
        let stride = self.unit(region).stride;
        if let Some(count) = self.fixed.get(&region.0) {
            return (count * stride).to_string();
        }
        self.size(region).room(stride)
    }

    fn earlier(&mut self, env: &Env) -> Env {
        let memory = self.term(Node::Memory);
        let mut env = env.clone();
        for (name, view) in &mut env.slices {
            view.0 = env.past.get(name).copied().unwrap_or(memory);
        }
        for (name, &x) in &env.before {
            env.scalars.insert(name.clone(), (x, None));
        }
        env
    }

    pub(super) fn translate(&mut self, env: &Env, e: &Expr) -> Result<(Term, Tag), String> {
        let node = match e {
            Expr::Num(n) => Node::Num(*n),
            Expr::Variant(width, n) => return Ok((self.constant(*n), tag(*width))),
            Expr::Name(name) => {
                return env
                    .scalars
                    .get(name)
                    .copied()
                    .ok_or_else(|| format!("expected a scalar in scope, found '{name}'"))
            }
            Expr::Length(name) => {
                let (.., len) = self.view(env, &Expr::Name(name.clone()))?;
                return Ok((len, None));
            }
            Expr::Old(inner) => {
                let env = self.earlier(env);
                return self.translate(&env, inner);
            }
            Expr::At(name, index, Part::Element) if env.lanes(name).is_some() => {
                let (x, size) = env.lanes(name).expect("a vector");
                let index = self.natural(env, index)?;
                if let Some(k) = self.number(index).filter(|&k| k >= 16 / size.bytes()) {
                    return Err(super::act::missing(size, k));
                }
                Node::Lane(Act::At, size, [x, index, self.constant(0)])
            }
            Expr::At(name, index, part) => {
                let (memory, region, start, _) = self.view(env, &Expr::Name(name.clone()))?;
                let index = self.natural(env, index)?;
                let unit = env.units.get(name).copied().unwrap_or(Unit::BYTE);
                let (offset, size) = unit.part(*part)?;
                let index = self.spot(index, unit, offset);
                let index = self.term(Node::Add(start, index));
                Node::Load(memory, region, index, size)
            }
            Expr::Plus(a, b) => Node::Add(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Times(a, b) => Node::Mul(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Minus(a, b) => Node::Sub(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Binary(op, a, b) => {
                let (a, b) = (self.natural(env, a)?, self.natural(env, b)?);
                self.stated(*op, a, b)?
            }
            Expr::Spec(k, args) => {
                let kinds = self.specs[*k].kinds.clone();
                let list = self.actuals(env, &kinds, args)?;
                let def = &self.specs[*k];
                let field = match args.last() {
                    Some(Expr::Num(at)) => def.fields.get(*at as usize),
                    _ => None,
                };
                let result = tag(field.map_or(def.result, |f| f.1));
                return Ok((self.term(Node::Spec(*k, list)), result));
            }
            Expr::Predicate(c) => {
                let Fact(a, op, b) = self.compare(env, c)?;
                let x = self.term(Node::Decide(a, op, b));
                return Ok((x, Some(Width::Bool)));
            }
            Expr::Record(..) => return Err("expected a scalar, found a struct".into()),
            Expr::Lane(..) => {
                return Err("a specification speaks about elements, not about vectors".into())
            }
            Expr::Slice(..) | Expr::Find(..) | Expr::Matches(..) => {
                return Err("a specification function cannot use `s.find(..)` or `matches_at` here yet; describe the place with a recursive specification function or `forall`".into())
            }
        };
        Ok((self.term(node), None))
    }

    pub(super) fn compare(&mut self, env: &Env, c: &Condition) -> Result<Fact, String> {
        let (a, left) = self.translate(env, &c.0)?;
        let (b, right) = self.translate(env, &c.2)?;
        if left != right {
            return Err("incompatible types in comparison".into());
        }
        if left.is_some() && !matches!(c.1, Cmp::Eq | Cmp::Ne) {
            return Err("booleans and enum variants support only equality and inequality".into());
        }
        Ok(self.prepared(Fact(a, c.1, b)))
    }

    pub(super) fn bind(
        &mut self,
        env: &mut Env,
        (name, lo, hi): &(String, Expr, Expr),
    ) -> Result<(usize, Term, Term), String> {
        let (lo, hi) = (self.natural(env, lo)?, self.natural(env, hi)?);
        let p = self.params;
        self.params += 1;
        if !self.known_word(hi) {
            self.loose.insert(p);
        }
        let x = self.term(Node::Param(p));
        if env.scalars.insert(name.clone(), (x, None)).is_some() || env.slices.contains_key(name) {
            return Err(format!("repeated binding '{name}'"));
        }
        Ok((p, lo, hi))
    }

    pub(super) fn spread_claim(
        &self,
        mut claim: Claim,
        bound: Option<(usize, Term, Term)>,
    ) -> Result<Claim, String> {
        if bound.is_some_and(|b| self.claim_scope(&claim).contains(&b.0)) {
            if claim.bound.is_some() {
                return Err("a lemma clause with forall cannot use a forall variable".into());
            }
            claim.bound = bound;
        }
        Ok(claim)
    }

    pub(super) fn spread_result(
        &self,
        claim: Claim,
        bound: Option<(usize, Term, Term)>,
    ) -> Result<Claim, String> {
        let mut claim = self.spread_claim(claim, bound)?;
        claim.bound = claim.bound.or(bound);
        Ok(claim)
    }

    pub(super) fn claim(&mut self, env: &Env, c: &parse::Claim) -> Result<Claim, String> {
        let mut env = env.clone();
        let bound = match &c.range {
            None => None,
            Some(range) => {
                let table = if let Expr::Spec(k, _) = c.goal.2 {
                    Some(k)
                } else {
                    None
                };
                Some(self.implicit(table, |flow| flow.bind(&mut env, range))?)
            }
        };
        let guards = c
            .guards
            .iter()
            .map(|g| self.compare(&env, g))
            .collect::<Result<_, _>>()?;
        Ok(Claim {
            bound,
            guards,
            goal: self.compare(&env, &c.goal)?,
        })
    }

    pub(super) fn list(&mut self, list: Vec<Actual>) -> usize {
        self.lists
            .iter()
            .position(|l| *l == list)
            .unwrap_or_else(|| {
                self.lists.push(list);
                self.lists.len() - 1
            })
    }

    pub(super) fn words(&self, list: usize, names: Names) -> Vec<String> {
        Render::words(self, list, names)
    }

    pub(super) fn applied(&self, k: usize, words: &[String]) -> String {
        let def = &self.specs[k];
        let mut out = format!("({}", def.name);
        if let Some(w) = def.descent {
            write!(out, " {}", words[w]).unwrap();
        }
        for (w, text) in words.iter().enumerate() {
            if Some(w) != def.descent {
                write!(out, " {text}").unwrap();
            }
        }
        if words.is_empty() {
            return def.name.clone();
        }
        out + ")"
    }

    pub(super) fn actual_word(&self, list: usize, word: usize) -> Option<Term> {
        let mut at = 0;
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(memory, ..) if at == word => return Some(memory),
                Actual::Slice(.., len) if at + 2 == word => return Some(len),
                Actual::Slice(..) => at += 3,
                Actual::Scalar(x) if at == word => return Some(x),
                Actual::Scalar(_) => at += 1,
            }
        }
        None
    }

    fn formal_slice(&self, list: usize, word: usize) -> Option<(Region, Term)> {
        let mut at = 0;
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(_, region, start, _) if at + 1 == word => {
                    return Some((region, start))
                }
                Actual::Slice(..) => at += 3,
                Actual::Scalar(_) => at += 1,
            }
        }
        None
    }

    pub(super) fn rebase(&mut self, x: Term, list: usize, descent: Option<(usize, Term)>) -> Term {
        match self.node(x) {
            node @ Node::Num(_) if self.numbers.as_ref().is_some_and(|n| x.0 < n.declarations) => {
                self.observe(node);
                x
            }
            Node::Arg(k) if k >= FORMAL => {
                let word = k - FORMAL;
                match descent {
                    Some((w, value)) if w == word => value,
                    _ => self.actual_word(list, word).unwrap_or(x),
                }
            }
            Node::Load(memory, region, index, size) => {
                let memory = self.rebase(memory, list, descent);
                let index = self.rebase(index, list, descent);
                let (region, start) = self.shift(region, list);
                let index = self.sum(start, index);
                self.term(Node::Load(memory, region, index, size))
            }
            Node::Spec(k, inner) => {
                let inner = self.rebase_list(inner, list, descent);
                self.term(Node::Spec(k, inner))
            }
            _ => self.children(x, &mut |flow, y| flow.rebase(y, list, descent)),
        }
    }

    fn sum(&mut self, start: Option<Term>, index: Term) -> Term {
        match start {
            Some(start) => self.term(Node::Add(start, index)),
            None => index,
        }
    }

    fn shift(&self, region: Region, list: usize) -> (Region, Option<Term>) {
        if region.0 < FORMAL {
            return (region, None);
        }
        self.formal_slice(list, region.0 - FORMAL)
            .map_or((region, None), |(region, start)| (region, Some(start)))
    }

    pub(super) fn formula(&self, tree: &Tree, names: Names) -> String {
        match tree {
            Tree::Leaf(x) => self.show(*x, names),
            Tree::Test(fact, yes, no) => format!(
                "(if {} then {} else {})",
                self.state(*fact, names),
                self.formula(yes, names),
                self.formula(no, names)
            ),
        }
    }

    pub(super) fn described(&self) -> Vec<(String, String)> {
        let text = |def: &Definition| {
            let base = def.base.as_ref().map(|b| self.formula(b, &super::plain));
            let step = match def.least() {
                true => self.meant(def),
                false => self.formula(&def.step, &super::plain),
            };
            let shape = (&def.kinds, def.result, def.descent, &def.lens);
            let mut out = format!("{} {shape:?} {base:?} {step}", def.name);
            for (word, x) in def.reach.iter().flatten() {
                write!(out, "\nreach {word} {}", self.show(*x, &super::plain)).unwrap();
            }
            let carry = &def.carry;
            for claim in &carry.needs {
                write!(out, "\nneeds {}", self.announce(claim, &super::plain)).unwrap();
            }
            for fact in &carry.when {
                write!(out, "\nwhen {}", self.state(*fact, &super::plain)).unwrap();
            }
            let most = carry.most.map(|x| self.show(x, &super::plain));
            let texts = (&carry.same, &carry.limit, &carry.open);
            write!(out, "\n{most:?} {texts:?}").unwrap();
            if let Some((text, _)) = &carry.whole {
                write!(out, "\nwhole {text}").unwrap();
            }
            if let Some(tests) = &carry.tests {
                write!(out, "\ntests {}", tests.text).unwrap();
            }
            for (word, text) in &carry.moves {
                write!(out, "\nmoves {word} {text}").unwrap();
            }
            out
        };
        let kept = |k: usize| {
            let own = self.lemmas.iter().filter(|_| self.keeping);
            let own = own.filter(move |l| l.keeps.is_some_and(|w| w.0 == k));
            own.map(|l| {
                let end = self.announce(&l.ensures[0], &super::plain);
                format!("\nkeeps {:?} {} {end}", l.keeps, l.name)
            })
        };
        let all = self.specs.iter().enumerate();
        all.map(|(k, def)| (def.name.clone(), text(def) + &kept(k).collect::<String>()))
            .collect()
    }

    pub(super) fn library(&self) -> String {
        let mut out = String::new();
        let own = |def: &&Arc<Definition>| !def.equates() && !def.locates();
        for def in self.specs.iter().filter(own) {
            let name = &def.name;
            if def.least() {
                out.push_str(&self.meant(def));
                continue;
            }
            let step = self.formula(&def.step, &super::plain);
            let Some(w) = def.descent else {
                writeln!(out, "define {name} {}= {step};", def.binders()).unwrap();
                continue;
            };
            let base = self.formula(def.base.as_ref().expect("base case"), &super::plain);
            let others = def.formals()[1..].join(" ");
            let binders = def.binders();
            let rest = binders.split_once(") ").map_or("", |x| x.1);
            let own = format!("({name} ");
            writeln!(
                out,
                "define {name}_fit (g:{}) = ({}g 0 {others} = {base}) /\\ ({}g (a{w} + 1) {others} = {});\ndefine {name} {binders}= (@g. {name}_fit g) a{w} {others};",
                def.arrows(0),
                every(rest),
                every(&binders),
                step.replace(&own, "(g "),
            )
            .unwrap();
        }
        out
    }

    pub(super) fn recursion(&self, k: usize, label: &str) -> String {
        let def = &self.specs[k];
        let name = &def.name;
        let mut out = String::new();
        let Some(w) = def.descent else {
            return out;
        };
        let step = self.formula(&def.step, &super::plain);
        let base = self.formula(def.base.as_ref().expect("base case"), &super::plain);
        let binders = def.binders();
        let rest = binders.split_once(") ").map_or("", |x| x.1);
        let others = def.formals()[1..].join(" ");
        let own = format!("({name} ");
        let first = under(rest);
        let inner = step
            .replace(&format!("({name} a{w} "), "(g ")
            .replace(&format!("({name} a{w})"), "g");
        let shape = |g: &str| {
            format!(
                "({}{g} 0 {others} = {base}) /\\ ({}{g} (a{w} + 1) {others} = {})",
                every(rest),
                every(&binders),
                step.replace(&own, &format!("({g} "))
            )
        };
        writeln!(
            out,
            r#"
theorem {label}{name}_holds: {name}_fit (@g. {name}_fit g)
proof
  use num_rec "{first}{base}" "\(g:{}) (a{w}:num) {rest}. {inner}"
  have some "{name}_fit g"
  {{ unfold [{name}_fit_def]; split
    {{ intro; simp }}
    {{ intro; have next "a{w} + 1 = SUC a{w}" {{ arith }}; rewrite [next, h2] }} }}
  use select_ax "\g. {name}_fit g" "g"
  assumption
qed
theorem {label}{name}_open: !g. {name}_fit g ==> {}
proof intro; unfold_at h1 [{name}_fit_def]; conjs >> assumption qed
theorem {label}{name}_unfold: {}
proof unfold [{name}_def]; apply {label}{name}_open "@g. {name}_fit g"; apply {label}{name}_holds qed"#,
            def.arrows(1),
            shape("g"),
            shape(name),
        )
        .unwrap();
        out
    }

    pub(super) fn unrolling(&self, k: usize, label: &str) -> String {
        let def = &self.specs[k];
        let (Some(w), Some(base)) = (def.descent, &def.base) else {
            return String::new();
        };
        let name = &def.name;
        let binders = def.binders();
        let rest = every(binders.split_once(") ").map_or("", |x| x.1));
        let others = def.formals()[1..].join(" ");
        let base = self.formula(base, &super::plain);
        let step = self.formula(&def.step, &super::plain);
        let proof = format!("proof intro; rewrite [{label}{name}_unfold] qed");
        format!(
            "\ntheorem {label}{name}_first: {rest}{name} 0 {others} = {base}\n{proof}\ntheorem {label}{name}_later: {}{name} (a{w} + 1) {others} = {step}\n{proof}\n",
            every(&binders)
        )
    }

    pub(super) fn top(&self, k: usize) -> Option<u64> {
        let def = &self.specs[k];
        let flat = def.descent.is_none() && !def.least() && !def.locates();
        let few = 2..=super::closed::LARGE;
        if !flat || def.words == 0 || !few.contains(&def.step.count()) {
            return None;
        }
        let all = def.step.paths().into_iter().map(|p| self.number(p.1));
        all.collect::<Option<Vec<_>>>()?.into_iter().max()
    }

    fn under_top(&self, tree: &Tree) -> String {
        match tree {
            Tree::Leaf(_) => "arith".into(),
            Tree::Test(_, yes, no) => format!(
                "apply most_if {{ intro; {} }} {{ intro; {} }}",
                self.under_top(yes),
                self.under_top(no)
            ),
        }
    }

    pub(super) fn rules(&self, laned: bool) -> String {
        let mut out = String::new();
        for (k, def) in self.specs.iter().enumerate() {
            if def.least() {
                out.push_str(&self.closure(def));
                continue;
            }
            let name = &def.name;
            let formals = def.formals().join(" ");
            if !def.locates() {
                out.push_str(&self.recursion(k, ""));
            }
            for (kind, tree) in [("zero", def.base.as_ref()), ("next", Some(&def.step))] {
                let Some(tree) = tree.filter(|_| !def.locates()) else {
                    continue;
                };
                let (vars, call) = match def.descent {
                    Some(w) => {
                        let others = def.formals()[1..].join(" ");
                        if kind == "zero" {
                            (others.clone(), format!("({name} 0 {others})"))
                        } else {
                            (formals.clone(), format!("({name} (a{w} + 1) {others})"))
                        }
                    }
                    None if formals.is_empty() => (String::new(), name.clone()),
                    None => (formals.clone(), format!("({name} {formals})")),
                };
                let open = if def.descent.is_some() {
                    format!("rewrite [{name}_unfold]")
                } else {
                    format!("unfold [{}]", def.opened())
                };
                if tree.count() > super::closed::LARGE {
                    let walk = Walk {
                        flow: self,
                        every: every(&vars),
                        call,
                        open,
                    };
                    let mut leaves = 0;
                    for step in walk.steps(tree) {
                        let name = match step.last {
                            true => format!("{name}_{kind}_{leaves}"),
                            false => format!("{name}_{kind}_at_{}", step.at),
                        };
                        leaves += usize::from(step.last);
                        let above = step.above.map(|k| format!("{}_{kind}_at_{k}", def.name));
                        spare(
                            &mut out,
                            &name,
                            &walk.theorem(&name, above.as_deref(), &step),
                        );
                    }
                    continue;
                }
                let counted = (laned && self.counts(def, tree)).then(|| self.weight(tree));
                if let Some((text, tests)) = counted.flatten() {
                    let cases = self.branches(tree, &tests, &mut Vec::new());
                    spare(&mut out, &format!("{name}_{kind}_sum"), &format!(
                        "theorem {name}_{kind}_sum: {}{call} = {text}\nproof intro; {open}; {cases} qed\n",
                        every(&vars)
                    ));
                }
                let paths = tree.paths();
                for (i, (guards, leaf)) in paths.iter().enumerate() {
                    let premises = guards
                        .iter()
                        .map(|(f, side)| self.side(*f, *side, &super::plain) + " ==> ")
                        .collect::<String>();
                    let choose = guards
                        .iter()
                        .map(|(_, side)| {
                            let rule = if *side { "take_yes" } else { "take_no" };
                            format!("; apply {rule} {{ assumption }}")
                        })
                        .collect::<String>();
                    let close = if guards.is_empty() {
                        ""
                    } else {
                        "; rewrite [reflexive]"
                    };
                    let text = format!(
                        "theorem {name}_{kind}_{i}: {}{premises}{call} = {}\nproof intro; {open}{choose}{close} qed\n",
                        every(&vars),
                        self.show(*leaf, &super::plain)
                    );
                    out.push_str(&text);
                }
            }
            spare(&mut out, &format!("{name}_code"), &self.code(k));
            if let Some(top) = self.top(k) {
                let name = format!("{name}_top");
                let bound = self.under_top(&def.step);
                spare(&mut out, &name, &format!(
                    "theorem {name}: !{}. {} {formals} <= {top}\nproof intro; unfold [{}]; {bound} qed\n",
                    def.binders(), def.name, def.opened()
                ));
            }
            let carry = &def.carry;
            let same = carry.same.clone().or_else(|| self.extension(k));
            let near = carry.near.clone().unwrap_or_default();
            for (kind, text) in [("most", &carry.limit), ("when", &carry.open)] {
                spare(&mut out, &format!("{name}_{kind}"), text);
            }
            spare(&mut out, &format!("{name}_same"), &same.unwrap_or_default());
            if let Some((whole, _)) = &carry.whole {
                spare(&mut out, &format!("{name}_whole"), whole);
            }
            if let Some(tests) = carry.tests.as_ref().filter(|t| !t.text.is_empty()) {
                spare(&mut out, &format!("{name}_tests"), &tests.text);
            }
            spare(&mut out, &format!("{name}_near"), &near);
            for (word, text) in &carry.moves {
                spare(&mut out, &format!("{name}_move{word}"), text);
            }
            out.push_str(&self.bit(k).unwrap_or_default());
        }
        out
    }

    fn added(&self, x: Term, out: &mut Vec<Term>) {
        match self.node(x) {
            Node::Add(a, b) => {
                self.added(a, out);
                self.added(b, out);
            }
            _ => out.push(x),
        }
    }

    fn more(&self, x: Term, low: Term) -> Option<Weight> {
        let mut rest = Vec::new();
        self.added(x, &mut rest);
        if let Some(at) = rest.iter().position(|&part| part == low) {
            rest.remove(at);
            if rest.iter().any(|&part| self.number(part).is_none()) {
                return Some(Weight::Value(rest));
            }
        }
        let parts = |x: Term| match self.node(x) {
            Node::Num(n) => (None, n),
            Node::Add(a, b) => match self.number(b) {
                Some(n) => (Some(a), n),
                None => (Some(x), 0),
            },
            _ => (Some(x), 0),
        };
        let ((a, m), (b, n)) = (parts(x), parts(low));
        (a == b && m > n).then(|| Weight::Fixed(m - n))
    }

    fn weights(&self, tree: &Tree) -> Option<(Term, Weight, Vec<Fact>)> {
        let paths = tree.paths();
        if !(2..=4).contains(&paths.len()) {
            return None;
        }
        (0..paths.len()).find_map(|at| {
            let mut others = paths.iter().enumerate().filter(|(i, _)| *i != at);
            let low = others.next()?.1 .1;
            if !others.all(|(_, path)| path.1 == low) {
                return None;
            }
            let (guards, leaf) = &paths[at];
            let step = self.more(*leaf, low)?;
            let tests = guards.iter().map(|&(f, side)| match side {
                true => f,
                false => f.invert(),
            });
            Some((low, step, tests.collect()))
        })
    }

    pub(super) fn adds(&self, def: &Definition, tree: &Tree) -> bool {
        self.laned() && self.counts(def, tree)
    }

    fn counts(&self, def: &Definition, tree: &Tree) -> bool {
        tree.count() == 2 || def.descent.is_some() && def.result != Width::Bool
    }

    fn weight(&self, tree: &Tree) -> Option<(String, Vec<Fact>)> {
        let (low, step, tests) = self.weights(tree)?;
        let bits = tests
            .iter()
            .map(|&f| format!("(if {} then 1 else 0)", self.state(f, &super::plain)));
        let bits = bits.reduce(|a, b| format!("({a} * {b})"))?;
        let part = match step {
            Weight::Fixed(1) => bits,
            Weight::Fixed(n) => format!("({bits} * {n})"),
            Weight::Value(parts) => {
                let parts = parts.iter().map(|&x| self.show(x, &super::plain));
                format!(
                    "({bits} * {})",
                    parts.reduce(|a, b| format!("({a} + {b})"))?
                )
            }
        };
        let text = match self.number(low) {
            Some(0) => part,
            _ => format!("({} + {part})", self.show(low, &super::plain)),
        };
        Some((text, tests))
    }

    fn branches(&self, tree: &Tree, tests: &[Fact], known: &mut Vec<(Fact, bool)>) -> String {
        if let Tree::Test(fact, yes, no) = tree {
            let mut out = format!("cases \"{}\"", self.state(*fact, &super::plain));
            for (side, tree) in [(true, yes), (false, no)] {
                known.push((*fact, side));
                out.push_str(&format!(" {{ {} }}", self.branches(tree, tests, known)));
                known.pop();
            }
            return out;
        }
        let mut lines = String::new();
        let mut names = (1..=known.len())
            .map(|i| format!("h{i}"))
            .collect::<Vec<_>>();
        let given = names.join(", ");
        for (i, &test) in tests.iter().enumerate() {
            let found = known.iter().find_map(|&(f, side)| match test {
                _ if test == f => Some(side),
                _ if test == f.invert() => Some(!side),
                _ => None,
            });
            let Some(found) = found else {
                continue;
            };
            let text = self.state(test, &super::plain);
            let (value, not) = if found { ("T", "") } else { ("F", "~") };
            lines.push_str(&format!("have own{i} \"({text}) = {value}\" {{ simp | {{ have t \"{not}({text})\" {{ arith }}; simp [t] }} }}; "));
            names.push(format!("own{i}"));
        }
        let all = names.join(", ");
        let own = match names.split_off(known.len()) {
            own if own.is_empty() => given.clone(),
            own => own.join(", "),
        };
        format!("{{ {lines}simp [{all}] >> arith | {lines}simp [{all}] | simp [{given}] >> arith | simp [{given}] | {lines}simp [{own}] >> arith | {lines}simp [{own}] }}")
    }

    pub(super) fn decided(&mut self, Fact(a, op, b): Fact) -> Term {
        self.term(match op {
            Cmp::Ge => Node::Decide(b, Cmp::Le, a),
            Cmp::Gt => Node::Decide(b, Cmp::Lt, a),
            _ => Node::Decide(a, op, b),
        })
    }

    pub(super) fn folded(&mut self, tree: &Tree) -> Option<Term> {
        let (low, step, tests) = self.weights(tree)?;
        let mut bits = None;
        for test in tests {
            let test = self.decided(test);
            bits = Some(match bits {
                Some(bits) => self.term(Node::Mul(bits, test)),
                None => test,
            });
        }
        let step = match step {
            Weight::Fixed(n) => self.constant(n),
            Weight::Value(parts) => parts
                .into_iter()
                .reduce(|a, b| self.term(Node::Add(a, b)))?,
        };
        let part = self.term(Node::Mul(bits?, step));
        Some(match self.number(low) {
            Some(0) => part,
            _ => self.term(Node::Add(low, part)),
        })
    }

    pub(super) fn side(&self, f: Fact, side: bool, names: Names) -> String {
        let text = self.state(f, names);
        if side {
            text
        } else {
            format!("~({text})")
        }
    }

    pub(super) fn place(&self, region: Region, start: Term, names: Names) -> String {
        Render::place(self, region, start, names)
    }

    pub(super) fn heap(&self, memory: Term, region: Region, names: Names) -> String {
        Render::heap(self, memory, region, names)
    }

    pub(super) fn state(&self, f: Fact, names: Names) -> String {
        Render::state(self, f, names)
    }

    pub(super) fn show(&self, x: Term, names: Names) -> String {
        Render::show(self, x, names)
    }

    pub(super) fn announce(&self, claim: &Claim, names: Names) -> String {
        Render::announce(self, claim, names)
    }
}

impl Render for Flow {
    fn flow(&self) -> &Flow {
        self
    }
}

pub(super) trait Render {
    fn flow(&self) -> &Flow;

    fn words(&self, list: usize, names: Names) -> Vec<String> {
        let mut out = Vec::new();
        for actual in &self.flow().lists[list] {
            match *actual {
                Actual::Slice(memory, region, start, len) => {
                    out.push(self.heap(memory, region, names));
                    out.push(self.place(region, start, names));
                    out.push(self.show(len, names));
                }
                Actual::Scalar(x) => out.push(self.show(x, names)),
            }
        }
        out
    }

    fn place(&self, region: Region, start: Term, names: Names) -> String {
        let base = names(Slot::Arg(region.0));
        match self.show(start, names).as_str() {
            "0" => base,
            start => format!("({base} + {start})"),
        }
    }

    fn heap(&self, memory: Term, region: Region, names: Names) -> String {
        shade::memory(region, self.show(memory, names))
    }

    fn state(&self, f: Fact, names: Names) -> String {
        comparison(f.1, &self.show(f.0, names), &self.show(f.2, names))
    }

    fn show(&self, x: Term, names: Names) -> String {
        self.describe(x, names)
    }

    fn describe(&self, x: Term, names: Names) -> String {
        if let Some(n) = self.flow().large(x) {
            return n.to_string();
        }
        match self.flow().node(x) {
            Node::Num(n) => n.to_string(),
            Node::Answer(k) => names(Slot::Answer(k)),
            Node::Link => "(r 30)".into(),
            Node::Arg(k) => names(Slot::Arg(k)),
            Node::Param(p) => match self.flow().labels.get(&p) {
                Some(label) => label.clone(),
                None => names(Slot::Param(p)),
            },
            Node::Memory => names(Slot::Memory),
            Node::After => names(Slot::After),
            Node::Load(memory, region, index, size) => {
                let at = self.place(region, index, names);
                let memory = self.heap(memory, region, names);
                if size == Size::Byte {
                    format!("({memory} {at})")
                } else {
                    format!("(load {} {memory} {at})", size.bytes())
                }
            }
            Node::Store(memory, region, index, value, size) => {
                let at = self.place(region, index, names);
                let memory = self.heap(memory, region, names);
                let value = self.show(value, names);
                if size == Size::Byte {
                    format!("(put {memory} {at} {value})")
                } else {
                    format!("(store {} {memory} {at} {value})", size.bytes())
                }
            }
            Node::Decide(a, op, b) => {
                format!("(if {} then 1 else 0)", self.state(Fact(a, op, b), names))
            }
            Node::Add(a, b) => format!("({} + {})", self.show(a, names), self.show(b, names)),
            Node::Sub(a, b) => {
                format!("(DIFF {} {})", self.show(a, names), self.show(b, names))
            }
            Node::Mul(a, b) => format!("({} * {})", self.show(a, names), self.show(b, names)),
            Node::Spec(k, list) => self.flow().applied(k, &self.words(list, names)),
            Node::Div(a, b) => format!("(DIV {} {})", self.show(a, names), self.show(b, names)),
            Node::Mod(a, b) => format!("(MOD {} {})", self.show(a, names), self.show(b, names)),
            Node::Bits(Logic::Leading, a, _) => format!("(aone 1 4 {})", self.show(a, names)),
            Node::Bits(Logic::Mirror, a, _) => format!(
                "(MOD (aone 1 0 {}) 18446744073709551616)",
                self.show(a, names)
            ),
            Node::Bits(Logic::Trailing, a, _) => format!(
                "(aone 1 4 (MOD (aone 1 0 {}) 18446744073709551616))",
                self.show(a, names)
            ),
            Node::Bits(Logic::Minus, a, b) => {
                format!("(WSUB {} {})", self.show(a, names), self.show(b, names))
            }
            Node::Bits(Logic::Swap, a, _) => format!("(aone 1 3 {})", self.show(a, names)),
            Node::Bits(Logic::Flip, a, _) => super::signed::up(&self.show(a, names)),
            Node::Bits(Logic::Extend, a, b) => {
                let bits = self.flow().number(b).unwrap_or(0);
                let size = 1u64 << bits.min(63);
                format!("(asx {bits} (MOD {} {size}))", self.show(a, names))
            }
            Node::Bits(Logic::Slide, a, b) => {
                format!("(aasr 1 {} {})", self.show(a, names), self.show(b, names))
            }
            Node::Bits(Logic::Share, a, b) => format!(
                "(MOD (asdiv 1 {} {}) 18446744073709551616)",
                self.show(a, names),
                self.show(b, names)
            ),
            Node::Bits(Logic::Carry, a, b) => format!(
                "(DIV ({} + {}) 18446744073709551616)",
                self.show(a, names),
                self.show(b, names)
            ),
            Node::Bits(op, a, b) => {
                let rule = match op {
                    Logic::And => "BAND",
                    Logic::Or => "BOR",
                    Logic::Xor => "BXOR",
                    _ => unreachable!(),
                };
                format!("({rule} {} {})", self.show(a, names), self.show(b, names))
            }
            Node::Wrap(a) => format!("(MOD {} 18446744073709551616)", self.show(a, names)),
            Node::Pow2(a) => format!("(pow2 {})", self.show(a, names)),
            Node::Lane(act, size, all) => {
                let all = all.map(|a| self.show(a, names)).join(" ");
                format!("({} {} {all})", act.name(), size as u8)
            }
            Node::Scan(memory, region, index, class, key) => {
                let at = self.place(region, index, names);
                let memory = self.heap(memory, region, names);
                let key = key.map(|k| self.show(k.byte, names));
                let clean = self.flow().classes[class].applied(key.as_deref());
                format!("(run 16 (\\i. {clean} ({memory} ({at} + i))))")
            }
        }
    }

    fn announce(&self, claim: &Claim, names: Names) -> String {
        let mut parts = Vec::new();
        let mut open = String::new();
        if let Some((p, lo, hi)) = claim.bound {
            let v = match self.flow().labels.get(&p) {
                Some(label) => label.clone(),
                None => names(Slot::Param(p)),
            };
            open = format!("!{v}. ");
            parts.push(format!("{} <= {v}", self.show(lo, names)));
            parts.push(format!("{v} < {}", self.show(hi, names)));
        }
        parts.extend(claim.guards.iter().map(|&g| self.state(g, names)));
        parts.push(self.state(claim.goal, names));
        if claim.is_plain() {
            return parts.remove(0);
        }
        format!("({open}{})", parts.join(" ==> "))
    }
}
