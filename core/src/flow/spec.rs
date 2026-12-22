use super::{Claim, Fact, Flow, Logic, Names, Node, Slot, Term};
use crate::contract::comparison;
use crate::model::{Cmp, Region, Size, Width};
use crate::parse::{self, Body, Condition, Expr, Guard, Kind, Spec};
use std::collections::BTreeMap;
use std::fmt::Write;

pub(super) type Tag = Option<Width>;
pub(super) const FORMAL: usize = 100;

pub(super) fn tag(width: Width) -> Tag {
    match width {
        Width::Bool | Width::Enum(_) => Some(width),
        Width::Byte | Width::Word => None,
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Actual {
    Slice(Region, Term, Term),
    Scalar(Term),
}

#[derive(Clone, Default)]
pub(super) struct Env {
    pub scalars: BTreeMap<String, (Term, Tag)>,
    pub slices: BTreeMap<String, (Region, Term, Term)>,
}

#[derive(Clone, Debug)]
pub(super) enum Tree {
    Leaf(Term),
    Test(Fact, Box<Tree>, Box<Tree>),
}

impl Tree {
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

#[derive(Clone, Debug)]
pub struct Definition {
    pub name: String,
    pub kinds: Vec<Kind>,
    pub result: Width,
    pub words: usize,
    pub descent: Option<usize>,
    pub(super) base: Option<Tree>,
    pub(super) step: Tree,
}

impl Definition {
    pub(super) fn formals(&self) -> Vec<String> {
        let mut out = Vec::new();
        out.extend(self.descent.map(|w| format!("a{w}")));
        out.push("h".into());
        out.extend(
            (0..self.words)
                .filter(|w| Some(*w) != self.descent)
                .map(|w| format!("a{w}")),
        );
        out
    }

    fn binders(&self) -> String {
        self.formals()
            .iter()
            .map(|v| {
                let ty = if v == "h" { "num -> num" } else { "num" };
                format!("({v}:{ty}) ")
            })
            .collect()
    }

    fn arrows(&self, skip: usize) -> String {
        self.formals()
            .iter()
            .skip(skip)
            .map(|v| {
                if v == "h" {
                    "(num -> num) -> "
                } else {
                    "num -> "
                }
            })
            .collect::<String>()
            + "num"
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
    pub(super) calls: Vec<(usize, usize)>,
    pub(super) line: usize,
}

struct Scope {
    this: usize,
    descent: Option<usize>,
}

fn itself(guard: &Guard, name: usize) -> bool {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => calls(a, name) || calls(b, name),
        Guard::And(a, b) | Guard::Or(a, b) => itself(a, name) || itself(b, name),
        Guard::Not(a) => itself(a, name),
    }
}

fn calls(e: &Expr, name: usize) -> bool {
    match e {
        Expr::Spec(k, args) => *k == name || args.iter().any(|a| calls(a, name)),
        Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_) => false,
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

fn recursive(body: &Body, name: usize) -> bool {
    match body {
        Body::Leaf(e) => calls(e, name),
        Body::Let(_, e, rest) => calls(e, name) || recursive(rest, name),
        Body::If(g, a, b) => itself(g, name) || recursive(a, name) || recursive(b, name),
    }
}

impl Flow {
    pub(super) fn define(&mut self, index: usize, spec: &Spec) -> Result<(), String> {
        let found = self.definition(index, spec)?;
        self.specs.push(found);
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
                Kind::Slice => {
                    let len = self.term(Node::Arg(base + 1));
                    env.slices.insert(name.clone(), (Region(base), zero, len));
                    words += 2;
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
                Kind::Slice => {
                    let len = self.term(Node::Arg(words + 1));
                    list.push(Actual::Slice(Region(words), zero, len));
                    words += 2;
                }
                Kind::Scalar(_) => {
                    list.push(Actual::Scalar(self.term(Node::Arg(words))));
                    words += 1;
                }
            }
        }
        self.list(list)
    }

    pub(super) fn prove(&mut self, lemma: &parse::Lemma) -> Result<(), String> {
        let (env, words, places) = self.formals(&lemma.params);
        let mut requires = Vec::new();
        for (word, (_, kind)) in places.iter().zip(&lemma.params) {
            let limit = match kind {
                Kind::Scalar(Width::Byte) => 255,
                Kind::Scalar(Width::Bool) => 1,
                _ => continue,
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
        let mut calls = Vec::new();
        for (_, index, args) in &lemma.calls {
            let kinds = self.lemmas[*index].kinds.clone();
            let list = self.actuals(&env, &kinds, args)?;
            calls.push((*index, list));
        }
        let induction = lemma.induction.as_ref().and_then(|name| {
            let at = lemma.params.iter().position(|(n, _)| n == name)?;
            Some(places[at])
        });
        if induction.is_some() && !requires.iter().all(Claim::is_plain) {
            return Err("induction needs requires clauses without forall or ==>".into());
        }
        self.lemmas.push(Proved {
            name: format!("lemma_{}", lemma.name),
            kinds: lemma.params.iter().map(|p| p.1).collect(),
            words,
            requires,
            ensures,
            induction,
            calls,
            line: lemma.line,
        });
        Ok(())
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
                Kind::Slice => {
                    let (region, start, len) = self.view(env, arg)?;
                    Actual::Slice(region, start, len)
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
                Actual::Slice(region, start, len) => {
                    let start = self.rebase(start, list, descent);
                    let len = self.rebase(len, list, descent);
                    let (region, first) = self.shift(region, list);
                    Actual::Slice(region, self.sum(first, start), len)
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
            name: format!("spec_{}", spec.name),
            kinds,
            result: spec.result,
            words,
            descent: None,
            base: None,
            step: Tree::Leaf(zero),
        };
        if !recursive(&spec.body, index) {
            found.step = self.body(&env, &spec.body, spec.result, None)?;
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
        found.base = Some(self.body(&first, base, spec.result, None)?);
        let one = self.constant(1);
        let before = self.term(Node::Arg(FORMAL + word));
        let whole = self.term(Node::Add(before, one));
        env.scalars.insert(n.clone(), (whole, None));
        self.specs.push(found.clone());
        let scope = Scope {
            this: index,
            descent: Some(at),
        };
        let step = self.body(&env, step, spec.result, Some(&scope));
        self.specs.pop();
        found.step = step?;
        Ok(found)
    }

    fn body(
        &mut self,
        env: &Env,
        body: &Body,
        result: Width,
        scope: Option<&Scope>,
    ) -> Result<Tree, String> {
        match body {
            Body::Leaf(e) => {
                self.descends(env, e, scope)?;
                let (x, found) = self.translate(env, e)?;
                if found != tag(result) {
                    return Err("incorrect return type".into());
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
                Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_) => {}
            }
        }
        Ok(())
    }

    fn natural(&mut self, env: &Env, e: &Expr) -> Result<Term, String> {
        match self.translate(env, e)? {
            (x, None) => Ok(x),
            _ => Err("expected a number".into()),
        }
    }

    fn view(&mut self, env: &Env, e: &Expr) -> Result<(Region, Term, Term), String> {
        let named = |name: &String| {
            env.slices
                .get(name)
                .copied()
                .ok_or_else(|| format!("unknown input slice '{name}'"))
        };
        match e {
            Expr::Name(name) => named(name),
            Expr::Slice(name, lo, hi) => {
                let (region, start, _) = named(name)?;
                let (lo, hi) = (self.natural(env, lo)?, self.natural(env, hi)?);
                let begin = self.term(Node::Add(start, lo));
                Ok((region, begin, self.term(Node::Sub(hi, lo))))
            }
            _ => Err("expected a byte slice".into()),
        }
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
                let (_, _, len) = self.view(env, &Expr::Name(name.clone()))?;
                return Ok((len, None));
            }
            Expr::Old(inner) => return self.translate(env, inner),
            Expr::At(name, index, size) => {
                let (region, start, _) = self.view(env, &Expr::Name(name.clone()))?;
                let index = self.natural(env, index)?;
                let index = self.term(Node::Add(start, index));
                Node::Load(region, index, *size)
            }
            Expr::Plus(a, b) => Node::Add(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Times(a, b) => Node::Mul(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Minus(a, b) => Node::Sub(self.natural(env, a)?, self.natural(env, b)?),
            Expr::Binary(op, a, b) => {
                let (a, b) = (self.natural(env, a)?, self.natural(env, b)?);
                self.operate(*op, a, b)?
            }
            Expr::Spec(k, args) => {
                let kinds = self.specs[*k].kinds.clone();
                let list = self.actuals(env, &kinds, args)?;
                let result = tag(self.specs[*k].result);
                return Ok((self.term(Node::Spec(*k, list)), result));
            }
            Expr::Predicate(c) => {
                let Fact(a, op, b) = self.compare(env, c)?;
                let x = self.term(Node::Decide(a, op, b));
                return Ok((x, Some(Width::Bool)));
            }
            Expr::Slice(..) | Expr::Find(..) | Expr::Matches(..) => {
                return Err("the control graph does not support slice searches yet".into())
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
        Ok(Fact(a, c.1, b))
    }

    pub(super) fn claim(&mut self, env: &Env, c: &parse::Claim) -> Result<Claim, String> {
        let mut env = env.clone();
        let bound = match &c.range {
            None => None,
            Some((name, lo, hi)) => {
                let (lo, hi) = (self.natural(&env, lo)?, self.natural(&env, hi)?);
                let p = self.params;
                self.params += 1;
                let x = self.term(Node::Param(p));
                if env.scalars.insert(name.clone(), (x, None)).is_some() {
                    return Err(format!("repeated binding '{name}'"));
                }
                Some((p, lo, hi))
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
        let mut out = Vec::new();
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(region, start, len) => {
                    out.push(self.place(region, start, names));
                    out.push(self.show(len, names));
                }
                Actual::Scalar(x) => out.push(self.show(x, names)),
            }
        }
        out
    }

    pub(super) fn applied(&self, k: usize, words: &[String]) -> String {
        let def = &self.specs[k];
        let mut out = format!("({}", def.name);
        if let Some(w) = def.descent {
            write!(out, " {}", words[w]).unwrap();
        }
        out.push_str(" h");
        for (w, text) in words.iter().enumerate() {
            if Some(w) != def.descent {
                write!(out, " {text}").unwrap();
            }
        }
        out + ")"
    }

    pub(super) fn actual_word(&self, list: usize, word: usize) -> Option<Term> {
        let mut at = 0;
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(..) => at += 2,
                Actual::Scalar(x) if at == word => return Some(x),
                Actual::Scalar(_) => at += 1,
            }
        }
        None
    }

    fn formal_slice(&self, list: usize, word: usize) -> Option<(Region, Term, Term)> {
        let mut at = 0;
        for actual in &self.lists[list] {
            match *actual {
                Actual::Slice(region, start, len) if at == word => {
                    return Some((region, start, len))
                }
                Actual::Slice(..) => at += 2,
                Actual::Scalar(_) => at += 1,
            }
        }
        None
    }

    pub(super) fn rebase(&mut self, x: Term, list: usize, descent: Option<(usize, Term)>) -> Term {
        match self.node(x) {
            Node::Num(_) | Node::Param(_) | Node::Answer => x,
            Node::Arg(k) if k < FORMAL => x,
            Node::Arg(k) => {
                let word = k - FORMAL;
                if let Some((w, value)) = descent {
                    if w == word {
                        return value;
                    }
                }
                self.actual_word(list, word)
                    .or_else(|| {
                        let (_, _, len) = self.formal_slice(list, word.checked_sub(1)?)?;
                        Some(len)
                    })
                    .unwrap_or(x)
            }
            Node::Div(a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Div(a, b))
            }
            Node::Mod(a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Mod(a, b))
            }
            Node::Bits(op, a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Bits(op, a, b))
            }
            Node::Wrap(a) => {
                let a = self.rebase(a, list, descent);
                self.term(Node::Wrap(a))
            }
            Node::Pow2(a) => {
                let a = self.rebase(a, list, descent);
                self.term(Node::Pow2(a))
            }
            Node::Decide(a, op, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Decide(a, op, b))
            }
            Node::Load(region, index, size) => {
                let index = self.rebase(index, list, descent);
                let (region, start) = self.shift(region, list);
                let index = self.sum(start, index);
                self.term(Node::Load(region, index, size))
            }
            Node::Add(a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Add(a, b))
            }
            Node::Sub(a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Sub(a, b))
            }
            Node::Mul(a, b) => {
                let (a, b) = (self.rebase(a, list, descent), self.rebase(b, list, descent));
                self.term(Node::Mul(a, b))
            }
            Node::Spec(k, inner) => {
                let inner = self.rebase_list(inner, list, descent);
                self.term(Node::Spec(k, inner))
            }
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
            .map_or((region, None), |(region, start, _)| (region, Some(start)))
    }

    fn formula(&self, tree: &Tree, names: Names) -> String {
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

    pub(super) fn library(&self) -> String {
        let mut out = String::new();
        for def in &self.specs {
            let Definition { name, .. } = def;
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
                "define {name}_fit (g:{}) = (!{rest}. g 0 {others} = {base}) /\\ (!{binders}. g (a{w} + 1) {others} = {});\ndefine {name} {binders}= (@g. {name}_fit g) a{w} {others};",
                def.arrows(0),
                step.replace(&own, "(g "),
            )
            .unwrap();
        }
        out
    }

    pub(super) fn rules(&self) -> String {
        let mut out = String::new();
        for def in &self.specs {
            let Definition { name, .. } = def;
            let formals = def.formals().join(" ");
            if let Some(w) = def.descent {
                let step = self.formula(&def.step, &super::plain);
                let base = self.formula(def.base.as_ref().expect("base case"), &super::plain);
                let binders = def.binders();
                let rest = binders.split_once(") ").map_or("", |x| x.1);
                let others = def.formals()[1..].join(" ");
                let own = format!("({name} ");
                let inner = step.replace(&format!("({name} a{w} "), "(g ");
                let shape = |g: &str| {
                    format!(
                        "(!{rest}. {g} 0 {others} = {base}) /\\ (!{binders}. {g} (a{w} + 1) {others} = {})",
                        step.replace(&own, &format!("({g} "))
                    )
                };
                writeln!(
                    out,
                    r#"
theorem {name}_holds: {name}_fit (@g. {name}_fit g)
proof
  use num_rec "\{rest}. {base}" "\(g:{}) (a{w}:num) {rest}. {inner}"
  have some "{name}_fit g"
  {{ unfold [{name}_fit_def]; split
    {{ intro; simp }}
    {{ intro; have next "a{w} + 1 = SUC a{w}" {{ arith }}; rewrite [next, h2] }} }}
  use select_ax "\g. {name}_fit g" "g"
  assumption
qed
theorem {name}_open: !g. {name}_fit g ==> {}
proof intro; unfold_at h1 [{name}_fit_def]; conjs >> assumption qed
theorem {name}_unfold: {}
proof unfold [{name}_def]; apply {name}_open "@g. {name}_fit g"; apply {name}_holds qed"#,
                    def.arrows(1),
                    shape("g"),
                    shape(name),
                )
                .unwrap();
            }
            for (kind, tree) in [("zero", def.base.as_ref()), ("next", Some(&def.step))] {
                let Some(tree) = tree else {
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
                    None => (formals.clone(), format!("({name} {formals})")),
                };
                let open = if def.descent.is_some() {
                    format!("rewrite [{name}_unfold]")
                } else {
                    format!("unfold [{name}_def]")
                };
                for (i, (guards, leaf)) in tree.paths().iter().enumerate() {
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
                    writeln!(
                        out,
                        "theorem {name}_{kind}_{i}: !{vars}. {premises}{call} = {}\nproof intro; {open}{choose}{close} qed",
                        self.show(*leaf, &super::plain)
                    )
                    .unwrap();
                }
            }
        }
        out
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
        let base = names(Slot::Arg(region.0));
        match self.show(start, names).as_str() {
            "0" => base,
            start => format!("({base} + {start})"),
        }
    }

    pub(super) fn state(&self, f: Fact, names: Names) -> String {
        comparison(f.1, &self.show(f.0, names), &self.show(f.2, names))
    }

    pub(super) fn show(&self, x: Term, names: Names) -> String {
        match self.node(x) {
            Node::Num(n) => n.to_string(),
            Node::Answer => "answer".into(),
            Node::Arg(k) => names(Slot::Arg(k)),
            Node::Param(p) => match self.labels.get(&p) {
                Some(label) => label.clone(),
                None => names(Slot::Param(p)),
            },
            Node::Load(region, index, size) => {
                let at = self.place(region, index, names);
                if size == Size::Byte {
                    format!("(h {at})")
                } else {
                    format!("(load {} h {at})", size.bytes())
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
            Node::Spec(k, list) => self.applied(k, &self.words(list, names)),
            Node::Div(a, b) => format!("(DIV {} {})", self.show(a, names), self.show(b, names)),
            Node::Mod(a, b) => format!("(MOD {} {})", self.show(a, names), self.show(b, names)),
            Node::Bits(op, a, b) => {
                let rule = match op {
                    Logic::And => "BAND",
                    Logic::Or => "BOR",
                    Logic::Xor => "BXOR",
                };
                format!("({rule} {} {})", self.show(a, names), self.show(b, names))
            }
            Node::Wrap(a) => format!("(MOD {} 18446744073709551616)", self.show(a, names)),
            Node::Pow2(a) => format!("(pow2 {})", self.show(a, names)),
        }
    }

    pub(super) fn announce(&self, claim: &Claim, names: Names) -> String {
        let mut parts = Vec::new();
        let mut open = String::new();
        if let Some((p, lo, hi)) = claim.bound {
            let v = match self.labels.get(&p) {
                Some(label) => label.clone(),
                None => super::plain(Slot::Param(p)),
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
