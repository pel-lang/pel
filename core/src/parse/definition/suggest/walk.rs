use super::super::{
    natural::Formula, Arithmetic, Binary, Call, Graph, Input, Path, Slice, Test, Value, Word,
};
use super::expression::{Condition, Expr};
use super::LARGE;
use crate::model::Cmp;
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Default)]
struct Scope {
    words: BTreeMap<Word, Expr>,
    slices: BTreeMap<String, String>,
}

impl Scope {
    fn start(params: &[Input]) -> Self {
        let mut scope = Self::default();
        for param in params {
            match param {
                Input::Scalar(w @ Word::Name(name, kind)) => {
                    scope
                        .words
                        .insert(w.clone(), Expr::entry(name.clone(), *kind));
                }
                Input::Slice(s) => {
                    scope.slices.insert(s.name.clone(), s.name.clone());
                }
                _ => (),
            }
        }
        scope
    }

    fn get(&self, w: &Word) -> Expr {
        match w {
            Word::Number(n) => Expr::number((*n).into()),
            Word::Truth(v) => Expr::truth(*v),
            Word::Length(s) => self.slice(s).map_or_else(Expr::hidden, Expr::length),
            _ => self.words.get(w).cloned().unwrap_or_else(Expr::hidden),
        }
    }

    fn slice(&self, s: &Slice) -> Option<&str> {
        self.slices.get(&s.name).map(String::as_str)
    }

    fn formula(&self, formula: &Formula) -> (Expr, Option<(Cmp, Expr)>) {
        let mut bound = BTreeMap::<&Word, Expr>::new();
        let get = |w: &Word, values: &BTreeMap<&Word, Expr>| {
            values.get(w).cloned().unwrap_or_else(|| self.get(w))
        };
        for (w, Binary(a, op, b)) in formula.operations() {
            bound.insert(w, Expr::math(get(a, &bound), *op, get(b, &bound)));
        }
        let (a, test) = formula.result();
        (get(a, &bound), test.map(|(cmp, b)| (cmp, get(b, &bound))))
    }

    fn value(&self, value: &Value) -> Expr {
        match value {
            Value::Contract(f) => self.formula(f).0,
            Value::Predicate(a, c, b) => {
                Expr::predicate(Condition::new(self.get(a), *c, self.get(b)))
            }
            Value::Math(Binary(a, op, b)) => Expr::math(self.get(a), *op, self.get(b)),
            Value::Read(s, at, part) => self.slice(s).map_or_else(Expr::hidden, |name| {
                Expr::read(name, s.size, self.get(at), *part)
            }),
            Value::Initial(_) | Value::Select(..) => Expr::hidden(),
        }
    }

    fn test(&self, test: &Test) -> Result<Condition, String> {
        Ok(match test {
            Test::Contract(f) => {
                let (a, test) = self.formula(f);
                let (cmp, b) = test.ok_or("missing helper comparison")?;
                Condition::new(a, cmp, b)
            }
            Test::Compare(a, c, b) => Condition::new(self.get(a), *c, self.get(b)),
            Test::Sum(a, b) | Test::Product(a, b) => {
                let op = if matches!(test, Test::Sum(..)) {
                    Arithmetic::Add
                } else {
                    Arithmetic::Mul
                };
                Condition(
                    Expr::math(self.get(a), op, self.get(b)),
                    Cmp::Le,
                    Expr::number(u64::MAX.into()),
                )
            }
        })
    }

    fn call<'a>(
        &self,
        graph: &'a Graph,
        Call(id, actual): &Call,
    ) -> Result<(Self, &'a Path), String> {
        let (formal, body, _) = graph.parts.get(*id).ok_or(LARGE)?;
        if formal.len() != actual.len() {
            return Err(LARGE.into());
        }
        let mut scope = Self::default();
        for (p, q) in formal.iter().zip(actual) {
            match (p, q) {
                (Input::Scalar(x), Input::Scalar(y)) => {
                    scope.words.insert(x.clone(), self.get(y));
                }
                (Input::Slice(x), Input::Slice(y)) => {
                    scope
                        .slices
                        .insert(x.name.clone(), self.slice(y).ok_or(LARGE)?.into());
                }
                _ => return Err(LARGE.into()),
            }
        }
        Ok((scope, body))
    }
}

struct Resume<'a> {
    locals: Vec<Word>,
    path: &'a Path,
    scope: Scope,
    parent: Option<Rc<Self>>,
}

#[derive(Clone)]
struct Cursor<'a> {
    scope: Scope,
    path: &'a Path,
    parent: Option<Rc<Resume<'a>>>,
    when: Vec<Condition>,
}

struct Rule {
    guards: Vec<String>,
    need: Condition,
}

struct Rules {
    given: Vec<Condition>,
    added: Vec<Rule>,
}

impl Rules {
    fn push(&mut self, mut guards: &[Condition], mut need: Condition) -> Result<(), String> {
        loop {
            match need.known() {
                Some(true) => return Ok(()),
                Some(false) => {
                    let (last, prefix) = guards
                        .split_last()
                        .ok_or("no input can take this path safely")?;
                    need = last.inverse();
                    guards = prefix;
                }
                None => break,
            }
        }
        let need = need.simplified();
        if guards.iter().chain(&self.given).any(|g| g.implies(&need)) {
            return Ok(());
        }
        if need.0.independent() && need.2.independent() {
            while let Some((last, prefix)) = guards.split_last() {
                if !last.inverse().implies(&need) {
                    break;
                }
                guards = prefix;
            }
        }
        if guards.len() > 12 {
            return Err(LARGE.into());
        }
        let test = need.text()?;
        let raw = guards;
        let guards = guards
            .iter()
            .map(Condition::text)
            .collect::<Result<Vec<_>, _>>()?;
        for rule in &mut self.added {
            if guards.starts_with(&rule.guards) && rule.need.implies(&need) {
                return Ok(());
            }
            if guards == rule.guards && need.covers(&rule.need) {
                rule.need = need;
                return Ok(());
            }
        }
        if need.0.independent() && need.2.independent() {
            if let Some((last, prefix)) = raw.split_last() {
                let mut opposite = guards.clone();
                opposite[prefix.len()] = last.inverse().text()?;
                if let Some(i) = self
                    .added
                    .iter()
                    .position(|r| r.guards == opposite && r.need.text().as_ref() == Ok(&test))
                {
                    self.added.remove(i);
                    return self.push(prefix, need);
                }
            }
        }
        if self.added.len() >= 64 {
            return Err(LARGE.into());
        }
        self.added.push(Rule { guards, need });
        Ok(())
    }

    fn clauses(self) -> Result<Vec<String>, String> {
        self.added
            .into_iter()
            .map(|rule| {
                let test = rule.need.text()?;
                if rule.guards.is_empty() {
                    Ok(test)
                } else {
                    Ok(format!("{} ==> {test}", rule.guards.join(" && ")))
                }
            })
            .collect()
    }
}

pub(super) trait Observer {
    fn require(&mut self, when: &[Condition], need: Condition) -> Result<(), String>;
    fn returns(&mut self, when: &[Condition], values: Vec<Expr>) -> Result<(), String>;
    fn implies(&self, previous: &Condition, next: &Condition) -> bool;
}

impl Observer for Rules {
    fn require(&mut self, when: &[Condition], need: Condition) -> Result<(), String> {
        self.push(when, need)
    }

    fn returns(&mut self, _: &[Condition], _: Vec<Expr>) -> Result<(), String> {
        Ok(())
    }

    fn implies(&self, previous: &Condition, next: &Condition) -> bool {
        previous.implies(next)
    }
}

fn blocked(path: &Path) -> bool {
    matches!(path, Path::Fail(_) | Path::Done(None))
}

pub(super) fn infer(
    graph: &Graph,
    params: &[Input],
    path: &Path,
    header: &super::head::Head,
) -> Result<Vec<String>, String> {
    let mut rules = Rules {
        given: header
            .guards
            .iter()
            .filter_map(|g| Condition::prior(g))
            .collect(),
        added: vec![],
    };
    visit(graph, params, path, &mut rules)?;
    rules.clauses()
}

pub(super) fn visit(
    graph: &Graph,
    params: &[Input],
    path: &Path,
    observer: &mut impl Observer,
) -> Result<(), String> {
    let mut work = vec![Cursor {
        scope: Scope::start(params),
        path,
        parent: None,
        when: vec![],
    }];
    let mut budget = 8192usize;
    while let Some(mut cursor) = work.pop() {
        loop {
            budget = budget.checked_sub(1).ok_or(LARGE)?;
            match cursor.path {
                Path::Done(Some(answer)) => {
                    let values = answer.values.iter().map(|w| cursor.scope.get(w));
                    let Some(parent) = cursor.parent else {
                        observer.returns(&cursor.when, values.collect())?;
                        break;
                    };
                    let mut scope = parent.scope.clone();
                    scope
                        .words
                        .extend(parent.locals.iter().cloned().zip(values));
                    cursor.scope = scope;
                    cursor.path = parent.path;
                    cursor.parent = parent.parent.clone();
                }
                Path::Done(None) | Path::Fail(_) => {
                    observer.require(
                        &cursor.when,
                        Condition(Expr::number(0), Cmp::Eq, Expr::number(1)),
                    )?;
                    break;
                }
                Path::Tail(call) => (cursor.scope, cursor.path) = cursor.scope.call(graph, call)?,
                Path::Invoke(id, call, rest, kind) => {
                    let (scope, path) = cursor.scope.call(graph, call)?;
                    cursor.parent = Some(Rc::new(Resume {
                        locals: kind.locals(*id).collect(),
                        scope: cursor.scope,
                        path: rest,
                        parent: cursor.parent,
                    }));
                    cursor.scope = scope;
                    cursor.path = path;
                }
                Path::Bind(id, value, rest) => {
                    let expr = cursor.scope.value(value);
                    cursor.scope.words.insert(value.local(*id), expr);
                    cursor.path = rest;
                }
                Path::If(test, yes, no, _) => {
                    let check = cursor.scope.test(test)?;
                    if let Some(taken) = check.known() {
                        cursor.path = if taken { yes } else { no };
                    } else if blocked(no) {
                        observer.require(&cursor.when, check)?;
                        cursor.path = yes;
                    } else if blocked(yes) {
                        observer.require(&cursor.when, check.inverse())?;
                        cursor.path = no;
                    } else if cursor
                        .when
                        .iter()
                        .any(|prev| observer.implies(prev, &check))
                    {
                        cursor.path = yes;
                    } else if cursor
                        .when
                        .iter()
                        .any(|prev| observer.implies(prev, &check.inverse()))
                    {
                        cursor.path = no;
                    } else {
                        if cursor.when.len() >= 16 {
                            return Err(LARGE.into());
                        }
                        budget = budget
                            .checked_sub(cursor.scope.words.len() / 4)
                            .ok_or(LARGE)?;
                        let mut other = cursor.clone();
                        other.path = no;
                        other.when.push(check.inverse());
                        work.push(other);
                        cursor.path = yes;
                        cursor.when.push(check);
                    }
                }
            }
        }
    }
    Ok(())
}
