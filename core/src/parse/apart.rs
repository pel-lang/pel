use super::{Condition, Expr, Op};
use crate::model::Cmp;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

type Term = Vec<String>;
type Sum = BTreeMap<Term, i128>;

const CASES: usize = 64;
const TERMS: usize = 64;
const GIVEN: usize = 10;
const DEPTH: usize = 6;
const STEPS: usize = 4000;
const SCALE: u64 = 1 << 24;

#[derive(Clone)]
pub(super) enum Value {
    Plain(Expr),
    Choice(Condition, Expr, Expr),
}

#[derive(Clone, Default)]
struct Case {
    given: Vec<Sum>,
    value: Sum,
}

#[derive(Clone)]
pub(super) struct Use {
    pub name: String,
    pub span: Option<(Expr, Expr)>,
    pub writes: bool,
}

#[derive(Default)]
pub(super) struct Tests<'a> {
    pub uses: &'a [Use],
    pub pieces: BTreeSet<usize>,
    pub pairs: Vec<(usize, usize)>,
}

pub(super) struct Pieces<'a> {
    pub var: &'a str,
    pub count: Expr,
    pub values: BTreeMap<String, Value>,
    quotients: RefCell<BTreeMap<String, (Sum, Sum)>>,
}

fn number(n: i128) -> Sum {
    let all = Sum::from([(Term::new(), n)]);
    all.into_iter().filter(|x| x.1 != 0).collect()
}

fn atom(name: String) -> Sum {
    Sum::from([(vec![name], 1)])
}

fn plus(a: &Sum, b: &Sum, by: i128) -> Option<Sum> {
    let mut out = a.clone();
    for (key, n) in b {
        let slot = out.entry(key.clone()).or_insert(0);
        *slot = slot.checked_add(n.checked_mul(by)?)?;
    }
    out.retain(|_, n| *n != 0);
    (out.len() <= TERMS).then_some(out)
}

fn joined(a: &Term, b: &Term) -> Term {
    let mut out = a.iter().chain(b).cloned().collect::<Vec<_>>();
    out.sort();
    out
}

fn times(a: &Sum, b: &Sum) -> Option<Sum> {
    let mut out = Sum::new();
    for (x, n) in a {
        let row = b
            .iter()
            .map(|(y, m)| Some((joined(x, y), n.checked_mul(*m)?)));
        out = plus(&out, &row.collect::<Option<Sum>>()?, 1)?;
    }
    Some(out)
}

fn rest(whole: &Term, part: &Term) -> Option<Term> {
    let mut out = whole.clone();
    for x in part {
        let at = out.iter().position(|y| y == x)?;
        out.remove(at);
    }
    Some(out)
}

fn natural(a: &Sum) -> bool {
    a.values().all(|n| *n > 0)
}

pub(super) fn reads(e: &Expr, out: &mut Vec<String>) -> bool {
    match e {
        Expr::Name(_) | Expr::Num(_) | Expr::Variant(..) | Expr::Length(_) => true,
        Expr::At(name, a, _) => {
            out.push(name.clone());
            reads(a, out)
        }
        Expr::Predicate(c) => reads(&c.0, out) && reads(&c.2, out),
        Expr::Plus(a, b) | Expr::Times(a, b) | Expr::Minus(a, b) | Expr::Binary(_, a, b) => {
            reads(a, out) && reads(b, out)
        }
        _ => false,
    }
}

pub(super) fn mentions(e: &Expr, name: &str) -> bool {
    match e {
        Expr::Name(own) => own == name,
        Expr::At(_, a, _) => mentions(a, name),
        Expr::Predicate(c) => mentions(&c.0, name) || mentions(&c.2, name),
        Expr::Plus(a, b) | Expr::Times(a, b) | Expr::Minus(a, b) | Expr::Binary(_, a, b) => {
            mentions(a, name) || mentions(b, name)
        }
        _ => false,
    }
}

impl Value {
    pub fn all(&self) -> Vec<&Expr> {
        match self {
            Self::Plain(e) => vec![e],
            Self::Choice(c, a, b) => vec![&c.0, &c.2, a, b],
        }
    }
}

impl<'a> Pieces<'a> {
    pub fn new(var: &'a str, count: Expr, values: BTreeMap<String, Value>) -> Self {
        Self {
            var,
            count,
            values,
            quotients: RefCell::default(),
        }
    }

    fn both(
        &self,
        a: &Expr,
        b: &Expr,
        turn: &Sum,
        join: &dyn Fn(&Sum, &Sum) -> Option<Sum>,
    ) -> Option<Vec<Case>> {
        let (a, b) = (self.cases(a, turn)?, self.cases(b, turn)?);
        let mut out = Vec::new();
        for x in &a {
            for y in &b {
                let given = x.given.iter().chain(&y.given).cloned().collect();
                let value = join(&x.value, &y.value)?;
                out.push(Case { given, value });
            }
        }
        (out.len() <= CASES).then_some(out)
    }

    fn held(&self, c: &Condition, holds: bool, turn: &Sum) -> Option<Vec<Case>> {
        let op = if holds { c.1 } else { c.1.invert() };
        let gaps = |a: &Sum, b: &Sum| {
            let less = |a, b, by| plus(&plus(b, a, -1)?, &number(by), -1);
            Some(match op {
                Cmp::Lt => vec![less(a, b, 1)?],
                Cmp::Le => vec![less(a, b, 0)?],
                Cmp::Gt => vec![less(b, a, 1)?],
                Cmp::Ge => vec![less(b, a, 0)?],
                Cmp::Eq => vec![less(a, b, 0)?, less(b, a, 0)?],
                Cmp::Ne => Vec::new(),
            })
        };
        let mut out = Vec::new();
        for x in self.cases(&c.0, turn)? {
            for y in self.cases(&c.2, turn)? {
                let mut given = [x.given.clone(), y.given.clone()].concat();
                given.extend(gaps(&x.value, &y.value)?);
                out.push(Case {
                    given,
                    value: Sum::new(),
                });
            }
        }
        Some(out)
    }

    fn named(&self, name: &str, turn: &Sum) -> Option<Vec<Case>> {
        let single = |value| {
            Some(vec![Case {
                given: Vec::new(),
                value,
            }])
        };
        if name == self.var {
            return single(turn.clone());
        }
        match self.values.get(name) {
            None => single(atom(name.into())),
            Some(Value::Plain(e)) => self.cases(e, turn),
            Some(Value::Choice(test, a, b)) => {
                let mut out = Vec::new();
                for (e, holds) in [(a, true), (b, false)] {
                    let found = self.cases(e, turn)?;
                    for test in self.held(test, holds, turn)? {
                        out.extend(found.iter().map(|x| Case {
                            given: [test.given.clone(), x.given.clone()].concat(),
                            value: x.value.clone(),
                        }));
                    }
                }
                (out.len() <= CASES).then_some(out)
            }
        }
    }

    fn divided(&self, a: &Sum, b: &Sum) -> Option<Sum> {
        let name = format!("{a:?} / {b:?}");
        let mut known = self.quotients.borrow_mut();
        known.insert(name.clone(), (a.clone(), b.clone()));
        Some(atom(name))
    }

    fn cases(&self, e: &Expr, turn: &Sum) -> Option<Vec<Case>> {
        let single = |value| {
            Some(vec![Case {
                given: Vec::new(),
                value,
            }])
        };
        let power = |b: &Expr| match b {
            Expr::Num(n) if *n < 64 => Some(number(1 << n)),
            _ => None,
        };
        match e {
            Expr::Num(n) | Expr::Variant(_, n) => single(number(i128::from(*n))),
            Expr::Name(name) => self.named(name, turn),
            Expr::Length(name) => single(atom(format!("{name}.len"))),
            Expr::Plus(a, b) => self.both(a, b, turn, &|a, b| plus(a, b, 1)),
            Expr::Times(a, b) => self.both(a, b, turn, &times),
            Expr::Minus(a, b) => {
                let mut out = self.both(a, b, turn, &|a, b| plus(a, b, -1))?;
                for case in &mut out {
                    case.given.push(case.value.clone());
                }
                Some(out)
            }
            Expr::Binary(Op::Div, a, b) => self.both(a, b, turn, &|a, b| self.divided(a, b)),
            Expr::Binary(Op::Shl, a, b) if power(b).is_some() => {
                let by = power(b)?;
                self.both(a, b, turn, &|a, _| times(a, &by))
            }
            Expr::Binary(Op::Shr, a, b) if power(b).is_some() => {
                let by = power(b)?;
                self.both(a, b, turn, &|a, _| self.divided(a, &by))
            }
            Expr::Binary(op, a, b) => {
                let name = |a: &Sum, b: &Sum| Some(atom(format!("{op:?} {a:?} {b:?}")));
                self.both(a, b, turn, &name)
            }
            Expr::At(name, a, part) => {
                let name = |a: &Sum, _: &Sum| Some(atom(format!("{name} {part:?} {a:?}")));
                self.both(a, &Expr::Num(0), turn, &name)
            }
            _ => None,
        }
    }

    fn larger(&self, term: &Term) -> Vec<Sum> {
        let known = self.quotients.borrow();
        let mut out = Vec::new();
        for (name, (a, by)) in term.iter().filter_map(|t| known.get_key_value(t)) {
            for (other, (b, own)) in known.iter() {
                let above = plus(b, a, -1).is_some_and(|gap| natural(&gap));
                if other != name && own == by && above {
                    out.extend(plus(&atom(other.clone()), &atom(name.clone()), -1));
                }
            }
        }
        out
    }

    fn proves(&self, goal: &Sum, given: &[Sum], depth: usize, left: &Cell<usize>) -> bool {
        if natural(goal) {
            return true;
        }
        if depth == 0 || left.replace(left.get().saturating_sub(1)) == 0 {
            return false;
        }
        for (term, n) in goal.iter().filter(|x| *x.1 < 0) {
            let larger = self.larger(term);
            let known = given.iter().chain(&larger);
            for own in known {
                for (part, k) in own.iter().filter(|(_, k)| **k < 0 && n % **k == 0) {
                    let Some(factor) = rest(term, part) else {
                        continue;
                    };
                    let next = times(own, &Sum::from([(factor, n / k)]));
                    let next = next.and_then(|own| plus(goal, &own, -1));
                    if next.is_some_and(|next| self.proves(&next, given, depth - 1, left)) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn impossible(given: &[Sum]) -> bool {
        (1u32..1 << given.len()).any(|chosen| {
            let own = given.iter().enumerate();
            let mut own = own.filter(|(k, _)| chosen >> k & 1 == 1);
            let all = own.try_fold(Sum::new(), |all, (_, x)| plus(&all, x, 1));
            all.is_some_and(|all| all.values().all(|n| *n < 0) && all.contains_key(&Term::new()))
        })
    }

    fn below(&self, low: (&Expr, &Sum), high: (&Expr, &Sum), last: &Sum) -> bool {
        let find = || {
            let (a, b) = (self.cases(low.0, low.1)?, self.cases(high.0, high.1)?);
            let mut ranges = Vec::new();
            let outside = Pieces::new("", Expr::Num(0), BTreeMap::new());
            for count in outside.cases(&self.count, &Sum::new())? {
                let room = plus(&plus(&count.value, last, -1)?, &number(1), -1)?;
                ranges.push([count.given, vec![room]].concat());
            }
            for range in &ranges {
                for x in &a {
                    for y in &b {
                        let all = range.iter().chain(&x.given).chain(&y.given);
                        let mut given = all.filter(|g| !natural(g)).cloned().collect::<Vec<_>>();
                        given.dedup();
                        given.truncate(GIVEN);
                        let goal = plus(&y.value, &x.value, -1)?;
                        let left = Cell::new(STEPS);
                        let holds = Self::impossible(&given)
                            || (1..=DEPTH).any(|d| self.proves(&goal, &given, d, &left));
                        if !holds {
                            return None;
                        }
                    }
                }
            }
            Some(())
        };
        find().is_some()
    }

    fn apart(&self, a: &(Expr, Expr), b: &(Expr, Expr), own: bool) -> bool {
        let first = atom("#first".into());
        let later = || plus(&plus(&first, &number(1), 1)?, &atom("#more".into()), 1);
        let (Some(later), other) = (later(), atom("#other".into())) else {
            return false;
        };
        let order = |x: &(Expr, Expr), i: &Sum, y: &(Expr, Expr), j: &Sum, last: &Sum| {
            self.below((&x.1, i), (&y.0, j), last)
        };
        if own {
            return order(a, &first, b, &later, &later) || order(b, &later, a, &first, &later);
        }
        let ends = [&first, &other];
        let all = |x: &(Expr, Expr), y: &(Expr, Expr)| {
            let [i, j] = ends;
            order(x, i, y, j, i) || order(x, i, y, j, j)
        };
        all(a, b) || all(b, a)
    }

    fn varies(&self, e: &Expr) -> bool {
        let below = |(name, value): (&String, &Value)| {
            mentions(e, name) && value.all().into_iter().any(|v| self.varies(v))
        };
        mentions(e, self.var) || self.values.iter().any(below)
    }

    fn wraps(&self, e: &Expr, scale: u64) -> bool {
        let by = |n: u64, e: &Expr| match scale.checked_mul(n) {
            Some(scale) => self.wraps(e, scale),
            None => self.varies(e),
        };
        match e {
            Expr::Name(name) => match self.values.get(name) {
                Some(value) => value.all().into_iter().any(|v| self.wraps(v, scale)),
                None => name == self.var && scale > SCALE,
            },
            Expr::Times(a, b) => match (&**a, &**b) {
                (Expr::Num(n), e) | (e, Expr::Num(n)) => by(*n, e),
                (a, b) => self.varies(a) || self.varies(b),
            },
            Expr::Binary(Op::Shl, a, b) => match **b {
                Expr::Num(n) if n < 64 => by(1 << n, a),
                _ => self.varies(a) || self.varies(b),
            },
            Expr::Plus(a, b) | Expr::Minus(a, b) | Expr::Binary(_, a, b) => {
                self.wraps(a, scale) || self.wraps(b, scale)
            }
            _ => false,
        }
    }

    pub fn separate<'b>(
        &self,
        uses: &'b [Use],
        read: &[String],
        tested: bool,
    ) -> Result<Tests<'b>, String> {
        let mut tests = Tests::default();
        for (k, own) in uses.iter().enumerate().filter(|(_, u)| u.writes) {
            let (name, var) = (&own.name, self.var);
            let seen = |s: &(Expr, Expr)| self.apart(s, s, true);
            let Some(span) = own.span.as_ref().filter(|s| tested || seen(s)) else {
                return Err(format!(
                    "two parts may write the same element of '{name}': give each part its own piece, such as {name}[{var} * n..({var} + 1) * n], or write 'apart' before the block to compare them at run time"
                ));
            };
            let clash = |(j, u): (usize, &Use)| {
                let far = |s: &(Expr, Expr)| self.apart(span, s, false);
                j != k && u.name == *name && !u.span.as_ref().is_some_and(far)
            };
            if uses.iter().enumerate().any(clash) || read.contains(name) {
                return Err(format!(
                    "a part may read what another part writes: '{name}'"
                ));
            }
            let others = uses.iter().enumerate();
            let others = others.filter(|(j, u)| *j != k && u.name == *name);
            let others = others.map(|(j, _)| j).collect::<Vec<_>>();
            if tested || !others.is_empty() || self.wraps(&span.0, 1) || self.wraps(&span.1, 1) {
                tests.pairs.extend(others.iter().map(|&j| (k, j)));
                tests.pieces.insert(k);
                tests.pieces.extend(others);
            }
        }
        tests.uses = uses;
        Ok(tests)
    }
}
