use super::apart::Value;
use super::{Claim, Condition, Expr};
use crate::model::Cmp;
use std::collections::BTreeMap;

type Cases = Vec<(Vec<Condition>, Expr)>;
type Claims = Vec<(usize, Claim)>;

const MOST: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Strip {
    pub slice: String,
    pub at: usize,
    pub own: usize,
    pub lows: usize,
    pub highs: usize,
    pub alone: bool,
}

#[derive(Clone)]
pub(super) struct Bounds {
    pub slice: String,
    pub alone: bool,
    low: Cases,
    high: Cases,
}

fn put(e: &mut Expr, name: &str, by: &Expr) {
    super::turn::visit(e, &mut |x| {
        if matches!(x, Expr::Name(own) if own == name) {
            *x = by.clone();
        }
    });
}

fn change(c: &mut Condition, name: &str, by: &Expr) {
    put(&mut c.0, name, by);
    put(&mut c.2, name, by);
}

fn found(e: &Expr, values: &BTreeMap<String, Value>) -> Option<String> {
    let mut own = None;
    super::turn::visit(&mut e.clone(), &mut |x| {
        if let Expr::Name(name) = x {
            if values.contains_key(name) {
                own = Some(name.clone());
            }
        }
    });
    own
}

fn spread(e: &Expr, values: &BTreeMap<String, Value>) -> Option<Cases> {
    let mut open = vec![(Vec::<Condition>::new(), e.clone())];
    let mut out = Vec::new();
    while let Some((given, e)) = open.pop() {
        let sides = given.iter().flat_map(|c| [&c.0, &c.2]);
        let own = sides.chain([&e]).find_map(|x| found(x, values));
        let Some(name) = own else {
            out.push((given, e));
            continue;
        };
        let mut with = |more: Option<Condition>, by: &Expr| {
            let (mut given, mut e) = (given.clone(), e.clone());
            given.iter_mut().for_each(|c| change(c, &name, by));
            put(&mut e, &name, by);
            given.extend(more);
            open.push((given, e));
        };
        match &values[&name] {
            Value::Plain(by) => with(None, by),
            Value::Choice(c, a, b) => {
                let other = Condition(c.0.clone(), c.1.invert(), c.2.clone());
                with(Some(c.clone()), a);
                with(Some(other), b);
            }
        }
        if open.len() + out.len() > MOST {
            return None;
        }
    }
    Some(out)
}

fn pairs(a: &Cases, b: &Cases) -> Vec<Claim> {
    let all = a.iter().flat_map(|x| b.iter().map(move |y| (x, y)));
    let all = all.map(|((g, a), (more, b))| Claim {
        range: None,
        guards: [g.clone(), more.clone()].concat(),
        goal: Condition(a.clone(), Cmp::Le, b.clone()),
    });
    all.collect()
}

fn turned(cases: &Cases, var: &str, by: &Expr) -> Cases {
    let mut all = cases.clone();
    for (given, e) in &mut all {
        given.iter_mut().for_each(|c| change(c, var, by));
        put(e, var, by);
    }
    all
}

impl Bounds {
    pub fn new(
        slice: &str,
        alone: bool,
        (low, high): &(Expr, Expr),
        values: &BTreeMap<String, Value>,
    ) -> Option<Self> {
        Some(Self {
            slice: slice.into(),
            alone,
            low: spread(low, values)?,
            high: spread(high, values)?,
        })
    }

    pub fn each(&mut self, mut f: impl FnMut(&mut Expr)) {
        for (given, e) in self.low.iter_mut().chain(&mut self.high) {
            given.iter_mut().for_each(|c| {
                f(&mut c.0);
                f(&mut c.2);
            });
            f(e);
        }
    }

    pub fn strip(&self, at: usize, own: usize) -> Strip {
        Strip {
            slice: self.slice.clone(),
            at,
            own,
            lows: self.low.len(),
            highs: self.high.len(),
            alone: self.alone,
        }
    }

    pub fn inside(&self) -> Vec<Claim> {
        let end = vec![(Vec::new(), Expr::Length(self.slice.clone()))];
        [pairs(&self.low, &self.high), pairs(&self.high, &end)].concat()
    }

    pub fn follow(&self, var: &str) -> Vec<Claim> {
        let before = Expr::Minus(Box::new(Expr::Name(var.into())), Box::new(Expr::Num(1)));
        pairs(&turned(&self.high, var, &before), &self.low)
    }

    pub fn below(&self, top: &str) -> Vec<Claim> {
        let top = vec![(Vec::new(), Expr::Name(top.into()))];
        pairs(&self.high, &top)
    }
}

pub(super) fn over(
    line: usize,
    claims: Vec<Claim>,
    (var, name): (&str, &str),
    (low, high): (u64, Expr),
    given: Option<&Condition>,
) -> Claims {
    let all = claims.into_iter().map(|claim| {
        let mut claim = claim.turns(var, name, Expr::Num(low), high.clone());
        claim.guards.splice(0..0, given.cloned());
        (line, claim)
    });
    all.collect()
}
