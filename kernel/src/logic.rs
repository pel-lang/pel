use crate::core::Ty;
use crate::Res;
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    Lit(i128),
    Var(u32),
    Bound(u32),
    Len(u32),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Div(Box<Term>, i128),
    Mod(Box<Term>, i128),
    Sel(u32, Box<Term>),
    App(u32, Vec<Arg>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Arg {
    Int(Term),
    Arr(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Formula {
    True,
    False,
    Le(Term, Term),
    Eq(Term, Term),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Imp(Box<Formula>, Box<Formula>),
    All(Box<Formula>),
    Ex(Box<Formula>),
    Pred(u32, Vec<Arg>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int,
    Arr(Ty),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Tree {
    Leaf(Term),
    If(Formula, Box<Tree>, Box<Tree>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SpecFn {
    pub name: String,
    pub params: Vec<Kind>,
    pub measure: Option<Term>,
    pub body: Tree,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pred {
    pub name: String,
    pub params: Vec<Kind>,
    pub body: Formula,
}

pub fn lit(n: i128) -> Term {
    Term::Lit(n)
}

pub fn add(a: Term, b: Term) -> Term {
    Term::Add(Box::new(a), Box::new(b))
}

pub fn mul(a: Term, b: Term) -> Term {
    Term::Mul(Box::new(a), Box::new(b))
}

pub fn sub(a: Term, b: Term) -> Term {
    add(a, mul(lit(-1), b))
}

pub fn le(a: Term, b: Term) -> Formula {
    Formula::Le(a, b)
}

pub fn lt(a: Term, b: Term) -> Formula {
    Formula::Le(add(a, lit(1)), b)
}

pub fn eq(a: Term, b: Term) -> Formula {
    Formula::Eq(a, b)
}

pub fn not(a: Formula) -> Formula {
    Formula::Not(Box::new(a))
}

pub fn and(a: Formula, b: Formula) -> Formula {
    Formula::And(Box::new(a), Box::new(b))
}

pub fn or(a: Formula, b: Formula) -> Formula {
    Formula::Or(Box::new(a), Box::new(b))
}

pub fn imp(a: Formula, b: Formula) -> Formula {
    Formula::Imp(Box::new(a), Box::new(b))
}

pub trait Subst {
    fn var(&self, v: u32) -> Res<Term>;
    fn arr(&self, a: u32) -> Res<u32>;
    fn spec(&self, f: u32) -> u32 {
        f
    }
    fn pred(&self, p: u32) -> u32 {
        p
    }
    fn var_at(&self, v: u32, _depth: u32) -> Res<Term> {
        self.var(v)
    }
    fn bound(&self, index: u32, _depth: u32) -> Res<Term> {
        Ok(Term::Bound(index))
    }
}

fn subst_args(args: &[Arg], s: &dyn Subst, depth: u32) -> Res<Vec<Arg>> {
    let go = |a: &Arg| {
        Ok(match a {
            Arg::Int(t) => Arg::Int(t.subst(s, depth)?),
            Arg::Arr(a) => Arg::Arr(s.arr(*a)?),
        })
    };
    args.iter().map(go).collect()
}

impl Term {
    pub fn subst(&self, s: &dyn Subst, depth: u32) -> Res<Term> {
        let go = |t: &Term| t.subst(s, depth).map(Box::new);
        Ok(match self {
            Term::Lit(n) => Term::Lit(*n),
            Term::Var(v) => s.var_at(*v, depth)?,
            Term::Bound(i) => s.bound(*i, depth)?,
            Term::Len(a) => Term::Len(s.arr(*a)?),
            Term::Add(a, b) => Term::Add(go(a)?, go(b)?),
            Term::Mul(a, b) => Term::Mul(go(a)?, go(b)?),
            Term::Div(a, k) => Term::Div(go(a)?, *k),
            Term::Mod(a, k) => Term::Mod(go(a)?, *k),
            Term::Sel(a, i) => Term::Sel(s.arr(*a)?, go(i)?),
            Term::App(f, args) => {
                Term::App(s.spec(*f), subst_args(args, s, depth)?)
            }
        })
    }
}

impl Tree {
    pub fn subst(&self, s: &dyn Subst) -> Res<Tree> {
        Ok(match self {
            Tree::Leaf(t) => Tree::Leaf(t.subst(s, 0)?),
            Tree::If(c, a, b) => {
                Tree::If(c.subst(s, 0)?, Box::new(a.subst(s)?), Box::new(b.subst(s)?))
            }
        })
    }
}

impl Formula {
    pub fn subst(&self, s: &dyn Subst, depth: u32) -> Res<Formula> {
        let go = |f: &Formula| f.subst(s, depth).map(Box::new);
        Ok(match self {
            Formula::True => Formula::True,
            Formula::False => Formula::False,
            Formula::Le(a, b) => Formula::Le(a.subst(s, depth)?, b.subst(s, depth)?),
            Formula::Eq(a, b) => Formula::Eq(a.subst(s, depth)?, b.subst(s, depth)?),
            Formula::Not(a) => Formula::Not(go(a)?),
            Formula::And(a, b) => Formula::And(go(a)?, go(b)?),
            Formula::Or(a, b) => Formula::Or(go(a)?, go(b)?),
            Formula::Imp(a, b) => Formula::Imp(go(a)?, go(b)?),
            Formula::All(a) => Formula::All(Box::new(a.subst(s, depth + 1)?)),
            Formula::Ex(a) => Formula::Ex(Box::new(a.subst(s, depth + 1)?)),
            Formula::Pred(p, args) => Formula::Pred(s.pred(*p), subst_args(args, s, depth)?),
        })
    }

    pub fn open(&self, t: &Term) -> Res<Formula> {
        self.subst(&Open(t), 0)
    }

    pub fn nnf(&self, positive: bool) -> Formula {
        use Formula::*;
        match (self, positive) {
            (True, true) | (False, false) => True,
            (False, true) | (True, false) => False,
            (Le(a, b), true) => le(a.clone(), b.clone()),
            (Le(a, b), false) => lt(b.clone(), a.clone()),
            (Eq(a, b), true) => eq(a.clone(), b.clone()),
            (Eq(a, b), false) => not(eq(a.clone(), b.clone())),
            (Not(a), p) => a.nnf(!p),
            (And(a, b), true) => and(a.nnf(true), b.nnf(true)),
            (And(a, b), false) => or(a.nnf(false), b.nnf(false)),
            (Or(a, b), true) => or(a.nnf(true), b.nnf(true)),
            (Or(a, b), false) => and(a.nnf(false), b.nnf(false)),
            (Imp(a, b), true) => or(a.nnf(false), b.nnf(true)),
            (Imp(a, b), false) => and(a.nnf(true), b.nnf(false)),
            (All(a), true) => All(Box::new(a.nnf(true))),
            (All(a), false) => Ex(Box::new(a.nnf(false))),
            (Ex(a), true) => Ex(Box::new(a.nnf(true))),
            (Ex(a), false) => All(Box::new(a.nnf(false))),
            (Pred(..), true) => self.clone(),
            (Pred(..), false) => not(self.clone()),
        }
    }
}

struct Open<'a>(&'a Term);

impl Subst for Open<'_> {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
    fn bound(&self, index: u32, depth: u32) -> Res<Term> {
        Ok(match index.cmp(&depth) {
            std::cmp::Ordering::Less => Term::Bound(index),
            std::cmp::Ordering::Equal => self.0.clone(),
            std::cmp::Ordering::Greater => Term::Bound(index - 1),
        })
    }
}

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub vars: u32,
    pub arrs: &'a [Ty],
    pub specs: &'a [SpecFn],
    pub unfold: usize,
}

impl Scope<'_> {
    pub fn arr(&self, a: u32) -> Res<Ty> {
        self.arrs.get(a as usize).copied().ok_or_else(|| format!("unknown array {a}"))
    }

    pub fn term(&self, t: &Term, depth: u32) -> Res<()> {
        match t {
            Term::Lit(_) => Ok(()),
            Term::Var(v) if *v < self.vars => Ok(()),
            Term::Var(v) => Err(format!("unknown variable {v}")),
            Term::Bound(i) if *i < depth => Ok(()),
            Term::Bound(_) => Err("loose bound variable".into()),
            Term::Len(a) => self.arr(*a).map(|_| ()),
            Term::Add(a, b) | Term::Mul(a, b) => {
                self.term(a, depth)?;
                self.term(b, depth)
            }
            Term::Div(a, k) | Term::Mod(a, k) => {
                if *k <= 0 {
                    return Err("divisor must be a positive literal".into());
                }
                self.term(a, depth)
            }
            Term::Sel(a, i) => {
                self.arr(*a)?;
                self.term(i, depth)
            }
            Term::App(f, args) => {
                let spec = self.specs.get(*f as usize).ok_or_else(|| format!("unknown spec fn {f}"))?;
                if spec.params.len() != args.len() {
                    return Err(format!("wrong number of arguments for {}", spec.name));
                }
                for (k, a) in spec.params.iter().zip(args) {
                    match (k, a) {
                        (Kind::Int, Arg::Int(t)) => self.term(t, depth)?,
                        (Kind::Arr(ty), Arg::Arr(a)) if self.arr(*a)? == *ty => {}
                        _ => return Err(format!("wrong argument kind for {}", spec.name)),
                    }
                }
                Ok(())
            }
        }
    }

    pub fn formula(&self, f: &Formula, depth: u32) -> Res<()> {
        match f {
            Formula::True | Formula::False => Ok(()),
            Formula::Le(a, b) | Formula::Eq(a, b) => {
                self.term(a, depth)?;
                self.term(b, depth)
            }
            Formula::Not(a) => self.formula(a, depth),
            Formula::And(a, b) | Formula::Or(a, b) | Formula::Imp(a, b) => {
                self.formula(a, depth)?;
                self.formula(b, depth)
            }
            Formula::All(a) | Formula::Ex(a) => self.formula(a, depth + 1),
            Formula::Pred(..) => Err("predicate was not expanded".into()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Poly(pub BTreeMap<Vec<Term>, i128>);

fn overflow<T>() -> Res<T> {
    Err("arithmetic overflow in checker".into())
}

impl Poly {
    pub fn constant(n: i128) -> Poly {
        let mut p = Poly(BTreeMap::new());
        if n != 0 {
            p.0.insert(vec![], n);
        }
        p
    }

    fn atom(t: Term) -> Poly {
        Poly(BTreeMap::from([(vec![t], 1)]))
    }

    pub fn offset(&self) -> i128 {
        self.0.get(&vec![]).copied().unwrap_or(0)
    }

    pub fn add_scaled(&mut self, other: &Poly, k: i128) -> Res<()> {
        for (m, c) in &other.0 {
            let Some(d) = c.checked_mul(k) else { return overflow() };
            let old = self.0.get(m).copied().unwrap_or(0);
            let Some(n) = old.checked_add(d) else { return overflow() };
            if n == 0 {
                self.0.remove(m);
            } else {
                self.0.insert(m.clone(), n);
            }
        }
        Ok(())
    }

    fn product(&self, other: &Poly) -> Res<Poly> {
        let mut out = Poly::constant(0);
        for (m1, c1) in &self.0 {
            for (m2, c2) in &other.0 {
                let Some(c) = c1.checked_mul(*c2) else { return overflow() };
                let mut m = m1.clone();
                m.extend(m2.iter().cloned());
                m.sort();
                out.add_scaled(&Poly(BTreeMap::from([(m, 1)])), c)?;
            }
        }
        Ok(out)
    }

    pub fn of(t: &Term) -> Res<Poly> {
        Ok(match t {
            Term::Lit(n) => Poly::constant(*n),
            Term::Var(_) | Term::Bound(_) | Term::Len(_) => Poly::atom(t.clone()),
            Term::Add(a, b) => {
                let mut p = Poly::of(a)?;
                p.add_scaled(&Poly::of(b)?, 1)?;
                p
            }
            Term::Mul(a, b) => Poly::of(a)?.product(&Poly::of(b)?)?,
            Term::Div(a, k) => Poly::atom(Term::Div(Box::new(a.normal()?), *k)),
            Term::Mod(a, k) => Poly::atom(Term::Mod(Box::new(a.normal()?), *k)),
            Term::Sel(a, i) => Poly::atom(Term::Sel(*a, Box::new(i.normal()?))),
            Term::App(f, args) => {
                let mut out = vec![];
                for a in args {
                    out.push(match a {
                        Arg::Int(t) => Arg::Int(t.normal()?),
                        Arg::Arr(a) => Arg::Arr(*a),
                    });
                }
                Poly::atom(Term::App(*f, out))
            }
        })
    }

    pub fn to_term(&self) -> Term {
        let mut sum: Option<Term> = None;
        for (m, c) in &self.0 {
            let mut prod: Option<Term> = if *c == 1 && !m.is_empty() { None } else { Some(lit(*c)) };
            for a in m {
                prod = Some(match prod {
                    None => a.clone(),
                    Some(p) => mul(p, a.clone()),
                });
            }
            let prod = prod.unwrap_or(lit(1));
            sum = Some(match sum {
                None => prod,
                Some(s) => add(s, prod),
            });
        }
        sum.unwrap_or(lit(0))
    }

    pub fn gcd(&self) -> i128 {
        let mut g: u128 = 0;
        for (m, c) in &self.0 {
            if !m.is_empty() {
                let (mut a, mut b) = (g, c.unsigned_abs());
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                g = a;
            }
        }
        i128::try_from(g).unwrap_or(1)
    }

    pub fn at_least_zero(a: &Term, b: &Term) -> Res<Poly> {
        let mut p = Poly::of(b)?;
        p.add_scaled(&Poly::of(a)?, -1)?;
        let g = p.gcd();
        if g > 1 {
            let c = p.offset();
            p.0.remove(&vec![]);
            for v in p.0.values_mut() {
                *v /= g;
            }
            let c = c.div_euclid(g);
            if c != 0 {
                p.0.insert(vec![], c);
            }
        }
        Ok(p)
    }
}

impl Term {
    pub fn normal(&self) -> Res<Term> {
        Ok(Poly::of(self)?.to_term())
    }
}
