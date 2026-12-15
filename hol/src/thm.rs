use crate::term::{Equation, Kind, Name, Term, Type, SIG};
use crate::Res;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

#[derive(Debug)]
pub enum Step {
    Refl(Term),
    Trans(Thm, Thm),
    Comb(Thm, Thm),
    Abs(Term, Thm),
    Beta(Term),
    Assume(Term),
    EqMp(Thm, Thm),
    Deduct(Thm, Thm),
    InstType(Vec<(Name, Type)>, Thm),
    Inst(Vec<(Term, Term)>, Thm),
    Define(Name),
    TypeAbsRep(Name),
    TypeRepAbs(Name),
    Axiom(&'static str),
    Sealed(usize),
    Named(Name),
    Compute(Rc<crate::compute::Code>, Term),
}

#[derive(Debug)]
enum Conclusion {
    Proposition(Term),
    Equation(Equation),
}

#[derive(Debug)]
struct Inner {
    hyps: Hyps,
    concl: Conclusion,
    step: Step,
}

#[derive(Clone, Debug)]
pub struct Thm(Rc<Inner>);

#[derive(Clone, Debug)]
pub enum Event {
    Define(Name, Term),
    TypeDef { name: Name, abs: Name, rep: Name, witness: Thm },
}

struct Theory {
    events: Vec<Event>,
    logic: Vec<(&'static str, Thm)>,
}

thread_local! {
    static THEORY: RefCell<Theory> = const { RefCell::new(Theory { events: vec![], logic: vec![] }) };
}

thread_local! {
    static MADE: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub fn made() -> u64 {
    MADE.with(|m| m.get())
}

type Hyps = Rc<[Term]>;

thread_local! {
    static NONE: Hyps = Rc::from(Vec::new());
}

fn none() -> Hyps {
    NONE.with(|n| n.clone())
}

fn thm(hyps: Hyps, concl: Term, step: Step) -> Thm {
    make(hyps, Conclusion::Proposition(concl), step)
}

fn equation(hyps: Hyps, l: &Term, r: &Term, step: Step) -> Res<Thm> {
    Ok(make(hyps, Conclusion::Equation(Equation::new(l, r)?), step))
}

fn make(hyps: Hyps, concl: Conclusion, step: Step) -> Thm {
    MADE.with(|m| m.set(m.get() + 1));
    Thm(crate::allocate(Inner { hyps, concl, step }))
}

fn union(a: &Hyps, b: &Hyps) -> Hyps {
    if b.is_empty() || Rc::ptr_eq(a, b) {
        return a.clone();
    }
    if a.is_empty() {
        return b.clone();
    }
    if b.len() >= 16 && a.len().saturating_add(b.len()) >= 96 {
        if a.starts_with(b) {
            return a.clone();
        }
        let mut known = std::collections::HashSet::<&Term, crate::term::FxBuild>::default();
        known.reserve(a.len() + b.len());
        known.extend(a.iter());
        let mut extra = b.iter().filter(|t| known.insert(t));
        let Some(first) = extra.next() else { return a.clone() };
        let mut out = Vec::with_capacity(a.len() + b.len());
        out.extend_from_slice(a);
        out.push(first.clone());
        out.extend(extra.cloned());
        return out.into();
    }
    let Some(i) = b.iter().position(|t| !a.contains(t)) else { return a.clone() };
    let mut out = Vec::with_capacity(a.len() + b.len() - i);
    out.extend_from_slice(a);
    out.push(b[i].clone());
    for t in &b[i + 1..] {
        if !out.contains(t) {
            out.push(t.clone());
        }
    }
    out.into()
}

fn without(a: &Hyps, t: &Term) -> Hyps {
    let Some(i) = a.iter().position(|h| h == t) else { return a.clone() };
    if a.len() == 1 {
        return none();
    }
    let mut out = Vec::with_capacity(a.len() - 1);
    out.extend_from_slice(&a[..i]);
    out.extend(a[i + 1..].iter().filter(|h| *h != t).cloned());
    out.into()
}

fn mapped(a: &Hyps, f: impl Fn(&Term) -> Term) -> Hyps {
    let mut out = None;
    for (i, h) in a.iter().enumerate() {
        let t = f(h);
        if out.is_none() && h.key() == t.key() {
            continue;
        }
        let new = out.get_or_insert_with(|| {
            let mut terms = Vec::with_capacity(a.len());
            terms.extend_from_slice(&a[..i]);
            terms
        });
        if !new.contains(&t) {
            new.push(t);
        }
    }
    match out {
        Some(terms) if terms.as_slice() != a.as_ref() => terms.into(),
        _ => a.clone(),
    }
}

impl Thm {
    pub fn hyps(&self) -> &[Term] {
        &self.0.hyps
    }

    pub fn statement(&self) -> (Term, Rc<[Term]>) {
        (self.concl().clone(), self.0.hyps.clone())
    }

    pub fn concl(&self) -> &Term {
        match &self.0.concl {
            Conclusion::Proposition(t) => t,
            Conclusion::Equation(eq) => eq.term(),
        }
    }

    pub fn dest_eq(&self) -> Option<(&Term, &Term)> {
        match &self.0.concl {
            Conclusion::Proposition(t) => t.dest_eq(),
            Conclusion::Equation(eq) => Some(eq.sides()),
        }
    }

    pub fn step(&self) -> &Step {
        &self.0.step
    }

    pub(crate) fn seal(&self, id: usize) -> Thm {
        thm(self.0.hyps.clone(), self.concl().clone(), Step::Sealed(id))
    }

    pub(crate) fn named(name: &str, concl: &Term) -> Res<Thm> {
        concl.closed()?;
        let mut free = vec![];
        concl.free_vars(&mut free);
        if *concl.ty() != Type::bool() || !free.is_empty() {
            return Err(format!("{name} is not a closed proposition"));
        }
        Ok(thm(none(), concl.clone(), Step::Named(name.into())))
    }

    pub(crate) fn key(&self) -> *const () {
        Rc::as_ptr(&self.0) as *const ()
    }

    fn sides(&self) -> Res<(&Term, &Term)> {
        self.dest_eq().ok_or_else(|| "expected an equation".into())
    }

    pub fn refl(t: &Term) -> Res<Thm> {
        equation(none(), t, t, Step::Refl(t.clone()))
    }

    pub fn trans(a: &Thm, b: &Thm) -> Res<Thm> {
        let ((l, m), (n, r)) = (a.sides()?, b.sides()?);
        if m != n {
            return Err("trans: the middle terms differ".into());
        }
        if m.key() == n.key() {
            if matches!(a.step(), Step::Refl(_)) {
                return Ok(b.clone());
            }
            if matches!(b.step(), Step::Refl(_)) {
                return Ok(a.clone());
            }
        }
        equation(union(&a.0.hyps, &b.0.hyps), l, r, Step::Trans(a.clone(), b.clone()))
    }

    pub fn comb(a: &Thm, b: &Thm) -> Res<Thm> {
        let ((f, g), (x, y)) = (a.sides()?, b.sides()?);
        let left = Term::app(f, x)?;
        if matches!(a.step(), Step::Refl(_)) && matches!(b.step(), Step::Refl(_)) {
            return Self::refl(&left);
        }
        equation(union(&a.0.hyps, &b.0.hyps), &left, &Term::app(g, y)?, Step::Comb(a.clone(), b.clone()))
    }

    pub fn abs(x: &Term, a: &Thm) -> Res<Thm> {
        let (l, r) = a.sides()?;
        if a.hyps().iter().any(|h| h.has_free(x)) {
            return Err("abs: the variable is free in a hypothesis".into());
        }
        let left = Term::abs(x, l)?;
        if matches!(a.step(), Step::Refl(_)) {
            return Self::refl(&left);
        }
        equation(a.0.hyps.clone(), &left, &Term::abs(x, r)?, Step::Abs(x.clone(), a.clone()))
    }

    pub fn beta(t: &Term) -> Res<Thm> {
        t.closed()?;
        let Kind::App(f, x) = t.kind() else { return Err("beta: expected a redex".into()) };
        equation(none(), t, &f.open(x)?, Step::Beta(t.clone()))
    }

    pub fn assume(t: &Term) -> Res<Thm> {
        t.closed()?;
        if *t.ty() != Type::bool() {
            return Err("assume: expected a proposition".into());
        }
        Ok(thm(Rc::new([t.clone()]), t.clone(), Step::Assume(t.clone())))
    }

    pub fn eq_mp(a: &Thm, b: &Thm) -> Res<Thm> {
        let (l, r) = a.sides()?;
        if l != b.concl() {
            return Err("eq_mp: the propositions differ".into());
        }
        if l.key() == b.concl().key() && matches!(a.step(), Step::Refl(_)) {
            return Ok(b.clone());
        }
        Ok(thm(union(&a.0.hyps, &b.0.hyps), r.clone(), Step::EqMp(a.clone(), b.clone())))
    }

    pub fn deduct(a: &Thm, b: &Thm) -> Res<Thm> {
        let hyps = union(&without(&a.0.hyps, b.concl()), &without(&b.0.hyps, a.concl()));
        equation(hyps, a.concl(), b.concl(), Step::Deduct(a.clone(), b.clone()))
    }

    pub fn inst_type(map: &[(Name, Type)], a: &Thm) -> Res<Thm> {
        map.iter().try_for_each(|(_, t)| t.check())?;
        if map.is_empty() {
            return Ok(a.clone());
        }
        if let Step::Refl(t) = a.step() {
            return Self::refl(&t.retype(map));
        }
        let hyps = mapped(&a.0.hyps, |h| h.retype(map));
        Ok(thm(hyps, a.concl().retype(map), Step::InstType(map.to_vec(), a.clone())))
    }

    pub fn compute(code: &Rc<crate::compute::Code>, t: &Term) -> Res<Thm> {
        let v = code.eval(t)?;
        equation(none(), t, &v, Step::Compute(code.clone(), t.clone()))
    }

    pub fn inst(map: &[(Term, Term)], a: &Thm) -> Res<Thm> {
        for (x, t) in map {
            x.closed()?;
            t.closed()?;
            if !matches!(x.kind(), Kind::Var(_)) || x.ty() != t.ty() {
                return Err("inst: bad substitution".into());
            }
        }
        if map.is_empty() {
            return Ok(a.clone());
        }
        if let Step::Refl(t) = a.step() {
            return Self::refl(&t.replace(map));
        }
        let hyps = mapped(&a.0.hyps, |h| h.replace(map));
        Ok(thm(hyps, a.concl().replace(map), Step::Inst(map.to_vec(), a.clone())))
    }
}

pub fn events_from(start: usize) -> Vec<Event> {
    THEORY.with(|t| t.borrow().events[start..].to_vec())
}

fn fresh_const(name: &str) -> Res<()> {
    match crate::term::const_type(name) {
        Some(_) => Err(format!("constant {name} already exists")),
        None => Ok(()),
    }
}

pub fn define(name: &str, t: &Term) -> Res<Thm> {
    t.closed()?;
    fresh_const(name)?;
    let mut free = vec![];
    t.free_vars(&mut free);
    if !free.is_empty() {
        return Err(format!("the definition of {name} has free variables"));
    }
    let (mut inside, mut outside) = (BTreeSet::new(), BTreeSet::new());
    t.type_vars(&mut inside);
    t.ty().vars(&mut outside);
    if inside != outside {
        return Err(format!("the type of {name} does not mention all its type variables"));
    }
    SIG.with(|s| s.borrow_mut().consts.insert(name.into(), t.ty().clone()));
    let concl = Term::eq(&Term::constant(name, t.ty().clone())?, t)?;
    THEORY.with(|th| th.borrow_mut().events.push(Event::Define(name.into(), t.clone())));
    Ok(thm(none(), concl, Step::Define(name.into())))
}

pub fn define_type(name: &str, abs: &str, rep: &str, witness: &Thm) -> Res<(Thm, Thm)> {
    if crate::term::type_arity(name).is_some() {
        return Err(format!("type {name} already exists"));
    }
    fresh_const(abs)?;
    fresh_const(rep)?;
    if abs == rep || !witness.hyps().is_empty() {
        return Err("bad type definition".into());
    }
    let Kind::App(pred, example) = witness.concl().kind() else {
        return Err("a type definition needs a predicate and a witness".into());
    };
    let mut free = vec![];
    pred.free_vars(&mut free);
    if !free.is_empty() {
        return Err("the predicate of a type definition has free variables".into());
    }
    let mut params = BTreeSet::new();
    pred.type_vars(&mut params);
    let old = example.ty().clone();
    let new = Type::App(name.into(), params.iter().cloned().map(Type::Var).collect());
    let abs_ty = Type::fun(old.clone(), new.clone());
    let rep_ty = Type::fun(new.clone(), old.clone());
    SIG.with(|s| {
        let mut s = s.borrow_mut();
        s.types.insert(name.into(), params.len());
        s.consts.insert(abs.into(), abs_ty.clone());
        s.consts.insert(rep.into(), rep_ty.clone());
    });
    let event = Event::TypeDef {
        name: name.into(),
        abs: abs.into(),
        rep: rep.into(),
        witness: witness.clone(),
    };
    THEORY.with(|th| th.borrow_mut().events.push(event));
    let (abs, rep) = (Term::constant(abs, abs_ty)?, Term::constant(rep, rep_ty)?);
    let (a, r) = (Term::var("a", new)?, Term::var("r", old)?);
    let first = Term::eq(&Term::app(&abs, &Term::app(&rep, &a)?)?, &a)?;
    let back = Term::eq(&Term::app(&rep, &Term::app(&abs, &r)?)?, &r)?;
    let second = Term::eq(&Term::app(pred, &r)?, &back)?;
    Ok((
        thm(none(), first, Step::TypeAbsRep(name.into())),
        thm(none(), second, Step::TypeRepAbs(name.into())),
    ))
}

fn lam(vars: &[&Term], body: &Term) -> Res<Term> {
    vars.iter().rev().try_fold(body.clone(), |b, x| Term::abs(x, &b))
}

fn apply(name: &str, args: &[&Term]) -> Res<Term> {
    let result = Type::bool();
    let ty = args.iter().rev().fold(result, |r, a| Type::fun(a.ty().clone(), r));
    args.iter().try_fold(Term::constant(name, ty)?, |f, a| Term::app(&f, a))
}

fn all(x: &Term, body: &Term) -> Res<Term> {
    apply("!", &[&Term::abs(x, body)?])
}

fn bootstrap() -> Res<Vec<(&'static str, Thm)>> {
    let bool = Type::bool;
    let (a, b) = (Type::Var("'a".into()), Type::Var("'b".into()));
    let (p, q, r) = (Term::var("p", bool())?, Term::var("q", bool())?, Term::var("r", bool())?);
    let mut out = vec![];
    let id = Term::abs(&p, &p)?;
    out.push(("T", define("T", &Term::eq(&id, &id)?)?));
    let t = Term::constant("T", bool())?;
    let f = Term::var("f", Type::fun(bool(), Type::fun(bool(), bool())))?;
    let pair = |x: &Term, y: &Term| Term::abs(&f, &Term::app(&Term::app(&f, x)?, y)?);
    out.push(("/\\", define("/\\", &lam(&[&p, &q], &Term::eq(&pair(&p, &q)?, &pair(&t, &t)?)?)?)?));
    let imp = Term::eq(&apply("/\\", &[&p, &q])?, &p)?;
    out.push(("==>", define("==>", &lam(&[&p, &q], &imp)?)?));
    let pred = Term::var("P", Type::fun(a.clone(), bool()))?;
    let x = Term::var("x", a.clone())?;
    out.push(("!", define("!", &Term::abs(&pred, &Term::eq(&pred, &Term::abs(&x, &t)?)?)?)?));
    let each = all(&x, &apply("==>", &[&Term::app(&pred, &x)?, &q])?)?;
    let some = all(&q, &apply("==>", &[&each, &q])?)?;
    out.push(("?", define("?", &Term::abs(&pred, &some)?)?));
    let (pr, qr) = (apply("==>", &[&p, &r])?, apply("==>", &[&q, &r])?);
    let either = all(&r, &apply("==>", &[&pr, &apply("==>", &[&qr, &r])?])?)?;
    out.push(("\\/", define("\\/", &lam(&[&p, &q], &either)?)?));
    out.push(("F", define("F", &all(&p, &p)?)?));
    let no = apply("==>", &[&p, &Term::constant("F", bool())?])?;
    out.push(("~", define("~", &Term::abs(&p, &no)?)?));
    let g = Term::var("f", Type::fun(a.clone(), b.clone()))?;
    let (y, z) = (Term::var("y", a.clone())?, Term::var("y", b)?);
    let same = Term::eq(&Term::app(&g, &x)?, &Term::app(&g, &y)?)?;
    let inj = all(&x, &all(&y, &apply("==>", &[&same, &Term::eq(&x, &y)?])?)?)?;
    out.push(("ONE_ONE", define("ONE_ONE", &Term::abs(&g, &inj)?)?));
    let hit = Term::abs(&x, &Term::eq(&z, &Term::app(&g, &x)?)?)?;
    out.push(("ONTO", define("ONTO", &Term::abs(&g, &all(&z, &apply("?", &[&hit])?)?)?)?));
    Ok(out)
}

pub fn logic(name: &str) -> Res<Thm> {
    if THEORY.with(|t| t.borrow().logic.is_empty()) {
        let made = bootstrap()?;
        THEORY.with(|t| t.borrow_mut().logic = made);
    }
    let found = THEORY.with(|t| t.borrow().logic.iter().find(|l| l.0 == name).map(|l| l.1.clone()));
    found.ok_or_else(|| format!("unknown logical constant {name}"))
}

pub fn eta_axiom() -> Res<Thm> {
    let a = Type::Var("'a".into());
    let f = Term::var("f", Type::fun(a.clone(), Type::Var("'b".into())))?;
    let x = Term::var("x", a)?;
    let concl = Term::eq(&Term::abs(&x, &Term::app(&f, &x)?)?, &f)?;
    Ok(thm(none(), concl, Step::Axiom("eta")))
}

pub fn select_axiom() -> Res<Thm> {
    logic("==>")?;
    let a = Type::Var("'a".into());
    let pred = Type::fun(a.clone(), Type::bool());
    let p = Term::var("P", pred.clone())?;
    let x = Term::var("x", a.clone())?;
    let pick = Term::app(&Term::constant("@", Type::fun(pred, a))?, &p)?;
    let concl = apply("==>", &[&Term::app(&p, &x)?, &Term::app(&p, &pick)?])?;
    Ok(thm(none(), concl, Step::Axiom("select")))
}

pub fn infinity_axiom() -> Res<Thm> {
    logic("ONTO")?;
    let ind = Type::App("ind".into(), Rc::new([]));
    let f = Term::var("f", Type::fun(ind.clone(), ind))?;
    let not_onto = apply("~", &[&apply("ONTO", &[&f])?])?;
    let both = apply("/\\", &[&apply("ONE_ONE", &[&f])?, &not_onto])?;
    let concl = apply("?", &[&Term::abs(&f, &both)?])?;
    Ok(thm(none(), concl, Step::Axiom("infinity")))
}

impl Drop for Inner {
    fn drop(&mut self) {
        crate::release::<Self>();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn large_unions_match_first_occurrence_order_and_keep_logical_equality() -> Res<()> {
        let term = |i: usize| Term::var(&format!("h{i}"), Type::bool());
        for (n, m) in [(1, 95), (80, 15), (80, 16), (96, 129), (512, 512)] {
            let a: Hyps = (0..n).map(term).collect::<Res<Vec<_>>>()?.into();
            for offset in [0, n / 2, n, 2 * n] {
                let b: Hyps = (offset..offset + m).rev().map(term).collect::<Res<Vec<_>>>()?.into();
                let mut expected = a.to_vec();
                for t in b.iter() {
                    if !expected.contains(t) {
                        expected.push(t.clone());
                    }
                }
                let got = union(&a, &b);
                assert_eq!(got.as_ref(), expected.as_slice());
                if expected.len() == n {
                    assert!(Rc::ptr_eq(&got, &a));
                }
                assert!(Rc::ptr_eq(&union(&got, &a), &got));
                assert!(Rc::ptr_eq(&union(&got, &b), &got));
            }
        }
        Ok(())
    }

    #[test]
    fn hypothesis_sets_preserve_order_and_collapse_substitutions() -> Res<()> {
        let p = Term::var("p", Type::bool())?;
        let q = Term::var("q", Type::bool())?;
        let r = Term::var("r", Type::bool())?;
        let basic: Hyps = Rc::new([p.clone(), q.clone()]);
        let sub: Hyps = Rc::new([q.clone(), p.clone()]);
        assert!(Rc::ptr_eq(&union(&basic, &sub), &basic));
        assert!(Rc::ptr_eq(&mapped(&basic, Clone::clone), &basic));
        assert!(Rc::ptr_eq(&without(&basic, &r), &basic));
        let extra: Hyps = Rc::new([q.clone(), r.clone(), p.clone()]);
        let all = union(&basic, &extra);
        assert_eq!(&*all, &[p.clone(), q.clone(), r.clone()]);
        assert_eq!(&*without(&all, &q), &[p.clone(), r.clone()]);
        let left = mapped(&all, |x| if x == &q { p.clone() } else { x.clone() });
        assert_eq!(&*left, &[p.clone(), r.clone()]);
        let right = mapped(&all, |x| if x == &p { r.clone() } else { x.clone() });
        assert_eq!(&*right, &[r, q]);
        assert!(without(&Thm::assume(&p)?.0.hyps, &p).is_empty());
        Ok(())
    }
}
