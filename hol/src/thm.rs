use crate::term::{Kind, Name, Term, Type, SIG};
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
}

#[derive(Debug)]
struct Inner {
    hyps: Vec<Term>,
    concl: Term,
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

fn thm(hyps: Vec<Term>, concl: Term, step: Step) -> Thm {
    Thm(Rc::new(Inner { hyps, concl, step }))
}

fn union(a: &[Term], b: &[Term]) -> Vec<Term> {
    let mut out = a.to_vec();
    for t in b {
        if !out.contains(t) {
            out.push(t.clone());
        }
    }
    out
}

fn without(a: &[Term], t: &Term) -> Vec<Term> {
    a.iter().filter(|h| *h != t).cloned().collect()
}

impl Thm {
    pub fn hyps(&self) -> &[Term] {
        &self.0.hyps
    }

    pub fn concl(&self) -> &Term {
        &self.0.concl
    }

    pub fn step(&self) -> &Step {
        &self.0.step
    }

    pub(crate) fn seal(&self, id: usize) -> Thm {
        thm(self.hyps().to_vec(), self.concl().clone(), Step::Sealed(id))
    }

    pub(crate) fn named(name: &str, concl: &Term) -> Res<Thm> {
        concl.closed()?;
        let mut free = vec![];
        concl.free_vars(&mut free);
        if *concl.ty() != Type::bool() || !free.is_empty() {
            return Err(format!("{name} is not a closed proposition"));
        }
        Ok(thm(vec![], concl.clone(), Step::Named(name.into())))
    }

    pub(crate) fn key(&self) -> *const () {
        Rc::as_ptr(&self.0) as *const ()
    }

    fn sides(&self) -> Res<(&Term, &Term)> {
        self.concl().dest_eq().ok_or_else(|| "expected an equation".into())
    }

    pub fn refl(t: &Term) -> Res<Thm> {
        Ok(thm(vec![], Term::eq(t, t)?, Step::Refl(t.clone())))
    }

    pub fn trans(a: &Thm, b: &Thm) -> Res<Thm> {
        let ((l, m), (n, r)) = (a.sides()?, b.sides()?);
        if m != n {
            return Err("trans: the middle terms differ".into());
        }
        let concl = Term::eq(l, r)?;
        Ok(thm(union(a.hyps(), b.hyps()), concl, Step::Trans(a.clone(), b.clone())))
    }

    pub fn comb(a: &Thm, b: &Thm) -> Res<Thm> {
        let ((f, g), (x, y)) = (a.sides()?, b.sides()?);
        let concl = Term::eq(&Term::app(f, x)?, &Term::app(g, y)?)?;
        Ok(thm(union(a.hyps(), b.hyps()), concl, Step::Comb(a.clone(), b.clone())))
    }

    pub fn abs(x: &Term, a: &Thm) -> Res<Thm> {
        let (l, r) = a.sides()?;
        if a.hyps().iter().any(|h| h.has_free(x)) {
            return Err("abs: the variable is free in a hypothesis".into());
        }
        let concl = Term::eq(&Term::abs(x, l)?, &Term::abs(x, r)?)?;
        Ok(thm(a.hyps().to_vec(), concl, Step::Abs(x.clone(), a.clone())))
    }

    pub fn beta(t: &Term) -> Res<Thm> {
        t.closed()?;
        let Kind::App(f, x) = t.kind() else { return Err("beta: expected a redex".into()) };
        Ok(thm(vec![], Term::eq(t, &f.open(x)?)?, Step::Beta(t.clone())))
    }

    pub fn assume(t: &Term) -> Res<Thm> {
        t.closed()?;
        if *t.ty() != Type::bool() {
            return Err("assume: expected a proposition".into());
        }
        Ok(thm(vec![t.clone()], t.clone(), Step::Assume(t.clone())))
    }

    pub fn eq_mp(a: &Thm, b: &Thm) -> Res<Thm> {
        let (l, r) = a.sides()?;
        if l != b.concl() {
            return Err("eq_mp: the propositions differ".into());
        }
        Ok(thm(union(a.hyps(), b.hyps()), r.clone(), Step::EqMp(a.clone(), b.clone())))
    }

    pub fn deduct(a: &Thm, b: &Thm) -> Res<Thm> {
        let hyps = union(&without(a.hyps(), b.concl()), &without(b.hyps(), a.concl()));
        let concl = Term::eq(a.concl(), b.concl())?;
        Ok(thm(hyps, concl, Step::Deduct(a.clone(), b.clone())))
    }

    pub fn inst_type(map: &[(Name, Type)], a: &Thm) -> Res<Thm> {
        map.iter().try_for_each(|(_, t)| t.check())?;
        let mut hyps = vec![];
        for h in a.hyps() {
            hyps = union(&hyps, &[h.retype(map)]);
        }
        Ok(thm(hyps, a.concl().retype(map), Step::InstType(map.to_vec(), a.clone())))
    }

    pub fn inst(map: &[(Term, Term)], a: &Thm) -> Res<Thm> {
        for (x, t) in map {
            x.closed()?;
            t.closed()?;
            if !matches!(x.kind(), Kind::Var(_)) || x.ty() != t.ty() {
                return Err("inst: bad substitution".into());
            }
        }
        let mut hyps = vec![];
        for h in a.hyps() {
            hyps = union(&hyps, &[h.replace(map)]);
        }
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
    Ok(thm(vec![], concl, Step::Define(name.into())))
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
        thm(vec![], first, Step::TypeAbsRep(name.into())),
        thm(vec![], second, Step::TypeRepAbs(name.into())),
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
    Ok(thm(vec![], concl, Step::Axiom("eta")))
}

pub fn select_axiom() -> Res<Thm> {
    logic("==>")?;
    let a = Type::Var("'a".into());
    let pred = Type::fun(a.clone(), Type::bool());
    let p = Term::var("P", pred.clone())?;
    let x = Term::var("x", a.clone())?;
    let pick = Term::app(&Term::constant("@", Type::fun(pred, a))?, &p)?;
    let concl = apply("==>", &[&Term::app(&p, &x)?, &Term::app(&p, &pick)?])?;
    Ok(thm(vec![], concl, Step::Axiom("select")))
}

pub fn infinity_axiom() -> Res<Thm> {
    logic("ONTO")?;
    let ind = Type::App("ind".into(), Rc::new([]));
    let f = Term::var("f", Type::fun(ind.clone(), ind))?;
    let not_onto = apply("~", &[&apply("ONTO", &[&f])?])?;
    let both = apply("/\\", &[&apply("ONE_ONE", &[&f])?, &not_onto])?;
    let concl = apply("?", &[&Term::abs(&f, &both)?])?;
    Ok(thm(vec![], concl, Step::Axiom("infinity")))
}
