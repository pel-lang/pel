use crate::syntax::{is_const, strip_app, term};
use crate::Res;
use pel_hol::term::{Kind, Name, Term, Type};
use pel_hol::thm::{eta_axiom, logic, select_axiom, Thm};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;

thread_local! {
    static COUNT: Cell<usize> = const { Cell::new(0) };
    static CACHE: RefCell<HashMap<&'static str, Thm>> = RefCell::new(HashMap::new());
}

pub(crate) fn counter() -> usize {
    COUNT.get()
}

pub(crate) fn advance(n: usize) {
    COUNT.set(COUNT.get() + n);
}

pub(crate) fn reserve_names(n: usize) -> usize {
    COUNT.with(|c| {
        if c.get() == 0 {
            if let Some(v) = std::env::var("PEL_COUNT").ok().and_then(|v| v.parse().ok()) {
                c.set(v);
            }
        }
        c.replace(c.get() + n)
    })
}

pub(crate) fn numbered(hint: &str, n: usize) -> String {
    let base = hint.split('%').next().unwrap_or("x");
    format!("{base}%{n}")
}

pub fn fresh_name(hint: &str) -> String {
    numbered(hint, reserve_names(1) + 1)
}

pub fn fresh(hint: &str, ty: &Type) -> Res<Term> {
    Term::var(&fresh_name(hint), ty.clone())
}

fn cached(name: &'static str, make: impl FnOnce() -> Res<Thm>) -> Res<Thm> {
    if let Some(t) = CACHE.with(|c| c.borrow().get(name).cloned()) {
        return Ok(t);
    }
    let t = pel_hol::trace::seal(&make()?)?;
    CACHE.with(|c| c.borrow_mut().insert(name, t.clone()));
    Ok(t)
}

pub fn bvar(name: &str) -> Res<Term> {
    Term::var(name, Type::bool())
}

pub fn unary(op: &str, a: &Term) -> Res<Term> {
    Term::app(&Term::constant(op, Type::fun(a.ty().clone(), Type::bool()))?, a)
}

pub fn binary(op: &str, a: &Term, b: &Term) -> Res<Term> {
    let ty = Type::fun(a.ty().clone(), Type::fun(b.ty().clone(), Type::bool()));
    Term::app(&Term::app(&Term::constant(op, ty)?, a)?, b)
}

pub fn quant(op: &str, x: &Term, body: &Term) -> Res<Term> {
    unary(op, &Term::abs(x, body)?)
}

pub fn select(x: &Term, body: &Term) -> Res<Term> {
    let f = Term::abs(x, body)?;
    Term::app(&Term::constant("@", Type::fun(f.ty().clone(), x.ty().clone()))?, &f)
}

pub fn dest_unary(op: &str, t: &Term) -> Option<Term> {
    match t.kind() {
        Kind::App(f, x) if is_const(f, op) => Some(x.clone()),
        _ => None,
    }
}

pub fn dest_binary(op: &str, t: &Term) -> Option<(Term, Term)> {
    match t.kind() {
        Kind::App(f, b) => dest_unary(op, f).map(|a| (a, b.clone())),
        _ => None,
    }
}

fn binder(op: &str, t: &Term) -> Option<(Term, Term)> {
    let f = dest_unary(op, t)?;
    let Kind::Abs(hint, _) = f.kind() else { return None };
    let x = fresh(hint, f.ty().dest_fun()?.0).ok()?;
    Some((x, f))
}

pub fn open_quant(op: &str, t: &Term) -> Option<(Term, Term)> {
    let (x, f) = binder(op, t)?;
    let body = f.open(&x).ok()?;
    Some((x, body))
}

pub fn beta_conv(t: &Term) -> Res<Thm> {
    Thm::beta(t)
}

pub fn rhs(th: &Thm) -> Res<Term> {
    th.dest_eq().map(|p| p.1.clone()).ok_or_else(|| "expected an equation".into())
}

pub fn sym(th: &Thm) -> Res<Thm> {
    if matches!(th.step(), pel_hol::thm::Step::Refl(_)) {
        return Ok(th.clone());
    }
    if !crate::request::search().open {
        return symmetric(th);
    }
    thread_local! {
        static SWAPS: RefCell<pel_hol::term::FxMap<Type, (Term, Term, Thm)>> = Default::default();
    }
    let (a, b) = th.dest_eq().ok_or("sym: expected an equation")?;
    let ty = a.ty();
    let saved = SWAPS.with_borrow(|m| m.get(ty).cloned());
    let (x, y, schema) = match saved {
        Some(s) => s,
        None if SWAPS.with_borrow(|m| m.len() >= 128) => return symmetric(th),
        None => {
            let x = Term::var("x", ty.clone())?;
            let y = Term::var("y", ty.clone())?;
            let premise = Thm::assume(&binary("=", &x, &y)?)?;
            let schema = pel_hol::trace::seal(&symmetric(&premise)?)?;
            let entry = (x, y, schema);
            SWAPS.with_borrow_mut(|m| m.insert(ty.clone(), entry.clone()));
            entry
        }
    };
    use_schema(&schema, &[(x, a.clone()), (y, b.clone())], &[th])
}

fn symmetric(th: &Thm) -> Res<Thm> {
    let (l, _) = th.concl().dest_eq().ok_or("sym: expected an equation")?;
    let Kind::App(f, _) = th.concl().kind() else { return Err("sym".into()) };
    let Kind::App(eq, _) = f.kind() else { return Err("sym".into()) };
    let same = Thm::refl(l)?;
    let swap = Thm::comb(&Thm::comb(&Thm::refl(eq)?, th)?, &same)?;
    Thm::eq_mp(&swap, &same)
}

pub fn ap_term(f: &Term, th: &Thm) -> Res<Thm> {
    Thm::comb(&Thm::refl(f)?, th)
}

pub fn ap_thm(th: &Thm, x: &Term) -> Res<Thm> {
    Thm::comb(th, &Thm::refl(x)?)
}

pub fn instance(def: &Thm, ty: &Type) -> Res<Thm> {
    let (c, _) = def.concl().dest_eq().ok_or("expected a definition")?;
    let mut map = vec![];
    if !c.ty().matches(ty, &mut map) {
        return Err("bad type instance".into());
    }
    Thm::inst_type(&map, def)
}

pub fn unfold_app(t: &Term, def: &Thm) -> Res<Thm> {
    let (head, args) = strip_app(t);
    let mut th = instance(def, head.ty())?;
    for a in &args {
        th = ap_thm(&th, a)?;
        let r = rhs(&th)?;
        if let Kind::App(f, _) = r.kind() {
            if let Kind::Abs(..) = f.kind() {
                th = Thm::trans(&th, &Thm::beta(&r)?)?;
            }
        }
    }
    Ok(th)
}

fn unfold(t: &Term) -> Res<Thm> {
    let (head, _) = strip_app(t);
    let Kind::Const(n) = head.kind() else { return Err("expected a constant".into()) };
    unfold_app(t, &logic(n)?)
}

pub fn truth() -> Res<Thm> {
    cached("truth", || {
        let def = logic("T")?;
        let (l, _) = rhs(&def)?.dest_eq().map(|(a, b)| (a.clone(), b.clone())).ok_or("T")?;
        Thm::eq_mp(&sym(&def)?, &Thm::refl(&l)?)
    })
}

pub fn eqt_intro(th: &Thm) -> Res<Thm> {
    Thm::deduct(th, &truth()?)
}

pub fn eqt_elim(th: &Thm) -> Res<Thm> {
    Thm::eq_mp(&sym(th)?, &truth()?)
}

pub fn prove_hyp(a: &Thm, b: &Thm) -> Res<Thm> {
    if crate::request::search().open && matches!(a.step(), pel_hol::thm::Step::Assume(_)) {
        return Ok(b.clone());
    }
    match b.hyps().contains(a.concl()) {
        true => Thm::eq_mp(&Thm::deduct(a, b)?, a),
        false => Ok(b.clone()),
    }
}

fn use_schema(schema: &Thm, map: &[(Term, Term)], premises: &[&Thm]) -> Res<Thm> {
    let mut th = Thm::inst(map, schema)?;
    for p in premises {
        th = prove_hyp(p, &th)?;
    }
    Ok(th)
}

pub fn conj(a: &Thm, b: &Thm) -> Res<Thm> {
    let schema = cached("conj", || {
        let (p, q) = (bvar("p")?, bvar("q")?);
        let ty = Type::fun(Type::bool(), Type::fun(Type::bool(), Type::bool()));
        let f = Term::var("f", ty)?;
        let (tp, tq) = (eqt_intro(&Thm::assume(&p)?)?, eqt_intro(&Thm::assume(&q)?)?);
        let body = Thm::comb(&Thm::comb(&Thm::refl(&f)?, &tp)?, &tq)?;
        Thm::eq_mp(&sym(&unfold(&binary("/\\", &p, &q)?)?)?, &Thm::abs(&f, &body)?)
    })?;
    let map = [(bvar("p")?, a.concl().clone()), (bvar("q")?, b.concl().clone())];
    use_schema(&schema, &map, &[a, b])
}

fn project(first: bool) -> Res<Thm> {
    let (p, q) = (bvar("p")?, bvar("q")?);
    let both = binary("/\\", &p, &q)?;
    let eq = Thm::eq_mp(&unfold(&both)?, &Thm::assume(&both)?)?;
    let pick = Term::abs(&p, &Term::abs(&q, if first { &p } else { &q })?)?;
    let applied = ap_thm(&eq, &pick)?;
    eqt_elim(&beta_both(&applied)?)
}

fn beta_both(th: &Thm) -> Res<Thm> {
    let (l, r) = th.concl().dest_eq().ok_or("expected an equation")?;
    let (bl, br) = (beta_norm(l)?, beta_norm(r)?);
    Thm::trans(&Thm::trans(&sym(&bl)?, th)?, &br)
}

pub fn beta_norm(t: &Term) -> Res<Thm> {
    if !t.has_redex() {
        return Thm::refl(t);
    }
    match t.kind() {
        Kind::App(f, x) => {
            if crate::request::search().open && !f.has_redex() && !x.has_redex() {
                let step = Thm::beta(t)?;
                let result = rhs(&step)?;
                return if result.has_redex() { Thm::trans(&step, &beta_norm(&result)?) } else { Ok(step) };
            }
            let th = Thm::comb(&beta_norm(f)?, &beta_norm(x)?)?;
            let r = rhs(&th)?;
            match r.kind() {
                Kind::App(f, _) if matches!(f.kind(), Kind::Abs(..)) => {
                    let step = Thm::beta(&r)?;
                    let rest = beta_norm(&rhs(&step)?)?;
                    Thm::trans(&th, &Thm::trans(&step, &rest)?)
                }
                _ => Ok(th),
            }
        }
        Kind::Abs(hint, _) => {
            let arg = t.ty().dest_fun().ok_or("bad abstraction")?.0;
            let x = fresh(hint, arg)?;
            Thm::abs(&x, &beta_norm(&t.open(&x)?)?)
        }
        _ => Thm::refl(t),
    }
}

pub fn beta_rule(th: &Thm) -> Res<Thm> {
    if !th.concl().has_redex() {
        return Ok(th.clone());
    }
    Thm::eq_mp(&beta_norm(th.concl())?, th)
}

pub fn conjunct1(th: &Thm) -> Res<Thm> {
    let (a, b) = dest_binary("/\\", th.concl()).ok_or("expected a conjunction")?;
    let schema = cached("conjunct1", || project(true))?;
    use_schema(&schema, &[(bvar("p")?, a), (bvar("q")?, b)], &[th])
}

pub fn conjunct2(th: &Thm) -> Res<Thm> {
    let (a, b) = dest_binary("/\\", th.concl()).ok_or("expected a conjunction")?;
    let schema = cached("conjunct2", || project(false))?;
    use_schema(&schema, &[(bvar("p")?, a), (bvar("q")?, b)], &[th])
}

pub fn conjuncts(th: &Thm) -> Res<Vec<Thm>> {
    if dest_binary("/\\", th.concl()).is_none() {
        return Ok(vec![th.clone()]);
    }
    let mut out = conjuncts(&conjunct1(th)?)?;
    out.extend(conjuncts(&conjunct2(th)?)?);
    Ok(out)
}

pub fn mp(imp: &Thm, th: &Thm) -> Res<Thm> {
    let (a, b) = dest_binary("==>", imp.concl()).ok_or("mp: expected an implication")?;
    if a != *th.concl() {
        return Err("mp: the antecedent does not match".into());
    }
    let schema = cached("mp", || {
        let (p, q) = (bvar("p")?, bvar("q")?);
        let pq = binary("==>", &p, &q)?;
        let eq = Thm::eq_mp(&unfold(&pq)?, &Thm::assume(&pq)?)?;
        conjunct2(&Thm::eq_mp(&sym(&eq)?, &Thm::assume(&p)?)?)
    })?;
    use_schema(&schema, &[(bvar("p")?, a), (bvar("q")?, b)], &[imp, th])
}

pub fn disch(a: &Term, th: &Thm) -> Res<Thm> {
    let both = conj(&Thm::assume(a)?, th)?;
    let back = conjunct1(&Thm::assume(both.concl())?)?;
    let eq = Thm::deduct(&both, &back)?;
    if crate::request::search().open {
        let schema = cached("disch", || sym(&unfold(&binary("==>", &bvar("p")?, &bvar("q")?)?)?))?;
        let rule = Thm::inst(&[(bvar("p")?, a.clone()), (bvar("q")?, th.concl().clone())], &schema)?;
        return Thm::eq_mp(&rule, &eq);
    }
    Thm::eq_mp(&sym(&unfold(&binary("==>", a, th.concl())?)?)?, &eq)
}

pub fn undisch(th: &Thm) -> Res<Thm> {
    let (a, _) = dest_binary("==>", th.concl()).ok_or("undisch: expected an implication")?;
    mp(th, &Thm::assume(&a)?)
}

pub fn gen(x: &Term, th: &Thm) -> Res<Thm> {
    let eq = Thm::abs(x, &eqt_intro(th)?)?;
    if crate::request::search().open {
        thread_local! {
            static GENERAL: RefCell<pel_hol::term::FxMap<Type, (Term, Thm)>> = Default::default();
        }
        let (predicate, _) = eq.dest_eq().ok_or("gen: expected predicate equality")?;
        let saved = GENERAL.with_borrow(|m| m.get(x.ty()).cloned());
        let (p, schema) = match saved {
            Some(pair) => pair,
            None => {
                let p = Term::var("P", predicate.ty().clone())?;
                let rule = pel_hol::trace::seal(&sym(&unfold(&unary("!", &p)?)?)?)?;
                let entry = (p, rule);
                GENERAL.with_borrow_mut(|m| {
                    if m.len() < 128 {
                        m.insert(x.ty().clone(), entry.clone());
                    }
                });
                entry
            }
        };
        return Thm::eq_mp(&Thm::inst(&[(p, predicate.clone())], &schema)?, &eq);
    }
    Thm::eq_mp(&sym(&unfold(&quant("!", x, th.concl())?)?)?, &eq)
}

pub fn spec(t: &Term, th: &Thm) -> Res<Thm> {
    thread_local! {
        static SCHEMAS: RefCell<pel_hol::term::FxMap<Type, (Term, Term, Thm)>> = Default::default();
    }
    let f = dest_unary("!", th.concl()).ok_or("spec: expected a universal statement")?;
    let (a, _) = f.ty().dest_fun().ok_or("spec: expected a predicate")?;
    if a != t.ty() {
        return Err("spec: wrong argument type".into());
    }
    let saved = SCHEMAS.with_borrow(|m| m.get(a).cloned());
    let (predicate, argument, schema) = match saved {
        Some(s) => s,
        None if SCHEMAS.with_borrow(|m| m.len() >= 128) => return specialize(t, th),
        None => {
            let p = Term::var("P", f.ty().clone())?;
            let x = Term::var("x", a.clone())?;
            let assumed = Thm::assume(&unary("!", &p)?)?;
            let schema = pel_hol::trace::seal(&specialize(&x, &assumed)?)?;
            let entry = (p, x, schema);
            SCHEMAS.with_borrow_mut(|m| m.insert(a.clone(), entry.clone()));
            entry
        }
    };
    let beta = matches!(f.kind(), Kind::Abs(..));
    let at = use_schema(&schema, &[(predicate, f), (argument, t.clone())], &[th])?;
    if beta {
        Thm::eq_mp(&Thm::beta(at.concl())?, &at)
    } else {
        Ok(at)
    }
}

fn specialize(t: &Term, th: &Thm) -> Res<Thm> {
    let f = dest_unary("!", th.concl()).ok_or("spec: expected a universal statement")?;
    let eq = Thm::eq_mp(&unfold(th.concl())?, th)?;
    let at = ap_thm(&eq, t)?;
    let (l, r) = at.concl().dest_eq().ok_or("spec")?;
    let at = Thm::trans(&at, &Thm::beta(r)?)?;
    let at = match f.kind() {
        Kind::Abs(..) => Thm::trans(&sym(&Thm::beta(l)?)?, &at)?,
        _ => at,
    };
    eqt_elim(&at)
}

pub fn spec_all(th: &Thm) -> Res<(Vec<Term>, Thm)> {
    let (mut vars, mut th) = (vec![], th.clone());
    while let Some((x, _)) = binder("!", th.concl()) {
        th = spec(&x, &th)?;
        vars.push(x);
    }
    Ok((vars, th))
}

pub fn gen_all(vars: &[Term], th: &Thm) -> Res<Thm> {
    vars.iter().rev().try_fold(th.clone(), |th, x| gen(x, &th))
}

pub fn gen_free(th: &Thm) -> Res<Thm> {
    let mut vars = vec![];
    th.concl().free_vars(&mut vars);
    vars.retain(|v| !th.hyps().iter().any(|h| h.has_free(v)));
    gen_all(&vars, th)
}

fn poly(f: &Term) -> Res<(Vec<(Name, Type)>, Type, Term)> {
    let ty = f.ty().dest_fun().ok_or("expected a predicate")?.0.clone();
    Ok((vec![("'a".into(), ty.clone())], ty.clone(), Term::var("P", Type::fun(ty, Type::bool()))?))
}

pub fn exists(goal: &Term, t: &Term, th: &Thm) -> Res<Thm> {
    let f = dest_unary("?", goal).ok_or("exists: expected an existential goal")?;
    let schema = cached("exists", || {
        let a = Type::Var("'a".into());
        let p = Term::var("P", Type::fun(a.clone(), Type::bool()))?;
        let (x, q) = (Term::var("x", a)?, bvar("q")?);
        let px = Term::app(&p, &x)?;
        let each = quant("!", &x, &binary("==>", &px, &q)?)?;
        let got = mp(&spec(&x, &Thm::assume(&each)?)?, &Thm::assume(&px)?)?;
        let all = gen(&q, &disch(&each, &got)?)?;
        Thm::eq_mp(&sym(&unfold(&unary("?", &p)?)?)?, &all)
    })?;
    let (types, ty, p) = poly(&f)?;
    let schema = Thm::inst_type(&types, &schema)?;
    let applied = Term::app(&f, t)?;
    let th = match f.kind() {
        Kind::Abs(..) if applied != *th.concl() => Thm::eq_mp(&sym(&Thm::beta(&applied)?)?, th)?,
        _ => th.clone(),
    };
    use_schema(&schema, &[(p, f), (Term::var("x", ty)?, t.clone())], &[&th])
}

pub fn choose(x: &Term, ex: &Thm, th: &Thm) -> Res<Thm> {
    let f = dest_unary("?", ex.concl()).ok_or("choose: expected an existential theorem")?;
    let all = Thm::eq_mp(&unfold(ex.concl())?, ex)?;
    let at = spec(th.concl(), &all)?;
    let px = Term::app(&f, x)?;
    let th = match f.kind() {
        Kind::Abs(..) => prove_hyp(&Thm::eq_mp(&Thm::beta(&px)?, &Thm::assume(&px)?)?, th)?,
        _ => th.clone(),
    };
    mp(&at, &gen(x, &disch(&px, &th)?)?)
}

pub fn disj1(th: &Thm, b: &Term) -> Res<Thm> {
    disj(th.concl(), b, th, true)
}

pub fn disj2(a: &Term, th: &Thm) -> Res<Thm> {
    disj(a, th.concl(), th, false)
}

fn disj(a: &Term, b: &Term, th: &Thm, left: bool) -> Res<Thm> {
    let schema = cached(if left { "disj1" } else { "disj2" }, || {
        let (p, q, r) = (bvar("p")?, bvar("q")?, bvar("r")?);
        let (pr, qr) = (binary("==>", &p, &r)?, binary("==>", &q, &r)?);
        let got = match left {
            true => mp(&Thm::assume(&pr)?, &Thm::assume(&p)?)?,
            false => mp(&Thm::assume(&qr)?, &Thm::assume(&q)?)?,
        };
        let all = gen(&r, &disch(&pr, &disch(&qr, &got)?)?)?;
        Thm::eq_mp(&sym(&unfold(&binary("\\/", &p, &q)?)?)?, &all)
    })?;
    use_schema(&schema, &[(bvar("p")?, a.clone()), (bvar("q")?, b.clone())], &[th])
}

pub fn disj_cases(or: &Thm, left: &Thm, right: &Thm) -> Res<Thm> {
    let (a, b) = dest_binary("\\/", or.concl()).ok_or("expected a disjunction")?;
    let all = Thm::eq_mp(&unfold(or.concl())?, or)?;
    let at = spec(left.concl(), &all)?;
    mp(&mp(&at, &disch(&a, left)?)?, &disch(&b, right)?)
}

pub fn not_elim(th: &Thm) -> Res<Thm> {
    Thm::eq_mp(&unfold(th.concl())?, th)
}

pub fn not_intro(th: &Thm) -> Res<Thm> {
    let (a, _) = dest_binary("==>", th.concl()).ok_or("not_intro: expected p ==> F")?;
    Thm::eq_mp(&sym(&unfold(&unary("~", &a)?)?)?, th)
}

pub fn contr(t: &Term, th: &Thm) -> Res<Thm> {
    spec(t, &Thm::eq_mp(&logic("F")?, th)?)
}

pub fn eqf_intro(th: &Thm) -> Res<Thm> {
    let a = dest_unary("~", th.concl()).ok_or("eqf_intro: expected a negation")?;
    let no = undisch(&not_elim(th)?)?;
    Thm::deduct(&contr(&a, &Thm::assume(no.concl())?)?, &no).and_then(|e| sym_if(&e, &a))
}

fn sym_if(e: &Thm, left: &Term) -> Res<Thm> {
    match e.concl().dest_eq() {
        Some((l, _)) if l == left => Ok(e.clone()),
        _ => sym(e),
    }
}

pub fn imp_antisym(a: &Thm, b: &Thm) -> Res<Thm> {
    Thm::deduct(&undisch(b)?, &undisch(a)?)
}

pub fn eq_imp(th: &Thm) -> Res<(Thm, Thm)> {
    let (l, r) = th.concl().dest_eq().ok_or("expected an equivalence")?;
    let there = disch(l, &Thm::eq_mp(th, &Thm::assume(l)?)?)?;
    let back = disch(r, &Thm::eq_mp(&sym(th)?, &Thm::assume(r)?)?)?;
    Ok((there, back))
}

pub fn select_rule(th: &Thm) -> Res<Thm> {
    let f = dest_unary("?", th.concl()).ok_or("select: expected an existential theorem")?;
    let (types, ty, p) = poly(&f)?;
    let x = fresh("x", &ty)?;
    let axiom = Thm::inst_type(&types, &select_axiom()?)?;
    let axiom = Thm::inst(&[(p, f.clone()), (Term::var("x", ty)?, x.clone())], &axiom)?;
    let got = undisch(&axiom)?;
    let px = Term::app(&f, &x)?;
    let got = match f.kind() {
        Kind::Abs(..) => {
            let reduced = rhs(&Thm::beta(&px)?)?;
            let back = Thm::eq_mp(&sym(&Thm::beta(&px)?)?, &Thm::assume(&reduced)?)?;
            let got = prove_hyp(&back, &got)?;
            Thm::eq_mp(&Thm::beta(got.concl())?, &got)?
        }
        _ => got,
    };
    choose(&x, th, &got)
}

pub fn eta(t: &Term) -> Res<Thm> {
    let (a, b) = t.ty().dest_fun().ok_or("eta: expected a function")?;
    let map = [("'a".into(), a.clone()), ("'b".into(), b.clone())];
    let axiom = Thm::inst_type(&map, &eta_axiom()?)?;
    Thm::inst(&[(Term::var("f", t.ty().clone())?, t.clone())], &axiom)
}

pub fn ext(x: &Term, th: &Thm) -> Res<Thm> {
    let (l, r) = th.concl().dest_eq().ok_or("ext: expected an equation")?;
    let (Kind::App(f, _), Kind::App(g, _)) = (l.kind(), r.kind()) else {
        return Err("ext: expected applications".into());
    };
    if f.has_free(x) || g.has_free(x) {
        return Err("ext: the variable occurs in a function".into());
    }
    Thm::trans(&Thm::trans(&sym(&eta(f)?)?, &Thm::abs(x, th)?)?, &eta(g)?)
}

pub fn excluded_middle() -> Res<Thm> {
    cached("excluded_middle", || {
        let (t, x) = (bvar("t")?, bvar("x")?);
        let (tt, ff) = (term("T")?, term("F")?);
        let goal = term("t \\/ ~t")?;
        let side = |c: &Term| -> Res<(Term, Thm)> {
            let body = binary("\\/", &Term::eq(&x, c)?, &t)?;
            let ex = quant("?", &x, &body)?;
            let here = disj1(&Thm::refl(c)?, &t)?;
            let got = select_rule(&exists(&ex, c, &here)?)?;
            Ok((select(&x, &body)?, got))
        };
        let ((a, pa), (b, pb)) = (side(&ff)?, side(&tt)?);
        let yes = disj1(&Thm::assume(&t)?, &unary("~", &t)?)?;
        let (af, bt) = (Term::eq(&a, &ff)?, Term::eq(&b, &tt)?);
        let one = |c: &Term| -> Res<Thm> {
            let body = binary("\\/", &Term::eq(&x, c)?, &t)?;
            eqt_intro(&disj2(&Term::eq(&x, c)?, &Thm::assume(&t)?)?).map(|e| (body, e)).map(|p| p.1)
        };
        let same = Thm::trans(&one(&ff)?, &sym(&one(&tt)?)?)?;
        let fun = Thm::abs(&x, &same)?;
        let Kind::App(pick, _) = a.kind() else { return Err("select".into()) };
        let ab = ap_term(pick, &fun)?;
        let f_is_t = Thm::trans(
            &Thm::trans(&sym(&Thm::assume(&af)?)?, &ab)?,
            &Thm::assume(&bt)?,
        )?;
        let no = not_intro(&disch(&t, &eqt_elim(&f_is_t)?)?)?;
        let no = disj2(&t, &no)?;
        let inner = disj_cases(&pb, &no, &yes)?;
        let done = disj_cases(&pa, &inner, &yes)?;
        match *done.concl() == goal && done.hyps().is_empty() {
            true => Ok(done),
            false => Err("excluded middle failed".into()),
        }
    })
}

pub fn em(t: &Term) -> Res<Thm> {
    Thm::inst(&[(bvar("t")?, t.clone())], &excluded_middle()?)
}

pub fn ccontr(t: &Term, th: &Thm) -> Res<Thm> {
    let no = unary("~", t)?;
    disj_cases(&em(t)?, &Thm::assume(t)?, &contr(t, th)?).and_then(|r| match r.hyps().contains(&no) {
        true => Err("ccontr failed".into()),
        false => Ok(r),
    })
}

pub fn bool_cases(t: &Term) -> Res<Thm> {
    let (tt, ff) = (term("T")?, term("F")?);
    let (is_t, is_f) = (Term::eq(t, &tt)?, Term::eq(t, &ff)?);
    let yes = disj1(&eqt_intro(&Thm::assume(t)?)?, &is_f)?;
    let no = disj2(&is_t, &eqf_intro(&Thm::assume(&unary("~", t)?)?)?)?;
    disj_cases(&em(t)?, &yes, &no)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specialization_preserves_bound_variables_and_live_assumptions() -> Res<()> {
        logic("!")?;
        for ty in [Type::bool(), Type::Var("'a".into()), Type::fun(Type::bool(), Type::bool()), Type::bool()] {
            let x = Term::var("x", ty.clone())?;
            let y = Term::var("y", ty.clone())?;
            let predicate = Term::var("P", Type::fun(ty.clone(), Type::bool()))?;
            let opaque = Thm::assume(&unary("!", &predicate)?)?;
            let at = spec(&x, &opaque)?;
            assert_eq!(at.statement(), specialize(&x, &opaque)?.statement());
            assert_eq!(at.concl(), &Term::app(&predicate, &x)?);
            assert_eq!(at.hyps(), &[opaque.concl().clone()]);
            let claim = quant("!", &x, &quant("!", &y, &Term::eq(&x, &y)?)?)?;
            let assumed = Thm::assume(&claim)?;
            let outer = spec(&y, &assumed)?;
            assert_eq!(outer.statement(), specialize(&y, &assumed)?.statement());
            let inner = spec(&x, &outer)?;
            assert_eq!(inner.concl(), &Term::eq(&y, &x)?);
            assert_eq!(inner.hyps(), &[claim]);
            assert!(spec(&predicate, &opaque).is_err());
            assert!(spec(&x, &inner).is_err());
        }
        Ok(())
    }
}
