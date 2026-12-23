use crate::arith::{self, dest_numeral, num};
use crate::derive::*;
use crate::Res;
use pel_hol::term::{Term, Type};
use pel_hol::thm::Thm;
use std::cmp::Ordering;

const TERMS: usize = 48;

fn op(name: &str, a: &Term, b: &Term) -> Res<Term> {
    let f = Term::constant(name, Type::fun(num(), Type::fun(num(), num())))?;
    Term::app(&Term::app(&f, a)?, b)
}

fn both(name: &str, a: &Thm, b: &Thm) -> Res<Thm> {
    let f = Term::constant(name, Type::fun(num(), Type::fun(num(), num())))?;
    Thm::comb(&ap_term(&f, a)?, b)
}

fn sum(t: &Term) -> Option<(Term, Term)> {
    dest_binary("+", t)
}

fn times(t: &Term) -> Option<(Term, Term)> {
    dest_binary("*", t)
}

fn swap(a: &Term, b: &Term) -> Res<Thm> {
    arith::with("arith_mult_comm", &[a, b])
}

fn gather(a: &Term, b: &Term, c: &Term) -> Res<Thm> {
    sym(&arith::with("arith_mult_assoc", &[a, b, c])?)
}

fn order(a: &Term, b: &Term) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    crate::syntax::show(a).cmp(&crate::syntax::show(b))
}

fn then(first: Thm, next: impl FnOnce(&Term) -> Res<Thm>) -> Res<Thm> {
    let next = next(&rhs(&first)?)?;
    Thm::trans(&first, &next)
}

fn under(a: &Term, th: &Thm) -> Res<Thm> {
    both("*", &Thm::refl(a)?, th)
}

fn flip(a: &Term, rest: &Term) -> Res<Thm> {
    let Some((b, c)) = times(rest) else { return swap(a, rest) };
    let left = arith::with("arith_mult_assoc", &[a, &b, &c])?;
    let turned = both("*", &swap(a, &b)?, &Thm::refl(&c)?)?;
    Thm::trans(&Thm::trans(&left, &turned)?, &gather(&b, a, &c)?)
}

fn insert(a: &Term, rest: &Term) -> Res<Thm> {
    let first = times(rest).map_or_else(|| rest.clone(), |(b, _)| b);
    if order(a, &first) != Ordering::Greater {
        return Thm::refl(&op("*", a, rest)?);
    }
    let turned = flip(a, rest)?;
    match times(rest) {
        Some((b, c)) => Thm::trans(&turned, &under(&b, &insert(a, &c)?)?),
        None => Ok(turned),
    }
}

fn merge(a: &Term, b: &Term) -> Res<Thm> {
    let Some((x, rest)) = times(a) else { return insert(a, b) };
    let inner = merge(&rest, b)?;
    let whole = Thm::trans(&gather(&x, &rest, b)?, &under(&x, &inner)?)?;
    then(whole, |_| insert(&x, &rhs(&inner)?))
}

fn scaled(t: &Term) -> Option<(Term, Term)> {
    times(t).filter(|(k, _)| dest_numeral(k).is_some())
}

fn numeral(a: &Term, b: &Term) -> Res<Thm> {
    arith::eval(&op("*", a, b)?)?.ok_or_else(|| "ring: a product of numbers".into())
}

fn monomial(a: &Term, b: &Term) -> Res<Thm> {
    if dest_numeral(a).is_some() {
        if dest_numeral(b).is_some() {
            return numeral(a, b);
        }
        return match scaled(b) {
            Some((k, m)) => {
                let left = arith::with("arith_mult_assoc", &[a, &k, &m])?;
                Thm::trans(&left, &both("*", &numeral(a, &k)?, &Thm::refl(&m)?)?)
            }
            None => Thm::refl(&op("*", a, b)?),
        };
    }
    if dest_numeral(b).is_some() {
        return then(swap(a, b)?, |_| monomial(b, a));
    }
    if let Some((k, m)) = scaled(a) {
        let inner = monomial(&m, b)?;
        let whole = Thm::trans(&gather(&k, &m, b)?, &under(&k, &inner)?)?;
        return then(whole, |_| monomial(&k, &rhs(&inner)?));
    }
    if scaled(b).is_some() {
        return then(swap(a, b)?, |_| monomial(b, a));
    }
    merge(a, b)
}

fn spread(a: &Term, b: &Term, room: &mut usize) -> Res<Thm> {
    if let Some((u, v)) = sum(b) {
        let parts = both("+", &spread(a, &u, room)?, &spread(a, &v, room)?)?;
        return Thm::trans(&arith::with("arith_mult_add", &[a, &u, &v])?, &parts);
    }
    if sum(a).is_some() {
        return then(swap(a, b)?, |_| spread(b, a, room));
    }
    *room = room.checked_sub(1).ok_or("ring: too many terms")?;
    monomial(a, b)
}

const DEPTH: usize = 3;

struct Scope<'a> {
    room: usize,
    depth: usize,
    names: &'a [(Term, Thm)],
}

pub fn normal(t: &Term) -> Res<Thm> {
    normal_in(t, &mut Scope { room: TERMS, depth: 0, names: &[] })
}

fn normal_in(t: &Term, scope: &mut Scope) -> Res<Thm> {
    if let Some((a, b)) = sum(t) {
        return both("+", &normal_in(&a, scope)?, &normal_in(&b, scope)?);
    }
    if let Some((a, b)) = times(t) {
        let inner = both("*", &normal_in(&a, scope)?, &normal_in(&b, scope)?)?;
        let (a, b) = times(&rhs(&inner)?).ok_or("ring: not a product")?;
        return Thm::trans(&inner, &spread(&a, &b, &mut scope.room)?);
    }
    let found = scope.names.iter().find(|(x, _)| x == t);
    let Some((_, th)) = found.filter(|_| scope.depth > 0) else { return Thm::refl(t) };
    scope.depth -= 1;
    let out = then(th.clone(), |t| normal_in(t, scope));
    scope.depth += 1;
    out
}

fn composed(t: &Term) -> bool {
    sum(t).is_some() || times(t).is_some()
}

fn plain(t: &Term) -> bool {
    dest_numeral(t).is_none()
}

fn atoms(t: &Term, out: &mut Vec<Term>) {
    match sum(t).or_else(|| times(t)) {
        Some((a, b)) => {
            atoms(&a, out);
            atoms(&b, out);
        }
        None if plain(t) => out.push(t.clone()),
        None => {}
    }
}

fn names(facts: &[Thm], wanted: &[Term]) -> Res<Vec<(Term, Thm)>> {
    let mut out: Vec<(Term, Thm)> = vec![];
    for th in facts {
        let Some((l, r)) = th.concl().dest_eq().map(|(l, r)| (l.clone(), r.clone())) else { continue };
        for (x, t, turned) in [(&l, &r, false), (&r, &l, true)] {
            let known = composed(t) || !plain(t) || order(t, x) == Ordering::Less;
            if !wanted.contains(x) || composed(x) || !plain(x) || !known || out.iter().any(|(y, _)| y == x) {
                continue;
            }
            let mut inner = vec![];
            atoms(t, &mut inner);
            if !inner.contains(x) {
                out.push((x.clone(), if turned { sym(th)? } else { th.clone() }));
            }
        }
    }
    Ok(out)
}

pub fn deep(t: &Term) -> bool {
    times(t).is_some_and(|(a, b)| plain(&a) && plain(&b) && (composed(&a) || composed(&b)))
}

pub fn equations(products: &[Term], facts: &[Thm]) -> Res<Vec<Thm>> {
    let mut wanted = vec![];
    products.iter().for_each(|t| atoms(t, &mut wanted));
    let names = names(facts, &wanted)?;
    if names.is_empty() && !products.iter().any(deep) {
        return Ok(vec![]);
    }
    let mut out: Vec<Thm> = vec![];
    for t in products.iter().take(TERMS) {
        for names in [&[], &names[..]] {
            let Ok(th) = normal_in(t, &mut Scope { room: TERMS, depth: DEPTH, names }) else { continue };
            if rhs(&th)? != *t && !out.iter().any(|o| o.concl() == th.concl()) {
                out.push(th);
            }
        }
    }
    Ok(out)
}

pub fn prove(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    let (l, r) = goal.dest_eq().ok_or("ring: not an equation")?;
    let mut wanted = vec![];
    atoms(l, &mut wanted);
    atoms(r, &mut wanted);
    let names = names(facts, &wanted)?;
    let side = |t: &Term| normal_in(t, &mut Scope { room: 4 * TERMS, depth: DEPTH, names: &names });
    let (a, b) = (side(l)?, side(r)?);
    let same = arith::decide(&Term::eq(&rhs(&a)?, &rhs(&b)?)?, &[])?;
    Thm::trans(&Thm::trans(&a, &same)?, &sym(&b)?)
}
