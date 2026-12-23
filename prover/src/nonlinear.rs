use crate::arith::{self, dest_numeral};
use crate::derive::*;
use crate::Res;
use pel_hol::term::{Kind, Term, Type};
use pel_hol::thm::Thm;

const PRODUCTS: usize = 6;
const BOUNDS: usize = 2;
const LARGE: u128 = 1 << 62;
const TRIES: usize = 4;

fn walk(t: &Term, f: &mut dyn FnMut(&Term)) {
    f(t);
    match t.kind() {
        Kind::App(a, b) => {
            walk(a, f);
            walk(b, f);
        }
        Kind::Abs(_, b) => walk(b, f),
        _ => {}
    }
}

fn numerals(t: &Term, out: &mut Vec<u128>) {
    if let Some(n) = dest_numeral(t) {
        if !out.contains(&n) {
            out.push(n);
        }
        return;
    }
    if let Kind::App(a, b) = t.kind() {
        numerals(a, out);
        numerals(b, out);
    }
}

fn product(t: &Term) -> Option<(Term, Term)> {
    dest_binary("*", t).filter(|(a, b)| dest_numeral(a).is_none() && dest_numeral(b).is_none() && t.is_closed())
}

pub fn products(terms: &[&Term]) -> Vec<Term> {
    let mut out: Vec<Term> = vec![];
    for t in terms {
        walk(t, &mut |s| {
            if product(s).is_some() && !out.contains(s) {
                out.push(s.clone());
            }
        });
    }
    out
}

fn above(x: &Term, facts: &[Thm]) -> Res<Vec<(Thm, bool)>> {
    let mut out = vec![];
    for th in facts {
        let c = th.concl();
        let found = if let Some((_, r)) = dest_binary("<", c).filter(|(l, _)| l == x) {
            Some((r, true))
        } else if let Some((_, r)) = dest_binary("<=", c).filter(|(l, _)| l == x) {
            Some((r, false))
        } else if let Some((l, _)) = dest_unary("~", c).and_then(|n| dest_binary("<=", &n)).filter(|(_, r)| r == x) {
            Some((l, true))
        } else if let Some((l, _)) = dest_unary("~", c).and_then(|n| dest_binary("<", &n)).filter(|(_, r)| r == x) {
            Some((l, false))
        } else {
            None
        };
        let Some((t, strict)) = found else { continue };
        if t == *x || out.len() >= BOUNDS || dest_numeral(&t).is_some_and(|n| n > LARGE) {
            continue;
        }
        let goal = binary(if strict { "<" } else { "<=" }, x, &t)?;
        if let Ok(th) = arith::prove(&goal, std::slice::from_ref(th)) {
            out.push((th, strict));
        }
    }
    if out.is_empty() && !matches!(x.kind(), Kind::Var(..)) {
        let mut found: Vec<u128> = vec![];
        let mut mine = vec![];
        x.free_vars(&mut mine);
        for th in facts {
            let c = th.concl();
            let side = dest_binary("<", c).or_else(|| dest_binary("<=", c));
            let Some((l, n)) = side.filter(|(_, n)| dest_numeral(n).is_some()) else { continue };
            let mut theirs = vec![];
            l.free_vars(&mut theirs);
            if theirs.iter().any(|v| mine.contains(v)) {
                numerals(&n, &mut found);
            }
        }
        found.retain(|n| *n > 1 && *n <= LARGE);
        found.sort();
        for n in found.into_iter().take(TRIES) {
            let goal = binary("<=", x, &arith::mk_numeral(n)?)?;
            if let Some(th) = shown(&goal, facts) {
                out.push((th, false));
                break;
            }
        }
    }
    Ok(out)
}

fn shown(goal: &Term, facts: &[Thm]) -> Option<Thm> {
    if let Ok(th) = arith::prove(goal, facts) {
        return Some(th);
    }
    let plain: Vec<Thm> = facts.iter().filter(|t| products(&[t.concl()]).is_empty()).cloned().collect();
    match arith::exact::close(goal, &plain) {
        Ok(arith::exact::Verdict::Proved(th)) => Some(th),
        _ => None,
    }
}

fn swap(a: &Term, b: &Term) -> Res<Thm> {
    arith::with("arith_mult_comm", &[a, b])
}

fn fixed(x: &Term, y: &Term, facts: &[Thm], out: &mut Vec<Thm>) -> Res<bool> {
    if matches!(x.kind(), Kind::Var(..)) {
        return Ok(false);
    }
    let times = Term::constant("*", Type::fun(num(), Type::fun(num(), num())))?;
    for n in [0, 1] {
        let goal = Term::eq(x, &arith::mk_numeral(n)?)?;
        if let Some(th) = shown(&goal, facts) {
            out.push(ap_thm(&ap_term(&times, &th)?, y)?);
            return Ok(true);
        }
    }
    Ok(false)
}

fn one_side(x: &Term, y: &Term, facts: &[Thm], out: &mut Vec<Thm>) -> Res<()> {
    if fixed(x, y, facts, out)? {
        return Ok(());
    }
    for (th, strict) in above(x, facts)? {
        let (_, t) = dest_binary(if strict { "<" } else { "<=" }, th.concl()).ok_or("nonlinear: no bound")?;
        let low = match strict {
            true => {
                let one = arith::mk_numeral(1)?;
                let x1 = Term::app(&Term::app(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, x)?, &one)?;
                let Ok(le) = arith::prove(&binary("<=", &x1, &t)?, &[th.clone()]) else { continue };
                out.push(arith::with("arith_mult_add", &[y, x, &one])?);
                mp(&arith::with("arith_le_mul", &[y, &x1, &t])?, &le)?
            }
            false => mp(&arith::with("arith_le_mul", &[y, x, &t])?, &th)?,
        };
        out.push(low);
        if dest_numeral(&t).is_none() {
            out.push(swap(y, &t)?);
        }
    }
    let zero = arith::mk_numeral(0)?;
    let is0 = Term::eq(x, &zero)?;
    let times = Term::constant("*", Type::fun(num(), Type::fun(num(), num())))?;
    let at0 = Thm::trans(&ap_term(&Term::app(&times, y)?, &Thm::assume(&is0)?)?, &arith::with("arith_mult_0r", &[y])?)?;
    out.push(disch(&is0, &at0)?);
    let not0 = unary("~", &is0)?;
    let one = arith::mk_numeral(1)?;
    if let Ok(arith::exact::Verdict::Proved(pos)) = arith::exact::close(&binary("<=", &one, x)?, &[Thm::assume(&not0)?]) {
        out.push(disch(&not0, &mp(&arith::with("arith_le_mul", &[y, &one, x])?, &pos)?)?);
    }
    Ok(())
}

fn num() -> Type {
    Type::App("num".into(), [].into())
}

fn spread(a: &Term, b: &Term, out: &mut Vec<Thm>) -> Res<()> {
    if let Some((u, v)) = dest_binary("+", b) {
        out.push(arith::with("arith_mult_add", &[a, &u, &v])?);
    }
    if let Some((u, v)) = dest_binary("+", a) {
        out.push(Thm::trans(&swap(a, b)?, &arith::with("arith_mult_add", &[b, &u, &v])?)?);
    }
    Ok(())
}

pub fn instances(goal: Option<&Term>, facts: &[Thm]) -> Res<Vec<Thm>> {
    let mut terms: Vec<&Term> = facts.iter().map(|t| t.concl()).collect();
    if let Some(g) = goal {
        terms.push(g);
    }
    let found = products(&terms);
    let mut out = crate::ring::equations(&found, facts)?;
    for p in found.into_iter().take(PRODUCTS) {
        let Some((a, b)) = product(&p) else { continue };
        out.push(swap(&a, &b)?);
        spread(&a, &b, &mut out)?;
        one_side(&a, &b, facts, &mut out)?;
        if a != b {
            one_side(&b, &a, facts, &mut out)?;
        }
    }
    Ok(out)
}
