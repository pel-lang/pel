use crate::derive::*;
use crate::simplex::{Answer, Simplex};
use crate::syntax::is_const;
use crate::Res;
use pel_hol::term::{const_type, Kind, Term, Type};
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::HashMap;

thread_local! {
    static RULES: RefCell<HashMap<String, Thm>> = RefCell::new(HashMap::new());
    static OPEN: RefCell<HashMap<String, (Vec<Term>, Thm)>> = RefCell::new(HashMap::new());
    static VALUES: RefCell<pel_hol::term::FxMap<Term, Thm>> = RefCell::new(Default::default());
}

pub fn register(name: &str, th: &Thm) {
    if name.starts_with("arith_") {
        RULES.with(|r| r.borrow_mut().insert(name.into(), th.clone()));
        OPEN.with(|o| o.borrow_mut().remove(name));
    }
}

fn opened(name: &str) -> Res<Option<(Vec<Term>, Thm)>> {
    if let Some(found) = OPEN.with(|o| o.borrow().get(name).cloned()) {
        return Ok(Some(found));
    }
    let Some(th) = rule(name) else { return Ok(None) };
    let found = spec_all(&th)?;
    OPEN.with(|o| o.borrow_mut().insert(name.into(), found.clone()));
    Ok(Some(found))
}

fn rule(name: &str) -> Option<Thm> {
    RULES.with(|r| r.borrow().get(name).cloned())
}

fn with(name: &str, args: &[&Term]) -> Res<Thm> {
    if let Some((vars, body)) = opened(name)? {
        if vars.len() == args.len() {
            let map: Vec<(Term, Term)> = vars.iter().cloned().zip(args.iter().map(|t| (*t).clone())).collect();
            return Thm::inst(&map, &body);
        }
    }
    let th = rule(name).ok_or_else(|| format!("{name} is not proved yet"))?;
    args.iter().try_fold(th, |th, t| spec(t, &th))
}

fn num() -> Type {
    Type::App("num".into(), [].into())
}

pub fn binary_ready() -> bool {
    const_type("BIT1").is_some()
}

pub fn ready() -> bool {
    rule("arith_b0_0").is_some()
}

pub fn dest_numeral(t: &Term) -> Option<u128> {
    match t.kind() {
        Kind::Const(n) if &**n == "0" => Some(0),
        Kind::App(f, x) => {
            let n = match f.kind() {
                Kind::Const(n) if &**n == "BIT0" => dest_numeral(x).filter(|n| *n > 0)?.checked_mul(2)?,
                Kind::Const(n) if &**n == "BIT1" => dest_numeral(x)?.checked_mul(2)?.checked_add(1)?,
                _ => return None,
            };
            Some(n)
        }
        _ => None,
    }
}

fn call(name: &str, x: &Term) -> Res<Term> {
    Term::app(&Term::constant(name, Type::fun(num(), num()))?, x)
}

fn op(name: &str, a: &Term, b: &Term) -> Res<Term> {
    let f = Term::constant(name, Type::fun(num(), Type::fun(num(), num())))?;
    Term::app(&Term::app(&f, a)?, b)
}

pub fn mk_numeral(n: u128) -> Res<Term> {
    match n {
        0 => Term::constant("0", num()),
        n => call(if n % 2 == 1 { "BIT1" } else { "BIT0" }, &mk_numeral(n / 2)?),
    }
}

fn bits(t: &Term) -> Option<(u8, Term)> {
    dest_unary("BIT0", t).map(|x| (0, x)).or_else(|| dest_unary("BIT1", t).map(|x| (1, x)))
}

fn under(name: &str, th: &Thm) -> Res<Thm> {
    ap_term(&Term::constant(name, Type::fun(num(), num()))?, th)
}

fn suc(n: &Term) -> Res<Thm> {
    match bits(n) {
        None => with("arith_suc_0", &[]),
        Some((0, x)) => with("arith_suc_b0", &[&x]),
        Some((_, x)) => Thm::trans(&with("arith_suc_b1", &[&x])?, &under("BIT0", &suc(&x)?)?),
    }
}

fn add(m: &Term, n: &Term) -> Res<Thm> {
    let (Some((i, x)), Some((j, y))) = (bits(m), bits(n)) else {
        return match bits(m) {
            None => with("arith_add_0l", &[n]),
            Some(_) => with("arith_add_0r", &[m]),
        };
    };
    let inner = add(&x, &y)?;
    if i + j < 2 {
        let name = format!("arith_add_{i}{j}");
        let outer = if i + j == 0 { "BIT0" } else { "BIT1" };
        return Thm::trans(&with(&name, &[&x, &y])?, &under(outer, &inner)?);
    }
    let up = Thm::trans(&under("SUC", &inner)?, &suc(&rhs(&inner)?)?)?;
    Thm::trans(&with("arith_add_11", &[&x, &y])?, &under("BIT0", &up)?)
}

fn double(th: &Thm) -> Res<Thm> {
    let n = rhs(th)?;
    let th = under("BIT0", th)?;
    match bits(&n) {
        Some(_) => Ok(th),
        None => Thm::trans(&th, &with("arith_b0_0", &[])?),
    }
}

fn mul(m: &Term, n: &Term) -> Res<Thm> {
    let ones = |t: &Term| dest_numeral(t).map_or(0, |v| v.count_ones());
    if ones(m) > ones(n) && rule("arith_mult_comm").is_some() {
        return Thm::trans(&with("arith_mult_comm", &[m, n])?, &times(n, m)?);
    }
    times(m, n)
}

fn times(m: &Term, n: &Term) -> Res<Thm> {
    let Some((i, x)) = bits(m) else { return with("arith_mult_0l", &[n]) };
    let inner = double(&times(&x, n)?)?;
    if i == 0 {
        return Thm::trans(&with("arith_mult_00", &[&x, n])?, &inner);
    }
    let plus = Term::app(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, n)?;
    let sum = Thm::trans(&ap_term(&plus, &inner)?, &add(n, &rhs(&inner)?)?)?;
    Thm::trans(&with("arith_mult_11", &[&x, n])?, &sum)
}

fn add_suc_is(a: &Term, d: &Term) -> Res<Thm> {
    let next = suc(d)?;
    let plus = Term::app(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, a)?;
    Thm::trans(&ap_term(&plus, &next)?, &add(a, &rhs(&next)?)?)
}

pub fn eval(t: &Term) -> Res<Option<Thm>> {
    if !["DIV", "MOD"].iter().any(|op| dest_binary(op, t).is_some()) {
        return compute(t);
    }
    if let Some(th) = VALUES.with(|v| v.borrow().get(t).cloned()) {
        return Ok(Some(th));
    }
    let Some(th) = compute(t)? else { return Ok(None) };
    let th = pel_hol::trace::seal(&th)?;
    VALUES.with(|v| v.borrow_mut().insert(t.clone(), th.clone()));
    Ok(Some(th))
}

fn split_pair(th: &Thm) -> Res<(Thm, Thm)> {
    Ok((conjunct1(th)?, conjunct2(th)?))
}

fn op_thm(name: &str, a: &Thm, b: &Term) -> Res<Thm> {
    let f = Term::constant(name, Type::fun(num(), Type::fun(num(), num())))?;
    ap_thm(&ap_term(&f, a)?, b)
}

fn positives(k: &Term) -> Res<Vec<Thm>> {
    match bits(k) {
        Some((1, j)) => Ok(vec![with("arith_pos1", &[&j])?]),
        Some((_, j)) => {
            let mut rest = positives(&j)?;
            let top = mp(&with("arith_pos0", &[&j])?, &rest[0])?;
            rest.insert(0, top);
            Ok(rest)
        }
        None => Err("zero is not positive".into()),
    }
}

fn halves(a: &Term, b: &Term, y: u128, pos: &[Thm]) -> Res<(Thm, Thm)> {
    if y == 2 {
        return match bits(a) {
            Some((0, z)) => split_pair(&with("arith_half0", &[&z])?),
            Some((_, z)) => split_pair(&with("arith_half1", &[&z])?),
            None => Ok((slow(a, b, "DIV")?, slow(a, b, "MOD")?)),
        };
    }
    let k = dest_unary("BIT0", b).ok_or("not even")?;
    let (d, m) = split_pair(&mp(&with("arith_even", &[a, &k])?, &pos[0])?)?;
    let (half, low) = halves(a, &mk_numeral(2)?, 2, pos)?;
    let x2 = rhs(&half)?;
    let (q, r) = match y / 2 {
        n if n > 1 && n % 2 == 0 => halves(&x2, &k, n, &pos[1..])?,
        _ => (slow(&x2, &k, "DIV")?, slow(&x2, &k, "MOD")?),
    };
    let div = Thm::trans(&d, &Thm::trans(&op_thm("DIV", &half, &k)?, &q)?)?;
    let inner = double(&Thm::trans(&op_thm("MOD", &half, &k)?, &r)?)?;
    let plus = Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?;
    let sum = Thm::comb(&ap_term(&plus, &low)?, &inner)?;
    let total = add(&rhs(&low)?, &rhs(&inner)?)?;
    let modv = Thm::trans(&m, &Thm::trans(&sum, &total)?)?;
    Ok((div, modv))
}

fn slow(a: &Term, b: &Term, name: &str) -> Res<Thm> {
    let (x, y) = (dest_numeral(a).ok_or("bad")?, dest_numeral(b).ok_or("bad")?);
    let (q, r) = (mk_numeral(x / y)?, mk_numeral(x % y)?);
    let product = mul(&q, b)?;
    let sum = Thm::comb(
        &ap_term(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, &product)?,
        &Thm::refl(&r)?,
    )?;
    let whole = Thm::trans(&sum, &add(&rhs(&product)?, &r)?)?;
    let small = eval(&binary("<", &r, b)?)?.ok_or("division failed")?;
    let th = with(if name == "DIV" { "arith_div" } else { "arith_mod" }, &[a, b, &q, &r])?;
    mp(&mp(&th, &whole)?, &eqt_elim(&small)?)
}

fn compute(t: &Term) -> Res<Option<Thm>> {
    if rule("arith_b0_0").is_none() {
        return Ok(None);
    }
    if let Some(x) = dest_unary("SUC", t) {
        return dest_numeral(&x).map(|_| suc(&x)).transpose();
    }
    if dest_unary("BIT0", t).is_some_and(|x| is_const(&x, "0")) {
        return with("arith_b0_0", &[]).map(Some);
    }
    for name in ["+", "*", "<", "<=", "=", "DIV", "MOD", "DIFF"] {
        let Some((a, b)) = dest_binary(name, t) else { continue };
        let (Some(x), Some(y)) = (dest_numeral(&a), dest_numeral(&b)) else { return Ok(None) };
        let compare = |rule: &str, small: &Term, gap: u128, strict: bool| -> Res<Option<Thm>> {
            let d = mk_numeral(gap)?;
            let fact = if strict { add_suc_is(small, &d)? } else { add(small, &d)? };
            mp(&with(rule, &[&a, &b, &d])?, &fact).map(Some)
        };
        return match name {
            "+" => add(&a, &b).map(Some),
            "*" => mul(&a, &b).map(Some),
            "<" if x < y => compare("arith_lt_true", &a, y - x - 1, true),
            "<" => compare("arith_lt_false", &b, x - y, false),
            "<=" if x <= y => compare("arith_le_true", &a, y - x, false),
            "<=" => compare("arith_le_false", &b, x - y - 1, true),
            "=" if x < y => compare("arith_eq_lt", &a, y - x - 1, true),
            "=" if x > y => compare("arith_eq_gt", &b, x - y - 1, true),
            "DIFF" if x >= y && rule("arith_diff").is_some() => {
                let d = mk_numeral(x - y)?;
                mp(&with("arith_diff", &[&a, &b, &d])?, &add(&b, &d)?).map(Some)
            }
            "DIV" | "MOD" if y > 1 && y % 2 == 0 && rule("arith_pos0").is_some() => {
                let k = dest_unary("BIT0", &b).ok_or("not even")?;
                let (d, m) = halves(&a, &b, y, &positives(&k)?)?;
                Ok(Some(if name == "DIV" { d } else { m }))
            }
            "DIV" | "MOD" if y > 0 && rule("arith_mod").is_some() => {
                let (q, r) = (mk_numeral(x / y)?, mk_numeral(x % y)?);
                let product = mul(&q, &b)?;
                let sum = Thm::comb(
                    &ap_term(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, &product)?,
                    &Thm::refl(&r)?,
                )?;
                let whole = Thm::trans(&sum, &add(&rhs(&product)?, &r)?)?;
                let small = eval(&binary("<", &r, &b)?)?.ok_or("division failed")?;
                let th = with(if name == "DIV" { "arith_div" } else { "arith_mod" }, &[&a, &b, &q, &r])?;
                mp(&mp(&th, &whole)?, &eqt_elim(&small)?).map(Some)
            }
            _ => Ok(None),
        };
    }
    Ok(None)
}

#[derive(Default)]
struct Linear {
    atoms: Vec<Term>,
}

impl Linear {
    fn index(&mut self, t: &Term) -> usize {
        match self.atoms.iter().position(|a| a == t) {
            Some(i) => i,
            None => {
                self.atoms.push(t.clone());
                self.atoms.len() - 1
            }
        }
    }

    fn split(&self, t: &Term) -> Option<(Term, Term, Term, usize)> {
        let (head, rest) = dest_binary("+", t)?;
        let (c, x) = dest_binary("*", &head)?;
        let i = self.atoms.iter().position(|a| *a == x)?;
        Some((c, x, rest, i))
    }

    fn atom(&mut self, t: &Term) -> Res<Thm> {
        self.index(t);
        with("arith_atom", &[t])
    }

    fn norm(&mut self, t: &Term) -> Res<Thm> {
        if dest_numeral(t).is_some() {
            return Thm::refl(t);
        }
        if let Some(x) = dest_unary("SUC", t) {
            let th = with("arith_suc_add", &[&x])?;
            return Thm::trans(&th, &self.norm(&rhs(&th)?)?);
        }
        if let Some((a, b)) = dest_binary("+", t) {
            let (ta, tb) = (self.norm(&a)?, self.norm(&b)?);
            let both = self.both("+", &ta, &tb)?;
            return Thm::trans(&both, &self.merge(&rhs(&ta)?, &rhs(&tb)?)?);
        }
        if let Some((a, b)) = dest_binary("*", t) {
            let (ta, tb) = (self.norm(&a)?, self.norm(&b)?);
            let (fa, fb) = (rhs(&ta)?, rhs(&tb)?);
            if dest_numeral(&fa).is_some() {
                return Thm::trans(&self.both("*", &ta, &tb)?, &self.scale(&fa, &fb)?);
            }
            if dest_numeral(&fb).is_some() {
                let flip = with("arith_mult_comm", &[&fa, &fb])?;
                let both = Thm::trans(&self.both("*", &ta, &tb)?, &flip)?;
                return Thm::trans(&both, &self.scale(&fb, &fa)?);
            }
        }
        self.atom(t)
    }

    fn both(&self, name: &str, a: &Thm, b: &Thm) -> Res<Thm> {
        let f = Term::constant(name, Type::fun(num(), Type::fun(num(), num())))?;
        Thm::comb(&ap_term(&f, a)?, b)
    }

    fn after(&self, c: &Term, x: &Term, rest: &Thm) -> Res<Thm> {
        self.both("+", &Thm::refl(&op("*", c, x)?)?, rest)
    }

    fn merge(&self, l: &Term, r: &Term) -> Res<Thm> {
        match (self.split(l), self.split(r)) {
            (None, None) => add(l, r),
            (Some((c, x, a, i)), Some((d, _, b, j))) if i == j => {
                let th = with("arith_merge", &[&c, &d, &x, &a, &b])?;
                let sum = add(&c, &d)?;
                let head = self.both("*", &sum, &Thm::refl(&x)?)?;
                Thm::trans(&th, &self.both("+", &head, &self.merge(&a, &b)?)?)
            }
            (Some((c, x, a, i)), other) if other.as_ref().map_or(true, |o| i < o.3) => {
                let th = with("arith_assoc", &[&op("*", &c, &x)?, &a, r])?;
                Thm::trans(&th, &self.after(&c, &x, &self.merge(&a, r)?)?)
            }
            (_, Some((d, y, b, _))) => {
                let th = with("arith_swap", &[l, &op("*", &d, &y)?, &b])?;
                Thm::trans(&th, &self.after(&d, &y, &self.merge(l, &b)?)?)
            }
            _ => Err("bad linear form".into()),
        }
    }

    fn scale(&self, k: &Term, t: &Term) -> Res<Thm> {
        if is_const(k, "0") {
            return with("arith_mult_0l", &[t]);
        }
        let Some((c, x, rest, _)) = self.split(t) else { return mul(k, t) };
        let th = with("arith_scale", &[k, &c, &x, &rest])?;
        let head = self.both("*", &mul(k, &c)?, &Thm::refl(&x)?)?;
        Thm::trans(&th, &self.both("+", &head, &self.scale(k, &rest)?)?)
    }

    fn read(&self, t: &Term, sign: i128, row: &mut HashMap<usize, i128>) -> Res<i128> {
        let value = |t: &Term| -> Res<i128> {
            let n = dest_numeral(t).ok_or("bad linear form")?;
            i128::try_from(n).map_err(|_| "number is too large".to_string())
        };
        match self.split(t) {
            Some((c, _, rest, i)) => {
                *row.entry(i).or_insert(0) += sign * value(&c)?;
                self.read(&rest, sign, row)
            }
            None => Ok(sign * value(t)?),
        }
    }
}

fn collect(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    let c = th.concl();
    if dest_binary("/\\", c).is_some() {
        collect(&conjunct1(th)?, out)?;
        return collect(&conjunct2(th)?, out);
    }
    if let Some((a, _)) = dest_binary("<=", c) {
        if *a.ty() == num() {
            out.push(th.clone());
        }
    } else if let Some((a, b)) = dest_binary("<", c) {
        out.push(Thm::eq_mp(&with("arith_lt_le", &[&a, &b])?, th)?);
    } else if let Some((a, b)) = c.dest_eq() {
        if *a.ty() == num() {
            out.push(mp(&with("arith_eq_le", &[a, b])?, th)?);
            out.push(mp(&with("arith_eq_le", &[b, a])?, &sym(th)?)?);
        }
    } else if let Some(inner) = dest_unary("~", c) {
        for (name, lemma) in [("<", "arith_not_lt"), ("<=", "arith_not_le")] {
            if let Some((a, b)) = dest_binary(name, &inner) {
                return collect(&Thm::eq_mp(&with(lemma, &[&a, &b])?, th)?, out);
            }
        }
    }
    Ok(())
}

fn refute(facts: &[Thm]) -> Res<Thm> {
    let (mut lin, mut lp) = (Linear::default(), Simplex::default());
    let (mut rows, mut facts) = (vec![], facts.to_vec());
    for th in &facts {
        let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
        let (fa, fb) = (rhs(&lin.norm(&a)?)?, rhs(&lin.norm(&b)?)?);
        let mut row = HashMap::new();
        let k = lin.read(&fb, 1, &mut row)? + lin.read(&fa, -1, &mut row)?;
        rows.push((row, k));
    }
    for (i, x) in lin.atoms.iter().enumerate() {
        facts.push(with("arith_zero_le", &[x])?);
        rows.push((HashMap::from([(i, 1)]), 0));
    }
    let mut answer = Answer::Open;
    for (n, (row, k)) in rows.iter().enumerate() {
        let mut row: Vec<(usize, i128)> = row.iter().map(|(i, c)| (*i, *c)).collect();
        row.sort();
        answer = lp.assert(&row, *k, n);
        if !matches!(answer, Answer::Open) {
            break;
        }
    }
    if let Answer::Open = answer {
        answer = lp.solve();
    }
    let Answer::Conflict(parts) = answer else {
        return Err("arith cannot prove this".into());
    };
    let mut sum: Option<Thm> = None;
    for (n, k) in parts.into_iter().filter(|p| p.1 != 0) {
        let (a, b) = dest_binary("<=", facts[n].concl()).ok_or("bad fact")?;
        let k = mk_numeral(u128::try_from(k).map_err(|_| "bad coefficient")?)?;
        let part = mp(&with("arith_le_mul", &[&k, &a, &b])?, &facts[n])?;
        sum = Some(match sum {
            None => part,
            Some(old) => {
                let (c, d) = dest_binary("<=", old.concl()).ok_or("bad sum")?;
                let (a, b) = dest_binary("<=", part.concl()).ok_or("bad sum")?;
                mp(&mp(&with("arith_le_add", &[&c, &d, &a, &b])?, &old)?, &part)?
            }
        });
    }
    let sum = sum.ok_or("empty combination")?;
    let (a, b) = dest_binary("<=", sum.concl()).ok_or("bad sum")?;
    let le = Term::constant("<=", Type::fun(num(), Type::fun(num(), Type::bool())))?;
    let mut th = Thm::comb(&ap_term(&le, &lin.norm(&a)?)?, &lin.norm(&b)?)?;
    loop {
        let (l, r) = dest_binary("<=", &rhs(&th)?).ok_or("bad sum")?;
        match (lin.split(&l), lin.split(&r)) {
            (Some((c, x, m, i)), Some((d, _, n, j))) if i == j && c == d => {
                th = Thm::trans(&th, &with("arith_le_cancel", &[&op("*", &c, &x)?, &m, &n])?)?;
            }
            (None, None) => break,
            _ => return Err("the combination does not cancel".into()),
        }
    }
    let last = eval(&rhs(&th)?)?.ok_or("bad constants")?;
    Thm::eq_mp(&Thm::trans(&th, &last)?, &sum)
}

pub fn prove(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    if let Some((a, b)) = dest_binary("/\\", goal) {
        return conj(&prove(&a, facts)?, &prove(&b, facts)?);
    }
    let mut all = vec![];
    for th in facts {
        collect(th, &mut all)?;
    }
    if is_const(goal, "F") {
        return refute(&all);
    }
    if let Some((a, b)) = goal.dest_eq() {
        let there = prove(&binary("<=", a, b)?, facts)?;
        let back = prove(&binary("<=", b, a)?, facts)?;
        return mp(&mp(&with("arith_antisym", &[a, b])?, &there)?, &back);
    }
    if let Some(a) = dest_unary("~", goal) {
        collect(&Thm::assume(&a)?, &mut all)?;
        return not_intro(&disch(&a, &refute(&all)?)?);
    }
    collect(&Thm::assume(&unary("~", goal)?)?, &mut all)?;
    ccontr(goal, &refute(&all)?)
}
