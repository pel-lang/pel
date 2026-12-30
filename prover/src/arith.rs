use crate::derive::*;
use crate::simplex::Answer;
use crate::syntax::is_const;
use crate::Res;
use pel_hol::term::{const_type, FxMap, Kind, Term, Type};
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::HashMap;

pub mod exact;
mod tableaux;
mod residues;
pub use tableaux::Tableaux;

#[cfg(test)]
mod tests;

thread_local! {
    static ENABLED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static NUMERALS: RefCell<FxMap<u128, Term>> = Default::default();
    static RULES: RefCell<HashMap<String, Thm>> = RefCell::new(HashMap::new());
    static OPEN: RefCell<HashMap<String, (Vec<Term>, Thm)>> = RefCell::new(HashMap::new());
    static VALUES: RefCell<pel_hol::term::FxMap<Term, Thm>> = RefCell::new(Default::default());
}

pub(crate) fn registered(name: &str) -> bool {
    name.starts_with("arith_")
}

pub fn register(name: &str, th: &Thm) {
    if registered(name) {
        if name == "arith_b0_0" {
            ENABLED.set(true);
        }
        crate::simp::clear_prepared();
        EXAMPLES.with_borrow_mut(Vec::clear);
        SUPPORTED.with_borrow_mut(|bank| bank.proofs.clear());
        RULES.with(|r| r.borrow_mut().insert(name.into(), th.clone()));
        OPEN.with(|o| o.borrow_mut().remove(name));
    }
}

fn opened(name: &str) -> Res<Option<(Vec<Term>, Thm)>> {
    if let Some(found) = OPEN.with(|o| o.borrow().get(name).cloned()) {
        return Ok(Some(found));
    }
    let Some(th) = rule(name) else { return Ok(None) };
    let (vars, body) = spec_all(&th)?;
    let found = (vars, pel_hol::trace::seal(&body)?);
    OPEN.with(|o| o.borrow_mut().insert(name.into(), found.clone()));
    Ok(Some(found))
}

fn rule(name: &str) -> Option<Thm> {
    RULES.with(|r| r.borrow().get(name).cloned())
}

pub(crate) fn with(name: &str, args: &[&Term]) -> Res<Thm> {
    if let Some((vars, body)) = opened(name)? {
        if vars.len() == args.len() {
            let map: Vec<(Term, Term)> = vars.iter().cloned().zip(args.iter().map(|t| (*t).clone())).collect();
            return Thm::inst(&map, &body);
        }
    }
    let th = rule(name).ok_or_else(|| format!("{name} is not proved yet"))?;
    args.iter().try_fold(th, |th, t| spec(t, &th))
}

pub fn num() -> Type {
    thread_local! {
        static NUM: Type = Type::App("num".into(), std::rc::Rc::new([]));
    }
    NUM.with(Clone::clone)
}

pub fn binary_ready() -> bool {
    const_type("BIT1").is_some()
}

pub fn ready() -> bool {
    ENABLED.get()
}

fn named(n: &str, w: &[u8; 4]) -> bool {
    n.len() == 4 && n.as_bytes() == w
}

pub fn dest_numeral(t: &Term) -> Option<u128> {
    let (mut word, mut shift, mut canonical) = (0u128, 0, true);
    let mut part = t;
    loop {
        match part.kind() {
            Kind::Const(n) if &**n == "0" => return canonical.then_some(word),
            Kind::App(f, x) if shift < 128 => {
                canonical = match f.kind() {
                    Kind::Const(n) if named(n, b"BIT0") => false,
                    Kind::Const(n) if named(n, b"BIT1") => true,
                    _ => return None,
                };
                word |= u128::from(canonical) << shift;
                shift += 1;
                part = x;
            }
            _ => return None,
        }
    }
}

pub fn dest_numeral_slow(t: &Term) -> Option<u128> {
    match t.kind() {
        Kind::Const(n) if &**n == "0" => Some(0),
        Kind::App(f, x) => {
            let n = match f.kind() {
                Kind::Const(n) if &**n == "BIT0" => dest_numeral_slow(x).filter(|n| *n > 0)?.checked_mul(2)?,
                Kind::Const(n) if &**n == "BIT1" => dest_numeral_slow(x)?.checked_mul(2)?.checked_add(1)?,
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
    if let Some(known) = NUMERALS.with_borrow(|map| map.get(&n).cloned()) {
        return Ok(known);
    }
    let value = match n {
        0 => Term::constant("0", num())?,
        n => call(if n % 2 == 1 { "BIT1" } else { "BIT0" }, &mk_numeral(n / 2)?)?,
    };
    NUMERALS.with_borrow_mut(|map| {
        if map.len() >= 4096 {
            map.clear();
        }
        map.insert(n, value.clone());
    });
    Ok(value)
}

fn bits(t: &Term) -> Option<(u8, Term)> {
    dest_unary("BIT0", t).map(|x| (0, x)).or_else(|| dest_unary("BIT1", t).map(|x| (1, x)))
}

fn under(name: &str, th: &Thm) -> Res<Thm> {
    ap_term(&Term::constant(name, Type::fun(num(), num()))?, th)
}

fn suc(n: &Term) -> Res<Thm> {
    if let Some(th) = crate::compute::numbers(&call("SUC", n)?) {
        return Ok(th);
    }
    match bits(n) {
        None => with("arith_suc_0", &[]),
        Some((0, x)) => with("arith_suc_b0", &[&x]),
        Some((_, x)) => Thm::trans(&with("arith_suc_b1", &[&x])?, &under("BIT0", &suc(&x)?)?),
    }
}

fn add(m: &Term, n: &Term) -> Res<Thm> {
    if let Some(th) = crate::compute::numbers(&op("+", m, n)?) {
        return Ok(th);
    }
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

fn shift(k: u32) -> Res<(Term, Thm)> {
    thread_local! {
        static SHIFTS: RefCell<HashMap<u32, (Term, Thm)>> = RefCell::new(HashMap::new());
    }
    if let Some(found) = SHIFTS.with(|s| s.borrow().get(&k).cloned()) {
        return Ok(found);
    }
    let n = Term::var("n", num())?;
    let th = match k {
        0 => {
            let zero = mk_numeral(0)?;
            let none = Thm::trans(&under("BIT0", &with("arith_mult_0l", &[&n])?)?, &with("arith_b0_0", &[])?)?;
            let plus = Term::app(&Term::constant("+", Type::fun(num(), Type::fun(num(), num())))?, &n)?;
            let sum = Thm::trans(&ap_term(&plus, &none)?, &with("arith_add_0r", &[&n])?)?;
            Thm::trans(&with("arith_mult_11", &[&zero, &n])?, &sum)?
        }
        k => {
            let (_, prev) = shift(k - 1)?;
            Thm::trans(&with("arith_mult_00", &[&mk_numeral(1 << (k - 1))?, &n])?, &under("BIT0", &prev)?)?
        }
    };
    let found = (n, pel_hol::trace::seal(&th)?);
    SHIFTS.with(|s| s.borrow_mut().insert(k, found.clone()));
    Ok(found)
}

fn mul(m: &Term, n: &Term) -> Res<Thm> {
    if let Some(th) = crate::compute::numbers(&op("*", m, n)?) {
        return Ok(th);
    }
    if let (Some(x), Some(y)) = (dest_numeral(m), dest_numeral(n)) {
        let power = |v: u128| v > 1 && v.is_power_of_two();
        if power(x) && y > 0 {
            let (var, th) = shift(x.trailing_zeros())?;
            return Thm::inst(&[(var, n.clone())], &th);
        }
        if power(y) && x > 0 && rule("arith_mult_comm").is_some() {
            let (var, th) = shift(y.trailing_zeros())?;
            return Thm::trans(&with("arith_mult_comm", &[m, n])?, &Thm::inst(&[(var, m.clone())], &th)?);
        }
    }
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
    let Kind::App(f, _) = t.kind() else { return Ok(None) };
    match f.kind() {
        Kind::Const(op) if matches!(&**op, "SUC" | "BIT0") => return compute(t),
        Kind::App(head, _) => match head.kind() {
            Kind::Const(op) if matches!(&**op, "DIV" | "MOD") => {}
            Kind::Const(op) if matches!(&**op, "+" | "*" | "<" | "<=" | "=" | "DIFF") => return compute(t),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    }
    if let Some(th) = VALUES.with(|v| v.borrow().get(t).cloned()) {
        return Ok(Some(th));
    }
    let Some(th) = compute(t)? else { return Ok(None) };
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
    if !ready() {
        return Ok(None);
    }
    if let Some(th) = crate::compute::closed(t) {
        return Ok(Some(th));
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

thread_local! {
    static UNDIVIDED: RefCell<FxMap<*const Kind, Term>> = Default::default();
    static IDS: RefCell<pel_hol::term::FxMap<Term, usize>> = RefCell::new(Default::default());
    static NORMS: RefCell<pel_hol::term::FxMap<Term, Thm>> = RefCell::new(Default::default());
    static READS: RefCell<pel_hol::term::FxMap<Term, std::rc::Rc<(Vec<(Term, i128)>, i128)>>> = RefCell::new(Default::default());
    static COLLECTED: RefCell<Memo<(), Vec<Thm>>> = RefCell::new(Default::default());
}

pub fn cached() -> (usize, usize) {
    (IDS.with(|m| m.borrow().len()), NORMS.with(|m| m.borrow().len()))
}

pub fn held() -> (usize, usize, usize) {
    (VALUES.with(|m| m.borrow().len()), RULES.with(|m| m.borrow().len()), OPEN.with(|m| m.borrow().len()))
}

pub fn forget() {
    crate::compute::forget_closed();
    SUPPORTED.with_borrow_mut(|bank| bank.proofs.clear());
    NUMERALS.with_borrow_mut(|m| m.clear());
    UNDIVIDED.with_borrow_mut(|m| m.clear());
    IDS.with(|m| *m.borrow_mut() = Default::default());
    NORMS.with(|m| *m.borrow_mut() = Default::default());
    READS.with(|m| *m.borrow_mut() = Default::default());
    COLLECTED.with(|m| *m.borrow_mut() = Default::default());
    FACTS.with(|m| *m.borrow_mut() = Default::default());
    EXAMPLES.with_borrow_mut(Vec::clear);
    NAMES.with(|m| *m.borrow_mut() = Default::default());
    SIDES.with(|m| *m.borrow_mut() = Default::default());
    RATIONAL.with(|m| *m.borrow_mut() = Default::default());
    PREFIX.with(|m| *m.borrow_mut() = Default::default());
    LINEAR.with(|m| *m.borrow_mut() = Default::default());
    SINGLE.with(|m| *m.borrow_mut() = Default::default());
    VALUES.with(|m| *m.borrow_mut() = Default::default());
}

thread_local! {
    static NAMES: RefCell<pel_hol::term::FxMap<Term, std::rc::Rc<str>>> = RefCell::new(Default::default());
}

fn shown(t: &Term) -> std::rc::Rc<str> {
    if let Some(s) = NAMES.with(|m| m.borrow().get(t).cloned()) {
        return s;
    }
    let s: std::rc::Rc<str> = crate::syntax::show(t).into();
    NAMES.with(|m| {
        let mut m = m.borrow_mut();
        if m.len() > cap(15_000) {
            m.clear();
        }
        m.insert(t.clone(), s.clone());
    });
    s
}

fn cap(n: usize) -> usize {
    thread_local! {
        static SCALE: usize = std::env::var("PEL_ARITH_MEMO").ok().and_then(|v| v.parse().ok()).unwrap_or(100);
    }
    SCALE.with(|s| n.saturating_mul(*s) / 100)
}

fn id_of(t: &Term) -> usize {
    IDS.with(|m| {
        let mut m = m.borrow_mut();
        let next = m.len();
        *m.entry(t.clone()).or_insert(next)
    })
}

#[derive(Clone, Default)]
struct Linear {
    atoms: Vec<Term>,
    local: FxMap<usize, usize>,
}

impl Linear {
    fn index(&mut self, t: &Term) -> usize {
        let id = id_of(t);
        match self.local.get(&id) {
            Some(i) => *i,
            None => {
                self.atoms.push(t.clone());
                self.local.insert(id, self.atoms.len() - 1);
                self.atoms.len() - 1
            }
        }
    }

    fn split(&self, t: &Term) -> Option<(Term, Term, Term, usize)> {
        let (head, rest) = dest_binary("+", t)?;
        let (c, x) = dest_binary("*", &head)?;
        let i = IDS.with(|m| m.borrow().get(&x).copied())?;
        Some((c, x, rest, i))
    }

    fn atom(&mut self, t: &Term) -> Res<Thm> {
        id_of(t);
        with("arith_atom", &[t])
    }

    fn norm(&mut self, t: &Term) -> Res<Thm> {
        if dest_numeral(t).is_some() {
            return Thm::refl(t);
        }
        if let Some(th) = NORMS.with(|m| m.borrow().get(t).cloned()) {
            return Ok(th);
        }
        let th = self.normal(t)?;
        NORMS.with(|m| {
            let mut m = m.borrow_mut();
            if m.len() > cap(15_000) {
                m.clear();
            }
            m.insert(t.clone(), th.clone());
        });
        Ok(th)
    }

    fn normal(&mut self, t: &Term) -> Res<Thm> {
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

    fn parts(&self, t: &Term) -> Res<std::rc::Rc<Parts>> {
        let value = |t: &Term| -> Res<i128> {
            let n = dest_numeral(t).ok_or("bad linear form")?;
            i128::try_from(n).map_err(|_| "number is too large".to_string())
        };
        Ok(match READS.with(|r| r.borrow().get(t).cloned()) {
            Some(p) => p,
            None => {
                let mut items = vec![];
                let mut cur = t.clone();
                let k = loop {
                    match self.split(&cur) {
                        Some((c, x, rest, _)) => {
                            items.push((x, value(&c)?));
                            cur = rest;
                        }
                        None => break value(&cur)?,
                    }
                };
                let p = std::rc::Rc::new((items, k));
                READS.with(|r| {
                    let mut r = r.borrow_mut();
                    if r.len() > cap(15_000) {
                        r.clear();
                    }
                    r.insert(t.clone(), p.clone());
                });
                p
            }
        })
    }

    fn put(&mut self, parts: &Parts, sign: i128, row: &mut FxMap<usize, i128>) -> i128 {
        for (x, v) in &parts.0 {
            let i = self.index(x);
            *row.entry(i).or_insert(0) += sign * v;
        }
        sign * parts.1
    }

    fn sides(&mut self, a: &Term, b: &Term) -> Res<std::rc::Rc<(std::rc::Rc<Parts>, std::rc::Rc<Parts>)>> {
        let key = (a.clone(), b.clone());
        if let Some(p) = SIDES.with(|m| m.borrow().get(&key).cloned()) {
            return Ok(p);
        }
        let (fa, fb) = (rhs(&self.norm(a)?)?, rhs(&self.norm(b)?)?);
        let pb = self.parts(&fb)?;
        let p = std::rc::Rc::new((self.parts(&fa)?, pb));
        SIDES.with(|m| {
            let mut m = m.borrow_mut();
            if m.len() > cap(15_000) {
                m.clear();
            }
            m.insert(key, p.clone());
        });
        Ok(p)
    }

    fn row(&mut self, a: &Term, b: &Term, row: &mut FxMap<usize, i128>) -> Res<i128> {
        let p = self.sides(a, b)?;
        Ok(self.put(&p.1, 1, row) + self.put(&p.0, -1, row))
    }
}

type Parts = (Vec<(Term, i128)>, i128);

thread_local! {
    static SIDES: RefCell<HashMap<(Term, Term), std::rc::Rc<(std::rc::Rc<Parts>, std::rc::Rc<Parts>)>, pel_hol::term::FxBuild>> = RefCell::new(Default::default());
}

struct Key(Box<[(Term, std::rc::Rc<[Term]>)]>);

fn same_hyps(a: &[Term], b: &[Term]) -> bool {
    std::ptr::eq(a, b) || a == b
}

fn same_fact(a: &Thm, b: &Thm) -> bool {
    a.concl() == b.concl() && same_hyps(a.hyps(), b.hyps())
}

fn same_facts(a: &[Thm], b: &[Thm]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_fact(a, b))
}

impl Key {
    fn of(facts: &[Thm]) -> Key {
        Key(facts.iter().map(Thm::statement).collect())
    }

    fn is(&self, facts: &[Thm]) -> bool {
        self.0.len() == facts.len() && self.0.iter().zip(facts).all(|((goal, hyps), th)| {
            goal == th.concl() && same_hyps(hyps, th.hyps())
        })
    }
}

fn hash_facts(seed: u64, facts: &[Thm]) -> u64 {
    use std::hash::BuildHasher;
    let b = pel_hol::term::FxBuild::default();
    facts.iter().fold(seed, |h, th| b.hash_one((h, th.concl(), th.hyps())))
}

struct Memo<X, V> {
    map: HashMap<u64, Vec<(Key, X, V)>, pel_hol::term::FxBuild>,
    count: usize,
}

impl<X: PartialEq, V: Clone> Default for Memo<X, V> {
    fn default() -> Self {
        Memo { map: Default::default(), count: 0 }
    }
}

impl<X: PartialEq, V: Clone> Memo<X, V> {
    fn get(&self, h: u64, facts: &[Thm], x: &X) -> Option<V> {
        self.map.get(&h)?.iter().find(|(k, y, _)| y == x && k.is(facts)).map(|e| e.2.clone())
    }

    fn put(&mut self, h: u64, facts: &[Thm], x: X, v: V, most: usize) {
        if self.count > most {
            self.map.clear();
            self.count = 0;
        }
        self.count += 1;
        self.map.entry(h).or_default().push((Key::of(facts), x, v));
    }
}

fn collect(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    let one = std::slice::from_ref(th);
    let h = hash_facts(0, one);
    if let Some(found) = COLLECTED.with(|m| m.borrow().get(h, one, &())) {
        crate::stats::count("arith collect hit");
        out.extend(found);
        return Ok(());
    }
    crate::stats::count("arith collect miss");
    let mut mine = vec![];
    collect_do(th, &mut mine)?;
    COLLECTED.with(|m| m.borrow_mut().put(h, one, (), mine.clone(), cap(6_000)));
    out.extend(mine);
    Ok(())
}

fn collect_do(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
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
    query(facts, false)?.map_err(|_| "arith cannot prove this".to_string())
}

type Point = Vec<(Term, crate::simplex::Rat)>;
#[derive(Clone)]
enum Model {
    Point(Point),
    Natural,
    Other,
}

type Rational = Res<Result<Thm, Model>>;

thread_local! {
    static RATIONAL: RefCell<Memo<bool, Rational>> = RefCell::new(Default::default());
}

fn rational(facts: &[Thm]) -> Res<Result<Thm, Point>> {
    match query(facts, true)? {
        Ok(th) => Ok(Ok(th)),
        Err(Model::Point(point)) => Ok(Err(point)),
        Err(_) => Err("arith missing rational model".into()),
    }
}

fn index_value(point: &mut FxMap<Term, i128>, t: &Term, depth: usize) -> Option<i128> {
    if let Some(v) = point.get(t) {
        return Some(*v);
    }
    let next = depth.checked_sub(1)?;
    let v = if let Some(n) = dest_numeral(t) {
        i128::try_from(n).ok()?
    } else if dest_unary("BIT0", t).is_some() || dest_unary("BIT1", t).is_some() {
        return None;
    } else if let Some(x) = dest_unary("SUC", t) {
        index_value(point, &x, next)?.checked_add(1)?
    } else if let Some((a, b)) = dest_binary("+", t) {
        index_value(point, &a, next)?.checked_add(index_value(point, &b, next)?)?
    } else if let Some((a, b)) = dest_binary("*", t) {
        index_value(point, &a, next)?.checked_mul(index_value(point, &b, next)?)?
    } else {
        0
    };
    point.insert(t.clone(), v);
    Some(v)
}

type Assignment = FxMap<Term, i128>;

struct Prefix {
    lp: Lp,
    evaluated: RefCell<Option<(usize, Option<Assignment>)>>,
}

impl Prefix {
    fn new(lp: Lp) -> Self {
        Self { lp, evaluated: RefCell::new(None) }
    }

    fn evaluate(&self, n: usize) -> Option<Assignment> {
        if let Some((_, value)) = self.evaluated.borrow().as_ref().filter(|(m, _)| *m == n) {
            return value.clone();
        }
        let value = natural_assignment(self.lp.inputs.get(..n)?, &self.lp);
        if value.as_ref().is_none_or(|p| p.len() <= 1024) {
            self.evaluated.replace(Some((n, value.clone())));
        }
        value
    }
}

fn natural_assignment(bounds: &[Thm], lp: &Lp) -> Option<Assignment> {
    let mut point = FxMap::default();
    for (x, v) in lp.point() {
        if v.d != 1 || v.n < 0 {
            return None;
        }
        point.insert(x, v.n);
    }
    let mut value = |x: &Term| index_value(&mut point, x, 128);
    for th in bounds {
        let (a, b) = dest_binary("<=", th.concl())?;
        if value(&a)? > value(&b)? {
            return None;
        }
    }
    Some(point)
}

fn consistent(k: &Known, mut point: Assignment) -> Option<Assignment> {
    let mut value = |x: &Term| index_value(&mut point, x, 128);
    for (_, _, th) in &k.nes {
        let neq = dest_unary("~", th.concl())?;
        let (a, b) = neq.dest_eq()?;
        if value(a)? == value(b)? {
            return None;
        }
    }
    Some(point)
}

fn local_points(k: &Known) -> impl Iterator<Item = Assignment> + '_ {
    let states: Vec<_> = PREFIX.with(|p| p.borrow().values().flatten().filter(|prefix| {
        prefix.lp.inputs.get(..k.all.len()).is_some_and(|xs| same_facts(xs, &k.all))
    }).take(12).cloned().collect());
    states.into_iter().filter_map(move |st| consistent(k, st.evaluate(k.all.len())?))
}

pub(crate) fn apart_possible(facts: &[Thm]) -> bool {
    if rule("arith_ne").is_none() {
        return false;
    }
    let Ok(k) = known(facts, 1, true) else { return false };
    let mut points = local_points(&k);
    !k.nes.is_empty() && points.next().is_some()
}

pub(crate) fn separate(facts: &[Thm], reads: &[(Term, Term)]) -> Vec<Vec<i128>> {
    if !(8..=1024).contains(&reads.len()) {
        return vec![];
    }
    let Ok(k) = known(facts, 1, rule("arith_ne").is_some()) else { return vec![] };
    let mut rows = vec![];
    for mut point in local_points(&k) {
        let values: Option<Vec<_>> = reads.iter().map(|(_, i)| index_value(&mut point, i, 128)).collect();
        if let Some(values) = values {
            if !rows.contains(&values) {
                rows.push(values);
            }
        }
    }
    crate::stats::count(if rows.is_empty() { "auto no points" } else { "auto points" });
    rows
}

fn query(facts: &[Thm], need_point: bool) -> Rational {
    let hs = prefix_hashes(facts);
    let h = hs[facts.len()];
    if let Some(r) = RATIONAL.with(|m| m.borrow().get(h, facts, &need_point)) {
        crate::stats::count("arith rational hit");
        return r;
    }
    crate::stats::count("arith rational miss");
    let r = rational_do(facts, &hs, need_point);
    RATIONAL.with(|m| m.borrow_mut().put(h, facts, need_point, r.clone(), cap(1_200)));
    r
}

#[derive(Clone, Default)]
struct Lp {
    lin: Linear,
    lp: tableaux::State,
    all: Vec<Thm>,
    inputs: Vec<Thm>,
}

enum Grown {
    Open,
    Shut(Vec<(usize, i128)>),
    Unknown,
}

impl Lp {
    fn grow(&mut self, facts: &[Thm]) -> Res<Grown> {
        let atoms = self.lin.atoms.len();
        let mut rows = vec![];
        for th in facts {
            let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
            let mut row = FxMap::default();
            let k = self.lin.row(&a, &b, &mut row)?;
            rows.push((row, k));
            self.inputs.push(th.clone());
        }
        self.all.extend(facts.iter().cloned());
        for i in atoms..self.lin.atoms.len() {
            let x = self.lin.atoms[i].clone();
            self.all.push(with("arith_zero_le", &[&x])?);
            rows.push(([(i, 1)].into_iter().collect(), 0));
        }
        let rows = rows.into_iter().map(|(row, k)| {
            let mut row: Vec<_> = row.into_iter().collect();
            row.sort_unstable();
            (row, k)
        }).collect();
        Ok(match self.lp.extend(rows) {
            Answer::Open => Grown::Open,
            Answer::Conflict(parts) => Grown::Shut(parts),
            Answer::Unknown => Grown::Unknown,
        })
    }

    fn point(&self) -> Point {
        let at = self.lp.point();
        let zero = crate::simplex::Rat::ZERO;
        self.lin.atoms.iter().enumerate().map(|(i, t)| (t.clone(), at.get(&i).copied().unwrap_or(zero))).collect()
    }

    fn conclude(&mut self, parts: Vec<(usize, i128)>) -> Res<Thm> {
        let mut sum: Option<Thm> = None;
        for (n, k) in parts.into_iter().filter(|p| p.1 != 0) {
            let fact = self.all.get(n).ok_or("bad constraint index")?;
            let part = if k == 1 {
                fact.clone()
            } else {
                let (a, b) = dest_binary("<=", fact.concl()).ok_or("bad fact")?;
                let k = mk_numeral(u128::try_from(k).map_err(|_| "bad coefficient")?)?;
                mp(&with("arith_le_mul", &[&k, &a, &b])?, fact)?
            };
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
        let lin = &mut self.lin;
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
        let proof = Thm::eq_mp(&Thm::trans(&th, &last)?, &sum)?;
        if !is_const(proof.concl(), "F") {
            return Err("the combination does not contradict the constraints".into());
        }
        Ok(proof)
    }
}

thread_local! {
    static PREFIX: RefCell<HashMap<u64, Vec<std::rc::Rc<Prefix>>, pel_hol::term::FxBuild>> = RefCell::new(Default::default());
}

fn prefix_hashes(facts: &[Thm]) -> Vec<u64> {
    use std::hash::BuildHasher;
    let b = pel_hol::term::FxBuild::default();
    let mut out = Vec::with_capacity(facts.len() + 1);
    out.push(0u64);
    for th in facts {
        let last = *out.last().unwrap_or(&0);
        out.push(b.hash_one((last, th.concl(), th.hyps())));
    }
    out
}

fn prefix_get(h: u64, facts: &[Thm]) -> Option<Lp> {
    PREFIX.with(|p| {
        p.borrow().get(&h)?.iter().find(|s| same_facts(&s.lp.inputs, facts)).map(|s| s.lp.clone())
    })
}

fn prefix_put(h: u64, st: Lp) {
    PREFIX.with(|p| {
        let mut p = p.borrow_mut();
        if p.len() > cap(90) {
            p.clear();
        }
        p.entry(h).or_default().push(std::rc::Rc::new(Prefix::new(st)));
    });
}

struct Edge {
    limit: i128,
    row: usize,
    from: Vec<usize>,
}

const ROUNDS: usize = 12;

fn core(facts: &[Thm]) -> Res<Option<Vec<Thm>>> {
    let mut lin = Linear::default();
    let mut rows = Vec::with_capacity(facts.len());
    for th in facts {
        let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
        let mut row = FxMap::default();
        let k = lin.row(&a, &b, &mut row)?;
        let mut row: Vec<_> = row.into_iter().filter(|p| p.1 != 0).collect();
        row.sort_unstable();
        rows.push((row, k));
    }
    let mut trail = Vec::<Edge>::new();
    let mut ends = vec![[None::<usize>; 2]; lin.atoms.len()];
    let most = |trail: &[Edge], ends: &[[Option<usize>; 2]], (i, c): (usize, i128)| {
        let edge = ends[i][usize::from(c > 0)];
        let limit = match edge {
            Some(e) => trail[e].limit,
            None if c > 0 => return None,
            None => 0,
        };
        Some((c.checked_mul(limit)?, edge))
    };
    let trace = |trail: &[Edge], row: usize, from: Vec<usize>| {
        let (mut used, mut seen, mut stack) = (vec![row], vec![false; trail.len()], from);
        while let Some(e) = stack.pop() {
            if !std::mem::replace(&mut seen[e], true) {
                used.push(trail[e].row);
                stack.extend(&trail[e].from);
            }
        }
        used.sort_unstable();
        used.dedup();
        used.into_iter().map(|n| facts[n].clone()).collect::<Vec<_>>()
    };
    for _ in 0..ROUNDS {
        let mark = trail.len();
        for (n, (row, k)) in rows.iter().enumerate() {
            let parts: Vec<_> = row.iter().map(|&p| most(&trail, &ends, p)).collect();
            let gather = |skip: Option<usize>| {
                let mut sum = *k;
                let mut from = Vec::new();
                for (_, part) in parts.iter().enumerate().filter(|p| Some(p.0) != skip) {
                    let (value, edge) = (*part)?;
                    sum = sum.checked_add(value)?;
                    from.extend(edge);
                }
                Some((sum, from))
            };
            if let Some((sum, from)) = gather(None) {
                if sum < 0 {
                    return Ok(Some(trace(&trail, n, from)));
                }
            }
            for (at, &(atom, c)) in row.iter().enumerate() {
                let Some((rest, from)) = gather(Some(at)) else { continue };
                let high = c < 0;
                let found = if high {
                    c.checked_neg().and_then(|c| rest.checked_div_euclid(c))
                } else {
                    rest.checked_div_euclid(c).and_then(i128::checked_neg)
                };
                let Some(limit) = found else { continue };
                let better = match ends[atom][usize::from(high)] {
                    Some(e) if high => limit < trail[e].limit,
                    Some(e) => limit > trail[e].limit,
                    None => high || limit > 0,
                };
                if better {
                    ends[atom][usize::from(high)] = Some(trail.len());
                    trail.push(Edge { limit, row: n, from });
                }
            }
        }
        if trail.len() == mark {
            break;
        }
    }
    Ok(None)
}

fn lighter(facts: &[Thm]) -> Res<Option<Vec<Thm>>> {
    let mut lin = Linear::default();
    let mut sizes = Vec::with_capacity(facts.len());
    for th in facts {
        let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
        let (row, _) = row_of(&mut lin, &a, &b)?;
        sizes.push(row.values().map(|c| c.unsigned_abs()).max().unwrap_or(0));
    }
    let limit = sizes.iter().max().map_or(0, |m| m >> 16);
    if limit == 0 {
        return Ok(None);
    }
    Ok(Some(facts.iter().zip(&sizes).filter(|p| *p.1 <= limit).map(|p| p.0.clone()).collect()))
}

fn rational_do(facts: &[Thm], hs: &[u64], need_point: bool) -> Rational {
    let n = facts.len();
    let found = (1..n).rev().find_map(|m| prefix_get(hs[m], &facts[..m]).map(|s| (m, s)));
    let (m, mut st) = match found {
        Some((m, s)) => {
            crate::stats::count("arith prefix hit");
            (m, s)
        }
        None if n >= 2 => {
            crate::stats::count("arith prefix miss");
            let mut st = Lp::default();
            match st.grow(&facts[..n - 1])? {
                Grown::Open => {
                    prefix_put(hs[n - 1], st.clone());
                    (n - 1, st)
                }
                Grown::Shut(parts) => return st.conclude(parts).map(Ok),
                Grown::Unknown => (0, Lp::default()),
            }
        }
        None => (0, Lp::default()),
    };
    let mut grown = st.grow(&facts[m..])?;
    if matches!(grown, Grown::Unknown) && m > 0 {
        crate::stats::count("arith rational fresh");
        st = Lp::default();
        grown = st.grow(facts)?;
    }
    let r = match grown {
        Grown::Open => {
            let model = if need_point {
                Model::Point(st.point())
            } else if st.lp.natural() {
                Model::Natural
            } else {
                Model::Other
            };
            prefix_put(hs[n], st);
            Ok(Err(model))
        }
        Grown::Shut(parts) => st.conclude(parts).map(Ok),
        Grown::Unknown => {
            if let Some(few) = core(facts)?.filter(|few| few.len() < n) {
                if let Ok(Ok(th)) = rational_do(&few, &prefix_hashes(&few), false) {
                    return Ok(Ok(th));
                }
            }
            if let Some(few) = lighter(facts)? {
                if let Ok(Ok(th)) = rational_do(&few, &prefix_hashes(&few), false) {
                    return Ok(Ok(th));
                }
            }
            Err("arith cannot prove this".into())
        }
    };
    crate::stats::count(match &r {
        Ok(Ok(_)) => "arith rational shut",
        Ok(Err(_)) => "arith rational open",
        Err(_) => "arith rational error",
    });
    r
}

fn equalities(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    let c = th.concl();
    if dest_binary("/\\", c).is_some() {
        equalities(&conjunct1(th)?, out)?;
        return equalities(&conjunct2(th)?, out);
    }
    if let Some((a, _)) = c.dest_eq() {
        if *a.ty() == num() {
            out.push(th.clone());
        }
    }
    Ok(())
}

fn unequal(th: &Thm, out: &mut Vec<(Term, u128, Thm)>) -> Res<()> {
    let c = th.concl();
    if dest_binary("/\\", c).is_some() {
        unequal(&conjunct1(th)?, out)?;
        return unequal(&conjunct2(th)?, out);
    }
    let Some(inner) = dest_unary("~", c) else { return Ok(()) };
    let Some((a, b)) = inner.dest_eq() else { return Ok(()) };
    if *a.ty() != num() {
        return Ok(());
    }
    if let Some(k) = dest_numeral(b) {
        out.push((a.clone(), k, th.clone()));
    } else if let Some(k) = dest_numeral(a) {
        out.push((b.clone(), k, th.clone()));
    } else {
        out.push((inner.clone(), 0, th.clone()));
    }
    Ok(())
}

type Exclusion = (Term, u128, Thm);

fn separated(parts: (&Parts, &Parts), point: &Point) -> Option<bool> {
    use crate::simplex::Rat;
    let value = |p: &Parts| {
        p.0.iter().try_fold(Rat::int(p.1), |sum, (x, c)| {
            let v = point.iter().find(|e| &e.0 == x).map_or(Rat::ZERO, |e| e.1);
            sum.add(v.mul(Rat::int(*c))?)
        })
    };
    let gap = value(parts.0)?.sub(value(parts.1)?)?;
    Some(gap.n.unsigned_abs() >= gap.d.unsigned_abs())
}

thread_local! {
    static EXAMPLES: RefCell<Vec<(Key, Point)>> = const { RefCell::new(Vec::new()) };
}

fn remember(facts: &[Thm], point: Point) {
    if facts.len() > 2048 || point.len() > 512 || cap(8) == 0 {
        return;
    }
    EXAMPLES.with_borrow_mut(|bank| {
        if bank.len() == cap(8).min(16) {
            bank.remove(0);
        }
        bank.push((Key::of(facts), point));
    });
}

fn refuted_equality(goal: &Term, facts: &[Thm]) -> bool {
    let Some((a, b)) = goal.dest_eq() else { return false };
    if *a.ty() != num() {
        return false;
    }
    EXAMPLES.with_borrow(|bank| {
        let mut terms = None;
        bank.iter().rev().any(|(key, point)| {
            if !key.is(facts) {
                return false;
            }
            let sides = terms.get_or_insert_with(|| Linear::default().sides(a, b));
            sides.as_ref().is_ok_and(|s| separated((&s.0, &s.1), point) == Some(true))
        })
    })
}

fn violates(nes: &[Exclusion], point: &Point) -> Option<usize> {
    let mut lin = Linear::default();
    nes.iter().position(|(_, _, th)| {
        let mut apart = || {
            let inner = dest_unary("~", th.concl())?;
            let (a, b) = inner.dest_eq()?;
            let sides = lin.sides(a, b).ok()?;
            separated((&sides.0, &sides.1), point)
        };
        apart() != Some(true)
    })
}

fn apart(all: &[Thm], eqs: &[Thm], nes: &[Exclusion], budget: &mut usize, close: &dyn Fn(&[Thm], &[Thm]) -> Res<Thm>, guide: Option<&[Thm]>) -> Res<Thm> {
    let i = if let Some(facts) = guide {
        let point = match rational(all) {
            Ok(Ok(th)) => return Ok(th),
            Ok(Err(point)) => point,
            Err(_) => return apart(all, eqs, nes, budget, close, None),
        };
        if rule("arith_gcd").is_some() {
            if let Ok(th) = single(eqs) {
                return Ok(th);
            }
        }
        let Some(i) = violates(nes, &point) else {
            crate::stats::count("arith separated");
            remember(facts, point);
            return Err("arith cannot prove this".into());
        };
        i
    } else {
        match close(all, eqs) {
            Ok(th) => return Ok(th),
            Err(e) if nes.is_empty() => return Err(e),
            Err(_) => 0,
        }
    };
    if *budget == 0 {
        return Err("arith cannot prove this".into());
    }
    let (t, k, th) = &nes[i];
    *budget -= 1;
    let inner = dest_unary("~", th.concl()).ok_or("bad fact")?;
    let (a, b) = inner.dest_eq().ok_or("bad fact")?;
    let or = mp(&with("arith_ne", &[a, b])?, th)?;
    let (l, r) = dest_binary("\\/", or.concl()).ok_or("bad fact")?;
    let low_first = dest_numeral(b).is_some();
    let mut sides = vec![];
    for (side, low) in [(&l, low_first), (&r, !low_first)] {
        let mut more = all.to_vec();
        collect(&Thm::assume(side)?, &mut more)?;
        let left: Vec<Exclusion> =
            nes.iter().filter(|(u, j, _)| u != t || (if low { j < k } else { j > k })).cloned().collect();
        sides.push(apart(&more, eqs, &left, budget, close, guide)?);
    }
    disj_cases(&or, &sides[0], &sides[1])
}

fn gcd(a: i128, b: i128) -> i128 {
    match b {
        0 => a.abs(),
        _ => gcd(b, a % b),
    }
}

thread_local! {
    static SINGLE: RefCell<Memo<(), Res<Thm>>> = RefCell::new(Default::default());
}

fn single(eqs: &[Thm]) -> Res<Thm> {
    if eqs.len() < 4 {
        return single_do(eqs);
    }
    let h = hash_facts(0, eqs);
    if let Some(r) = SINGLE.with(|m| m.borrow().get(h, eqs, &())) {
        crate::stats::count("arith gcd hit");
        return r;
    }
    crate::stats::count("arith gcd miss");
    let r = single_do(eqs);
    SINGLE.with(|m| m.borrow_mut().put(h, eqs, (), r.clone(), cap(256)));
    r
}

fn single_do(eqs: &[Thm]) -> Res<Thm> {
    for th in eqs {
        let Some((a, b)) = th.concl().dest_eq() else { continue };
        let mut lin = Linear::default();
        let mut row = FxMap::default();
        let k = lin.row(a, b, &mut row)?;
        let g = row.values().fold(0, |g, c| gcd(g, *c));
        if g < 2 || k % g == 0 {
            continue;
        }
        let mut order: Vec<(usize, i128)> = row.iter().map(|(i, c)| (*i, *c)).filter(|p| p.1 != 0).collect();
        order.sort();
        let side = |positive: bool, extra: i128| -> Res<Term> {
            let mut sum = mk_numeral(extra as u128)?;
            for (i, c) in order.iter().filter(|p| (p.1 > 0) == positive) {
                let part = op("*", &mk_numeral((c.abs() / g) as u128)?, &lin.atoms[*i])?;
                sum = op("+", &part, &sum)?;
            }
            Ok(sum)
        };
        let (q, c) = (k.abs() / g, k.abs() % g);
        let (big, small) = match k > 0 {
            true => (side(false, 0)?, side(true, q)?),
            false => (side(true, 0)?, side(false, q)?),
        };
        let (g, c) = (mk_numeral(g as u128)?, mk_numeral(c as u128)?);
        let target = Term::eq(&op("*", &g, &big)?, &op("+", &op("*", &g, &small)?, &c)?)?;
        let step = linear(&target, std::slice::from_ref(th), 0)?;
        let zero = mk_numeral(0)?;
        let low = eval(&binary("<", &zero, &c)?)?.ok_or("bad remainder")?;
        let high = eval(&binary("<", &c, &g)?)?.ok_or("bad remainder")?;
        let lemma = with("arith_gcd", &[&g, &big, &small, &c])?;
        return mp(&mp(&mp(&lemma, &eqt_elim(&low)?)?, &eqt_elim(&high)?)?, &step);
    }
    Err("arith cannot prove this".into())
}

pub fn prove(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    crate::memo::room();
    linear(goal, facts, 1)
}

pub fn decide(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    crate::memo::room();
    linear(goal, facts, 2)
}

thread_local! {
    static WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn spend(cost: usize) -> Res<()> {
    WORK.with(|w| match w.get().checked_sub(cost / 8 + 1) {
        None => Err("decide: out of steps".to_string()),
        Some(left) => {
            w.set(left);
            Ok(())
        }
    })
}

const STEPS: usize = 200_000;

pub fn settle(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    crate::memo::room();
    WORK.with(|w| w.set(STEPS));
    MARK.with(|m| *m.borrow_mut() = unary("~", goal).ok());
    let done = settled(goal, facts);
    MARK.with(|m| *m.borrow_mut() = None);
    done
}

fn overflow(t: &Term, big: &Term) -> bool {
    t == big
        || match t.kind() {
            Kind::Const(n) => matches!(n.as_ref(), "WORD" | "WADD" | "WMUL" | "WSUB"),
            Kind::App(f, x) => overflow(f, big) || overflow(x, big),
            Kind::Abs(_, b) => overflow(b, big),
            _ => false,
        }
}

fn lengths(goal: &Term, facts: &[Thm]) -> Res<Vec<Thm>> {
    if overflow(goal, &mk_numeral(1 << 64)?) {
        return Ok(facts.to_vec());
    }
    let bounds = [mk_numeral(1 << 63)?, mk_numeral(1 << 60)?];
    Ok(facts.iter().filter(|th| !dest_binary("<", th.concl()).is_some_and(|(_, n)| bounds.contains(&n))).cloned().collect())
}

fn settled(goal: &Term, facts: &[Thm]) -> Res<Thm> {
    let facts = &lengths(goal, facts)?[..];
    let (mut lits, mut rules) = (vec![], vec![]);
    for th in facts {
        let c = th.concl();
        let inner = dest_unary("~", c).unwrap_or_else(|| c.clone());
        let head = crate::syntax::strip_app(&inner).0;
        let noise = ["installed", "tame", "meets", "moves_out", "moves_on", "stack", "fine", "reaches"];
        let off = matches!(head.kind(), Kind::Const(n) if noise.contains(&&**n))
            || inner.dest_eq().is_some_and(|(a, _)| *a.ty() != num() && *a.ty() != Type::bool());
        match open_quant("!", c).is_some() {
            _ if off => {}
            true => rules.push(flat(th).unwrap_or_else(|_| th.clone())),
            false => literals(&beta_rule(th)?, &mut lits)?,
        }
    }
    let (t0, debug) = (std::time::Instant::now(), std::env::var("PEL_DECIDE_DEBUG").is_ok());
    literals(&beta_rule(&Thm::assume(&unary("~", goal)?)?)?, &mut lits)?;
    updates(&mut lits)?;
    if debug {
        eprintln!("DECIDE start: {} lits {} rules, updates {:?}", lits.len(), rules.len(), t0.elapsed());
    }
    let mut seen: Vec<Term> = vec![];
    let mut reach: std::collections::HashSet<Term> = Default::default();
    let mut pending = vec![];
    reached(&unary("~", goal)?, &mut reach, &mut pending);
    let mut used: Vec<Vec<Term>> = vec![vec![]; rules.len()];
    for _ in 0..16 {
        loop {
            crate::auto::tick(1);
            let before = reach.len();
            for th in &lits {
                let mut sides = vec![];
                equations(th.concl(), &mut sides);
                for (a, b) in sides {
                    if reach.contains(&a) && !reach.contains(&b) {
                        reached(&b, &mut reach, &mut pending);
                    }
                }
            }
            if reach.len() == before {
                break;
            }
        }
        let ground = std::mem::take(&mut pending);
        let mut more = vec![];
        for (rule, used) in rules.iter().zip(used.iter_mut()) {
            instances(rule, &ground, &mut lits, &mut more, &mut seen, used)?;
        }
        if debug {
            eprintln!("DECIDE round: {} ground, {} instances, {:?}", ground.len(), more.len(), t0.elapsed());
        }
        if more.is_empty() {
            break;
        }
        if debug && more.len() > 20 {
            for th in &more {
                let t = crate::syntax::show(th.concl());
                eprintln!("  INST {}", &t[..t.len().min(230)]);
            }
        }
        for th in more.iter().take(80) {
            let th = beta_rule(th)?;
            reached(th.concl(), &mut reach, &mut pending);
            let Some((guard, _)) = dest_binary("==>", th.concl()) else {
                literals(&th, &mut lits)?;
                continue;
            };
            if !numeric(&guard) {
                literals(&th, &mut lits)?;
                continue;
            }
            let no = unary("~", &guard)?;
            if let Ok(yes) = linear(&guard, &[], 2) {
                literals(&mp(&th, &yes)?, &mut lits)?;
                continue;
            }
            if linear(&no, &[], 2).is_ok() {
                continue;
            }
            spend(lits.len())?;
            let first = linear(&guard, &lits, 2);
            if let Ok(yes) = first {
                literals(&mp(&th, &yes)?, &mut lits)?;
            } else if linear(&no, &lits, 2).is_err() {
                literals(&th, &mut lits)?;
            }
        }
        if debug {
            eprintln!("DECIDE guards done: {} lits, used {}, {:?}", lits.len(), STEPS - WORK.with(|w| w.get()), t0.elapsed());
        }
        updates(&mut lits)?;
        if debug {
            eprintln!("DECIDE updates done: {} lits, {:?}", lits.len(), t0.elapsed());
        }
    }
    let mut found = vec![];
    for th in &lits {
        differences(th.concl(), &mut found);
    }
    for (a, b) in found.iter().filter(|_| rule("arith_diff_ge").is_some()) {
        literals(&with("arith_diff_ge", &[a, b])?, &mut lits)?;
    }
    if debug {
        eprintln!("DECIDE wide: {} lits, used {}, {:?}", lits.len(), STEPS - WORK.with(|w| w.get()), t0.elapsed());
    }
    let shown = lits.clone();
    let done = wide(lits, &std::cell::Cell::new(64), &[]);
    if debug && done.is_err() {
        for th in &shown {
            let t = crate::syntax::show(th.concl());
            eprintln!("  LIT {}", &t[..t.len().min(260)]);
        }
    }
    if debug {
        eprintln!("DECIDE end: ok {}, used {}, {:?}", done.is_ok(), STEPS - WORK.with(|w| w.get()), t0.elapsed());
    }
    ccontr(goal, &done?)
}

fn reached(t: &Term, all: &mut std::collections::HashSet<Term>, new: &mut Vec<Term>) {
    let Kind::App(f, x) = t.kind() else { return };
    if dest_numeral(t).is_some() || !all.insert(t.clone()) {
        return;
    }
    new.push(t.clone());
    reached(f, all, new);
    reached(x, all, new);
}

fn equations(t: &Term, out: &mut Vec<(Term, Term)>) {
    if let Some(a) = dest_unary("~", t) {
        return equations(&a, out);
    }
    for op in ["/\\", "\\/", "==>"] {
        if let Some((a, b)) = dest_binary(op, t) {
            equations(&a, out);
            return equations(&b, out);
        }
    }
    if let Some((a, b)) = t.dest_eq() {
        if *a.ty() == num() {
            out.push((a.clone(), b.clone()));
        }
    }
}

fn numeric(t: &Term) -> bool {
    if let Some(a) = dest_unary("~", t) {
        return numeric(&a);
    }
    for op in ["/\\", "\\/", "==>"] {
        if let Some((a, b)) = dest_binary(op, t) {
            return numeric(&a) && numeric(&b);
        }
    }
    ["<", "<="].iter().any(|op| dest_binary(op, t).is_some()) || t.dest_eq().is_some_and(|(a, _)| *a.ty() == num())
}

fn subterms(t: &Term, out: &mut Vec<Term>) {
    let Kind::App(f, x) = t.kind() else { return };
    if dest_numeral(t).is_some() || out.contains(t) {
        return;
    }
    out.push(t.clone());
    subterms(f, out);
    subterms(x, out);
}

fn triggers(t: &Term, vars: &[Term], out: &mut Vec<Term>) {
    let Kind::App(f, x) = t.kind() else { return };
    let (head, args) = crate::syntax::strip_app(t);
    let plain = match head.kind() {
        Kind::Const(n) => !["+", "*", "<", "<=", "=", "/\\", "\\/", "==>", "~", "DIV", "MOD", "COND", "SUC", "DIFF", "!", "?"].contains(&&**n),
        Kind::Var(_) => !vars.contains(&head),
        _ => false,
    };
    if plain && !args.is_empty() && vars.iter().all(|v| t.has_free(v)) && !out.contains(t) {
        out.push(t.clone());
        return;
    }
    triggers(f, vars, out);
    triggers(x, vars, out);
}

fn inside(small: &Term, t: &Term) -> bool {
    match t.kind() {
        Kind::App(f, x) => f == small || x == small || inside(small, f) || inside(small, x),
        _ => false,
    }
}

fn grown(t: &Term, used: &[Term]) -> bool {
    used.iter().any(|b| inside(b, t) && used.iter().any(|a| inside(a, b)))
}

fn flat(th: &Thm) -> Res<Thm> {
    if let Some((x, _)) = open_quant("!", th.concl()) {
        return gen(&x, &flat(&spec(&x, th)?)?);
    }
    let Some((g, _)) = dest_binary("==>", th.concl()) else { return Ok(th.clone()) };
    let mut cur = flat(&undisch(th)?)?;
    let mut vars = vec![];
    while let Some((v, _)) = open_quant("!", cur.concl()) {
        cur = spec(&v, &cur)?;
        vars.push(v);
    }
    if vars.is_empty() {
        return Ok(th.clone());
    }
    let mut out = disch(&g, &cur)?;
    for v in vars.iter().rev() {
        out = gen(v, &out)?;
    }
    Ok(out)
}

fn partial(t: &Term, vars: &[Term], out: &mut Vec<Term>) {
    let Kind::App(f, x) = t.kind() else { return };
    let (head, args) = crate::syntax::strip_app(t);
    let plain = match head.kind() {
        Kind::Const(n) => !["+", "*", "<", "<=", "=", "/\\", "\\/", "==>", "~", "DIV", "MOD", "COND", "SUC", "DIFF", "!", "?"].contains(&&**n),
        Kind::Var(_) => !vars.contains(&head),
        _ => false,
    };
    if plain && !args.is_empty() && vars.iter().any(|v| t.has_free(v)) && !out.contains(t) {
        out.push(t.clone());
        return;
    }
    partial(f, vars, out);
    partial(x, vars, out);
}

fn instances(rule: &Thm, ground: &[Term], lits: &mut [Thm], more: &mut Vec<Thm>, seen: &mut Vec<Term>, used: &mut Vec<Term>) -> Res<()> {
    let (mut vars, mut body) = (vec![], rule.concl().clone());
    while let Some((x, inner)) = open_quant("!", &body) {
        vars.push(x);
        body = inner;
    }
    let at = |m: &crate::simp::Match| -> Res<Option<Thm>> {
        let mut th = rule.clone();
        for v in &vars {
            let Some(t) = m.get(v) else { return Ok(None) };
            th = spec(t, &th)?;
        }
        Ok(Some(th))
    };
    let opens = match body.dest_eq() {
        Some((l, _)) => matches!(crate::syntax::strip_app(l).0.kind(), Kind::Const(_)) && vars.iter().all(|v| l.has_free(v)),
        None => false,
    };
    if opens {
        let (l, _) = body.dest_eq().ok_or("bad rule")?;
        for _ in 0..40 {
            let mut all = vec![];
            for th in lits.iter() {
                subterms(th.concl(), &mut all);
            }
            let mut hit = None;
            for t in &all {
                let mut m = crate::simp::Match::default();
                if crate::simp::match_term(l, t, &vars, &mut vec![], &mut m) && m.types.is_empty() {
                    hit = at(&m)?.map(|eq| (t.clone(), eq));
                    break;
                }
            }
            let Some((t, eq)) = hit else { break };
            for th in lits.iter_mut() {
                if let Some(conv) = replace(th.concl(), &t, &eq)? {
                    *th = beta_rule(&Thm::eq_mp(&conv, th)?)?;
                }
            }
        }
        return Ok(());
    }
    let mut pats = vec![];
    triggers(&body, &vars, &mut pats);
    if pats.is_empty() && vars.len() == 2 {
        let mut some = vec![];
        partial(&body, &vars, &mut some);
        let of = |v: &Term| some.iter().find(|p| p.has_free(v) && vars.iter().filter(|w| p.has_free(w)).count() == 1).cloned();
        if let (Some(p), Some(q)) = (of(&vars[0]), of(&vars[1])) {
            let mut made = 0;
            for t in ground {
                let mut m = crate::simp::Match::default();
                if !crate::simp::match_term(&p, t, &vars, &mut vec![], &mut m) || !m.types.is_empty() {
                    continue;
                }
                for u in ground {
                    let mut both = m.clone();
                    if made >= 64 || !crate::simp::match_term(&q, u, &vars, &mut vec![], &mut both) || !both.types.is_empty() {
                        continue;
                    }
                    let Some(th) = at(&both)? else { continue };
                    let values: Vec<Term> = vars.iter().filter_map(|v| both.get(v).cloned()).collect();
                    if values.iter().any(|t| grown(t, used)) {
                        continue;
                    }
                    for t in values {
                if !used.contains(&t) {
                    used.push(t);
                }
            }
                    if !seen.contains(th.concl()) {
                        seen.push(th.concl().clone());
                        more.push(th);
                        made += 1;
                    }
                }
            }
        }
        return Ok(());
    }
    for pat in &pats {
        for t in ground {
            let mut m = crate::simp::Match::default();
            if !crate::simp::match_term(pat, t, &vars, &mut vec![], &mut m) || !m.types.is_empty() {
                continue;
            }
            let Some(th) = at(&m)? else { continue };
            let values: Vec<Term> = vars.iter().filter_map(|v| m.get(v).cloned()).collect();
            if values.iter().any(|t| grown(t, used)) {
                continue;
            }
            for t in values {
                if !used.contains(&t) {
                    used.push(t);
                }
            }
            if !seen.contains(th.concl()) {
                seen.push(th.concl().clone());
                more.push(th);
            }
        }
    }
    Ok(())
}

fn updates(lits: &mut Vec<Thm>) -> Res<()> {
    if rule("arith_update").is_none() {
        return Ok(());
    }
    fn find(t: &Term) -> Option<(Term, Vec<Term>)> {
        let Kind::App(f, x) = t.kind() else { return None };
        if let Some(found) = find(f).or_else(|| find(x)) {
            return Some(found);
        }
        let (head, args) = crate::syntax::strip_app(t);
        (is_const(&head, "UPDATE") && args.len() == 4 && *t.ty() == num()).then(|| (t.clone(), args))
    }
    for _ in 0..400 {
        let Some((t, args)) = lits.iter().find_map(|th| find(th.concl())) else { return Ok(()) };
        let (f, a, v, x) = (&args[0], &args[1], &args[2], &args[3]);
        let mut eq = with("arith_update", &[f, a, v, x])?;
        if dest_numeral(a).is_some() && dest_numeral(x).is_some() {
            let c = Term::eq(x, a)?;
            let rest = Term::app(f, x)?;
            let short = match linear(&c, &[], 0) {
                Ok(yes) => mp(&with("arith_cond_t", &[&c, v, &rest])?, &yes)?,
                Err(_) => mp(&with("arith_cond_f", &[&c, v, &rest])?, &linear(&unary("~", &c)?, &[], 0)?)?,
            };
            eq = Thm::trans(&eq, &short)?;
        }
        let mut next = vec![];
        for th in lits.iter() {
            match replace(th.concl(), &t, &eq)? {
                Some(conv) => literals(&beta_rule(&Thm::eq_mp(&conv, th)?)?, &mut next)?,
                None => next.push(th.clone()),
            }
        }
        *lits = next;
    }
    Ok(())
}

fn learn(lits: &mut Vec<Thm>) -> Res<bool> {
    let mut changed = false;
    let mut at = 0;
    while at < lits.len() {
        let Some((l, r)) = dest_binary("\\/", lits[at].concl()) else {
            at += 1;
            continue;
        };
        let mut got = None;
        for (side, other, left) in [(&l, &r, true), (&r, &l, false)] {
            let Some(guard) = dest_unary("~", side).filter(numeric) else { continue };
            spend(lits.len())?;
            let Ok(yes) = linear(&guard, lits, 2) else { continue };
            let dead = mp(&not_elim(&Thm::assume(side)?)?, &yes)?;
            let (a, b) = (contr(other, &dead)?, Thm::assume(other)?);
            got = Some(match left {
                true => disj_cases(&lits[at], &a, &b)?,
                false => disj_cases(&lits[at], &b, &a)?,
            });
            break;
        }
        match got {
            Some(th) => {
                lits.remove(at);
                literals(&th, lits)?;
                changed = true;
            }
            None => at += 1,
        }
    }
    Ok(changed)
}

fn differences(t: &Term, out: &mut Vec<(Term, Term)>) {
    if let Some(pair) = dest_binary("DIFF", t) {
        if !out.contains(&pair) {
            out.push(pair);
        }
    }
    if let Kind::App(f, x) = t.kind() {
        differences(f, out);
        differences(x, out);
    }
}

fn literals(th: &Thm, out: &mut Vec<Thm>) -> Res<()> {
    let c = th.concl().clone();
    if dest_binary("/\\", &c).is_some() {
        literals(&conjunct1(th)?, out)?;
        return literals(&conjunct2(th)?, out);
    }
    if let Some((a, b)) = dest_binary("==>", &c) {
        let na = unary("~", &a)?;
        let left = disj2(&na, &mp(th, &Thm::assume(&a)?)?)?;
        let right = disj1(&Thm::assume(&na)?, &b)?;
        out.push(disj_cases(&em(&a)?, &left, &right)?);
        return Ok(());
    }
    if let Some(inner) = dest_unary("~", &c) {
        let f = not_elim(th)?;
        if let Some((a, b)) = dest_binary("\\/", &inner) {
            literals(&not_intro(&disch(&a, &mp(&f, &disj1(&Thm::assume(&a)?, &b)?)?)?)?, out)?;
            return literals(&not_intro(&disch(&b, &mp(&f, &disj2(&a, &Thm::assume(&b)?)?)?)?)?, out);
        }
        if let Some((a, b)) = dest_binary("==>", &inner) {
            let no = Thm::assume(&unary("~", &a)?)?;
            let imp = disch(&a, &contr(&b, &mp(&not_elim(&no)?, &Thm::assume(&a)?)?)?)?;
            literals(&ccontr(&a, &mp(&f, &imp)?)?, out)?;
            return literals(&not_intro(&disch(&b, &mp(&f, &disch(&a, &Thm::assume(&b)?)?)?)?)?, out);
        }
        if let Some((a, b)) = dest_binary("/\\", &inner) {
            let nb = not_intro(&disch(&b, &mp(&f, &conj(&Thm::assume(&a)?, &Thm::assume(&b)?)?)?)?)?;
            let na = unary("~", &a)?;
            let left = disj2(&na, &nb)?;
            let right = disj1(&Thm::assume(&na)?, nb.concl())?;
            out.push(disj_cases(&em(&a)?, &left, &right)?);
            return Ok(());
        }
        if let Some(a) = dest_unary("~", &inner) {
            return literals(&ccontr(&a, &mp(&f, &Thm::assume(&inner)?)?)?, out);
        }
    }
    out.push(th.clone());
    Ok(())
}

fn replace(t: &Term, l: &Term, eq: &Thm) -> Res<Option<Thm>> {
    if t == l {
        return Ok(Some(eq.clone()));
    }
    let Kind::App(f, x) = t.kind() else { return Ok(None) };
    Ok(match (replace(f, l, eq)?, replace(x, l, eq)?) {
        (None, None) => None,
        (a, b) => Some(Thm::comb(&a.map_or_else(|| Thm::refl(f), Ok)?, &b.map_or_else(|| Thm::refl(x), Ok)?)?),
    })
}

fn choice(t: &Term) -> Option<(Term, Term, Term)> {
    let Kind::App(f, x) = t.kind() else { return None };
    let (head, args) = crate::syntax::strip_app(t);
    if is_const(&head, "COND") && args.len() == 3 && *args[1].ty() == num() {
        return Some((args[0].clone(), args[1].clone(), args[2].clone()));
    }
    choice(f).or_else(|| choice(x))
}

fn calls(t: &Term, out: &mut Vec<Term>) {
    let Kind::App(f, x) = t.kind() else { return };
    if dest_numeral(t).is_some() {
        return;
    }
    if *t.ty() == num() {
        let (head, args) = crate::syntax::strip_app(t);
        let own = matches!(head.kind(), Kind::Const(n) if matches!(&**n, "+" | "SUC" | "COND")
            || &**n == "*" && args.iter().any(|t| dest_numeral(t).is_some()));
        if !own && !matches!(head.kind(), Kind::Abs(..)) && !out.contains(t) {
            out.push(t.clone());
        }
    }
    calls(f, out);
    calls(x, out);
}

fn same_calls(lits: &mut [Thm], failed: &mut std::collections::HashSet<(Term, Term)>, all: bool) -> Res<bool> {
    let mark = MARK.with(|m| m.borrow().clone());
    let (mut atoms, mut hot) = (vec![], vec![]);
    for th in lits.iter() {
        calls(th.concl(), &mut atoms);
        if mark.as_ref().is_some_and(|m| th.hyps().contains(m)) {
            calls(th.concl(), &mut hot);
        }
    }
    atoms.sort_by_cached_key(|t| (crate::syntax::show(t).len(), crate::syntax::show(t)));
    let mut pairs = vec![];
    for i in 0..atoms.len() {
        let (head, args) = crate::syntax::strip_app(&atoms[i]);
        for j in 0..i {
            let (other, theirs) = crate::syntax::strip_app(&atoms[j]);
            if head != other || args.len() != theirs.len() || failed.contains(&(atoms[i].clone(), atoms[j].clone())) {
                continue;
            }
            let mut apart = false;
            for (x, y) in args.iter().zip(&theirs).filter(|(x, y)| x != y) {
                apart |= *x.ty() != num() || {
                    let (row, k) = row_of(&mut Linear::default(), x, y)?;
                    row.is_empty() && k != 0
                };
            }
            if apart {
                continue;
            }
            let cold = !hot.contains(&atoms[i]) && !hot.contains(&atoms[j]);
            if all || !cold {
                pairs.push((cold, i, j));
            }
        }
    }
    pairs.sort();
    let mut tried = 0;
    {
        for (_, i, j) in pairs {
            let (head, args) = crate::syntax::strip_app(&atoms[i]);
            let (_, theirs) = crate::syntax::strip_app(&atoms[j]);
            let pair = (atoms[i].clone(), atoms[j].clone());
            if tried == 60 {
                return Ok(true);
            }
            tried += 1;
            spend(lits.len())?;
            let mut eq = Some(Thm::refl(&head)?);
            for (x, y) in args.iter().zip(&theirs) {
                let arg = match x == y {
                    true => Thm::refl(x).ok(),
                    false if *x.ty() == num() => linear(&Term::eq(x, y)?, lits, 2).ok(),
                    false => None,
                };
                eq = match (eq, arg) {
                    (Some(e), Some(a)) => Some(Thm::comb(&e, &a)?),
                    _ => None,
                };
            }
            if std::env::var("PEL_DECIDE_DEBUG").is_ok() {
                let (a, b) = (crate::syntax::show(&atoms[i]), crate::syntax::show(&atoms[j]));
                eprintln!("  PAIR {} {} ~ {}", eq.is_some(), &a[..a.len().min(110)], &b[..b.len().min(110)]);
            }
            let Some(eq) = eq else {
                failed.insert(pair);
                continue;
            };
            for th in lits.iter_mut() {
                if let Some(conv) = replace(th.concl(), &atoms[i], &eq)? {
                    *th = Thm::eq_mp(&conv, th)?;
                }
            }
            return Ok(true);
        }
    }
    Ok(false)
}

type Pairs = std::collections::HashSet<(Term, Term)>;

fn closing(lits: &mut Vec<Thm>, all: bool, failed: &mut Pairs) -> Res<Result<Thm, String>> {
    let f = Term::constant("F", Type::bool())?;
    let mut e = String::new();
    let mut fresh = false;
    for _ in 0..80 {
        spend(lits.len())?;
        match linear(&f, lits, 2) {
            Ok(th) => return Ok(Ok(th)),
            Err(why) => e = why,
        }
        if learn(lits)? {
            fresh = true;
            continue;
        }
        if same_calls(lits, failed, all)? {
            continue;
        }
        if !fresh {
            break;
        }
        fresh = false;
        failed.clear();
    }
    Ok(Err(e))
}

fn fork(lits: &[Thm], failed: &Pairs, tried: &[Term]) -> Res<Option<Term>> {
    let Some(mark) = MARK.with(|m| m.borrow().clone()) else { return Ok(None) };
    let mut seed = vec![];
    calls(&mark, &mut seed);
    let mut present = vec![];
    for th in lits {
        calls(th.concl(), &mut present);
    }
    let mut found: Vec<(usize, String, Term)> = vec![];
    for (a, b) in failed {
        if !(seed.contains(a) || seed.contains(b)) || !present.contains(a) || !present.contains(b) {
            continue;
        }
        let (head, xs) = crate::syntax::strip_app(a);
        let (_, ys) = crate::syntax::strip_app(b);
        if matches!(head.kind(), Kind::Const(n) if ["DIV", "MOD"].contains(&&**n)) {
            continue;
        }
        let differ: Vec<_> = xs.iter().zip(&ys).filter(|(x, y)| x != y).collect();
        let [(x, y)] = differ[..] else { continue };
        if *x.ty() != num() {
            continue;
        }
        let eq = Term::eq(x, y)?;
        if !tried.contains(&eq) {
            let shown = crate::syntax::show(&eq);
            found.push((shown.len(), shown, eq));
        }
    }
    found.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
    Ok(found.into_iter().next().map(|f| f.2))
}

fn wide(mut lits: Vec<Thm>, budget: &std::cell::Cell<usize>, tried: &[Term]) -> Res<Thm> {
    let mut failed = Pairs::default();
    let mut e = match closing(&mut lits, false, &mut failed)? {
        Ok(th) => return Ok(th),
        Err(e) => e,
    };
    if budget.get() == 0 {
        return Err(e);
    }
    budget.set(budget.get() - 1);
    if let Some((c, a, b)) = lits.iter().find_map(|th| choice(th.concl())) {
        let mut sides = vec![];
        for (side, name) in [(c.clone(), "arith_cond_t"), (unary("~", &c)?, "arith_cond_f")] {
            let given = Thm::assume(&side)?;
            let eq = mp(&with(name, &[&c, &a, &b])?, &given)?;
            let l = eq.concl().dest_eq().ok_or("bad rule")?.0.clone();
            let mut more = vec![];
            for th in &lits {
                match replace(th.concl(), &l, &eq)? {
                    Some(conv) => literals(&Thm::eq_mp(&conv, th)?, &mut more)?,
                    None => more.push(th.clone()),
                }
            }
            literals(&given, &mut more)?;
            sides.push(wide(more, budget, tried)?);
        }
        return disj_cases(&em(&c)?, &sides[0], &sides[1]);
    }
    if let Some(g) = fork(&lits, &failed, tried)? {
        if std::env::var("PEL_DECIDE_DEBUG").is_ok() {
            let t = crate::syntax::show(&g);
            eprintln!("  FORK budget {} left {}: {}", budget.get(), WORK.with(|w| w.get()), &t[..t.len().min(200)]);
        }
        let mut next = tried.to_vec();
        next.push(g.clone());
        let mut sides = vec![];
        for side in [g.clone(), unary("~", &g)?] {
            let mut more = lits.clone();
            literals(&Thm::assume(&side)?, &mut more)?;
            sides.push(wide(more, budget, &next)?);
        }
        return disj_cases(&em(&g)?, &sides[0], &sides[1]);
    }
    let mark = MARK.with(|m| m.borrow().clone());
    let mut hot = vec![];
    for th in lits.iter().filter(|th| mark.as_ref().is_some_and(|m| th.hyps().contains(m))) {
        parts(th.concl(), &mut hot);
    }
    let guard = |th: &Thm| -> Option<Term> {
        let (l, r) = dest_binary("\\/", th.concl())?;
        [l, r].iter().find_map(|side| {
            let g = dest_unary("~", side)?;
            let mut own = vec![];
            parts(&g, &mut own);
            (numeric(&g) && own.iter().any(|a| hot.contains(a))).then_some(g)
        })
    };
    if let Some((at, g)) = (0..lits.len()).find_map(|i| guard(&lits[i]).map(|g| (i, g))) {
        if std::env::var("PEL_DECIDE_DEBUG").is_ok() {
            let t = crate::syntax::show(&g);
            eprintln!("  CASE budget {} left {}: {}", budget.get(), WORK.with(|w| w.get()), &t[..t.len().min(200)]);
        }
        let no = unary("~", &g)?;
        let mut sides = vec![];
        for (side, drop) in [(&g, false), (&no, true)] {
            let mut more = lits.clone();
            if drop {
                more.remove(at);
            }
            literals(&Thm::assume(side)?, &mut more)?;
            sides.push(wide(more, budget, tried)?);
        }
        return disj_cases(&em(&g)?, &sides[0], &sides[1]);
    }
    e = match closing(&mut lits, true, &mut failed)? {
        Ok(th) => return Ok(th),
        Err(e) => e,
    };
    let Some(at) = lits.iter().position(|th| dest_binary("\\/", th.concl()).is_some()) else { return Err(e) };
    let or = lits.remove(at);
    let (l, r) = dest_binary("\\/", or.concl()).ok_or("bad fact")?;
    let mut sides = vec![];
    for side in [&l, &r] {
        let mut more = lits.clone();
        literals(&Thm::assume(side)?, &mut more)?;
        sides.push(wide(more, budget, tried)?);
    }
    disj_cases(&or, &sides[0], &sides[1])
}

#[derive(Clone, Default)]
struct Known {
    all: Vec<Thm>,
    eqs: Vec<Thm>,
    nes: Vec<(Term, u128, Thm)>,
    ors: Vec<Thm>,
}

fn spread(th: &Thm, k: &mut Known) -> Res<()> {
    let c = th.concl().clone();
    if dest_binary("/\\", &c).is_some() {
        spread(&conjunct1(th)?, k)?;
        return spread(&conjunct2(th)?, k);
    }
    if dest_binary("\\/", &c).is_some() {
        k.ors.push(th.clone());
        return Ok(());
    }
    if let Some(inner) = dest_unary("~", &c) {
        let f = not_elim(th)?;
        if let Some((a, b)) = dest_binary("\\/", &inner) {
            let na = not_intro(&disch(&a, &mp(&f, &disj1(&Thm::assume(&a)?, &b)?)?)?)?;
            let nb = not_intro(&disch(&b, &mp(&f, &disj2(&a, &Thm::assume(&b)?)?)?)?)?;
            spread(&na, k)?;
            return spread(&nb, k);
        }
        if let Some((a, b)) = dest_binary("==>", &inner) {
            let no = Thm::assume(&unary("~", &a)?)?;
            let imp = disch(&a, &contr(&b, &mp(&not_elim(&no)?, &Thm::assume(&a)?)?)?)?;
            let ya = ccontr(&a, &mp(&f, &imp)?)?;
            let nb = not_intro(&disch(&b, &mp(&f, &disch(&a, &Thm::assume(&b)?)?)?)?)?;
            spread(&ya, k)?;
            return spread(&nb, k);
        }
        if let Some((a, b)) = dest_binary("/\\", &inner) {
            let (ya, yb) = (Thm::assume(&a)?, Thm::assume(&b)?);
            let nb = not_intro(&disch(&b, &mp(&f, &conj(&ya, &yb)?)?)?)?;
            let na = unary("~", &a)?;
            let left = disj2(&na, &nb)?;
            let right = disj1(&Thm::assume(&na)?, nb.concl())?;
            k.ors.push(disj_cases(&em(&a)?, &left, &right)?);
            return Ok(());
        }
        if let Some(a) = dest_unary("~", &inner) {
            return spread(&ccontr(&a, &mp(&f, &Thm::assume(&inner)?)?)?, k);
        }
    }
    collect(th, &mut k.all)?;
    equalities(th, &mut k.eqs)?;
    unequal(th, &mut k.nes)
}

fn scan_divisions(t: &Term, out: &mut Vec<(Term, Term)>) -> bool {
    let Kind::App(f, x) = t.kind() else { return false };
    let mut found = false;
    if let Kind::App(op, a) = f.kind() {
        if matches!(op.kind(), Kind::Const(n) if matches!(&**n, "DIV" | "MOD")) && dest_numeral(x).is_some_and(|v| v > 0) {
            found = true;
            if !out.iter().any(|p| &p.0 == a && &p.1 == x) {
                out.push((a.clone(), x.clone()));
            }
        }
    }
    found |= scan_divisions(f, out);
    found |= scan_divisions(x, out);
    found
}

fn divisions(t: &Term, out: &mut Vec<(Term, Term)>) {
    let key = std::ptr::from_ref(t.kind());
    if UNDIVIDED.with_borrow(|memo| memo.contains_key(&key)) {
        return;
    }
    if !scan_divisions(t, out) {
        UNDIVIDED.with_borrow_mut(|memo| {
            if memo.len() < cap(4096) {
                memo.insert(key, t.clone());
            }
        });
    }
}

fn divided(goal: &Term, k: &mut Known) -> Res<()> {
    let mut found = vec![];
    divisions(goal, &mut found);
    for th in &k.all {
        divisions(th.concl(), &mut found);
    }
    for (_, _, th) in &k.nes {
        divisions(th.concl(), &mut found);
    }
    let zero = mk_numeral(0)?;
    for (a, n) in found {
        let pos = eval(&binary("<", &zero, &n)?)?.ok_or("bad divisor")?;
        let th = mp(&with("arith_div_mod", &[&a, &n])?, &eqt_elim(&pos)?)?;
        collect(&th, &mut k.all)?;
        equalities(&th, &mut k.eqs)?;
    }
    Ok(())
}

type Row = (FxMap<usize, i128>, i128);

fn row_of(lin: &mut Linear, a: &Term, b: &Term) -> Res<Row> {
    let mut row = FxMap::default();
    let k = lin.row(a, b, &mut row)?;
    row.retain(|_, c| *c != 0);
    Ok((row, k))
}

fn bounds(count: usize, rows: &[Row]) -> Res<(Vec<i128>, Vec<Option<i128>>)> {
    let (mut lo, mut hi) = (vec![0; count], vec![None; count]);
    for (row, k) in rows.iter().filter(|r| r.0.len() == 1) {
        let (&i, &c) = row.iter().next().ok_or("bad row")?;
        if c > 0 {
            lo[i] = lo[i].max((-k).div_euclid(c) + i128::from((-k).rem_euclid(c) != 0));
        } else {
            let most = k.div_euclid(-c);
            hi[i] = Some(hi[i].map_or(most, |h: i128| h.min(most)));
        }
    }
    Ok((lo, hi))
}

enum Find {
    Odd(Row),
    Cut(Vec<(usize, i128)>, i128, i128),
    Nothing,
}

fn inequalities(lin: &mut Linear, all: &[Thm]) -> Res<Vec<Row>> {
    let mut rows = Vec::with_capacity(all.len());
    for th in all {
        let (a, b) = dest_binary("<=", th.concl()).ok_or("bad fact")?;
        rows.push(row_of(lin, &a, &b)?);
    }
    Ok(rows)
}

fn scan(lin: &mut Linear, all: &[Thm], eqs: &[Thm], tried: &[Term]) -> Res<Find> {
    let rows = inequalities(lin, all)?;
    let (lo, hi) = bounds(lin.atoms.len(), &rows)?;
    scan_bounds(lin, &lo, &hi, eqs, tried)
}

fn scan_bounds(lin: &mut Linear, lo: &[i128], hi: &[Option<i128>], eqs: &[Thm], tried: &[Term]) -> Res<Find> {
    let stop = || "arith cannot prove this".to_string();
    let mut rows = Vec::<Row>::with_capacity(eqs.len());
    let fixed: Vec<_> = (0..lo.len()).filter(|&i| hi[i] == Some(lo[i])).collect();
    for th in eqs {
        let Some((a, b)) = th.concl().dest_eq() else { continue };
        let (mut row, mut k) = row_of(lin, a, b)?;
        for &i in &fixed {
            if let Some(c) = row.remove(&i) {
                k = c.checked_mul(lo[i]).and_then(|v| v.checked_add(k)).ok_or_else(stop)?;
            }
        }
        rows.push((row, k));
    }
    let open = |i: &usize| hi.get(*i).copied().flatten().is_none();
    let mut cut: Option<(i128, Find)> = None;
    loop {
        for (row, k) in &rows {
            let g = row.values().fold(0, |g, c| gcd(g, *c));
            if g >= 2 && k % g != 0 {
                return Ok(Find::Odd((row.clone(), *k)));
            }
            let mut steps: Vec<i128> = row.values().map(|c| c.abs()).filter(|c| *c >= 2).collect();
            steps.sort();
            steps.dedup();
            for g in steps {
                if row.iter().any(|(i, c)| c % g != 0 && open(i)) {
                    continue;
                }
                let (mut least, mut most) = (*k, *k);
                for (i, c) in row.iter().filter(|p| p.1 % g != 0) {
                    let (l, h) = (c.checked_mul(lo[*i]).ok_or_else(stop)?, c.checked_mul(hi[*i].unwrap_or(0)).ok_or_else(stop)?);
                    least = least.checked_add(l.min(h)).ok_or_else(stop)?;
                    most = most.checked_add(l.max(h)).ok_or_else(stop)?;
                }
                let (high, low) = (most.checked_neg().ok_or_else(stop)?, least.checked_neg().ok_or_else(stop)?);
                let (m1, m2) = (high.div_euclid(g) + i128::from(high.rem_euclid(g) != 0), low.div_euclid(g));
                let width = m2.checked_sub(m1).ok_or_else(stop)?.max(0);
                if width <= 16 && cut.as_ref().map_or(true, |c| width < c.0) {
                    let mut parts: Vec<(usize, i128)> = row.iter().filter(|p| p.1 % g == 0).map(|(i, c)| (*i, c / g)).collect();
                    parts.sort();
                    if parts.len() < row.len() && !tried.contains(&mark(lin, &parts)?) {
                        cut = Some((width, Find::Cut(parts, m1, m2)));
                    }
                }
            }
        }
        let unit = |row: &FxMap<usize, i128>| {
            row.iter().filter(|p| p.1.abs() == 1).map(|(i, c)| (!open(i), *i, *c)).min()
        };
        let Some(at) = rows.iter().position(|(row, _)| unit(row).is_some_and(|u| !u.0)).or_else(|| rows.iter().position(|(row, _)| unit(row).is_some()))
        else {
            return Ok(cut.map_or(Find::Nothing, |c| c.1));
        };
        let (pivot, pk) = rows.remove(at);
        let (_, j, s) = unit(&pivot).ok_or_else(stop)?;
        for (row, k) in rows.iter_mut() {
            let Some(&c) = row.get(&j) else { continue };
            let m = c.checked_mul(s).ok_or_else(stop)?;
            for (i, d) in &pivot {
                let v = m.checked_mul(*d).and_then(|x| row.get(i).copied().unwrap_or(0).checked_sub(x)).ok_or_else(stop)?;
                row.insert(*i, v);
            }
            *k = m.checked_mul(pk).and_then(|x| k.checked_sub(x)).ok_or_else(stop)?;
            row.retain(|_, c| *c != 0);
        }
    }
}

fn odd(lin: &Linear, row: &FxMap<usize, i128>, k: i128, all: &[Thm]) -> Res<Thm> {
    let g = row.values().fold(0, |g, c| gcd(g, *c));
    let mut order: Vec<(usize, i128)> = row.iter().map(|(i, c)| (*i, c / g)).collect();
    order.sort();
    let (q, c) = (k.abs() / g, k.abs() % g);
    let (big, small) = match k > 0 {
        true => (total(lin, &order, false, 0)?, total(lin, &order, true, q)?),
        false => (total(lin, &order, true, 0)?, total(lin, &order, false, q)?),
    };
    let (g, c) = (mk_numeral(g as u128)?, mk_numeral(c as u128)?);
    let target = Term::eq(&op("*", &g, &big)?, &op("+", &op("*", &g, &small)?, &c)?)?;
    let step = linear(&target, all, 0)?;
    let zero = mk_numeral(0)?;
    let low = eval(&binary("<", &zero, &c)?)?.ok_or("bad remainder")?;
    let high = eval(&binary("<", &c, &g)?)?.ok_or("bad remainder")?;
    let lemma = with("arith_gcd", &[&g, &big, &small, &c])?;
    mp(&mp(&mp(&lemma, &eqt_elim(&low)?)?, &eqt_elim(&high)?)?, &step)
}

fn mark(lin: &Linear, parts: &[(usize, i128)]) -> Res<Term> {
    binary("<=", &total(lin, parts, true, 0)?, &total(lin, parts, false, 0)?)
}

fn total(lin: &Linear, parts: &[(usize, i128)], positive: bool, extra: i128) -> Res<Term> {
    let mut sum = mk_numeral(extra as u128)?;
    for (i, c) in parts.iter().filter(|p| (p.1 > 0) == positive) {
        sum = op("+", &op("*", &mk_numeral(c.unsigned_abs())?, &lin.atoms[*i])?, &sum)?;
    }
    Ok(sum)
}

fn chain(lin: &Linear, parts: &[(usize, i128)], m: i128, last: i128, all: &[Thm], eqs: &[Thm], tried: &[Term], budget: &std::cell::Cell<usize>) -> Res<Thm> {
    let stop = || "arith cannot prove this".to_string();
    if budget.get() == 0 {
        return Err(stop());
    }
    budget.set(budget.get() - 1);
    let (p, n) = match m >= 0 {
        true => (total(lin, parts, true, 0)?, total(lin, parts, false, m)?),
        false => (total(lin, parts, true, -m)?, total(lin, parts, false, 0)?),
    };
    let (cut, eq) = (binary("<=", &p, &n)?, Term::eq(&p, &n)?);
    let or = em(&cut)?;
    let mut here = all.to_vec();
    collect(&Thm::assume(&cut)?, &mut here)?;
    let left = refute(&here).or_else(|e| {
        let mut eqs = eqs.to_vec();
        eqs.push(linear(&eq, &here, 0).map_err(|_| e)?);
        integral(&here, &eqs, tried, budget)
    })?;
    let mut above = all.to_vec();
    collect(&Thm::assume(&unary("~", &cut)?)?, &mut above)?;
    let right = match m >= last {
        true => refute(&above)?,
        false => chain(lin, parts, m + 1, last, &above, eqs, tried, budget)?,
    };
    disj_cases(&or, &left, &right)
}

fn integral(all: &[Thm], eqs: &[Thm], tried: &[Term], budget: &std::cell::Cell<usize>) -> Res<Thm> {
    let stop = || "arith cannot prove this".to_string();
    let mut lin = Linear::default();
    let rows = inequalities(&mut lin, all)?;
    let (lo, hi) = bounds(lin.atoms.len(), &rows)?;
    let found = scan_bounds(&mut lin, &lo, &hi, eqs, tried)?;
    if let Find::Odd((row, k)) = &found {
        return odd(&lin, row, *k, all);
    }
    if let Find::Cut(parts, m1, m2) = &found {
        let mut tried = tried.to_vec();
        tried.push(mark(&lin, parts)?);
        return chain(&lin, parts, m1 - 1, *m2, all, eqs, &tried, budget);
    }
    if budget.get() == 0 {
        return Err(stop());
    }
    budget.set(budget.get() - 1);
    let (mut low, mut high): (Vec<i128>, Vec<Option<i128>>) = (vec![0; lin.atoms.len()], vec![None; lin.atoms.len()]);
    let mut cuts: Vec<(usize, i128)> = vec![];
    for _ in 0..6 {
        let mut changed = false;
        for (row, k) in &rows {
            for (&j, &c) in row.iter() {
                let mut rest = Some(-*k);
                for (&i, &d) in row.iter().filter(|p| *p.0 != j) {
                    let most = if d > 0 { high[i].and_then(|h| d.checked_mul(h)) } else { d.checked_mul(low[i]) };
                    rest = rest.zip(most).and_then(|(r, m)| r.checked_sub(m));
                }
                let Some(rest) = rest else { continue };
                if c > 0 {
                    let least = rest.div_euclid(c) + i128::from(rest.rem_euclid(c) != 0);
                    if least > low[j] {
                        changed = true;
                        low[j] = least;
                        if c >= 2 && rest.rem_euclid(c) != 0 && least >= 1 {
                            cuts.push((j, least - 1));
                        }
                    }
                } else {
                    let most = (-rest).div_euclid(-c);
                    if most >= 0 && high[j].is_none_or(|h| most < h) {
                        changed = true;
                        high[j] = Some(most);
                        if c <= -2 && (-rest).rem_euclid(-c) != 0 {
                            cuts.push((j, most));
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (i, most) in cuts {
        let cut = binary("<=", &lin.atoms[i], &mk_numeral(most as u128)?)?;
        if tried.contains(&cut) {
            continue;
        }
        let mut tried = tried.to_vec();
        tried.push(cut.clone());
        let or = em(&cut)?;
        let mut sides = vec![];
        for side in [cut.clone(), unary("~", &cut)?] {
            let mut more = all.to_vec();
            collect(&Thm::assume(&side)?, &mut more)?;
            sides.push(refute(&more).or_else(|_| integral(&more, eqs, &tried, budget))?);
        }
        return disj_cases(&or, &sides[0], &sides[1]);
    }
    let mut steep = vec![];
    for th in eqs {
        let Some((a, b)) = th.concl().dest_eq() else { continue };
        let (row, _) = row_of(&mut lin, a, b)?;
        if row.values().any(|c| c.abs() >= 2) {
            steep.extend(row.keys().copied());
        }
    }
    let width = |i: &usize| hi.get(*i).copied().flatten().map(|h| h - lo[*i]).filter(|w| (1..=16).contains(w) && steep.contains(i));
    let i = (0..lo.len()).filter(|i| width(i).is_some()).min_by_key(|i| (width(i), *i)).ok_or_else(stop)?;
    let cut = binary("<=", &lin.atoms[i], &mk_numeral(lo[i] as u128)?)?;
    let or = em(&cut)?;
    let mut sides = vec![];
    for side in [cut.clone(), unary("~", &cut)?] {
        let mut more = all.to_vec();
        collect(&Thm::assume(&side)?, &mut more)?;
        sides.push(refute(&more).or_else(|_| integral(&more, eqs, tried, budget))?);
    }
    disj_cases(&or, &sides[0], &sides[1])
}

fn solve(k: &Known, deep: u8, budget: &std::cell::Cell<usize>, facts: &[Thm]) -> Res<Thm> {
    let plain = |all: &[Thm], eqs: &[Thm]| -> Res<Thm> {
        let error = match query(all, false) {
            Ok(Ok(th)) => return Ok(th),
            Ok(Err(Model::Natural)) => {
                crate::stats::count("arith natural model");
                return Err("arith cannot prove this".into());
            }
            Ok(Err(_)) => "arith cannot prove this".into(),
            Err(e) => e,
        };
        match deep {
            2 if rule("arith_gcd").is_some() => integral(all, eqs, &[], budget).map_err(|_| error),
            1 if rule("arith_gcd").is_some() => single(eqs).map_err(|_| error),
            _ => Err(error),
        }
    };
    let first = match k.nes.is_empty() {
        true => plain(&k.all, &k.eqs),
        false => {
            let mut left = 12;
            let guided = (deep == 1 && k.nes.len() > 1).then_some(facts);
            let result = apart(&k.all, &k.eqs, &k.nes, &mut left, &plain, guided);
            if guided.is_some() && left == 0 && result.is_err() {
                apart(&k.all, &k.eqs, &k.nes, &mut 12, &plain, None)
            } else {
                result
            }
        }
    };
    let e = match first {
        Ok(th) => return Ok(th),
        Err(e) => e,
    };
    let Some((or, rest)) = k.ors.split_first() else { return Err(e) };
    let (l, r) = dest_binary("\\/", or.concl()).ok_or("bad fact")?;
    let mut sides = vec![];
    for side in [&l, &r] {
        let mut more = Known { ors: rest.to_vec(), ..k.clone() };
        spread(&Thm::assume(side)?, &mut more)?;
        sides.push(solve(&more, deep, budget, facts)?);
    }
    disj_cases(or, &sides[0], &sides[1])
}

thread_local! {
    static MARK: RefCell<Option<Term>> = const { RefCell::new(None) };
}

fn parts(t: &Term, out: &mut Vec<Term>) {
    if dest_numeral(t).is_some() {
        return;
    }
    if let Kind::App(f, b) = t.kind() {
        match f.kind() {
            Kind::Const(n) if matches!(&**n, "~" | "SUC") => return parts(b, out),
            Kind::App(op, a) => if let Kind::Const(n) = op.kind() {
                let recurse = match &**n {
                    "+" | "*" | "<" | "<=" | "/\\" | "\\/" | "==>" => true,
                    "=" => *a.ty() == num(),
                    _ => false,
                };
                if recurse {
                    parts(a, out);
                    return parts(b, out);
                }
                if matches!(&**n, "DIV" | "MOD") && dest_numeral(b).is_some() {
                    parts(a, out);
                }
            },
            _ => {}
        }
    }
    if *t.ty() == num() {
        out.push(t.clone());
    }
}

fn near(goal: &Term, facts: &[Thm], hops: usize) -> Option<Vec<Thm>> {
    let mark = MARK.with(|m| m.borrow().clone());
    let mut seen: std::collections::HashSet<Term> = Default::default();
    let mut first = vec![];
    parts(goal, &mut first);
    seen.extend(first);
    let mut rows: Vec<(usize, Vec<Term>)> = vec![];
    let mut keep = vec![false; facts.len()];
    for (i, th) in facts.iter().enumerate() {
        if !numeric(th.concl()) {
            continue;
        }
        let mut own = vec![];
        parts(th.concl(), &mut own);
        if mark.as_ref().is_some_and(|m| th.hyps().contains(m)) {
            seen.extend(own);
            keep[i] = true;
        } else {
            rows.push((i, own));
        }
    }
    if seen.is_empty() {
        return None;
    }
    for _ in 0..hops {
        let before = rows.len();
        let mut found = vec![];
        rows.retain(|(i, own)| {
            if !own.iter().any(|a| seen.contains(a)) {
                return true;
            }
            found.extend(own.iter().cloned());
            keep[*i] = true;
            false
        });
        seen.extend(found);
        if rows.len() == before {
            break;
        }
    }
    Some(facts.iter().zip(&keep).filter(|p| *p.1).map(|p| p.0.clone()).collect())
}


thread_local! {
    static LINEAR: RefCell<Memo<(Term, u8, Option<Term>), Res<Thm>>> = RefCell::new(Default::default());
}

#[derive(Default)]
struct Supported {
    proofs: FxMap<(Term, u8), Vec<Thm>>,
}

impl Supported {
    fn find(&self, goal: &Term, deep: u8, facts: &[Thm]) -> Option<Thm> {
        self.proofs.get(&(goal.clone(), deep))?.iter().find(|th| {
            th.hyps().iter().all(|h| facts.iter().any(|f| {
                matches!(f.step(), pel_hol::thm::Step::Assume(t) if t == h)
            }))
        }).cloned()
    }

    fn keep(&mut self, th: &Thm, deep: u8, facts: &[Thm]) {
        if th.hyps().len() > 12 || !facts.iter().all(|f| matches!(f.step(), pel_hol::thm::Step::Assume(_))) {
            return;
        }
        if self.proofs.len() >= cap(1024) {
            self.proofs.clear();
        }
        let entries = self.proofs.entry((th.concl().clone(), deep)).or_default();
        if entries.len() == 4 {
            entries.remove(0);
        }
        entries.push(th.clone());
    }
}

thread_local! {
    static SUPPORTED: RefCell<Supported> = Default::default();
}

fn arithmetic_key(goal: &Term, facts: &[Thm]) -> Option<(u64, u64)> {
    use std::hash::{BuildHasher, Hash, Hasher};
    if !(64..=2048).contains(&facts.len()) || !crate::fragments::arithmetic_active() {
        return None;
    }
    let mut h = pel_hol::term::Fx::default();
    for th in facts {
        let pel_hol::thm::Step::Assume(t) = th.step() else { return None };
        let Kind::App(f, _) = t.kind() else { continue };
        let relevant = match f.kind() {
            Kind::Const(n) => &**n == "~",
            Kind::App(op, x) => match op.kind() {
                Kind::Const(n) => match &**n {
                    "=" => *x.ty() == num(),
                    "<=" | "<" | "/\\" => true,
                    _ => false,
                },
                _ => false,
            },
            _ => false,
        };
        if relevant {
            t.hash(&mut h);
        }
    }
    Some((pel_hol::term::FxBuild::default().hash_one(goal), h.finish()))
}

fn linear(goal: &Term, facts: &[Thm], deep: u8) -> Res<Thm> {
    use std::hash::BuildHasher;
    let mark = MARK.with(|m| m.borrow().clone());
    let x = (goal.clone(), deep, mark);
    let h = hash_facts(pel_hol::term::FxBuild::default().hash_one(&x), facts);
    if let Some(r) = LINEAR.with(|m| m.borrow().get(h, facts, &x)) {
        crate::stats::count("arith linear hit");
        return r;
    }
    if x.2.is_none() {
        if let Some(th) = SUPPORTED.with_borrow(|bank| bank.find(goal, deep, facts)) {
            crate::stats::count("arith supported");
            return Ok(th);
        }
    }
    crate::stats::count("arith linear miss");
    let trial = if deep == 2 && x.2.is_none() { arithmetic_key(goal, facts) } else { None };
    if trial.is_some_and(crate::fragments::arithmetic_skip) {
        return Err("arith cannot prove this".into());
    }
    let before = (crate::auto::work(), crate::derive::counter());
    let r = linear_do(goal, facts, deep).or_else(|err| difference(goal, facts, deep)
        .or_else(|| euclidean(goal, facts, deep)).or_else(|| residues::prove(goal, facts, deep)).ok_or(err));
    if let Some(key) = trial {
        let failure = (r.as_ref().is_err_and(|e| e == "arith cannot prove this") && !crate::auto::late())
            .then(|| (crate::auto::work() - before.0, crate::derive::counter() - before.1));
        crate::fragments::arithmetic_seen(key, failure);
    }
    if x.2.is_none() {
        if let Ok(th) = &r {
            SUPPORTED.with_borrow_mut(|bank| bank.keep(th, deep, facts));
        }
    }
    LINEAR.with(|m| m.borrow_mut().put(h, facts, x, r.clone(), cap(1_500)));
    r
}

const DIVISION_TERMS: usize = 96;

fn quotient(a: &Term, b: &Term, r: &Term, facts: &[Thm]) -> Option<Term> {
    fn factor(t: &Term, d: &Term) -> Option<Term> {
        if t == d {
            return mk_numeral(1).ok();
        }
        let (x, y) = dest_binary("*", t)?;
        if &x == d {
            return Some(y);
        }
        if &y == d {
            return Some(x);
        }
        if let Some(q) = factor(&x, d) {
            return op("*", &q, &y).ok();
        }
        op("*", &x, &factor(&y, d)?).ok()
    }
    fn split(t: &Term, d: &Term, plus: &mut Vec<Term>, minus: &mut Vec<Term>, room: &mut usize) -> Option<()> {
        *room = room.checked_sub(1)?;
        if t != d {
            if let Some((x, y)) = dest_binary("+", t) {
                split(&x, d, plus, minus, room)?;
                return split(&y, d, plus, minus, room);
            }
            if let Some((x, y)) = dest_binary("DIFF", t) {
                split(&x, d, plus, minus, room)?;
                return split(&y, d, minus, plus, room);
            }
        }
        if let Some(i) = minus.iter().position(|x| x == t) {
            minus.swap_remove(i);
        } else if dest_numeral(t) != Some(0) {
            plus.push(t.clone());
        }
        Some(())
    }
    let sum = |t: &Term| {
        if t == r {
            return mk_numeral(0).ok();
        }
        let (mut plus, mut minus, mut room) = (vec![], vec![], DIVISION_TERMS);
        split(t, b, &mut plus, &mut minus, &mut room)?;
        split(r, b, &mut minus, &mut plus, &mut room)?;
        if !minus.is_empty() {
            return None;
        }
        let mut parts = plus.iter().map(|x| factor(x, b));
        let Some(first) = parts.next() else { return mk_numeral(0).ok() };
        parts.try_fold(first?, |q, x| op("+", &q, &x?).ok())
    };
    sum(a).or_else(|| {
        let mut eqs = vec![];
        for th in facts {
            equalities(th, &mut eqs).ok()?;
        }
        eqs.iter().find_map(|th| {
            let (x, y) = th.concl().dest_eq()?;
            if x == a { sum(y) } else if y == a { sum(x) } else { None }
        })
    })
}

fn decomposition(a: &Term, product: &Term, r: &Term, support: &mut Vec<Thm>, deep: u8) -> Option<Thm> {
    let total = op("+", product, r).ok()?;
    let goal = Term::eq(&total, a).ok()?;
    if r == a {
        return linear_do(&goal, &[], 0).ok();
    }
    let products = crate::nonlinear::products(&[a, product, r]);
    let expanded = crate::ring::equations(&products, &[]).ok()?;
    let mut forms = vec![product];
    forms.extend(expanded.iter().map(Thm::concl));
    for t in crate::nonlinear::products(&forms) {
        let (x, y) = dest_binary("*", &t)?;
        support.push(with("arith_mult_comm", &[&x, &y]).ok()?);
    }
    support.extend(expanded);
    let mut diffs = vec![];
    differences(r, &mut diffs);
    differences(a, &mut diffs);
    for th in near(&goal, support, 1).unwrap_or_default() {
        if diffs.len() >= DIVISION_TERMS {
            break;
        }
        differences(th.concl(), &mut diffs);
    }
    for (x, y) in diffs.iter().take(DIVISION_TERMS).rev() {
        let Ok(lower) = linear_do(&binary("<=", y, x).ok()?, support, deep) else { continue };
        let step = mp(&with("arith_diff_ge", &[x, y]).ok()?, &lower).ok()?;
        if step.concl().dest_eq() == Some((a, &total)) {
            return sym(&step).ok();
        }
        support.push(step);
    }
    linear_do(&goal, support, deep).ok()
}

fn division(term: &Term, value: &Term, facts: &[Thm], deep: u8) -> Option<Thm> {
    let (a, b, q, rest) = if let Some((a, b)) = dest_binary("DIV", term) {
        (a, b, value.clone(), None)
    } else {
        let (a, b) = dest_binary("MOD", term)?;
        let q = quotient(&a, &b, value, facts)?;
        (a, b, q, Some(value))
    };
    let product = op("*", &q, &b).ok()?;
    let (rule, r) = match rest {
        Some(r) => ("arith_mod", r.clone()),
        None if dest_numeral(&q) == Some(0) => ("arith_div", a.clone()),
        None => ("arith_div", op("DIFF", &a, &product).ok()?),
    };
    let mut support = facts.to_vec();
    let proof = decomposition(&a, &product, &r, &mut support, deep)?;
    support.push(proof.clone());
    let small = linear_do(&binary("<", &r, &b).ok()?, &support, deep).ok()?;
    let step = with(rule, &[&a, &b, &q, &r]).ok()?;
    mp(&mp(&step, &proof).ok()?, &small).ok()
}

fn euclidean(goal: &Term, facts: &[Thm], deep: u8) -> Option<Thm> {
    let (l, r) = goal.dest_eq()?;
    if *l.ty() != num() {
        return None;
    }
    for (term, value, reverse) in [(l, r, false), (r, l, true)] {
        let Some(th) = division(term, value, facts, deep) else { continue };
        let result = if reverse { sym(&th).ok()? } else { th };
        if result.concl() == goal {
            return Some(result);
        }
    }
    None
}

fn difference(goal: &Term, facts: &[Thm], deep: u8) -> Option<Thm> {
    let (l, r) = goal.dest_eq()?;
    if *l.ty() != num() {
        return None;
    }
    for (x, d, reverse) in [(l, r, false), (r, l, true)] {
        let Some((a, b)) = dest_binary("DIFF", x) else { continue };
        let step = with("arith_diff", &[&a, &b, d]).ok()?;
        let (premise, expected) = dest_binary("==>", step.concl())?;
        if expected.dest_eq() != Some((x, d)) {
            continue;
        }
        let Ok(proof) = linear_do(&premise, facts, deep) else { continue };
        let result = mp(&step, &proof).ok()?;
        let result = if reverse { sym(&result).ok()? } else { result };
        if result.concl() == goal {
            return Some(result);
        }
    }
    None
}

fn linear_do(goal: &Term, facts: &[Thm], deep: u8) -> Res<Thm> {
    if deep == 1 && refuted_equality(goal, facts) {
        crate::stats::count("arith example");
        return Err("arith cannot prove this".into());
    }
    if facts.len() > 24 && deep == 2 {
        let narrow = MARK.with(|m| m.borrow().is_some());
        let mut last = 0;
        let (mut closed, mut plain) = (false, false);
        for hops in [2, 4, usize::MAX] {
            let Some(few) = near(goal, facts, hops) else { break };
            if few.len() == last {
                closed = plain;
                break;
            }
            if few.len() == facts.len() {
                break;
            }
            last = few.len();
            match whole(goal, &few, deep) {
                Ok(th) => return Ok(th),
                Err(e) if narrow && (hops == 4 || few.len() > 60) => return Err(e),
                Err(e) if narrow && hops == usize::MAX => return Err(e),
                Err(e) => {
                    plain = e == "arith cannot prove this";
                    closed = hops == usize::MAX && plain;
                }
            }
        }
        if narrow && last > 0 {
            return Err("arith cannot prove this".into());
        }
        if closed && crate::tactic::pruning() {
            return Err("arith cannot prove this".into());
        }
    }
    whole(goal, facts, deep)
}

#[derive(Default)]
struct Collected {
    rows: Vec<(Thm, usize, usize, usize)>,
    known: Known,
}

thread_local! {
    static FACTS: RefCell<Collected> = RefCell::new(Default::default());
}

impl Collected {
    fn extend(&mut self, facts: &[Thm]) -> Res<()> {
        let keep = self.rows.iter().zip(facts).take_while(|((was, ..), th)| {
            same_fact(was, th)
        }).count();
        self.rows.truncate(keep);
        let (a, b, c) = self.rows.last().map_or((0, 0, 0), |(_, a, b, c)| (*a, *b, *c));
        self.known.all.truncate(a);
        self.known.eqs.truncate(b);
        self.known.nes.truncate(c);
        for th in &facts[keep..] {
            collect(th, &mut self.known.all)?;
            equalities(th, &mut self.known.eqs)?;
            unequal(th, &mut self.known.nes)?;
            self.rows.push((th.clone(), self.known.all.len(), self.known.eqs.len(), self.known.nes.len()));
        }
        Ok(())
    }
}

fn known(facts: &[Thm], deep: u8, ne: bool) -> Res<Known> {
    if ne && (16..=2048).contains(&facts.len()) {
        let mut state = FACTS.with(|f| f.take());
        state.extend(facts)?;
        let result = state.known.clone();
        FACTS.with(|f| f.replace(state));
        return Ok(result);
    }
    let mut k = Known::default();
    for th in facts {
        collect(th, &mut k.all)?;
        if deep > 0 {
            equalities(th, &mut k.eqs)?;
        }
        if ne {
            unequal(th, &mut k.nes)?;
        }
    }
    Ok(k)
}

fn whole(goal: &Term, facts: &[Thm], deep: u8) -> Res<Thm> {
    if let Some((a, b)) = dest_binary("/\\", goal) {
        return conj(&whole(&a, facts, deep)?, &whole(&b, facts, deep)?);
    }
    if let Some((a, b)) = goal.dest_eq() {
        if *a.ty() == num() {
            let there = whole(&binary("<=", a, b)?, facts, deep)?;
            let back = whole(&binary("<=", b, a)?, facts, deep)?;
            return mp(&mp(&with("arith_antisym", &[a, b])?, &there)?, &back);
        }
    }
    let ne = deep > 0 && rule("arith_ne").is_some();
    let mut k = known(facts, deep, ne)?;
    if ne {
        k.nes.sort_by_cached_key(|x| (shown(&x.0), x.1));
        k.nes.dedup_by(|x, y| x.0 == y.0 && x.1 == y.1);
        if let Some(mark) = MARK.with(|m| m.borrow().clone()) {
            k.nes.sort_by_key(|x| !x.2.hyps().contains(&mark));
        }
        let mut own = vec![];
        parts(goal, &mut own);
        if !own.is_empty() {
            k.nes.sort_by_cached_key(|x| {
                let mut theirs = vec![];
                parts(x.2.concl(), &mut theirs);
                theirs.iter().filter(|a| !own.contains(a)).count()
            });
        }
    }
    let budget = std::cell::Cell::new(20);
    let full = deep == 2 && rule("arith_div_mod").is_some();
    if is_const(goal, "F") {
        if full {
            divided(goal, &mut k)?;
        }
        return solve(&k, deep, &budget, facts);
    }
    let no = Thm::assume(&unary("~", goal)?)?;
    if deep == 2 {
        spread(&no, &mut k)?;
    } else if let Some(a) = dest_unary("~", goal) {
        let assumed = Thm::assume(&a)?;
        collect(&assumed, &mut k.all)?;
        if deep > 0 {
            equalities(&assumed, &mut k.eqs)?;
        }
        if full {
            divided(goal, &mut k)?;
        }
        return not_intro(&disch(&a, &solve(&k, deep, &budget, facts)?)?);
    } else {
        collect(&no, &mut k.all)?;
    }
    if deep < 2 {
        k.ors.clear();
    }
    if full {
        divided(goal, &mut k)?;
    }
    ccontr(goal, &solve(&k, deep, &budget, facts)?)
}

fn search(rows: &[(Vec<(usize, i128)>, i128)], n: usize) -> Option<Vec<i128>> {
    const TOP: i128 = 1 << 100;
    fn tighten(rows: &[(Vec<(usize, i128)>, i128)], lo: &mut [i128], hi: &mut [i128]) -> bool {
        for _ in 0..64 {
            let mut moved = false;
            for (row, k) in rows {
                for &(i, c) in row {
                    let mut rest = *k;
                    let mut open = false;
                    for &(j, d) in row.iter().filter(|p| p.0 != i) {
                        let edge = if d > 0 { hi[j] } else { lo[j] };
                        if edge >= TOP {
                            open = true;
                            break;
                        }
                        rest += d * edge;
                    }
                    if open {
                        continue;
                    }
                    if c > 0 {
                        let need = (-rest).div_euclid(c) + i128::from((-rest).rem_euclid(c) != 0);
                        if need > lo[i] {
                            lo[i] = need;
                            moved = true;
                        }
                    } else {
                        let most = rest.div_euclid(-c);
                        if most < hi[i] {
                            hi[i] = most;
                            moved = true;
                        }
                    }
                    if lo[i] > hi[i] {
                        return false;
                    }
                }
            }
            if !moved {
                return true;
            }
        }
        true
    }
    fn go(rows: &[(Vec<(usize, i128)>, i128)], lo: Vec<i128>, hi: Vec<i128>, fuel: &mut usize) -> Option<Vec<i128>> {
        if *fuel == 0 {
            return None;
        }
        *fuel -= 1;
        let (mut lo, mut hi) = (lo, hi);
        if !tighten(rows, &mut lo, &mut hi) {
            return None;
        }
        let Some(i) = (0..lo.len()).find(|i| lo[*i] != hi[*i]) else {
            let fine = rows.iter().all(|(row, k)| row.iter().map(|(i, c)| c * lo[*i]).sum::<i128>() + k >= 0);
            return fine.then_some(lo);
        };
        let mut tries = vec![lo[i], lo[i] + 1];
        if hi[i] < TOP {
            tries.push(hi[i]);
        }
        for v in tries.into_iter().filter(|v| *v <= hi[i]) {
            let (mut a, mut b) = (lo.clone(), hi.clone());
            a[i] = v;
            b[i] = v;
            if let Some(found) = go(rows, a, b, fuel) {
                return Some(found);
            }
        }
        None
    }
    go(rows, vec![0; n], vec![TOP; n], &mut 400)
}

pub fn example(goal: &Term, facts: &[Thm]) -> Option<String> {
    let mut all = vec![];
    for th in facts {
        if dest_unary("!", th.concl()).is_none() {
            collect(th, &mut all).ok()?;
        }
    }
    let mut goal = goal.clone();
    loop {
        if let Some((_, body)) = open_quant("!", &goal) {
            goal = body;
        } else if let Some((a, b)) = dest_binary("==>", &goal) {
            collect(&Thm::assume(&a).ok()?, &mut all).ok()?;
            goal = b;
        } else {
            break;
        }
    }
    let mut cases = vec![];
    match goal.dest_eq() {
        Some((a, b)) if *a.ty() == num() => {
            cases.push(binary("<", a, b).ok()?);
            cases.push(binary("<", b, a).ok()?);
        }
        _ => cases.push(unary("~", &goal).ok()?),
    }
    for case in cases {
        let mut these = all.clone();
        let before = these.len();
        collect(&Thm::assume(&case).ok()?, &mut these).ok()?;
        if these.len() == before {
            return None;
        }
        let mut lin = Linear::default();
        let mut rows = vec![];
        for th in &these {
            let (a, b) = dest_binary("<=", th.concl())?;
            let mut row = FxMap::default();
            let k = lin.row(&a, &b, &mut row).ok()?;
            let mut row: Vec<(usize, i128)> = row.into_iter().filter(|p| p.1 != 0).collect();
            row.sort();
            rows.push((row, k));
        }
        if lin.atoms.len() > 400 {
            return None;
        }
        let Some(found) = search(&rows, lin.atoms.len()) else { continue };
        let mut inside = vec![];
        walk_atoms(&goal, &lin.atoms, &mut inside);
        let parts: Vec<String> =
            inside.iter().map(|i| format!("{} = {}", crate::syntax::show(&lin.atoms[*i]), found[*i])).collect();
        if parts.is_empty() {
            return None;
        }
        return Some(parts.join(", "));
    }
    None
}

fn walk_atoms(t: &Term, atoms: &[Term], out: &mut Vec<usize>) {
    if let Some(i) = atoms.iter().position(|a| a == t) {
        if !out.contains(&i) {
            out.push(i);
        }
        return;
    }
    if let Kind::App(a, b) = t.kind() {
        walk_atoms(a, atoms, out);
        walk_atoms(b, atoms, out);
    }
}
