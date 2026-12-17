use super::{
    concrete, ordinary, public, scalar, Expr, ExprKind as E, FnDef, Item, Stmt, StmtKind as S,
    Type, Unit, NAME,
};
use std::collections::BTreeMap;

const LIMIT: i128 = 16;

#[derive(Ord, PartialOrd, Eq, PartialEq, Clone)]
enum Atom {
    Word(String),
    Length(String),
}

#[derive(Clone, Default, PartialEq, Eq)]
struct Form {
    offset: i128,
    terms: BTreeMap<Atom, i128>,
}

fn expr(line: u32, kind: E) -> Expr {
    Expr { line, kind }
}

fn bin(op: &'static str, a: Expr, b: Expr) -> Expr {
    expr(a.line, E::Bin(op, Box::new(a), Box::new(b)))
}

fn word(line: u32, n: i128) -> Option<Expr> {
    u64::try_from(n).ok()?;
    Some(expr(line, E::Num(n)))
}

impl Form {
    fn number(offset: i128) -> Self {
        Self {
            offset,
            ..Self::default()
        }
    }

    fn atom(atom: Atom) -> Self {
        Self {
            offset: 0,
            terms: BTreeMap::from([(atom, 1)]),
        }
    }

    fn add(mut self, that: Self) -> Option<Self> {
        self.offset = self.offset.checked_add(that.offset)?;
        for (atom, factor) in that.terms {
            let item = self.terms.entry(atom).or_default();
            *item = item.checked_add(factor)?;
        }
        self.terms.retain(|_, k| *k != 0);
        Some(self)
    }

    fn scale(mut self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::default());
        }
        self.offset = self.offset.checked_mul(factor)?;
        for k in self.terms.values_mut() {
            *k = k.checked_mul(factor)?;
        }
        Some(self)
    }

    fn subtract(self, that: Self) -> Option<Self> {
        self.add(that.scale(-1)?)
    }

    fn constant(self) -> Option<i128> {
        self.terms.is_empty().then_some(self.offset)
    }

    fn expression(&self, line: u32) -> Option<Expr> {
        let mut out = None;
        for (atom, factor) in &self.terms {
            let mut x = match atom {
                Atom::Word(n) => expr(line, E::Var(n.clone())),
                Atom::Length(n) => expr(line, E::Len(Box::new(expr(line, E::Var(n.clone()))))),
            };
            if *factor != 1 {
                x = bin("*", x, word(line, *factor)?);
            }
            out = Some(match out {
                None => x,
                Some(y) => bin("+", y, x),
            });
        }
        match out {
            None => word(line, self.offset),
            Some(x) if self.offset == 0 => Some(x),
            Some(x) => Some(bin("+", x, word(line, self.offset)?)),
        }
    }
}

type Env = BTreeMap<Atom, Form>;

fn atom(e: &Expr) -> Option<Atom> {
    match &e.kind {
        E::Var(n) => Some(Atom::Word(n.clone())),
        E::Len(x) => match &x.kind {
            E::Var(n) => Some(Atom::Length(n.clone())),
            _ => None,
        },
        _ => None,
    }
}

fn form(e: &Expr, env: &Env) -> Option<Form> {
    match &e.kind {
        E::Num(n) => Some(Form::number(*n)),
        E::Bin(op, a, b) => {
            let (x, y) = (form(a, env)?, form(b, env)?);
            match *op {
                "+" => x.add(y),
                "-" => x
                    .subtract(y)
                    .filter(|z| z.offset >= 0 && z.terms.values().all(|k| *k >= 0)),
                "*" if x.terms.is_empty() => y.scale(x.offset),
                "*" if y.terms.is_empty() => x.scale(y.offset),
                _ => None,
            }
        }
        _ => env.get(&atom(e)?).cloned(),
    }
}

fn result(e: &Expr, name: &str, env: &Env) -> Option<Form> {
    let E::Bin("==", x, y) = &e.kind else {
        return None;
    };
    let is = |e: &Expr| matches!(&e.kind, E::Var(n) if n == name);
    if is(x) {
        form(y, env)
    } else if is(y) {
        form(x, env)
    } else {
        None
    }
}

struct Transfer<'a> {
    source: &'a str,
    target: &'a str,
    result: &'a str,
    env: Env,
}

impl<'a> Transfer<'a> {
    fn new(f: &'a FnDef) -> Option<Self> {
        let (result, ty) = f.result.as_ref()?;
        if !scalar(ty) {
            return None;
        }
        let (mut source, mut target) = (None, None);
        let mut env = Env::new();
        for (name, ty) in &f.params {
            let key = match ty {
                Type::Slice(mutable, elem, None) if elem == "u8" => {
                    let place = if *mutable { &mut target } else { &mut source };
                    if place.replace(name.as_str()).is_some() {
                        return None;
                    }
                    Atom::Length(name.clone())
                }
                _ if scalar(ty) => Atom::Word(name.clone()),
                _ => return None,
            };
            env.insert(key.clone(), Form::atom(key));
        }
        for e in &f.requires {
            let E::Bin("==", a, b) = &e.kind else {
                continue;
            };
            for (arg, val) in [(a, b), (b, a)] {
                if let (Some(k), E::Num(n)) = (atom(arg), &val.kind) {
                    if let Some(x) = env.get_mut(&k) {
                        *x = Form::number(*n);
                    }
                }
            }
        }
        Some(Self {
            source: source?,
            target: target?,
            result,
            env,
        })
    }

    fn columns<'b>(&self, clause: &'b Expr) -> Option<(&'b Expr, &'b Expr)> {
        let E::Quant(true, _, _, _, eq) = &clause.kind else {
            return None;
        };
        let E::Bin("==", a, b) = &eq.kind else {
            return None;
        };
        let E::Index(x, i) = &a.kind else { return None };
        let E::Index(y, j) = &b.kind else { return None };
        let (E::Var(x), E::Var(y)) = (&x.kind, &y.kind) else {
            return None;
        };
        let (src, dst) = match (x.as_str(), y.as_str()) {
            (x, y) if x == self.target && y == self.source => (j, i),
            (x, y) if y == self.target && x == self.source => (i, j),
            _ => return None,
        };
        Some((src, dst))
    }

    fn row(&self, clause: &Expr, value: &Form) -> Option<(Form, Form, i128)> {
        let E::Quant(true, var, lo, hi, _) = &clause.kind else {
            return None;
        };
        let (src, dst) = self.columns(clause)?;
        let mut env = self.env.clone();
        env.insert(Atom::Word(self.result.to_owned()), value.clone());
        let low = form(lo, &env)?;
        let width = form(hi, &env)?.subtract(low.clone())?.constant()?;
        if !(0..=LIMIT).contains(&width) {
            return None;
        }
        if var == self.target || var == self.source {
            return None;
        }
        let key = Atom::Word(var.clone());
        if env
            .insert(key.clone(), Form::atom(key.clone()).add(low)?)
            .is_some()
        {
            return None;
        }
        let start = |index: &Expr| {
            let mut x = form(index, &env)?;
            if x.terms.remove(&key)? != 1 {
                return None;
            }
            Some(x)
        };
        Some((start(src)?, start(dst)?, width))
    }

    fn framed(&self, f: &FnDef, value: &Form, dst: &Form, width: i128) -> Option<()> {
        let mut env = self.env.clone();
        env.insert(Atom::Word(self.result.into()), value.clone());
        let zero = Form::default();
        let end = dst.clone().add(Form::number(width))?;
        let length = env.get(&Atom::Length(self.target.into()))?;
        let mut prefix = dst == &zero;
        let mut suffix = &end == length;
        for clause in &f.ensures {
            let E::Quant(true, var, lo, hi, body) = &clause.kind else {
                continue;
            };
            if env.contains_key(&Atom::Word(var.clone()))
                || var == self.target
                || var == self.source
            {
                continue;
            }
            let is_var = |e: &Expr| matches!(&e.kind, E::Var(n) if n == var);
            let same = |e: &Expr, old: bool| {
                let E::Index(a, i) = &e.kind else {
                    return false;
                };
                is_var(i)
                    && match &a.kind {
                        E::Var(n) => !old && n == self.target,
                        E::Old(n) => old && n == self.target,
                        _ => false,
                    }
            };
            let (guard, eq) = match &body.kind {
                E::Bin("==>", test, eq) => (Some(test.as_ref()), eq.as_ref()),
                _ => (None, body.as_ref()),
            };
            let E::Bin("==", left, right) = &eq.kind else {
                continue;
            };
            if !((same(left, false) && same(right, true))
                || (same(left, true) && same(right, false)))
            {
                continue;
            }
            let (Some(a), Some(b)) = (form(lo, &env), form(hi, &env)) else {
                continue;
            };
            let full = a == zero && &b == length;
            let before = |test: &Expr| match &test.kind {
                E::Bin("<", i, x) | E::Bin(">", x, i) => {
                    is_var(i) && form(x, &env).as_ref() == Some(dst)
                }
                _ => false,
            };
            let after = |test: &Expr| match &test.kind {
                E::Bin(">=", i, x) | E::Bin("<=", x, i) => {
                    is_var(i) && form(x, &env).as_ref() == Some(&end)
                }
                _ => false,
            };
            match guard.map(|e| &e.kind) {
                None => {
                    prefix |= a == zero && &b == dst;
                    suffix |= a == end && &b == length;
                }
                Some(E::Bin("||", x, y)) if full => {
                    prefix |= before(x) || before(y);
                    suffix |= after(x) || after(y);
                }
                Some(_) if full => {
                    prefix |= guard.is_some_and(before);
                    suffix |= guard.is_some_and(after);
                }
                _ => (),
            }
        }
        (prefix && suffix).then_some(())
    }

    fn writes(&self, f: &FnDef, clause: &Expr, value: &Form) -> Option<(Vec<Stmt>, i128)> {
        let (src, dst, width) = self.row(clause, value)?;
        self.framed(f, value, &dst, width)?;
        let line = clause.line;
        let mut code = vec![];
        let mut index = |x: Form, name: &str| -> Option<Expr> {
            let raw = x.expression(line)?;
            if matches!(&raw.kind, E::Num(_) | E::Var(_)) {
                return Some(raw);
            }
            if self.env.contains_key(&Atom::Word(name.into()))
                || self.result == name
                || self.target == name
                || self.source == name
            {
                return None;
            }
            code.push(Stmt {
                line,
                kind: S::Let(false, name.to_owned(), None, raw),
            });
            Some(expr(line, E::Var(name.to_owned())))
        };
        if width != 0 {
            let read = index(src, "pel__read_at")?;
            let write = index(dst, "pel__write_at")?;
            for offset in 0..width {
                let at = |base: &Expr| match &base.kind {
                    E::Num(n) => word(line, n.checked_add(offset)?),
                    _ if offset == 0 => Some(base.clone()),
                    _ => Some(bin("+", base.clone(), word(line, offset)?)),
                };
                let get = expr(
                    line,
                    E::Index(
                        Box::new(expr(line, E::Var(self.source.into()))),
                        Box::new(at(&read)?),
                    ),
                );
                code.push(Stmt {
                    line,
                    kind: S::Store(self.target.into(), at(&write)?, get),
                });
            }
        }
        code.push(Stmt {
            line,
            kind: S::Return(value.expression(line)?),
        });
        Some((code, width))
    }

    fn body(&self, f: &FnDef) -> Option<Vec<Stmt>> {
        let mut rows = f
            .ensures
            .iter()
            .filter(|clause| self.columns(clause).is_some());
        let row = rows.next()?;
        if rows.next().is_some() {
            return None;
        }
        if let Some(fixed) = f
            .ensures
            .iter()
            .find_map(|e| result(e, self.result, &self.env))
        {
            let (code, width) = self.writes(f, row, &fixed)?;
            return (width > 0).then_some(code);
        }
        let cases = f
            .ensures
            .iter()
            .filter_map(|e| {
                let E::Bin("==>", cond, tail) = &e.kind else {
                    return None;
                };
                let E::Bin(op, x, y) = &cond.kind else {
                    return None;
                };
                let (x, y) = (form(x, &self.env)?, form(y, &self.env)?);
                let (le, gt) = match *op {
                    "<=" => ((x, y), false),
                    ">" => ((x, y), true),
                    ">=" => ((y, x), false),
                    "<" => ((y, x), true),
                    _ => return None,
                };
                Some((le, gt, result(tail, self.result, &self.env)?))
            })
            .collect::<Vec<_>>();
        let [x, y] = cases.as_slice() else {
            return None;
        };
        let (yes, no) = if x.1 { (y, x) } else { (x, y) };
        if yes.1 || !no.1 || yes.0 != no.0 {
            return None;
        }
        let line = row.line;
        let (left, right) = &yes.0;
        let guard = bin("<=", left.expression(line)?, right.expression(line)?);
        let (body, size) = self.writes(f, row, &yes.2)?;
        let (rest, other) = self.writes(f, row, &no.2)?;
        if size == 0 || other != 0 {
            return None;
        }
        let mut code = vec![Stmt {
            line,
            kind: S::If(guard, body, vec![]),
        }];
        code.extend(rest);
        Some(code)
    }
}

pub(super) fn propose(units: &[Unit]) -> Option<Unit> {
    let main = units.last()?;
    if main.name != "main" || main.calls.is_empty() || !units.iter().all(concrete) {
        return None;
    }
    let f = *public(&main.face).first()?;
    let mut candidate = public(&main.items).first().copied()?.clone();
    if !ordinary(f, false)
        || !ordinary(&candidate, false)
        || candidate.params != f.params
        || candidate.result != f.result
        || candidate.body.is_none()
        || f.requires.is_empty()
    {
        return None;
    }
    let body = Transfer::new(f)?.body(f)?;
    let mut face = f.clone();
    face.name = NAME.into();
    candidate.name = NAME.into();
    candidate.body = Some(body);
    let mut unit = main.clone();
    unit.name = NAME.into();
    unit.generated = true;
    unit.face = vec![Item::Fn(face)];
    unit.items = vec![Item::Fn(candidate)];
    unit.calls.clear();
    Some(unit)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(text: &str) -> Unit {
        super::super::super::unit("main", "main.pel", text, None, None, &[], &[]).unwrap()
    }

    const COPY: &str = "pub fn main(dst: &mut [u8], off: usize, src: &[u8], pos: usize, len: usize) -> (done: usize)
        requires pos + len <= src.len(), off + len <= dst.len(), 3 == len
        ensures len == done,
            forall i in 0..done: src[pos + i] == dst[off + i],
            forall i in 0..off: dst[i] == old(dst)[i],
            forall i in off + len..dst.len(): old(dst)[i] == dst[i]
        { return move_bytes(dst, off, src, pos, len); }";

    const TRY: &str = "pub fn main(dst: &mut [u8], n: usize, src: &[u8]) -> (r: usize)
        requires src.len() == 5, n * 5 <= dst.len()
        ensures dst.len() < n * 5 + 5 ==> r == n,
            dst.len() >= n * 5 + 5 ==> n + 1 == r,
            forall k in 5*n..5*r: dst[k] == src[k-n*5],
            forall k in 0..dst.len(): r*5 <= k || n*5 > k ==> dst[k] == old(dst)[k]
        { return append(dst, n, src); }";

    #[test]
    fn synthesizes_only_complete_copy_and_result_contracts() {
        let main = unit(COPY);
        let result = propose(std::slice::from_ref(&main)).unwrap();
        assert!(result.generated && result.calls.is_empty());
        assert_eq!(main.calls, ["move_bytes"]);
        let f = public(&result.items)[0];
        assert_eq!(f.name, NAME);
        let code = f.body.as_ref().unwrap();
        assert_eq!(code.len(), 4);
        for stmt in &code[..3] {
            assert!(matches!(&stmt.kind, S::Store(d, _, _) if d == "dst"));
        }
        assert!(matches!(
            &code[3].kind,
            S::Return(Expr {
                kind: E::Num(3),
                ..
            })
        ));
        for (before, after) in [
            ("len == done", "done <= len"),
            ("3 == len", "3 <= len"),
            ("3 == len", "17 == len"),
            ("3 == len", "0 == len"),
            ("off + i", "off + i * 2"),
            ("pos + i", "pos + i * 2"),
            ("0..off", "1..off"),
            ("off + len..", "off + len + 1.."),
            ("old(dst)[i]", "dst[i]"),
            ("off + i", "off - 1 + 1 + i"),
            ("off + i", "off + i - 1 + 1"),
            ("src: &[u8]", "src: &mut [u8]"),
            ("move_bytes(dst, off, src, pos, len)", "3"),
        ] {
            assert!(
                propose(&[unit(&COPY.replace(before, after))]).is_none(),
                "{after}"
            );
        }
        for n in 1..=16 {
            assert!(propose(&[unit(&COPY.replace("3 == len", &format!("{n} == len")))]).is_some());
        }
    }

    #[test]
    fn conditional_copy_covers_both_exits() {
        let fixed = propose(&[unit(TRY)]).unwrap();
        let code = public(&fixed.items)[0].body.as_ref().unwrap();
        assert!(
            matches!(&code[0].kind, S::If(_, body, other) if body.len() == 7 && other.is_empty())
        );
        assert!(matches!(&code[1].kind, S::Return(_)));
        for (before, after) in [
            ("dst.len() <", "dst.len() <="),
            ("==> r == n", "==> r == n + 1"),
            ("k-n*5", "k-r*5"),
            ("n*5 > k", "n*5 == k"),
            ("r*5 <= k", "r*5 < k"),
            ("5*r:", "5*r + 1:"),
        ] {
            assert!(
                propose(&[unit(&TRY.replace(before, after))]).is_none(),
                "{after}"
            );
        }
        let mut main = unit(TRY);
        main.trusted = true;
        assert!(propose(&[main.clone()]).is_none());
        main.trusted = false;
        main.again = true;
        assert!(propose(&[main]).is_none());
    }

    #[test]
    fn arithmetic_overflow_never_becomes_length_evidence() {
        let x = Form::number(i128::MAX);
        assert!(x.clone().add(Form::number(1)).is_none());
        assert!(x.clone().scale(2).is_none());
        assert!(x.expression(1).is_none());
        assert!(Form::number(2).subtract(Form::number(i128::MIN)).is_none());
        let word = Form::atom(Atom::Word("x".into())).scale(i128::MAX).unwrap();
        assert!(word.scale(2).is_none());
    }
}
