use super::{Expr, ExprKind, Res, Type};

pub(super) fn store(b: &str) -> String {
    format!("pel__own_{b}")
}

pub(super) fn length(b: &str) -> String {
    format!("pel__len_{b}")
}

pub(super) fn next(b: &str) -> String {
    format!("pel__new_{b}")
}

pub(super) fn give(b: &str) -> String {
    format!("pel__give_{b}")
}

pub(super) fn made(space: &str) -> String {
    format!("pel__made_{space}")
}

pub(super) fn capacity(b: &str) -> String {
    format!("pel__cap_{b}")
}

pub(super) fn used(b: &str) -> String {
    format!("pel__used_{b}")
}

pub(super) fn pass_local(how: Pass, arg: usize, b: &str, pos: usize) -> String {
    format!("pel__{}_{arg}_{b}_{pos}", how.word())
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Pass {
    Lend,
    Move,
    Make,
}

impl Pass {
    fn word(self) -> &'static str {
        match self {
            Pass::Lend => "lend",
            Pass::Move => "move",
            Pass::Make => "make",
        }
    }

    pub(super) fn marker(self) -> &'static str {
        match self {
            Pass::Lend => "#lend",
            Pass::Move => "#move",
            Pass::Make => "#own",
        }
    }

    pub(super) fn of_marker(f: &str) -> Option<Pass> {
        [Pass::Lend, Pass::Move, Pass::Make].into_iter().find(|p| p.marker() == f)
    }
}

pub(crate) fn passed(local: &str) -> Option<(Pass, usize, &str)> {
    let (how, rest) = [Pass::Lend, Pass::Move, Pass::Make]
        .into_iter()
        .find_map(|p| local.strip_prefix(&format!("pel__{}_", p.word())).map(|r| (p, r)))?;
    let (arg, rest) = rest.split_once('_')?;
    let (b, _) = rest.rsplit_once('_')?;
    Some((how, arg.parse().ok()?, b))
}

#[cfg(test)]
pub(crate) fn lent(local: &str) -> Option<(usize, &str)> {
    match passed(local)? {
        (Pass::Lend, k, b) => Some((k, b)),
        _ => None,
    }
}

pub(crate) fn takes(result: &str) -> bool {
    result.starts_with("pel__give_")
}

pub(crate) fn makes(result: &str, space: &str) -> bool {
    result.strip_prefix("pel__made_") == Some(space)
}

pub(crate) fn param_owner(param: &str) -> Option<&str> {
    param.strip_prefix("pel__own_")
}

pub(crate) fn owner_fn(f: &super::FnDef) -> bool {
    f.params.iter().any(|(p, _)| param_owner(p).is_some()) || f.result.as_ref().is_some_and(|(r, _)| r.starts_with("pel__made_"))
}

pub(crate) fn record(f: &super::FnDef) -> Option<String> {
    let (r, _) = f.result.as_ref()?;
    let slice = |k: usize| match &f.params.get(k)?.1 {
        Type::Slice(true, e, _) => Some(e.clone()),
        _ => None,
    };
    let (name, slot, length) = match f.params.iter().position(|(p, _)| param_owner(p).is_some()) {
        Some(k) => (param_owner(&f.params[k].0)?.to_string(), k, Some(k + 1)),
        None => {
            let space = r.strip_prefix("pel__made_")?;
            (space.to_string(), f.params.iter().position(|(p, _)| p == space)?, None)
        }
    };
    let store = match length {
        Some(_) => store(&name),
        None => name.clone(),
    };
    let length = length.map_or("none".to_string(), |l| l.to_string());
    Some(format!("owner {name}: {} storage {slot} length {length} result length; spare {store}[result..]", slice(slot)?))
}

pub(crate) fn spare(name: &str, from: Option<&Expr>) -> bool {
    match (param_owner(name), from.map(|e| &e.kind)) {
        (Some(b), Some(ExprKind::Var(x))) => *x == next(b) || *x == give(b),
        (None, Some(ExprKind::Var(x))) => *x == made(name),
        _ => false,
    }
}

fn var(line: u32, x: &str) -> Expr {
    Expr { line, kind: ExprKind::Var(x.into()) }
}

fn len(line: u32, x: &str) -> Expr {
    Expr { line, kind: ExprKind::Len(Box::new(var(line, x))) }
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr { line, kind: ExprKind::Bin(op, Box::new(a), Box::new(b)) }
}

pub(super) fn map(e: &Expr, f: &mut impl FnMut(&Expr) -> Res<Option<Expr>>) -> Res<Expr> {
    if let Some(done) = f(e)? {
        return Ok(done);
    }
    let mut one = |a: &Expr| -> Res<Box<Expr>> { Ok(Box::new(map(a, f)?)) };
    let kind = match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => e.kind.clone(),
        ExprKind::Len(a) => ExprKind::Len(one(a)?),
        ExprKind::Not(a) => ExprKind::Not(one(a)?),
        ExprKind::Neg(a) => ExprKind::Neg(one(a)?),
        ExprKind::Cast(a, t) => ExprKind::Cast(one(a)?, t.clone()),
        ExprKind::Index(a, i) => ExprKind::Index(one(a)?, one(i)?),
        ExprKind::Bin(op, a, b) => ExprKind::Bin(op, one(a)?, one(b)?),
        ExprKind::Part(x, a, b, w) => ExprKind::Part(x.clone(), one(a)?, one(b)?, *w),
        ExprKind::If(a, b, c) => ExprKind::If(one(a)?, one(b)?, one(c)?),
        ExprKind::Quant(all, v, a, b, c) => ExprKind::Quant(*all, v.clone(), one(a)?, one(b)?, one(c)?),
        ExprKind::Call(g, args) => ExprKind::Call(g.clone(), args.iter().map(|a| map(a, f)).collect::<Res<_>>()?),
        ExprKind::Make(a, b, args) => ExprKind::Make(a.clone(), b.clone(), args.iter().map(|a| map(a, f)).collect::<Res<_>>()?),
        ExprKind::Match(a, arms) => {
            let a = one(a)?;
            let arms = arms.iter().map(|(p, x)| Ok((p.clone(), map(x, f)?))).collect::<Res<_>>()?;
            ExprKind::Match(a, arms)
        }
    };
    Ok(Expr { line: e.line, kind })
}

fn named(e: &Expr, b: &str) -> Option<bool> {
    match &e.kind {
        ExprKind::Var(x) if x == b => Some(false),
        ExprKind::Old(x) if x == b => Some(true),
        _ => None,
    }
}

fn bound_by(hi: &Expr, b: &str, old: bool) -> bool {
    let now = matches!(&hi.kind, ExprKind::Len(x) if named(x, b) == Some(false));
    let before = matches!(&hi.kind, ExprKind::Var(x) if *x == length(b));
    before || (now && !old)
}

fn premises(e: &Expr, b: &str, old: bool, out: &mut Vec<Expr>) {
    match &e.kind {
        ExprKind::Bin("&&", x, y) => {
            premises(x, b, old, out);
            premises(y, b, old, out);
        }
        ExprKind::Bin("<", i, hi) if bound_by(hi, b, old) => out.push((**i).clone()),
        _ => {}
    }
}

fn mentions(e: &Expr, v: &str) -> bool {
    let mut seen = vec![];
    crate::alias::names(e, &mut seen);
    seen.iter().any(|x| x == v)
}

fn guard(e: &Expr, b: &str, safe: &[(Expr, bool)]) -> Res<()> {
    match &e.kind {
        ExprKind::Index(a, i) if named(a, b).is_some() => {
            let old = named(a, b) == Some(true);
            if !safe.iter().any(|(x, before)| x == &**i && (*before || !old)) {
                let what = if old { format!("old({b})") } else { b.to_string() };
                return Err(format!("line {}: {what}[i] may name spare capacity; bound i by {what}.len()", e.line));
            }
            guard(i, b, safe)
        }
        ExprKind::Quant(_, v, lo, hi, body) => {
            guard(lo, b, safe)?;
            guard(hi, b, safe)?;
            let mut inner: Vec<(Expr, bool)> = safe.iter().filter(|(x, _)| !mentions(x, v)).cloned().collect();
            if bound_by(hi, b, true) {
                inner.push((var(e.line, v), true));
            } else if bound_by(hi, b, false) {
                inner.push((var(e.line, v), false));
            }
            guard(body, b, &inner)
        }
        ExprKind::Bin("==>", p, q) => {
            guard(p, b, safe)?;
            let (mut old, mut now) = (vec![], vec![]);
            premises(p, b, true, &mut old);
            premises(p, b, false, &mut now);
            let mut inner = safe.to_vec();
            inner.extend(old.iter().cloned().map(|x| (x, true)));
            inner.extend(now.into_iter().filter(|x| !old.contains(x)).map(|x| (x, false)));
            guard(q, b, &inner)
        }
        _ => {
            let mut result = Ok(());
            map(e, &mut |x: &Expr| {
                if std::ptr::eq(x, e) {
                    return Ok(None);
                }
                if result.is_ok() {
                    result = guard(x, b, safe);
                }
                Ok(Some(x.clone()))
            })?;
            result
        }
    }
}

fn translate(e: &Expr, b: &str, after: Option<&str>) -> Res<Expr> {
    map(e, &mut |x: &Expr| {
        let line = x.line;
        Ok(match &x.kind {
            ExprKind::Len(a) if named(a, b) == Some(false) => Some(var(line, after.unwrap_or(&length(b)))),
            ExprKind::Len(a) if named(a, b) == Some(true) => Some(var(line, &length(b))),
            ExprKind::Call(f, args) if f == "#capacity" && matches!(args.as_slice(), [a] if named(a, b).is_some()) => Some(len(line, &store(b))),
            ExprKind::Index(a, i) if named(a, b).is_some() => {
                let old = named(a, b) == Some(true) || after.is_none();
                let base = Expr { line, kind: if old { ExprKind::Old(store(b)) } else { ExprKind::Var(store(b)) } };
                Some(Expr { line, kind: ExprKind::Index(Box::new(base), Box::new(translate(i, b, after)?)) })
            }
            ExprKind::Var(y) | ExprKind::Old(y) if y == b => {
                return Err(format!("line {line}: the owner {b} is not a value in a contract; use {b}.len(), {b}.capacity() or {b}[i]"));
            }
            _ => None,
        })
    })
}

fn taken_inputs(e: &Expr, b: &str, c: &str) -> Res<Expr> {
    map(e, &mut |x: &Expr| {
        let line = x.line;
        let is = |a: &Expr, n: &str| matches!(&a.kind, ExprKind::Var(y) if y == n);
        Ok(match &x.kind {
            ExprKind::Len(a) if is(a, b) => Some(var(line, &length(b))),
            ExprKind::Index(a, i) if is(a, b) => Some(Expr { line, kind: ExprKind::Index(Box::new(Expr { line, kind: ExprKind::Old(b.into()) }), Box::new(taken_inputs(i, b, c)?)) }),
            ExprKind::Call(f, args) if f == "#capacity" && matches!(args.as_slice(), [a] if is(a, b) || is(a, c)) => Some(Expr { line, kind: ExprKind::Call(f.clone(), vec![Expr { line, kind: ExprKind::Old(b.into()) }]) }),
            ExprKind::Old(y) if y == c => return Err(format!("line {line}: {c} is the returned owner; old({c}) has no meaning")),
            ExprKind::Var(y) if y == c => Some(var(line, b)),
            _ => None,
        })
    })
}

fn made_contract(e: &Expr, b: &str, space: &str) -> Res<Expr> {
    map(e, &mut |x: &Expr| {
        let line = x.line;
        let is = |a: &Expr| matches!(&a.kind, ExprKind::Var(y) if y == b);
        Ok(match &x.kind {
            ExprKind::Len(a) if is(a) => Some(var(line, &made(space))),
            ExprKind::Index(a, i) if is(a) => Some(Expr { line, kind: ExprKind::Index(Box::new(var(line, space)), Box::new(made_contract(i, b, space)?)) }),
            ExprKind::Call(f, args) if f == "#capacity" && matches!(args.as_slice(), [a] if is(a)) => Some(len(line, space)),
            ExprKind::Old(y) if y == b => return Err(format!("line {line}: the owner {b} is made by the call; old({b}) has no meaning")),
            ExprKind::Var(y) if y == b => {
                return Err(format!("line {line}: the owner {b} is not a value in a contract; use {b}.len(), {b}.capacity() or {b}[i]"));
            }
            _ => None,
        })
    })
}

fn mentions_owner(e: &Expr, b: &str) -> bool {
    let mut seen = vec![];
    crate::alias::names(e, &mut seen);
    seen.iter().any(|x| x == b)
}

pub(super) struct Signature<'a> {
    pub params: &'a mut Vec<(String, Type)>,
    pub result: &'a mut Option<(String, Type)>,
    pub requires: &'a mut Vec<Expr>,
    pub ensures: &'a mut Vec<Expr>,
    pub free: &'a mut Vec<(String, Option<Expr>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub(super) enum Owned {
    Borrowed(String),
    Taken(String),
    Made(String, String),
}

pub(super) struct Declared<'a> {
    pub owners: &'a [(String, String, u32, bool)],
    pub result: Option<&'a (String, String, u32)>,
}

pub(super) fn expand(declared: Declared, sig: Signature) -> Res<Option<Owned>> {
    let usize = || Type::Name("usize".into(), None);
    let (b, line, taken) = match (declared.owners, declared.result) {
        ([], None) => return Ok(None),
        ([], Some((b, space, line))) => {
            let line = *line;
            let fits = sig.params.iter().any(|(x, t)| x == space && matches!(t, Type::Slice(true, e, _) if e == "u8" || e == "u64"));
            if !fits {
                return Err(format!("line {line}: -> ({b}: own {space}) needs a parameter {space}: &mut [u8] or &mut [u64]"));
            }
            if sig.params.iter().any(|(x, _)| x == b) {
                return Err(format!("line {line}: the owner {b} needs a new name"));
            }
            if sig.requires.iter().any(|e| mentions_owner(e, b)) {
                return Err(format!("line {line}: the owner {b} is made by the call; it cannot appear in requires"));
            }
            for e in sig.ensures.iter() {
                guard(e, b, &[])?;
            }
            for e in sig.ensures.iter_mut() {
                *e = made_contract(e, b, space)?;
            }
            *sig.result = Some((made(space), usize()));
            sig.ensures.push(bin(line, "<=", var(line, &made(space)), len(line, space)));
            sig.free.push((space.clone(), Some(var(line, &made(space)))));
            return Ok(Some(Owned::Made(space.clone(), b.clone())));
        }
        ([_, (_, _, line, _), ..], _) => return Err(format!("line {line}: one owner per signature until M105")),
        ([(b, _, line, taken)], result) => {
            match (result, taken) {
                (None, false) => {}
                (None, true) => return Err(format!("line {line}: {b} is taken by value; give it back with -> (c: own {b})")),
                (Some((_, of, rl)), _) if of != b => return Err(format!("line {rl}: one owner per signature until M105")),
                (Some((_, _, rl)), false) => return Err(format!("line {rl}: {b} is borrowed with &mut own and goes back by itself; take it as {b}: own [T] to return it")),
                (Some(_), true) => {}
            }
            (b.as_str(), *line, *taken)
        }
    };
    if sig.result.is_some() {
        return Err(format!("line {line}: a function with an owner returns only its length until M105"));
    }
    if let (true, Some((c, _, rl))) = (taken, declared.result) {
        if sig.params.iter().any(|(x, _)| x == c) {
            return Err(format!("line {rl}: the returned owner {c} needs a new name"));
        }
        if sig.requires.iter().any(|e| mentions_owner(e, c)) {
            return Err(format!("line {rl}: {c} is the returned owner; it cannot appear in requires"));
        }
        for e in sig.ensures.iter_mut() {
            *e = taken_inputs(e, b, c)?;
        }
    }
    for e in sig.requires.iter().chain(sig.ensures.iter()) {
        guard(e, b, &[])?;
    }
    let at = sig.params.iter().position(|p| p.0 == b).ok_or_else(|| format!("line {line}: unknown owner {b}"))?;
    sig.params[at].0 = store(b);
    sig.params.insert(at + 1, (length(b), usize()));
    let result = if taken { give(b) } else { next(b) };
    *sig.result = Some((result.clone(), usize()));
    for e in sig.requires.iter_mut() {
        *e = translate(e, b, None)?;
    }
    for e in sig.ensures.iter_mut() {
        *e = translate(e, b, Some(&result))?;
    }
    sig.requires.push(bin(line, "<=", var(line, &length(b)), len(line, &store(b))));
    sig.ensures.push(bin(line, "<=", var(line, &result), len(line, &store(b))));
    sig.free.push((store(b), Some(var(line, &result))));
    Ok(Some(if taken { Owned::Taken(b.into()) } else { Owned::Borrowed(b.into()) }))
}
