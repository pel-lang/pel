use super::{Expr, ExprKind, Res, Type};

pub(super) fn internal(name: &str) -> bool {
    let Some(rest) = name.strip_prefix("pel__") else { return false };
    matches!(rest, "entry_cursor" | "outside") ||
        rest.split_once('_').is_some_and(|(kind, _)| matches!(kind,
            "own" | "len" | "new" | "give" | "made" | "cap" | "used" | "allocated" | "lend" | "move" | "make" | "receive" | "outcome" | "arguments" | "cleanup" | "loan"))
}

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
    Receive,
}

impl Pass {
    fn word(self) -> &'static str {
        match self {
            Pass::Lend => "lend",
            Pass::Move => "move",
            Pass::Make => "make",
            Pass::Receive => "receive",
        }
    }

    pub(super) fn marker(self) -> &'static str {
        match self {
            Pass::Lend => "#lend",
            Pass::Move => "#move",
            Pass::Make => "#own",
            Pass::Receive => "#receive",
        }
    }

    pub(super) fn of_marker(f: &str) -> Option<Pass> {
        [Pass::Lend, Pass::Move, Pass::Make].into_iter().find(|p| p.marker() == f)
    }
}

pub(crate) fn passed(local: &str) -> Option<(Pass, usize, &str)> {
    let (how, rest) = [Pass::Lend, Pass::Move, Pass::Make, Pass::Receive]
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

fn bound_by(hi: &Expr, b: &str, old: bool, arena: bool) -> bool {
    if arena {
        return match &hi.kind {
            ExprKind::Len(x) => named(x, b).is_some(),
            ExprKind::Call(f, args) if f == "#capacity" && args.len() == 1 => named(&args[0], b).is_some(),
            _ => false,
        };
    }
    let now = matches!(&hi.kind, ExprKind::Len(x) if named(x, b) == Some(false));
    let before = matches!(&hi.kind, ExprKind::Var(x) if *x == length(b));
    before || (now && !old)
}

fn premises(e: &Expr, b: &str, old: bool, arena: bool, out: &mut Vec<Expr>) {
    match &e.kind {
        ExprKind::Bin("&&", x, y) => {
            premises(x, b, old, arena, out);
            premises(y, b, old, arena, out);
        }
        ExprKind::Bin("<", i, hi) if bound_by(hi, b, old, arena) => out.push((**i).clone()),
        _ => {}
    }
}

fn mentions(e: &Expr, v: &str) -> bool {
    let mut seen = vec![];
    crate::alias::names(e, &mut seen);
    seen.iter().any(|x| x == v)
}

pub(super) fn same_index(a: &Expr, b: &Expr) -> bool {
    use ExprKind::*;
    let args = |x: &[Expr], y: &[Expr]| x.len() == y.len() && x.iter().zip(y).all(|(u, v)| same_index(u, v));
    match (&a.kind, &b.kind) {
        (Len(x), Len(y)) | (Neg(x), Neg(y)) | (Not(x), Not(y)) => same_index(x, y),
        (Index(x, i), Index(y, j)) => same_index(x, y) && same_index(i, j),
        (Bin(p, x, i), Bin(q, y, j)) => p == q && same_index(x, y) && same_index(i, j),
        (Cast(x, p), Cast(y, q)) => p == q && same_index(x, y),
        (Call(p, x), Call(q, y)) => p == q && args(x, y),
        (Make(p, i, x), Make(q, j, y)) => p == q && i == j && args(x, y),
        (Part(x, l, h, w), Part(y, i, j, v)) => x == y && w == v && same_index(l, i) && same_index(h, j),
        (If(c, x, y), If(d, u, v)) => same_index(c, d) && same_index(x, u) && same_index(y, v),
        (Quant(p, m, x, y, f), Quant(q, n, u, v, g)) => {
            p == q && m == n && same_index(x, u) && same_index(y, v) && same_index(f, g)
        }
        (Match(x, xs), Match(y, ys)) => {
            same_index(x, y) && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|((p, v), (q, w))| p == q && same_index(v, w))
        }
        _ => a.kind == b.kind,
    }
}

pub(super) fn guard(e: &Expr, b: &str, safe: &[(Expr, bool)]) -> Res<()> {
    guarded(e, b, false, safe)
}

pub(super) fn guard_arena(e: &Expr, b: &str) -> Res<()> {
    guarded(e, b, true, &[])
}

fn guarded(e: &Expr, b: &str, arena: bool, safe: &[(Expr, bool)]) -> Res<()> {
    match &e.kind {
        ExprKind::Index(a, i) if named(a, b).is_some() => {
            let old = named(a, b) == Some(true);
            if !safe.iter().any(|(x, before)| same_index(x, i) && (*before || !old)) {
                if arena {
                    return Err(format!("line {}: bound the index of {b} by its length or capacity", e.line));
                }
                let what = if old { format!("old({b})") } else { b.to_string() };
                return Err(format!("line {}: {what}[i] may name spare capacity; bound i by {what}.len()", e.line));
            }
            guarded(i, b, arena, safe)
        }
        ExprKind::Quant(_, v, lo, hi, body) => {
            guarded(lo, b, arena, safe)?;
            guarded(hi, b, arena, safe)?;
            let mut inner: Vec<(Expr, bool)> = safe.iter().filter(|(x, _)| !mentions(x, v)).cloned().collect();
            if bound_by(hi, b, true, arena) {
                inner.push((var(e.line, v), true));
            } else if bound_by(hi, b, false, arena) {
                inner.push((var(e.line, v), false));
            }
            guarded(body, b, arena, &inner)
        }
        ExprKind::Bin("==>", p, q) => {
            guarded(p, b, arena, safe)?;
            let (mut old, mut now) = (vec![], vec![]);
            premises(p, b, true, arena, &mut old);
            premises(p, b, false, arena, &mut now);
            let mut inner = safe.to_vec();
            inner.extend(old.iter().cloned().map(|x| (x, true)));
            inner.extend(now.into_iter().filter(|x| !old.contains(x)).map(|x| (x, false)));
            guarded(q, b, arena, &inner)
        }
        ExprKind::Match(value, arms) => {
            guarded(value, b, arena, safe)?;
            for (pattern, body) in arms {
                let inner: Vec<_> = safe
                    .iter()
                    .filter(|(x, _)| !pattern.binds.iter().any(|v| mentions(x, v)))
                    .cloned()
                    .collect();
                guarded(body, b, arena, &inner)?;
            }
            Ok(())
        }
        ExprKind::If(c, x, y) => {
            guarded(c, b, arena, safe)?;
            guarded(x, b, arena, safe)?;
            guarded(y, b, arena, safe)
        }
        ExprKind::Call(_, args) | ExprKind::Make(_, _, args) => args.iter().try_for_each(|x| guarded(x, b, arena, safe)),
        ExprKind::Index(x, y) | ExprKind::Part(_, x, y, _) | ExprKind::Bin(_, x, y) => {
            guarded(x, b, arena, safe)?;
            guarded(y, b, arena, safe)
        }
        ExprKind::Not(x) | ExprKind::Neg(x) | ExprKind::Cast(x, _) | ExprKind::Len(x) => guarded(x, b, arena, safe),
        ExprKind::Var(_) | ExprKind::Old(_) | ExprKind::Num(_) | ExprKind::Bool(_) => Ok(()),
    }
}

pub(super) fn prefix(line: u32, data: Expr, size: Expr) -> Expr {
    let zero = Expr { line, kind: ExprKind::Num(0) };
    Expr { line, kind: ExprKind::Call("#sub".into(), vec![data, zero, size]) }
}

pub(super) fn keeps_spare(line: u32, data: &str, size: Expr) -> Expr {
    let at = |base| Expr { line, kind: ExprKind::Index(Box::new(base), Box::new(var(line, "pel__outside"))) };
    let old = Expr { line, kind: ExprKind::Old(data.into()) };
    let same = bin(line, "==", at(var(line, data)), at(old));
    Expr { line, kind: ExprKind::Quant(true, "pel__outside".into(), Box::new(size), Box::new(len(line, data)), Box::new(same)) }
}

fn translate(e: &Expr, b: &str, after: Option<&str>) -> Res<Expr> {
    map(e, &mut |x: &Expr| {
        let line = x.line;
        Ok(match &x.kind {
            ExprKind::Len(a) if named(a, b) == Some(false) => Some(var(line, after.unwrap_or(&length(b)))),
            ExprKind::Len(a) if named(a, b) == Some(true) => Some(var(line, &length(b))),
            ExprKind::Call(f, args) if f == "#keeps_spare" && matches!(args.as_slice(), [a] if named(a, b).is_some()) => {
                let Some(size) = after.filter(|_| named(&args[0], b) == Some(false)) else {
                    return Err(format!("line {line}: use keeps_spare() on an output buffer in ensures"));
                };
                Some(keeps_spare(line, &store(b), var(line, size)))
            }
            ExprKind::Call(f, args) if f == "#prefix" && matches!(args.as_slice(), [a] if named(a, b).is_some()) => {
                let old = named(&args[0], b) == Some(true) || after.is_none();
                let data = Expr { line, kind: if old { ExprKind::Old(store(b)) } else { ExprKind::Var(store(b)) } };
                let size = if old { var(line, &length(b)) } else { var(line, after.unwrap()) };
                Some(prefix(line, data, size))
            }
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
            ExprKind::Call(f, args) if f == "#keeps_spare" && matches!(args.as_slice(), [a] if is(a, b)) => {
                return Err(format!("line {line}: use keeps_spare() on the returned owner {c}"));
            }
            ExprKind::Call(f, args) if f == "#prefix" && matches!(args.as_slice(), [a] if is(a, b)) => Some(Expr {
                line, kind: ExprKind::Call(f.clone(), vec![Expr { line, kind: ExprKind::Old(b.into()) }]),
            }),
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
            ExprKind::Call(f, args) if f == "#prefix" && matches!(args.as_slice(), [a] if is(a)) => Some(prefix(line, var(line, space), var(line, &made(space)))),
            ExprKind::Call(f, args) if f == "#keeps_spare" && matches!(args.as_slice(), [a] if is(a)) => Some(keeps_spare(line, space, var(line, &made(space)))),
            ExprKind::Call(f, args) if f == "#capacity" && matches!(args.as_slice(), [a] if is(a)) => Some(len(line, space)),
            ExprKind::Old(y) if y == b => return Err(format!("line {line}: the owner {b} is made by the call; old({b}) has no meaning")),
            ExprKind::Var(y) if y == b => {
                return Err(format!("line {line}: the owner {b} is not a value in a contract; use {b}.len(), {b}.capacity() or {b}[i]"));
            }
            _ => None,
        })
    })
}

pub(super) fn mentions_owner(e: &Expr, b: &str) -> bool {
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
    Allocated(String),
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
        ([_, (_, _, line, _), ..], _) => return Err(format!("line {line}: a function accepts at most one owner parameter")),
        ([(b, _, line, taken)], result) => {
            match (result, taken) {
                (None, false) => {}
                (None, true) => return Err(format!("line {line}: {b} is taken by value; give it back with -> (c: own {b})")),
                (Some((_, of, rl)), _) if of != b => return Err(format!("line {rl}: a function accepts at most one owner parameter")),
                (Some((_, _, rl)), false) => return Err(format!("line {rl}: {b} is borrowed with &mut own and goes back by itself; take it as {b}: own [T] to return it")),
                (Some(_), true) => {}
            }
            (b.as_str(), *line, *taken)
        }
    };
    if sig.result.is_some() {
        return Err(format!("line {line}: a function with an owner can only return the length of the owned buffer"));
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

pub(crate) const STATUS: &str = "pel__outcome_status";

pub(crate) const VALUE_STATUS: &str = "pel__outcome_payload";

pub(super) fn outcome(line: u32, result: &str, status: &str, params: &mut Vec<(String, Type)>, requires: &mut Vec<Expr>, ensures: &mut Vec<Expr>) -> Res<()> {
    let number = |n| Expr { line, kind: ExprKind::Num(n) };
    let word = |i| Expr { line, kind: ExprKind::Index(Box::new(var(line, status)), Box::new(number(i))) };
    let ok = || bin(line, "==", word(0), number(0));
    for fact in &mut *ensures {
        *fact = map(fact, &mut |part| match &part.kind {
            ExprKind::Call(op, args) if matches!(op.as_str(), "#success" | "#error_code" | "#payload") => {
                if !matches!(args.as_slice(), [Expr { kind: ExprKind::Var(x), .. }] if x == result) {
                    return Err(format!("line {line}: the outcome belongs to {result}"));
                }
                Ok(Some(match op.as_str() {
                    "#success" => ok(),
                    "#payload" => var(line, result),
                    _ => word(1),
                }))
            }
            ExprKind::Var(x) | ExprKind::Old(x) if status == VALUE_STATUS && x == result => {
                Err(format!("line {line}: inspect {result} using is_ok(), value() or error()"))
            }
            _ => Ok(None),
        })?;
    }
    params.push((status.into(), Type::Slice(true, "u64".into(), None)));
    requires.push(bin(line, "==", len(line, status), number(2)));
    ensures.push(bin(line, "<=", word(0), number(1)));
    ensures.push(bin(line, "==>", ok(), bin(line, "==", word(1), number(0))));
    if status == VALUE_STATUS {
        ensures.push(bin(line, "==>", bin(line, "!=", word(0), number(0)), bin(line, "==", var(line, result), number(0))));
    }
    Ok(())
}

pub(crate) fn result_arg(e: &Expr, transfer: bool) -> Option<&'static str> {
    match &e.kind {
        ExprKind::Var(x) if x == STATUS && !transfer => Some(VALUE_STATUS),
        ExprKind::Var(x) if x == STATUS || x.starts_with("pel__outcome_slot_") => Some(STATUS),
        ExprKind::Var(x) if x == VALUE_STATUS || x.starts_with("pel__outcome_word_") => Some(VALUE_STATUS),
        _ => None,
    }
}
