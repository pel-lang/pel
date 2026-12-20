use crate::syntax::{EnumDef, Expr, ExprKind, FnDef, Item, Pattern, SpecDef, Stmt, StmtKind, Type};
use crate::Res;

#[derive(Clone)]
struct Tagged {
    name: String,
    variants: Vec<(String, usize)>,
    slots: Vec<Type>,
    maps: Vec<Vec<usize>>,
}

thread_local! {
    static TEMPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static ENUMS: std::cell::RefCell<Vec<Tagged>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn reset() {
    ENUMS.with_borrow_mut(Vec::clear);
}

pub fn declare(d: &EnumDef) -> Res<(String, Vec<(String, Type)>)> {
    let n = d.variants.len();
    if n == 0 || n > 255 {
        return Err(format!("line {}: the enum {} needs between 1 and 255 variants", d.line, d.name));
    }
    for (i, (v, _)) in d.variants.iter().enumerate() {
        if d.variants[..i].iter().any(|(w, _)| w == v) {
            return Err(format!("line {}: the variant {v} appears twice", d.line));
        }
    }
    let (slots, maps) = layout(d);
    let mut fields = vec![(tag(n), Type::Name("u8".into(), None))];
    for (j, t) in slots.iter().enumerate() {
        fields.push((slot(j), t.clone()));
    }
    let entry = Tagged { name: d.name.clone(), variants: d.variants.iter().map(|(v, f)| (v.clone(), f.len())).collect(), slots, maps };
    ENUMS.with(|all| {
        let mut all = all.borrow_mut();
        all.retain(|e| e.name != entry.name);
        all.push(entry);
    });
    Ok((d.name.clone(), fields))
}

pub fn layout(d: &EnumDef) -> (Vec<Type>, Vec<Vec<usize>>) {
    let mut slots: Vec<Type> = vec![];
    let mut maps = vec![];
    for (_, fields) in &d.variants {
        let mut map: Vec<usize> = vec![];
        for (j, t) in fields.iter().enumerate() {
            let at = match slots.get(j) {
                Some(s) if s == t && !map.contains(&j) => j,
                _ => match (0..slots.len()).find(|k| slots[*k] == *t && !map.contains(k)) {
                    Some(k) => k,
                    None => {
                        slots.push(t.clone());
                        slots.len() - 1
                    }
                },
            };
            map.push(at);
        }
        maps.push(map);
    }
    (slots, maps)
}

pub fn limit(field: &str) -> Option<i128> {
    field.strip_prefix("pel__tag").and_then(|n| n.parse().ok())
}

fn tag(n: usize) -> String {
    format!("pel__tag{n}")
}

fn slot(j: usize) -> String {
    format!("pel__p{j}")
}

#[derive(Clone, Default)]
pub(crate) struct OutcomeNames {
    bare: bool,
    qualified: bool,
}

impl OutcomeNames {
    pub(crate) fn in_scope(structs: &crate::flat::Structs) -> Self {
        let mut names = Self::default();
        ENUMS.with_borrow(|enums| {
            for t in enums {
                if structs.iter().any(|(s, fields)| s == &t.name && fields.first().is_some_and(|(f, _)| limit(f).is_some())) {
                    names.bare |= t.variants.iter().all(|v| matches!(v.0.as_str(), "Ok" | "Err"));
                    names.qualified |= t.name == "Result";
                }
            }
        });
        names
    }

    pub(crate) fn user_defined(&self, qualified: bool) -> bool {
        if qualified { self.qualified } else { self.bare }
    }
}

pub fn arities(name: &str) -> Option<Vec<usize>> {
    named(name).map(|t| t.variants.iter().map(|v| v.1).collect())
}

fn named(name: &str) -> Option<Tagged> {
    ENUMS.with(|all| all.borrow().iter().find(|e| e.name == name).cloned())
}

fn owner(variant: &str, line: u32) -> Res<Tagged> {
    let found: Vec<Tagged> = ENUMS.with(|all| all.borrow().iter().filter(|e| e.variants.iter().any(|v| v.0 == variant)).cloned().collect());
    match found.as_slice() {
        [one] => Ok(one.clone()),
        [] => match crate::spectype::holder(variant) {
            Some(t) => Err(format!("line {line}: write the pattern as {t}::{variant}; a pattern of a spec type needs the name of the type")),
            None => Err(format!("line {line}: no enum has a variant {variant}")),
        },
        _ => Err(format!("line {line}: more than one enum has a variant {variant}")),
    }
}

pub fn lower(items: Vec<Item>) -> Res<Vec<Item>> {
    let mut out = vec![];
    for item in items {
        match item {
            Item::Enum(_) => {}
            Item::Fn(f) => out.push(Item::Fn(function(f)?)),
            Item::Spec(s) => {
                let truth = s.result == "bool";
                out.push(Item::Spec(SpecDef { measure: s.measure.as_ref().map(expr).transpose()?, body: value(&s.body, truth)?, ..s }))
            }
            other => out.push(other),
        }
    }
    Ok(out)
}

thread_local! {
    static GHOST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn function(f: FnDef) -> Res<FnDef> {
    GHOST.with(|g| g.set(f.ghost));
    Ok(FnDef {
        requires: facts(&f.requires)?,
        ensures: facts(&f.ensures)?,
        measure: f.measure.as_ref().map(expr).transpose()?,
        body: f.body.as_ref().map(|b| block(b)).transpose()?,
        ..f
    })
}

fn all(list: &[Expr]) -> Res<Vec<Expr>> {
    list.iter().map(expr).collect()
}

fn facts(list: &[Expr]) -> Res<Vec<Expr>> {
    list.iter().map(|e| value(e, true)).collect()
}

fn block(body: &[Stmt]) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    for s in body {
        let line = s.line;
        let kind = match &s.kind {
            StmtKind::Let(m, x, t, e) => StmtKind::Let(*m, x.clone(), t.clone(), expr(e)?),
            StmtKind::Assign(x, e) => StmtKind::Assign(x.clone(), expr(e)?),
            StmtKind::Store(x, i, v) => StmtKind::Store(x.clone(), expr(i)?, expr(v)?),
            StmtKind::If(c, a, b) => StmtKind::If(expr(c)?, block(a)?, block(b)?),
            StmtKind::While(c, invs, m, b) => StmtKind::While(expr(c)?, facts(invs)?, expr(m)?, block(b)?),
            StmtKind::Match(e, arms) if GHOST.with(|g| g.get()) && arms.iter().any(|a| crate::spectype::find(&a.0.of).is_some()) => {
                let arms = arms.iter().map(|(p, b)| Ok((p.clone(), block(b)?))).collect::<Res<Vec<_>>>()?;
                StmtKind::Match(expr(e)?, arms)
            }
            StmtKind::Match(_, arms) if arms.iter().any(|a| crate::spectype::find(&a.0.of).is_some()) => {
                return Err(format!("line {line}: a match on a spec type gives a value in a specification; it cannot be a statement of code"));
            }
            StmtKind::Match(e, arms) => {
                let held;
                let e = match &e.kind {
                    ExprKind::Var(_) | ExprKind::Old(_) => e,
                    _ => {
                        let name = format!("pel__m{}", TEMPS.with(|t| t.replace(t.get() + 1)));
                        out.push(Stmt { line, kind: StmtKind::Let(false, name.clone(), None, expr(e)?) });
                        held = Expr { line, kind: ExprKind::Var(name) };
                        &held
                    }
                };
                let (x, old, info, order) = scrutinee(e, arms.iter().map(|a| &a.0), line)?;
                let mut rest: Option<Vec<Stmt>> = None;
                for (k, i) in order.iter().enumerate().rev() {
                    let (p, body) = &arms[k];
                    let mut inner = vec![];
                    for (j, b) in p.binds.iter().enumerate() {
                        if b != "_" {
                            let value = Expr { line, kind: field(&x, old, &slot(info.maps[*i][j])) };
                            inner.push(Stmt { line, kind: StmtKind::Let(false, b.clone(), None, value) });
                        }
                    }
                    inner.extend(block(body)?);
                    rest = Some(match rest {
                        None => inner,
                        Some(other) => vec![Stmt { line, kind: StmtKind::If(test(&x, old, &info, *i, line), inner, other) }],
                    });
                }
                out.extend(rest.unwrap_or_default());
                continue;
            }
            StmtKind::Return(e) => StmtKind::Return(expr(e)?),
            StmtKind::Assert(e) => StmtKind::Assert(value(e, true)?),
            StmtKind::Call(f, args) => StmtKind::Call(f.clone(), all(args)?),
            StmtKind::ReturnUnit | StmtKind::Break | StmtKind::Array(..) => s.kind.clone(),
        };
        out.push(Stmt { line, kind });
    }
    Ok(out)
}

fn field(x: &str, old: bool, f: &str) -> ExprKind {
    match old {
        true => ExprKind::Old(format!("{x}.{f}")),
        false => ExprKind::Var(format!("{x}.{f}")),
    }
}

fn test(x: &str, old: bool, info: &Tagged, i: usize, line: u32) -> Expr {
    let left = Expr { line, kind: field(x, old, &tag(info.variants.len())) };
    Expr { line, kind: ExprKind::Bin("==", Box::new(left), Box::new(Expr { line, kind: ExprKind::Num(i as i128) })) }
}

fn scrutinee<'a>(e: &Expr, patterns: impl Iterator<Item = &'a Pattern>, line: u32) -> Res<(String, bool, Tagged, Vec<usize>)> {
    let (x, old) = match &e.kind {
        ExprKind::Var(x) => (x.clone(), false),
        ExprKind::Old(x) => (x.clone(), true),
        _ => return Err(format!("line {line}: a match in a contract needs a name")),
    };
    let patterns: Vec<&Pattern> = patterns.collect();
    let Some(first) = patterns.first() else {
        return Err(format!("line {line}: this match has no arms"));
    };
    let info = owner(&first.variant, line)?;
    let mut order = vec![];
    for p in &patterns {
        let Some(i) = info.variants.iter().position(|v| v.0 == p.variant) else {
            return Err(format!("line {line}: {} has no variant {}", info.name, p.variant));
        };
        if order.contains(&i) {
            return Err(format!("line {line}: the variant {} has two arms", p.variant));
        }
        if p.binds.len() != info.variants[i].1 {
            return Err(format!("line {line}: {} holds {} values", p.variant, info.variants[i].1));
        }
        order.push(i);
    }
    if let Some((v, _)) = info.variants.iter().enumerate().find(|(i, _)| !order.contains(i)).map(|(_, v)| v) {
        return Err(format!("line {line}: this match has no arm for {v}"));
    }
    Ok((x, old, info, order))
}

fn expr(e: &Expr) -> Res<Expr> {
    value(e, false)
}

fn value(e: &Expr, truth: bool) -> Res<Expr> {
    let line = e.line;
    let go = |x: &Expr| -> Res<Box<Expr>> { Ok(Box::new(expr(x)?)) };
    let same = |x: &Expr| -> Res<Box<Expr>> { Ok(Box::new(value(x, truth)?)) };
    let kind = match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => e.kind.clone(),
        ExprKind::Len(a) => ExprKind::Len(go(a)?),
        ExprKind::Index(a, b) => ExprKind::Index(go(a)?, go(b)?),
        ExprKind::Not(a) => ExprKind::Not(same(a)?),
        ExprKind::Neg(a) => ExprKind::Neg(go(a)?),
        ExprKind::Bin(op, a, b) if ["&&", "||", "==>", "<==>"].contains(op) => ExprKind::Bin(op, same(a)?, same(b)?),
        ExprKind::Bin(op, a, b) => ExprKind::Bin(op, go(a)?, go(b)?),
        ExprKind::Cast(a, t) => ExprKind::Cast(go(a)?, t.clone()),
        ExprKind::Part(x, a, b, w) => ExprKind::Part(x.clone(), go(a)?, go(b)?, *w),
        ExprKind::Call(f, args) => ExprKind::Call(f.clone(), all(args)?),
        ExprKind::Make(name, variant, args) => match named(name).filter(|_| name != "{}") {
            Some(info) => {
                let Some(i) = info.variants.iter().position(|v| v.0 == *variant) else {
                    return Err(format!("line {line}: {name} has no variant {variant}"));
                };
                if args.len() != info.variants[i].1 {
                    return Err(format!("line {line}: {variant} holds {} values", info.variants[i].1));
                }
                let mut list = vec![Expr { line, kind: ExprKind::Num(i as i128) }];
                for t in &info.slots {
                    let kind = match t {
                        Type::Name(n, _) if n == "bool" => ExprKind::Bool(false),
                        _ => ExprKind::Num(0),
                    };
                    list.push(Expr { line, kind });
                }
                for (j, a) in all(args)?.into_iter().enumerate() {
                    list[1 + info.maps[i][j]] = a;
                }
                ExprKind::Make("{}".into(), name.clone(), list)
            }
            None => ExprKind::Make(name.clone(), variant.clone(), all(args)?),
        },
        ExprKind::If(c, a, b) => ExprKind::If(go(c)?, same(a)?, same(b)?),
        ExprKind::Match(s, arms) if arms.iter().any(|a| crate::spectype::find(&a.0.of).is_some()) => {
            let mut list = vec![];
            for (p, body) in arms {
                list.push((p.clone(), value(body, truth)?));
            }
            ExprKind::Match(go(s)?, list)
        }
        ExprKind::Match(s, arms) => {
            let (x, old, info, order) = scrutinee(s, arms.iter().map(|a| &a.0), line)?;
            let mut rest: Option<Expr> = None;
            for (k, i) in order.iter().enumerate().rev() {
                let (p, body) = &arms[k];
                let mut map = vec![];
                for (j, b) in p.binds.iter().enumerate() {
                    if b != "_" {
                        map.push((b.clone(), field(&x, old, &slot(info.maps[*i][j]))));
                    }
                }
                let body = put(&value(body, truth)?, &map);
                if truth {
                    let case = Expr { line, kind: ExprKind::Bin("==>", Box::new(test(&x, old, &info, *i, line)), Box::new(body)) };
                    rest = Some(match rest {
                        None => case,
                        Some(other) => Expr { line, kind: ExprKind::Bin("&&", Box::new(case), Box::new(other)) },
                    });
                    continue;
                }
                rest = Some(match rest {
                    None => body,
                    Some(other) => Expr { line, kind: ExprKind::If(Box::new(test(&x, old, &info, *i, line)), Box::new(body), Box::new(other)) },
                });
            }
            return rest.ok_or_else(|| format!("line {line}: this match has no arms"));
        }
        ExprKind::Quant(u, x, lo, hi, body) => ExprKind::Quant(*u, x.clone(), go(lo)?, go(hi)?, Box::new(value(body, true)?)),
    };
    Ok(Expr { line, kind })
}

fn put(e: &Expr, map: &[(String, ExprKind)]) -> Expr {
    let line = e.line;
    let go = |x: &Expr| Box::new(put(x, map));
    let list = |xs: &[Expr]| xs.iter().map(|x| put(x, map)).collect::<Vec<_>>();
    let kind = match &e.kind {
        ExprKind::Var(x) => match map.iter().find(|m| m.0 == *x) {
            Some((_, to)) => to.clone(),
            None => match map.iter().find_map(|m| x.strip_prefix(&format!("{}.", m.0)).map(|rest| (rest, &m.1))) {
                Some((rest, ExprKind::Var(y))) => ExprKind::Var(format!("{y}.{rest}")),
                Some((rest, ExprKind::Old(y))) => ExprKind::Old(format!("{y}.{rest}")),
                _ => e.kind.clone(),
            },
        },
        ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Old(_) => e.kind.clone(),
        ExprKind::Len(a) => ExprKind::Len(go(a)),
        ExprKind::Index(a, b) => ExprKind::Index(go(a), go(b)),
        ExprKind::Not(a) => ExprKind::Not(go(a)),
        ExprKind::Neg(a) => ExprKind::Neg(go(a)),
        ExprKind::Bin(op, a, b) => ExprKind::Bin(op, go(a), go(b)),
        ExprKind::Cast(a, t) => ExprKind::Cast(go(a), t.clone()),
        ExprKind::Part(x, a, b, w) => ExprKind::Part(x.clone(), go(a), go(b), *w),
        ExprKind::Call(f, args) => ExprKind::Call(f.clone(), list(args)),
        ExprKind::Make(a, b, args) => ExprKind::Make(a.clone(), b.clone(), list(args)),
        ExprKind::If(c, a, b) => ExprKind::If(go(c), go(a), go(b)),
        ExprKind::Match(s, arms) => ExprKind::Match(go(s), arms.iter().map(|(p, b)| (p.clone(), put(b, map))).collect()),
        ExprKind::Quant(u, x, lo, hi, body) => {
            let inner: Vec<(String, ExprKind)> = map.iter().filter(|m| m.0 != *x).cloned().collect();
            ExprKind::Quant(*u, x.clone(), go(lo), go(hi), Box::new(put(body, &inner)))
        }
    };
    Expr { line, kind }
}
