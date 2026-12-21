use super::arena::Source;
use super::{own, Expr, ExprKind, FnDef, Item, Res, Stmt, StmtKind, Type};
use std::{cell::RefCell, collections::BTreeMap};

const PREFIX: &str = "pel__loan_";
const FORWARD: &str = "pel__loan_forward_";

#[derive(Clone, Copy, PartialEq)]
pub(crate) struct Origin {
    pub index: usize,
    pub write: bool,
    pub fallible: bool,
}

pub(super) struct Return {
    origin: Origin,
    parent: String,
}

thread_local! {
    static DECLARED: RefCell<BTreeMap<String, Origin>> = const { RefCell::new(BTreeMap::new()) };
}

pub(super) fn declared(name: &str) -> Option<Origin> {
    DECLARED.with_borrow(|known| known.get(super::instance::template(name)).copied())
}

pub(super) fn reset() {
    DECLARED.with_borrow_mut(BTreeMap::clear);
}

impl Origin {
    fn slot(self) -> String {
        format!(
            "{PREFIX}{}_{}{}",
            self.index,
            if self.fallible { "try" } else { "" },
            if self.write { "mut" } else { "ref" }
        )
    }

    pub(crate) fn from_slot(name: &str) -> Option<Self> {
        let (n, access) = name.strip_prefix(PREFIX)?.split_once('_')?;
        let (fallible, access) = match access.strip_prefix("try") {
            Some(rest) => (true, rest),
            None => (false, access),
        };
        let write = match access {
            "mut" => true,
            "ref" => false,
            _ => return None,
        };
        Some(Self {
            index: n.parse().ok()?,
            write,
            fallible,
        })
    }

    pub(crate) fn from_arg(e: &Expr) -> Option<Self> {
        let ExprKind::Var(x) = &e.kind else {
            return None;
        };
        Self::from_slot(x.split_once("_call_").map_or(x, |(slot, _)| slot))
    }
}

pub(crate) fn origin(f: &FnDef) -> Option<Origin> {
    let (x, _) = f.params.last()?;
    Origin::from_slot(x)
}

fn num(line: u32, n: i128) -> Expr {
    Expr {
        line,
        kind: ExprKind::Num(n),
    }
}

fn var(line: u32, x: &str) -> Expr {
    Expr {
        line,
        kind: ExprKind::Var(x.into()),
    }
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr {
        line,
        kind: ExprKind::Bin(op, Box::new(a), Box::new(b)),
    }
}

fn len(line: u32, x: &str) -> Expr {
    Expr {
        line,
        kind: ExprKind::Len(Box::new(var(line, x))),
    }
}

fn count(line: u32, x: &str) -> Expr {
    Expr {
        line,
        kind: ExprKind::Index(Box::new(var(line, x)), Box::new(num(line, 0))),
    }
}

fn cast(line: u32, x: Expr, ty: &str) -> Expr {
    Expr {
        line,
        kind: ExprKind::Cast(Box::new(x), ty.into()),
    }
}

fn source(
    line: u32,
    params: &[(String, Type)],
    write: bool,
    elem: &str,
    region: &Option<String>,
    fallible: bool,
) -> Res<Origin> {
    let mut choices = params.iter().enumerate().filter_map(|(i, (_, t))| {
        let Type::Slice(writable, ty, life) = t else {
            return None;
        };
        (region.is_none() || region == life).then_some((i, *writable, ty))
    });
    let Some((index, writable, ty)) = choices.next().filter(|_| choices.next().is_none()) else {
        return Err(format!(
            "line {line}: the return lifetime must identify exactly one input slice"
        ));
    };
    if ty != elem || write && !writable {
        return Err(format!(
            "line {line}: the returned slice changes element type or borrowing permission"
        ));
    }
    Ok(Origin {
        index,
        write,
        fallible,
    })
}

pub(super) fn signature(
    line: u32,
    params: &mut Vec<(String, Type)>,
    result: &mut Option<(String, Type)>,
    requires: &mut Vec<Expr>,
    ensures: &mut Vec<Expr>,
    fallible: bool,
) -> Res<Option<Return>> {
    let Some((name, Type::Slice(write, elem, region))) = result.as_ref() else {
        return Ok(None);
    };
    if params.iter().any(|(x, t)| {
        x == name
            || !matches!(t, Type::Slice(_, ty, _) if ty == "u8" || ty == "u64")
                && !matches!(t, Type::Name(ty, None) if ty == "usize")
    }) {
        return Err(format!(
            "line {line}: a returned slice needs a distinct name and slice or usize parameters"
        ));
    }
    let origin = source(line, params, *write, elem, region, fallible)?;
    let parent = &params[origin.index].0;
    let slot = origin.slot();
    let parent = parent.clone();
    let seen = |e: &Expr| matches!(&e.kind, ExprKind::Var(x) if x == name);
    let outcome = |line: u32, op: &str| Expr {
        line,
        kind: ExprKind::Call(op.into(), vec![var(line, name)]),
    };
    let start = |line: u32| match fallible {
        true => outcome(line, "#payload"),
        false => var(line, name),
    };
    for fact in &*requires {
        own::map(fact, &mut |e| {
            if seen(e) || matches!(&e.kind, ExprKind::Old(x) if x == name) {
                return Err(format!(
                    "line {line}: a returned slice can only appear in ensures"
                ));
            }
            Ok(None)
        })?;
    }
    for fact in &mut *ensures {
        *fact = own::map(fact, &mut |e| match &e.kind {
            ExprKind::Len(x) if seen(x) => Ok(Some(count(e.line, &slot))),
            ExprKind::Call(op, args)
                if op == "#loan_offset" && args.len() == 1 && seen(&args[0]) =>
            {
                Ok(Some(start(e.line)))
            }
            ExprKind::Call(op, args)
                if fallible
                    && matches!(op.as_str(), "#success" | "#error_code")
                    && args.len() == 1
                    && seen(&args[0]) =>
            {
                Ok(Some(e.clone()))
            }
            ExprKind::Var(x)
            | ExprKind::Old(x)
            | ExprKind::Part(x, ..)
            | ExprKind::Quant(_, x, ..)
                if x == name =>
            {
                Err(format!(
                    "line {}: use {name}.offset() and {name}.len() for the returned slice",
                    e.line
                ))
            }
            _ => Ok(None),
        })?;
    }
    requires.push(bin(line, "==", len(line, &slot), num(line, 1)));
    let inside = bin(
        line,
        "<=",
        bin(line, "+", start(line), count(line, &slot)),
        len(line, &parent),
    );
    if fallible {
        let failed = Expr {
            line,
            kind: ExprKind::Not(Box::new(outcome(line, "#success"))),
        };
        let empty = bin(line, "==", count(line, &slot), num(line, 0));
        ensures.push(bin(line, "==>", outcome(line, "#success"), inside));
        ensures.push(bin(line, "==>", failed, empty));
    } else {
        ensures.push(inside);
    }
    params.push((slot, Type::Slice(true, "u64".into(), None)));
    *result = Some((name.clone(), Type::Name("usize".into(), None)));
    Ok(Some(Return { origin, parent }))
}

impl Return {
    pub(super) fn lower(&self, body: Vec<Source>) -> Res<Vec<Source>> {
        let mut id = 0;
        self.block(body, &mut id)
    }

    fn block(&self, body: Vec<Source>, id: &mut usize) -> Res<Vec<Source>> {
        let mut out = Vec::with_capacity(body.len());
        for node in body {
            let Source::Code(line, code) = node else {
                out.push(node);
                continue;
            };
            let next = match code {
                StmtKind::If(test, a, b) => {
                    StmtKind::If(test, self.block(a, id)?, self.block(b, id)?)
                }
                StmtKind::While(test, inv, measure, b) => {
                    StmtKind::While(test, inv, measure, self.block(b, id)?)
                }
                StmtKind::Match(x, arms) => StmtKind::Match(
                    x,
                    arms.into_iter()
                        .map(|(p, b)| Ok((p, self.block(b, id)?)))
                        .collect::<Res<_>>()?,
                ),
                StmtKind::Return(e)
                    if matches!(&e.kind, ExprKind::Call(f, _) if f != "Ok" && f != "Err") =>
                {
                    let name = format!("{FORWARD}{id}");
                    *id += 1;
                    let offset = var(line, &name);
                    if self.origin.fallible {
                        out.push(Source::Propagate(line, name, e));
                        StmtKind::Return(Expr {
                            line,
                            kind: ExprKind::Call("Ok".into(), vec![offset]),
                        })
                    } else {
                        out.push(Source::Code(line, StmtKind::Let(false, name, None, e)));
                        StmtKind::Return(offset)
                    }
                }
                StmtKind::Return(e) => {
                    let e = match (self.origin.fallible, e.kind) {
                        (false, kind) => Expr { line: e.line, kind },
                        (true, ExprKind::Call(f, mut args)) if f == "Ok" && args.len() == 1 => {
                            args.remove(0)
                        }
                        (true, ExprKind::Make(t, f, mut args))
                            if t == "Result" && f == "Ok" && args.len() == 1 =>
                        {
                            args.remove(0)
                        }
                        (true, kind) => {
                            let failure = match &kind {
                                ExprKind::Call(f, args) => f == "Err" && args.len() == 1,
                                ExprKind::Make(t, f, args) => {
                                    t == "Result" && f == "Err" && args.len() == 1
                                }
                                _ => false,
                            };
                            if !failure {
                                return Err(format!(
                                    "line {line}: return Ok(a range of {}) or Err(code)",
                                    self.parent
                                ));
                            }
                            out.push(Source::Code(
                                line,
                                StmtKind::Store(self.origin.slot(), num(line, 0), num(line, 0)),
                            ));
                            out.push(Source::Code(
                                line,
                                StmtKind::Return(Expr { line: e.line, kind }),
                            ));
                            continue;
                        }
                    };
                    let ExprKind::Part(source, lo, hi, write) = e.kind else {
                        return Err(format!("line {line}: return a range of {}", self.parent));
                    };
                    if source != self.parent || write != self.origin.write {
                        return Err(format!("line {line}: returned range must borrow {} with its declared permission",self.parent));
                    }
                    let start = format!("{PREFIX}start_{id}");
                    let end = format!("{PREFIX}end_{id}");
                    *id += 1;
                    let a = var(line, &start);
                    let b = var(line, &end);
                    let size = cast(line, bin(line, "-", b.clone(), a.clone()), "u64");
                    for kind in [
                        StmtKind::Let(false, start, Some("usize".into()), *lo),
                        StmtKind::Let(false, end, Some("usize".into()), *hi),
                        StmtKind::Assert(bin(line, "<=", a.clone(), b.clone())),
                        StmtKind::Assert(bin(line, "<=", b, len(line, &source))),
                        StmtKind::Store(self.origin.slot(), num(line, 0), size),
                    ] {
                        out.push(Source::Code(line, kind));
                    }
                    match self.origin.fallible {
                        true => StmtKind::Return(Expr {
                            line,
                            kind: ExprKind::Call("Ok".into(), vec![a]),
                        }),
                        false => StmtKind::Return(a),
                    }
                }
                StmtKind::ReturnUnit => return Err(format!("line {line}: missing returned slice")),
                other => other,
            };
            out.push(Source::Code(line, next));
        }
        Ok(out)
    }
}

fn register(name: &str, line: u32, found: Origin) -> Res<()> {
    let base = super::instance::template(name);
    DECLARED.with_borrow_mut(|known| {
        if known.get(base).is_some_and(|old| *old != found) {
            return Err(format!(
                "line {line}: different return lifetimes or permissions for {base}"
            ));
        }
        known.insert(base.to_string(), found);
        Ok(())
    })
}

fn header(p: &mut super::Parser) -> Res<(String, Origin)> {
    let line = p.line();
    let name = p.name()?;
    p.type_names()?;
    p.need("(")?;
    let params = p.list(")", super::Parser::param)?;
    p.need("->")?;
    p.need("(")?;
    p.name()?;
    p.need(":")?;
    let fallible = p.ahead(0, &["Result", "<", "&"]);
    if fallible {
        p.next();
        p.need("<")?;
    }
    let ty = p.full_type()?;
    let Type::Slice(write, elem, region) = ty else {
        return Err("expected a returned slice".into());
    };
    Ok((
        name,
        source(line, &params, write, &elem, &region, fallible)?,
    ))
}

pub(crate) fn signatures(text: &str) -> Res<()> {
    if !text.contains('&') || !text.contains("->") {
        return Ok(());
    }
    let Ok(mut p) = super::Parser::new(text) else {
        return Ok(());
    };
    let mut pos = 0;
    while pos + 3 < p.toks.len() {
        p.pos = pos;
        pos += 1;
        if !p.at("fn")
            || (pos >= 2 && matches!(&p.toks[pos-2].0,super::Tok::Id(x) if matches!(x.as_str(), "view" | "spec" | "proof")))
        {
            continue;
        }
        let line = p.line();
        p.pos = pos;
        if let Ok((name, found)) = header(&mut p) {
            register(&name, line, found)?;
        }
    }
    Ok(())
}

fn bind(
    body: &mut Vec<Stmt>,
    known: &BTreeMap<String, Origin>,
    result: Option<(&str, Origin)>,
    id: &mut usize,
) -> Res<()> {
    let mut out = Vec::with_capacity(body.len());
    let mut rest = std::mem::take(body).into_iter().peekable();
    while let Some(mut stmt) = rest.next() {
        let line = stmt.line;
        match &mut stmt.kind {
            StmtKind::If(_, a, b) => {
                bind(a, known, result, id)?;
                bind(b, known, result, id)?;
            }
            StmtKind::While(_, _, _, b) => bind(b, known, result, id)?,
            StmtKind::Match(_, arms) => {
                for (_, b) in arms {
                    bind(b, known, result, id)?;
                }
            }
            StmtKind::Let(false, name, None, expr) if name.starts_with(FORWARD) => {
                let (source, target) = result.ok_or("missing return lifetime")?;
                let ExprKind::Call(f, args) = &mut expr.kind else {
                    return Err(format!("line {line}: expected a call returning a slice"));
                };
                let parent = known
                    .get(super::instance::template(f))
                    .filter(|p| p.fallible == target.fallible && p.write == target.write)
                    .ok_or_else(|| format!("line {line}: {f} must return the declared slice type"))?;
                let start = match args.get_mut(parent.index).map(|a| &mut a.kind) {
                    Some(ExprKind::Var(x)) if x == source => None,
                    Some(ExprKind::Part(x, lo, _, _)) if x == source => {
                        let base = format!("{PREFIX}base_{id}");
                        let value = std::mem::replace(lo.as_mut(), var(line, &base));
                        out.push(Stmt {
                            line,
                            kind: StmtKind::Let(false, base.clone(), Some("usize".into()), value),
                        });
                        Some(var(line, &base))
                    }
                    _ => return Err(format!("line {line}: the returned range must borrow {source}")),
                };
                let direct = *parent == target;
                let slot = if direct { target.slot() } else { format!("{}_call_{id}", parent.slot()) };
                let offset = format!("{PREFIX}relative_{id}");
                *id += 1;
                args.push(var(line, &slot));
                let forwarded = std::mem::replace(name, offset.clone());
                if !direct {
                    out.push(Stmt { line, kind: StmtKind::Array(slot.clone(), 1, true) });
                }
                out.push(stmt);
                if !direct {
                    out.push(Stmt {
                        line,
                        kind: StmtKind::Store(target.slot(), num(line, 0), count(line, &slot)),
                    });
                }
                if target.fallible {
                    let Some(branch @ Stmt { kind: StmtKind::If(..), .. }) = rest.next() else {
                        return Err(format!("line {line}: missing Result propagation"));
                    };
                    out.push(branch);
                }
                let relative = var(line, &offset);
                let absolute = match start {
                    Some(base) => bin(line, "+", base, relative),
                    None => relative,
                };
                out.push(Stmt {
                    line,
                    kind: StmtKind::Let(false, forwarded, Some("usize".into()), absolute),
                });
                continue;
            }
            StmtKind::Let(
                false,
                name,
                None,
                Expr {
                    kind: ExprKind::Call(f, args),
                    ..
                },
            ) if known.contains_key(super::instance::template(f)) => {
                let parent = known[super::instance::template(f)];
                let Some(Expr {
                    kind: ExprKind::Var(source),
                    ..
                }) = args.get(parent.index)
                else {
                    return Err(format!(
                        "line {line}: the returned range needs a named source slice"
                    ));
                };
                let source = source.clone();
                let offset = format!("{PREFIX}offset_{id}");
                let slot = format!("{}_call_{id}", parent.slot());
                let limit = format!("{PREFIX}length_{id}");
                *id += 1;
                args.push(var(line, &slot));
                if parent.fallible {
                    let value = name.clone();
                    let matched = value.starts_with("pel__outcome_scalar_");
                    let Some(Stmt {
                        kind: StmtKind::If(_, yes, no),
                        ..
                    }) = rest.peek_mut()
                    else {
                        return Err(format!(
                            "line {line}: match the Result returned by {f} or propagate its error"
                        ));
                    };
                    let size = cast(line, count(line, &slot), "usize");
                    let (start, bound) = match matched {
                        true => (value.clone(), None),
                        false => (offset.clone(), Some(value.clone())),
                    };
                    let user = match (matched, yes.first()) {
                        (false, _) => bound,
                        (
                            true,
                            Some(Stmt {
                                kind:
                                    StmtKind::Let(
                                        false,
                                        x,
                                        None,
                                        Expr {
                                            kind: ExprKind::Var(from),
                                            ..
                                        },
                                    ),
                                ..
                            }),
                        ) if *from == value => Some(x.clone()),
                        _ => None,
                    };
                    let mut made = Vec::new();
                    if let Some(x) = &user {
                        let end = bin(line, "+", var(line, &start), var(line, &limit));
                        let range = Expr {
                            line,
                            kind: ExprKind::Part(
                                source,
                                Box::new(var(line, &start)),
                                Box::new(end),
                                parent.write,
                            ),
                        };
                        let fact = bin(line, "==", len(line, x), var(line, &limit));
                        made.push(Stmt {
                            line,
                            kind: StmtKind::Let(false, limit.clone(), Some("usize".into()), size),
                        });
                        made.push(Stmt {
                            line,
                            kind: StmtKind::Let(false, x.clone(), None, range),
                        });
                        made.push(Stmt {
                            line,
                            kind: StmtKind::Call("#view_fact".into(), vec![var(line, x), fact]),
                        });
                    }
                    if matched && user.is_some() {
                        yes.remove(0);
                        yes.splice(0..0, made.drain(..));
                    }
                    bind(yes, known, result, id)?;
                    bind(no, known, result, id)?;
                    out.push(Stmt {
                        line,
                        kind: StmtKind::Array(slot, 1, true),
                    });
                    if !matched {
                        *name = offset;
                    }
                    out.push(stmt);
                    out.push(rest.next().unwrap());
                    out.extend(made);
                    continue;
                }
                let call = Expr {
                    line,
                    kind: ExprKind::Call(f.clone(), std::mem::take(args)),
                };
                let size = cast(line, count(line, &slot), "usize");
                let end = bin(line, "+", var(line, &offset), var(line, &limit));
                let range = Expr {
                    line,
                    kind: ExprKind::Part(
                        source,
                        Box::new(var(line, &offset)),
                        Box::new(end),
                        parent.write,
                    ),
                };
                out.push(Stmt {
                    line,
                    kind: StmtKind::Array(slot, 1, true),
                });
                out.push(Stmt {
                    line,
                    kind: StmtKind::Let(false, offset, None, call),
                });
                out.push(Stmt {
                    line,
                    kind: StmtKind::Let(false, limit.clone(), Some("usize".into()), size),
                });
                let fact = bin(line, "==", len(line, name), var(line, &limit));
                out.push(Stmt {
                    line,
                    kind: StmtKind::Let(false, name.clone(), None, range),
                });
                stmt.kind = StmtKind::Call("#view_fact".into(), vec![var(line, name), fact]);
            }
            _ => {}
        }
        out.push(stmt);
    }
    *body = out;
    Ok(())
}

pub(super) fn calls(items: &mut [Item]) -> Res<()> {
    DECLARED.with_borrow(|known| {
        let mut local = BTreeMap::new();
        for item in &*items {
            if let Item::Fn(f) = item {
                if let Some(found) = origin(f) {
                    local.insert(super::instance::template(&f.name).to_string(), found);
                }
            }
        }
        if known.is_empty() && local.is_empty() {
            return Ok(());
        }
        let all = if local.is_empty() {
            known
        } else {
            for (name, &sig) in known {
                local.entry(name.clone()).or_insert(sig);
            }
            &local
        };
        for item in items {
            if let Item::Fn(f) = item {
                let result = origin(f).map(|p| (f.params[p.index].0.as_str(), p));
                if let Some(body) = &mut f.body {
                    bind(body, all, result, &mut 0)?;
                }
            }
        }
        Ok(())
    })
}

#[cfg(test)]
#[path = "loan_tests.rs"]
mod tests;
