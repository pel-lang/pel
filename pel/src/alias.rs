use crate::syntax::{Check, Expr, ExprKind, Item, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::BTreeSet;

#[path = "loans.rs"]
mod loans;

#[derive(Clone)]
struct Alias {
    name: String,
    base: String,
    parents: Vec<String>,
    write: bool,
    lo: Expr,
    hi: Expr,
    reserved: Option<Expr>,
    extent: Option<Expr>,
    lenders: BTreeSet<String>,
}

#[derive(Clone, Default)]
struct Env {
    refs: std::rc::Rc<[crate::syntax::CallRef]>,
    parts: Vec<Alias>,
    muts: Vec<String>,
    shared: BTreeSet<String>,
    inactive: BTreeSet<String>,
    has_lenders: bool,
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr { line, kind: ExprKind::Bin(op, Box::new(a), Box::new(b)) }
}

fn plus(line: u32, a: &Expr, b: Expr) -> Expr {
    match (&a.kind, &b.kind) {
        (ExprKind::Num(0), _) => b,
        (_, ExprKind::Num(0)) => a.clone(),
        _ => bin(line, "+", a.clone(), b),
    }
}

pub fn names(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Var(x) | ExprKind::Old(x) => out.push(x.clone()),
        ExprKind::Part(x, a, b, _) => {
            out.push(x.clone());
            names(a, out);
            names(b, out);
        }
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => names(a, out),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => {
            names(a, out);
            names(b, out);
        }
        ExprKind::Call(_, args) | ExprKind::Make(_, _, args) => args.iter().for_each(|a| names(a, out)),
        ExprKind::If(a, b, c) => {
            names(a, out);
            names(b, out);
            names(c, out);
        }
        ExprKind::Match(a, arms) => {
            names(a, out);
            arms.iter().for_each(|(_, e)| names(e, out));
        }
        ExprKind::Quant(_, _, a, b, c) => {
            names(a, out);
            names(b, out);
            names(c, out);
        }
        ExprKind::Num(_) | ExprKind::Bool(_) => {}
    }
}

impl Env {
    fn find(&self, x: &str) -> Option<&Alias> {
        self.parts.iter().rev().find(|a| a.name == x)
    }

    fn used(&self, x: &str) -> Option<&Alias> {
        self.parts.iter().find(|a| {
            let mut all = a.parents.clone();
            names(&a.lo, &mut all);
            names(&a.hi, &mut all);
            all.iter().any(|n| n == x)
        })
    }

    fn visible(&self, line: u32, x: &str) -> Res<()> {
        if self.inactive.contains(x) {
            return Err(format!("line {line}: borrowed part {x} is out of scope"));
        }
        Ok(())
    }

    fn bind(&mut self, line: u32, x: &str) -> Res<()> {
        if let Some(a) = self.used(x) {
            return Err(format!("line {line}: {x} is used by the part {}, so the name cannot be given again", a.name));
        }
        self.parts.retain(|a| a.name != x);
        self.inactive.remove(x);
        Ok(())
    }

    fn list(&self, es: &[Expr]) -> Res<Vec<Expr>> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    fn boxed(&self, e: &Expr) -> Res<Box<Expr>> {
        Ok(Box::new(self.expr(e)?))
    }

    fn expr(&self, e: &Expr) -> Res<Expr> {
        let line = e.line;
        let kind = match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) => e.kind.clone(),
            ExprKind::Var(x) | ExprKind::Old(x) => {
                self.visible(line, x)?;
                e.kind.clone()
            }
            ExprKind::Call(f, args) if f == "#capacity" => {
                let [Expr { kind: ExprKind::Var(x), .. }] = args.as_slice() else {
                    return Err(format!("line {line}: capacity needs a buffer name"));
                };
                self.visible(line, x)?;
                let p = self.find(x).ok_or_else(|| format!("line {line}: unknown buffer {x}"))?;
                let end = p.reserved.as_ref().ok_or_else(|| format!("line {line}: {x} is not a buffer"))?;
                return Ok(match &p.lo.kind {
                    ExprKind::Num(0) => end.clone(),
                    _ => bin(line, "-", end.clone(), p.lo.clone()),
                });
            }
            ExprKind::Call(f, args) if f == "#store" => {
                let [Expr { kind: ExprKind::Var(x), .. }, direct @ ..] = args.as_slice() else {
                    return Err(format!("line {line}: a loan needs an owner name"));
                };
                self.visible(line, x)?;
                let p = self.find(x).filter(|p| p.write).ok_or_else(|| format!("line {line}: missing storage for {x}"))?;
                let end = p.reserved.as_ref().ok_or_else(|| format!("line {line}: {x} is not a buffer"))?;
                match direct {
                    [] => ExprKind::Part(p.base.clone(), Box::new(p.lo.clone()), Box::new(end.clone()), true),
                    [Expr { kind: ExprKind::Var(base), .. }] if *base == p.base && matches!(p.lo.kind, ExprKind::Num(0)) && self.find(base).is_none() => ExprKind::Var(base.clone()),
                    _ => return Err(format!("line {line}: {x} does not cover its storage")),
                }
            }
            ExprKind::Len(a) => match &a.kind {
                ExprKind::Var(x) if self.find(x).is_some() => {
                    let p = self.find(x).ok_or("alias")?;
                    if let Some(e) = &p.extent {
                        return Ok(e.clone());
                    }
                    return Ok(match &p.lo.kind {
                        ExprKind::Num(0) => p.hi.clone(),
                        _ => bin(line, "-", p.hi.clone(), p.lo.clone()),
                    });
                }
                _ => ExprKind::Len(self.boxed(a)?),
            },
            ExprKind::Index(a, i) => {
                let i = self.expr(i)?;
                match &a.kind {
                    ExprKind::Var(x) if self.find(x).is_some() => {
                        let p = self.find(x).ok_or("alias")?;
                        let base = Expr { line, kind: ExprKind::Var(p.base.clone()) };
                        ExprKind::Index(Box::new(base), Box::new(plus(line, &p.lo, i)))
                    }
                    ExprKind::Old(x) if self.find(x).is_some() => {
                        let p = self.find(x).ok_or("alias")?;
                        let base = Expr { line, kind: ExprKind::Old(p.base.clone()) };
                        ExprKind::Index(Box::new(base), Box::new(plus(line, &p.lo, i)))
                    }
                    _ => ExprKind::Index(self.boxed(a)?, Box::new(i)),
                }
            }
            ExprKind::Part(x, a, b, write) => {
                self.visible(line, x)?;
                let (a, b) = (self.expr(a)?, self.expr(b)?);
                match self.find(x) {
                    Some(p) => ExprKind::Part(p.base.clone(), Box::new(plus(line, &p.lo, a)), Box::new(plus(line, &p.lo, b)), *write),
                    None => ExprKind::Part(x.clone(), Box::new(a), Box::new(b), *write),
                }
            }
            ExprKind::Not(a) => ExprKind::Not(self.boxed(a)?),
            ExprKind::Neg(a) => ExprKind::Neg(self.boxed(a)?),
            ExprKind::Cast(a, t) => ExprKind::Cast(self.boxed(a)?, t.clone()),
            ExprKind::Bin(op, a, b) => ExprKind::Bin(*op, self.boxed(a)?, self.boxed(b)?),
            ExprKind::Call(f, args) => ExprKind::Call(f.clone(), self.args(f, args)?),
            ExprKind::Make(a, b, args) => ExprKind::Make(a.clone(), b.clone(), self.list(args)?),
            ExprKind::If(a, b, c) => ExprKind::If(self.boxed(a)?, self.boxed(b)?, self.boxed(c)?),
            ExprKind::Match(a, arms) => {
                let arms: Res<Vec<_>> = arms.iter().map(|(p, e)| {
                    let mut inner = self.clone();
                    for x in &p.binds {
                        inner.bind(line, x)?;
                    }
                    Ok((p.clone(), inner.expr(e)?))
                }).collect();
                ExprKind::Match(self.boxed(a)?, arms?)
            }
            ExprKind::Quant(all, v, a, b, c) => {
                if let Some(p) = self.used(v).or(self.find(v)) {
                    return Err(format!("line {line}: {v} is used by the part {}, so it cannot name a bound variable", p.name));
                }
                let mut inner = self.clone();
                inner.inactive.remove(v);
                ExprKind::Quant(*all, v.clone(), self.boxed(a)?, self.boxed(b)?, inner.boxed(c)?)
            }
        };
        Ok(Expr { line, kind })
    }

    fn args(&self, f: &str, args: &[Expr]) -> Res<Vec<Expr>> {
        args.iter().enumerate()
            .map(|(i, a)| match &a.kind {
                ExprKind::Var(x) if self.find(x).is_some() => {
                    let p = self.find(x).ok_or("alias")?;
                    let write = p.write && crate::syntax::written_ref(&self.refs, f, i, a.line, x) != Some(false);
                    Ok(Expr { line: a.line, kind: ExprKind::Part(p.base.clone(), Box::new(p.lo.clone()), Box::new(p.hi.clone()), write) })
                }
                _ => self.expr(a),
            })
            .collect()
    }

    fn remember_length(&mut self, name: &str, fact: &Expr) -> Res<()> {
        let ExprKind::Bin("==", x, y) = &fact.kind else { return Ok(()) };
        let refers = |term: &Expr| matches!(&term.kind, ExprKind::Len(a) if matches!(&a.kind, ExprKind::Var(n) if n == name));
        let value = match (refers(x), refers(y)) {
            (true, false) => self.expr(y)?,
            (false, true) => self.expr(x)?,
            _ => return Ok(()),
        };
        if !matches!(value.kind, ExprKind::Var(_) | ExprKind::Len(_) | ExprKind::Num(_)) || !loans::stable(&value) {
            return Ok(());
        }
        let Some(part) = self.parts.last_mut().filter(|p| p.name == name && p.reserved.is_none() && p.extent.is_none()) else {
            return Ok(());
        };
        let mut dependencies = part.parents.clone();
        names(&part.lo, &mut dependencies);
        names(&part.hi, &mut dependencies);
        let mut seen = vec![];
        names(&value, &mut seen);
        if seen.iter().all(|v| dependencies.contains(v) && !self.muts.contains(v)) {
            part.extent = Some(value);
        }
        Ok(())
    }

    fn extend_live<'a>(&self, live: &'a crate::liveness::Live) -> std::borrow::Cow<'a, crate::liveness::Live> {
        let mut set = std::borrow::Cow::Borrowed(live);
        if self.has_lenders {
            for part in &self.parts {
                if !part.lenders.is_empty() && live.contains(&part.name) {
                    set.to_mut().extend(part.lenders.iter().cloned());
                }
            }
        }
        set
    }

    fn keep(&mut self, line: u32, args: &[Expr]) -> Res<()> {
        let invalid = || format!("line {line}: invalid view lifetime");
        let [result, rest @ ..] = args else { return Err(invalid()) };
        let mut seen = BTreeSet::new();
        for arg in rest {
            let ExprKind::Var(name) = &arg.kind else { return Err(invalid()) };
            let loan = self.find(name).filter(|p| !p.write).ok_or_else(invalid)?;
            seen.extend(loan.lenders.iter().cloned());
            seen.insert(name.clone());
        }
        let ExprKind::Var(name) = &result.kind else { return Err(invalid()) };
        let result = self.parts.last_mut().filter(|p| p.name == *name).ok_or_else(invalid)?;
        result.lenders.extend(seen);
        self.has_lenders = true;
        Ok(())
    }

    fn block(&self, body: &[Stmt], after: &crate::liveness::Live, checks: &mut Vec<(u32, Check)>) -> Res<Vec<Stmt>> {
        let mut env = self.clone();
        let mut out = vec![];
        let live = crate::liveness::loans(body, after);
        for (pos, s) in body.iter().enumerate() {
            let line = s.line;
            let entered = env.extend_live(&live[pos]);
            let leaving = env.extend_live(&live[pos + 1]);
            let next = leaving.as_ref();
            if let StmtKind::Call(op, args) = &s.kind {
                if op == "#view_lenders" {
                    env.keep(line, args)?;
                    continue;
                }
                if op == "#view_fact" {
                    let [Expr { kind: ExprKind::Var(name), .. }, fact] = args.as_slice() else {
                        return Err(format!("line {line}: invalid view guarantee"));
                    };
                    let asserted = env.expr(fact)?;
                    checks.push((line, Check::Bounds(name.clone())));
                    out.push(Stmt { line, kind: StmtKind::Assert(asserted) });
                    if crate::opt::facts::Facts::read()? == crate::opt::facts::Facts::Auto {
                        env.remember_length(name, fact)?;
                    }
                    continue;
                }
                if op == "#take_field" {
                    let [Expr { kind: ExprKind::Var(storage), .. }] = args.as_slice() else {
                        return Err(format!("line {line}: invalid field transfer"));
                    };
                    if let Some(p) = env.parts.iter().find(|p| p.parents.contains(storage) && next.contains(&p.name)) {
                        return Err(format!("line {line}: cannot move an owner field while part {} is live", p.name));
                    }
                    continue;
                }
                if op == "#retire" {
                    continue;
                }
                if op == "#update" {
                    let [Expr { kind: ExprKind::Var(owner), .. }] = args.as_slice() else {
                        return Err(format!("line {line}: invalid buffer update"));
                    };
                    let buffer = env.find(owner).filter(|p| p.write && p.reserved.is_some());
                    if buffer.is_none() {
                        return Err(format!("line {line}: missing storage for {owner}"));
                    }
                    if let Some(loan) = env.parts.iter().find(|p| p.parents.contains(owner) && next.contains(&p.name)) {
                        return Err(format!("line {line}: cannot update {owner} while part {} is live", loan.name));
                    }
                    continue;
                }
                if op == "#reserve" {
                    let [Expr { kind: ExprKind::Var(name), .. }, Expr { kind: ExprKind::Var(from), .. }, lo, hi] = args.as_slice() else {
                        return Err(format!("line {line}: invalid reservation"));
                    };
                    let owner = env.find(name).filter(|p| p.write && p.reserved.is_some() && p.parents.last() == Some(from));
                    if owner.is_none() {
                        return Err(format!("line {line}: invalid buffer storage for {name}"));
                    }
                    for (fact, reason) in env.reservation(line, &entered, name, from, lo, hi)? {
                        checks.push((line, reason));
                        out.push(Stmt { line, kind: StmtKind::Assert(fact) });
                    }
                    continue;
                }
                if op == "#prefix" {
                    let [Expr { kind: ExprKind::Var(name), .. }, length, location @ ..] = args.as_slice() else {
                        return Err(format!("line {line}: invalid buffer length"));
                    };
                    let offset = env.parts.last().and_then(|p| p.parents.last()).and_then(|parent| env.find(parent)).map(|p| p.lo.clone());
                    let p = env.parts.last_mut().filter(|p| &p.name == name && p.write && p.reserved.is_none())
                        .ok_or_else(|| format!("line {line}: missing storage for {name}"))?;
                    if !location.is_empty() {
                        let [start, end] = location else {
                            return Err(format!("line {line}: invalid storage coordinates"));
                        };
                        let rebase = |e: &Expr| match &offset {
                            Some(base) => plus(line, base, e.clone()),
                            None => e.clone(),
                        };
                        for (slot, expr) in [(&mut p.lo, start), (&mut p.hi, end)] {
                            let next = rebase(expr);
                            if slot.kind == next.kind {
                                continue;
                            }
                            let same = bin(line, "==", slot.clone(), next.clone());
                            checks.push((line, Check::Bounds(name.clone())));
                            out.push(Stmt { line, kind: StmtKind::Assert(same) });
                            *slot = next;
                        }
                    }
                    let bound = plus(line, &p.lo, length.clone());
                    let fits = bin(line, "<=", bound.clone(), p.hi.clone());
                    checks.push((line, Check::Bounds(name.clone())));
                    out.push(Stmt { line, kind: StmtKind::Assert(fits) });
                    p.extent = None;
                    p.reserved = Some(std::mem::replace(&mut p.hi, bound));
                    continue;
                }
            }
            let required = env.obligations(s, &entered, next)?;
            let mut loop_checks = vec![];
            for (fact, reason) in required {
                checks.push((fact.line, reason));
                if matches!(s.kind, StmtKind::While(..)) {
                    loop_checks.push(fact);
                } else {
                    out.push(Stmt { line: fact.line, kind: StmtKind::Assert(fact) });
                }
            }
            let kind = match &s.kind {
                StmtKind::Let(mutable, x, ty, e) => {
                    if let ExprKind::Part(from, lo, hi, write) = &e.kind {
                        if *mutable || ty.is_some() {
                            return Err(format!("line {line}: declare a named part without a type or mut on the binding"));
                        }
                        env.visible(line, from)?;
                        let (lo, hi) = (env.expr(lo)?, env.expr(hi)?);
                        let mut seen = vec![];
                        names(&lo, &mut seen);
                        names(&hi, &mut seen);
                        if seen.contains(x) || from == x {
                            return Err(format!("line {line}: the name {x} would hide the source or a bound of the new borrow"));
                        }
                        if let Some(m) = seen.iter().find(|n| env.muts.contains(n)) {
                            return Err(format!("line {line}: the bounds of the part {x} use {m}, which can change\n  hint: copy {m} into a let without mut, and use that name"));
                        }
                        if !loans::stable(&lo) || !loans::stable(&hi) {
                            return Err(format!("line {line}: bind the bounds of {x} to immutable scalars before borrowing"));
                        }
                        let (base, lo, hi, mut parents) = match env.find(from) {
                            Some(p) => (p.base.clone(), plus(line, &p.lo, lo), plus(line, &p.lo, hi), p.parents.clone()),
                            None => (from.clone(), lo, hi, Vec::new()),
                        };
                        parents.push(from.clone());
                        env.bind(line, x)?;
                        let lenders = env.find(from).map(|p| p.lenders.clone()).unwrap_or_default();
                        env.parts.push(Alias { name: x.clone(), base, parents, write: *write, lo, hi, reserved: None, extent: None, lenders });
                        continue;
                    }
                    let e = env.expr(e)?;
                    env.bind(line, x)?;
                    if *mutable {
                        env.muts.push(x.clone());
                    } else {
                        env.muts.retain(|m| m != x);
                    }
                    StmtKind::Let(*mutable, x.clone(), ty.clone(), e)
                }
                StmtKind::Array(x, n, wide) => {
                    env.bind(line, x)?;
                    StmtKind::Array(x.clone(), *n, *wide)
                }
                StmtKind::Assign(x, e) => {
                    env.visible(line, x)?;
                    if env.find(x).is_some() {
                        return Err(format!("line {line}: the part {x} cannot be assigned"));
                    }
                    StmtKind::Assign(x.clone(), env.expr(e)?)
                }
                StmtKind::Store(x, i, e) => {
                    env.visible(line, x)?;
                    let (i, e) = (env.expr(i)?, env.expr(e)?);
                    match env.find(x) {
                        Some(p) => StmtKind::Store(p.base.clone(), plus(line, &p.lo, i), e),
                        None => StmtKind::Store(x.clone(), i, e),
                    }
                }
                StmtKind::If(c, a, b) => StmtKind::If(env.expr(c)?, env.block(a, next, checks)?, env.block(b, next, checks)?),
                StmtKind::While(c, invs, m, b) => {
                    let mut invs = env.list(invs)?;
                    invs.extend(loop_checks);
                    StmtKind::While(env.expr(c)?, invs, env.expr(m)?, env.block(b, &entered, checks)?)
                }
                StmtKind::Match(e, arms) => {
                    let arms: Res<Vec<_>> = arms.iter().map(|(p, b)| {
                        let mut inner = env.clone();
                        for x in &p.binds {
                            inner.bind(line, x)?;
                        }
                        Ok((p.clone(), inner.block(b, next, checks)?))
                    }).collect();
                    StmtKind::Match(env.expr(e)?, arms?)
                }
                StmtKind::Return(e) => StmtKind::Return(env.expr(e)?),
                StmtKind::Assert(e) => StmtKind::Assert(env.expr(e)?),
                StmtKind::Call(f, args) => StmtKind::Call(f.clone(), env.args(f, args)?),
                StmtKind::ReturnUnit => StmtKind::ReturnUnit,
                StmtKind::Break => StmtKind::Break,
            };
            out.push(Stmt { line, kind });
        }
        Ok(out)
    }
}

fn declarations(body: &[Stmt], parts: &mut BTreeSet<String>) {
    for s in body {
        match &s.kind {
            StmtKind::Let(_, x, _, e) if matches!(e.kind, ExprKind::Part(..)) => {
                parts.insert(x.clone());
            }
            StmtKind::If(_, a, b) => {
                declarations(a, parts);
                declarations(b, parts);
            }
            StmtKind::Match(_, arms) => arms.iter().for_each(|(_, b)| declarations(b, parts)),
            StmtKind::While(_, _, _, b) => declarations(b, parts),
            _ => {}
        }
    }
}

pub fn lower(items: Vec<Item>) -> Res<Vec<Item>> {
    items
        .into_iter()
        .map(|item| match item {
            Item::Fn(mut f) => {
                let mut env = Env::default();
                let body = f.body.as_deref().unwrap_or_default();
                declarations(body, &mut env.inactive);
                if env.inactive.is_empty() {
                    return Ok(Item::Fn(f));
                }
                env.refs = f.call_refs.as_slice().into();
                for (name, ty) in &f.params {
                    env.inactive.remove(name);
                    if matches!(ty, Type::Slice(false, _, _)) {
                        env.shared.insert(name.clone());
                    }
                }
                f.body = Some(env.block(body, &crate::liveness::Live::new(), &mut f.checks)?);
                Ok(Item::Fn(f))
            }
            other => Ok(other),
        })
        .collect()
}
