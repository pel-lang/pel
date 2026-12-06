use crate::syntax::{Expr, ExprKind, FnDef, Item, Stmt, StmtKind};
use crate::Res;

#[derive(Clone)]
struct Alias {
    name: String,
    base: String,
    lo: Expr,
    hi: Expr,
}

#[derive(Clone, Default)]
struct Env {
    parts: Vec<Alias>,
    muts: Vec<String>,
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
        ExprKind::Part(x, a, b) => {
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
            let mut all = vec![a.base.clone()];
            names(&a.lo, &mut all);
            names(&a.hi, &mut all);
            all.iter().any(|n| n == x)
        })
    }

    fn bind(&mut self, line: u32, x: &str) -> Res<()> {
        if let Some(a) = self.used(x) {
            return Err(format!("line {line}: {x} is used by the part {}, so the name cannot be given again", a.name));
        }
        self.parts.retain(|a| a.name != x);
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
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Var(_) | ExprKind::Old(_) => e.kind.clone(),
            ExprKind::Len(a) => match &a.kind {
                ExprKind::Var(x) if self.find(x).is_some() => {
                    let p = self.find(x).ok_or("alias")?;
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
            ExprKind::Part(x, a, b) => {
                let (a, b) = (self.expr(a)?, self.expr(b)?);
                match self.find(x) {
                    Some(p) => ExprKind::Part(p.base.clone(), Box::new(plus(line, &p.lo, a)), Box::new(plus(line, &p.lo, b))),
                    None => ExprKind::Part(x.clone(), Box::new(a), Box::new(b)),
                }
            }
            ExprKind::Not(a) => ExprKind::Not(self.boxed(a)?),
            ExprKind::Neg(a) => ExprKind::Neg(self.boxed(a)?),
            ExprKind::Cast(a, t) => ExprKind::Cast(self.boxed(a)?, t.clone()),
            ExprKind::Bin(op, a, b) => ExprKind::Bin(*op, self.boxed(a)?, self.boxed(b)?),
            ExprKind::Call(f, args) => ExprKind::Call(f.clone(), self.args(args)?),
            ExprKind::Make(a, b, args) => ExprKind::Make(a.clone(), b.clone(), self.list(args)?),
            ExprKind::If(a, b, c) => ExprKind::If(self.boxed(a)?, self.boxed(b)?, self.boxed(c)?),
            ExprKind::Match(a, arms) => {
                let arms: Res<Vec<_>> = arms.iter().map(|(p, e)| Ok((p.clone(), self.expr(e)?))).collect();
                ExprKind::Match(self.boxed(a)?, arms?)
            }
            ExprKind::Quant(all, v, a, b, c) => {
                if let Some(p) = self.used(v).or(self.find(v)) {
                    return Err(format!("line {line}: {v} is used by the part {}, so it cannot name a bound variable", p.name));
                }
                ExprKind::Quant(*all, v.clone(), self.boxed(a)?, self.boxed(b)?, self.boxed(c)?)
            }
        };
        Ok(Expr { line, kind })
    }

    fn args(&self, args: &[Expr]) -> Res<Vec<Expr>> {
        args.iter()
            .map(|a| match &a.kind {
                ExprKind::Var(x) if self.find(x).is_some() => {
                    let p = self.find(x).ok_or("alias")?;
                    Ok(Expr { line: a.line, kind: ExprKind::Part(p.base.clone(), Box::new(p.lo.clone()), Box::new(p.hi.clone())) })
                }
                _ => self.expr(a),
            })
            .collect()
    }

    fn block(&self, body: &[Stmt]) -> Res<Vec<Stmt>> {
        let mut env = self.clone();
        let mut out = vec![];
        for s in body {
            let line = s.line;
            let kind = match &s.kind {
                StmtKind::Let(mutable, x, ty, e) => {
                    if let ExprKind::Part(from, lo, hi) = &e.kind {
                        if *mutable || ty.is_some() {
                            return Err(format!("line {line}: a named part is written let {x} = &{from}[a..b]; without mut and without a type"));
                        }
                        let (lo, hi) = (env.expr(lo)?, env.expr(hi)?);
                        let mut seen = vec![];
                        names(&lo, &mut seen);
                        names(&hi, &mut seen);
                        if let Some(m) = seen.iter().find(|n| env.muts.contains(n)) {
                            return Err(format!(
                                "line {line}: the bounds of the part {x} use {m}, which can change\n  hint: copy {m} into a let without mut, and use that name"
                            ));
                        }
                        let (base, lo, hi, top) = match env.find(from) {
                            Some(p) => (p.base.clone(), plus(line, &p.lo, lo), plus(line, &p.lo, hi), p.hi.clone()),
                            None => {
                                let whole = Expr { line, kind: ExprKind::Var(from.clone()) };
                                (from.clone(), lo, hi, Expr { line, kind: ExprKind::Len(Box::new(whole)) })
                            }
                        };
                        env.bind(line, x)?;
                        let fits = bin(line, "&&", bin(line, "<=", lo.clone(), hi.clone()), bin(line, "<=", hi.clone(), top));
                        out.push(Stmt { line, kind: StmtKind::Assert(fits) });
                        env.parts.push(Alias { name: x.clone(), base, lo, hi });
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
                    if env.find(x).is_some() {
                        return Err(format!("line {line}: the part {x} cannot be assigned"));
                    }
                    StmtKind::Assign(x.clone(), env.expr(e)?)
                }
                StmtKind::Store(x, i, e) => {
                    let (i, e) = (env.expr(i)?, env.expr(e)?);
                    match env.find(x) {
                        Some(p) => StmtKind::Store(p.base.clone(), plus(line, &p.lo, i), e),
                        None => StmtKind::Store(x.clone(), i, e),
                    }
                }
                StmtKind::If(c, a, b) => StmtKind::If(env.expr(c)?, env.block(a)?, env.block(b)?),
                StmtKind::While(c, invs, m, b) => StmtKind::While(env.expr(c)?, env.list(invs)?, env.expr(m)?, env.block(b)?),
                StmtKind::Match(e, arms) => {
                    let arms: Res<Vec<_>> = arms.iter().map(|(p, b)| Ok((p.clone(), env.block(b)?))).collect();
                    StmtKind::Match(env.expr(e)?, arms?)
                }
                StmtKind::Return(e) => StmtKind::Return(env.expr(e)?),
                StmtKind::Assert(e) => StmtKind::Assert(env.expr(e)?),
                StmtKind::Call(f, args) => StmtKind::Call(f.clone(), env.args(args)?),
                StmtKind::ReturnUnit => StmtKind::ReturnUnit,
                StmtKind::Break => StmtKind::Break,
            };
            out.push(Stmt { line, kind });
        }
        Ok(out)
    }
}

fn has_part(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Let(_, _, _, e) => matches!(e.kind, ExprKind::Part(..)),
        StmtKind::If(_, a, b) => has_part(a) || has_part(b),
        StmtKind::While(_, _, _, b) => has_part(b),
        StmtKind::Match(_, arms) => arms.iter().any(|(_, b)| has_part(b)),
        _ => false,
    })
}

pub fn lower(items: Vec<Item>) -> Res<Vec<Item>> {
    items
        .into_iter()
        .map(|item| match item {
            Item::Fn(f) if f.body.as_deref().is_some_and(has_part) => {
                let body = Env::default().block(f.body.as_deref().unwrap_or(&[]))?;
                Ok(Item::Fn(FnDef { body: Some(body), ..f }))
            }
            other => Ok(other),
        })
        .collect()
}
