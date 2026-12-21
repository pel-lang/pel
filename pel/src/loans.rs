use super::*;
use crate::liveness::Live;

type Conditions = Vec<(Expr, Check)>;

pub(super) fn stable(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(x) => matches!(x.kind, ExprKind::Var(_)),
        ExprKind::Cast(x, _) => stable(x),
        ExprKind::Bin(_, a, b) => stable(a) && stable(b),
        _ => false,
    }
}

fn len(line: u32, x: &str) -> Expr {
    let v = Expr { line, kind: ExprKind::Var(x.into()) };
    Expr { line, kind: ExprKind::Len(Box::new(v)) }
}

struct Access<'a> {
    line: u32,
    live: &'a Live,
    out: &'a mut Conditions,
}

impl Access<'_> {
    fn separate(&mut self, env: &Env, source: &str, write: bool, lo: &Expr, hi: &Expr) {
        let at = self.line;
        for p in &env.parts {
            if !self.live.contains(&p.name) {
                continue;
            }
            let Some(index) = p.parents.iter().position(|n| n == source) else {
                continue;
            };
            let protected = p.parents[index + 1..].iter()
                .filter_map(|name| env.find(name))
                .find(|a| a.reserved.is_some())
                .unwrap_or(p);
            if !write && !protected.write {
                continue;
            }
            let begin = &protected.lo;
            let end = protected.reserved.as_ref().unwrap_or(&protected.hi);
            let left = bin(at, "<=", hi.clone(), begin.clone());
            let right = bin(at, "<=", end.clone(), lo.clone());
            let empty = bin(at, "==", lo.clone(), hi.clone());
            let other_empty = bin(at, "==", begin.clone(), end.clone());
            let apart = bin(at, "||", bin(at, "||", left, right), bin(at, "||", empty, other_empty));
            let label = if p.name.starts_with("pel__origin_") {
                let borrower = env.parts.iter().rev().find(|a| {
                    self.live.contains(&a.name) && a.lenders.contains(&p.name) && !a.name.starts_with("pel__origin_")
                });
                match borrower {
                    Some(active) => format!("{} holding {}", active.name, p.base),
                    None if p.name.starts_with("pel__origin_range_") => format!("of {} during iteration", p.parents.last().unwrap_or(&p.base)),
                    None => format!("of {}", p.base),
                }
            } else {
                p.name.clone()
            };
            self.out.push((apart, Check::Separate(source.into(), label)));
        }
    }

    fn index(&mut self, env: &Env, name: &str, i: &Expr, write: bool) -> Res<()> {
        let line = self.line;
        let i = env.expr(i)?;
        let pos = if let Some(p) = env.find(name) {
            if write && !p.write {
                return Err(format!("line {line}: cannot write through the read-only borrow {name}"));
            }
            let pos = plus(line, &p.lo, i);
            self.out.push((bin(line, "<", pos.clone(), p.hi.clone()), Check::Bounds(name.into())));
            pos
        } else {
            i
        };
        let end = bin(line, "+", pos.clone(), Expr { line, kind: ExprKind::Num(1) });
        self.separate(env, name, write, &pos, &end);
        Ok(())
    }

    fn part(&mut self, env: &Env, name: &str, lo: &Expr, hi: &Expr, write: bool) -> Res<()> {
        let line = self.line;
        let (lo, hi) = (env.expr(lo)?, env.expr(hi)?);
        let parent = env.find(name);
        if write && (env.shared.contains(name) || parent.is_some_and(|p| !p.write)) {
            return Err(format!("line {line}: cannot borrow a writable part of read-only {name}"));
        }
        let (lo, hi, top) = match parent {
            Some(p) => (plus(line, &p.lo, lo), plus(line, &p.lo, hi), p.hi.clone()),
            None => (lo, hi, len(line, name)),
        };
        let fits = bin(line, "&&", bin(line, "<=", lo.clone(), hi.clone()), bin(line, "<=", hi.clone(), top));
        self.out.push((fits, Check::Bounds(name.into())));
        self.separate(env, name, write, &lo, &hi);
        Ok(())
    }

    fn args(&mut self, env: &Env, f: &str, args: &[Expr]) -> Res<()> {
        for (i, arg) in args.iter().enumerate() {
            if let ExprKind::Var(x) = &arg.kind {
                let p = env.find(x);
                let write = crate::syntax::written_ref(&env.refs, f, i, arg.line, x).unwrap_or_else(|| {
                    p.map_or_else(|| !env.shared.contains(x), |a| a.write)
                });
                if write && p.is_some_and(|a| !a.write) {
                    return Err(format!("line {}: cannot pass read-only {x} as mutable", arg.line));
                }
                let (lo, hi) = match p {
                    Some(p) => (p.lo.clone(), p.hi.clone()),
                    None => (Expr { line: arg.line, kind: ExprKind::Num(0) }, len(arg.line, x)),
                };
                self.separate(env, x, write, &lo, &hi);
            } else {
                self.expr(env, arg)?;
            }
        }
        Ok(())
    }

    fn expr(&mut self, env: &Env, e: &Expr) -> Res<()> {
        match &e.kind {
            ExprKind::Index(a, i) => {
                self.expr(env, i)?;
                if let ExprKind::Var(x) = &a.kind {
                    self.index(env, x, i, false)?;
                } else {
                    self.expr(env, a)?;
                }
            }
            ExprKind::Part(x, lo, hi, write) => {
                self.expr(env, lo)?;
                self.expr(env, hi)?;
                self.part(env, x, lo, hi, *write)?;
            }
            ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => self.expr(env, a)?,
            ExprKind::Bin(_, a, b) => {
                self.expr(env, a)?;
                self.expr(env, b)?;
            }
            ExprKind::Call(f, _) if f == "#capacity" => {}
            ExprKind::Call(f, args) if f == "#store" => {
                if let [Expr { kind: ExprKind::Var(x), .. }, ..] = args.as_slice() {
                    if let Some(p) = env.find(x) {
                        let end = p.reserved.clone().unwrap_or_else(|| p.hi.clone());
                        self.separate(env, x, true, &p.lo.clone(), &end);
                    }
                }
            }
            ExprKind::Call(f, args) => self.args(env, f, args)?,
            ExprKind::Make(_, _, args) => self.args(env, "", args)?,
            ExprKind::If(c, a, b) => {
                self.expr(env, c)?;
                self.expr(env, a)?;
                self.expr(env, b)?;
            }
            ExprKind::Match(x, arms) => {
                self.expr(env, x)?;
                for (_, a) in arms {
                    self.expr(env, a)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

impl Env {
    pub(super) fn reservation(&self, line: u32, live: &Live, owner: &str, from: &str, lo: &Expr, hi: &Expr) -> Res<Conditions> {
        let mut other = live.clone();
        other.remove(owner);
        let mut out = vec![];
        Access { line, live: &other, out: &mut out }.part(self, from, lo, hi, true)?;
        Ok(out)
    }

    pub(super) fn obligations(&self, stmt: &Stmt, live: &Live, after: &Live) -> Res<Conditions> {
        let mut out = vec![];
        let mut a = Access { line: stmt.line, live, out: &mut out };
        match &stmt.kind {
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e)
            | StmtKind::If(e, ..) | StmtKind::While(e, ..) | StmtKind::Match(e, ..) => a.expr(self, e)?,
            StmtKind::Store(x, i, e) => {
                a.expr(self, i)?;
                a.expr(self, e)?;
                a.live = after;
                a.index(self, x, i, true)?;
            }
            StmtKind::Call(f, args) => a.args(self, f, args)?,
            _ => {}
        }
        Ok(out)
    }
}
