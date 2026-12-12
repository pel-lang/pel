use super::*;

pub(super) type Live = BTreeSet<String>;
type Conditions = Vec<(Expr, Check)>;

fn reads(e: &Expr, set: &mut Live) {
    let mut seen = vec![];
    names(e, &mut seen);
    set.extend(seen);
}

fn before(body: &[Stmt], after: &Live) -> Live {
    body.iter().rev().fold(after.clone(), |mut live, s| {
        transfer(s, &mut live);
        live
    })
}

fn transfer(s: &Stmt, live: &mut Live) {
    match &s.kind {
        StmtKind::Let(_, x, _, v) | StmtKind::Assign(x, v) => {
            live.remove(x);
            reads(v, live);
        }
        StmtKind::Array(x, ..) => {
            live.remove(x);
        }
        StmtKind::Store(x, i, v) => {
            live.insert(x.clone());
            reads(i, live);
            reads(v, live);
        }
        StmtKind::If(e, a, b) => {
            let mut both = before(a, live);
            both.extend(before(b, live));
            *live = both;
            reads(e, live);
        }
        StmtKind::While(e, _, _, b) => {
            live.extend(before(b, &Live::new()));
            reads(e, live);
        }
        StmtKind::Match(e, arms) => {
            let mut all = Live::new();
            for (_, b) in arms {
                all.extend(before(b, live));
            }
            *live = all;
            reads(e, live);
        }
        StmtKind::Return(e) => {
            live.clear();
            reads(e, live);
        }
        StmtKind::ReturnUnit => live.clear(),
        StmtKind::Call(_, args) => {
            for e in args {
                reads(e, live);
            }
        }
        StmtKind::Break | StmtKind::Assert(_) => {}
    }
}

pub(super) fn liveness(body: &[Stmt], after: &Live) -> Vec<Live> {
    let mut live = after.clone();
    let mut result = vec![live.clone()];
    for s in body.iter().rev() {
        transfer(s, &mut live);
        result.push(live.clone());
    }
    result.reverse();
    result
}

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
            if !(write || p.write) || !self.live.contains(&p.name) || !p.parents.iter().any(|n| n == source) {
                continue;
            }
            let left = bin(at, "<=", hi.clone(), p.lo.clone());
            let right = bin(at, "<=", p.hi.clone(), lo.clone());
            let empty = bin(at, "==", lo.clone(), hi.clone());
            let other_empty = bin(at, "==", p.lo.clone(), p.hi.clone());
            let apart = bin(at, "||", bin(at, "||", left, right), bin(at, "||", empty, other_empty));
            self.out.push((apart, Check::Separate(source.into(), p.name.clone())));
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

    fn args(&mut self, env: &Env, args: &[Expr]) -> Res<()> {
        for arg in args {
            if let ExprKind::Var(x) = &arg.kind {
                let p = env.find(x);
                let write = crate::syntax::written_ref(arg.line, x).unwrap_or_else(|| {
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
            ExprKind::Call(_, args) | ExprKind::Make(_, _, args) => self.args(env, args)?,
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
            StmtKind::Call(_, args) => a.args(self, args)?,
            _ => {}
        }
        Ok(out)
    }
}
