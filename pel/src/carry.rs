use crate::alias::names;
use crate::syntax::{changed, Expr, ExprKind, Stmt, StmtKind};

fn pure(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(a) => matches!(a.kind, ExprKind::Var(_)),
        ExprKind::Not(a) => pure(a),
        ExprKind::Bin(_, a, b) => pure(a) && pure(b),
        _ => false,
    }
}

fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Num(x), ExprKind::Num(y)) => x == y,
        (ExprKind::Var(x), ExprKind::Var(y)) => x == y,
        (ExprKind::Len(x), ExprKind::Len(y)) | (ExprKind::Not(x), ExprKind::Not(y)) => same(x, y),
        (ExprKind::Bin(o, x, y), ExprKind::Bin(p, z, w)) => o == p && same(x, z) && same(y, w),
        _ => false,
    }
}

fn simple(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(a) => matches!(a.kind, ExprKind::Var(_)),
        _ => false,
    }
}

fn of(e: &Expr) -> Vec<String> {
    let mut out = vec![];
    names(e, &mut out);
    out
}

fn breaks(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::If(_, a, b) => breaks(a) || breaks(b),
        StmtKind::Match(_, arms) => arms.iter().any(|(_, b)| breaks(b)),
        _ => false,
    })
}

fn kept(e: &Expr, rest: &[Stmt]) -> bool {
    let mut moved = vec![];
    changed(rest, false, &mut moved);
    pure(e) && of(e).iter().all(|n| moved.iter().all(|m| &m.0 != n))
}

pub fn standing(body: &mut [Stmt], known: &[Expr]) {
    let mut facts = known.to_vec();
    for k in 0..body.len() {
        let (head, rest) = body.split_at_mut(k + 1);
        let s = &mut head[k];
        let line = s.line;
        match &mut s.kind {
            StmtKind::While(c, invs, _, inner) => {
                for f in facts.clone() {
                    if invs.iter().all(|i| !same(i, &f)) {
                        invs.push(Expr { line, kind: f.kind });
                    }
                }
                standing(inner, &facts);
                if !breaks(inner) {
                    let done = Expr { line, kind: ExprKind::Not(Box::new(c.clone())) };
                    let after: Vec<Expr> = invs.iter().chain([&done]).filter(|i| kept(i, rest)).cloned().collect();
                    for a in after {
                        if facts.iter().all(|f| !same(f, &a)) {
                            facts.push(a);
                        }
                    }
                }
            }
            StmtKind::Assert(e) if kept(e, rest) => facts.push(e.clone()),
            StmtKind::Let(false, x, _, e) if simple(e) => {
                let var = Expr { line, kind: ExprKind::Var(x.clone()) };
                let same = Expr { line, kind: ExprKind::Bin("==", Box::new(var), Box::new(e.clone())) };
                if kept(&same, rest) {
                    facts.push(same);
                }
            }
            StmtKind::If(_, a, b) => {
                standing(a, &facts);
                standing(b, &facts);
            }
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| standing(b, &facts)),
            _ => {}
        }
    }
}
