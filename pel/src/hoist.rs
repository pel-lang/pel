use crate::syntax::{Expr, ExprKind, Item, Stmt, StmtKind};

fn float(f: &str) -> bool {
    crate::lower::FLOATS.iter().any(|n| n.0 == f)
}

pub(crate) fn has_call(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(f, args) if float(f) || f == "#capacity" || f == "#store" => args.iter().any(has_call),
        ExprKind::Call(..) => true,
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => has_call(a),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => has_call(a) || has_call(b),
        ExprKind::Part(_, a, b, _) => has_call(a) || has_call(b),
        _ => false,
    }
}

fn lift(e: &mut Expr, top: bool, n: &mut usize, out: &mut Vec<Stmt>) {
    match &mut e.kind {
        ExprKind::Call(f, args) if float(f) || f == "#capacity" || f == "#store" => {
            for a in args.iter_mut() {
                lift(a, false, n, out);
            }
        }
        ExprKind::Call(_, args) => {
            for a in args.iter_mut() {
                lift(a, false, n, out);
            }
            if !top {
                let name = format!("pel__h{n}");
                *n += 1;
                let line = e.line;
                let call = std::mem::replace(e, Expr { line, kind: ExprKind::Var(name.clone()) });
                out.push(Stmt { line, kind: StmtKind::Let(false, name, None, call) });
            }
        }
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => lift(a, false, n, out),
        ExprKind::Index(a, b) | ExprKind::Part(_, a, b, _) => {
            lift(a, false, n, out);
            lift(b, false, n, out);
        }
        ExprKind::Bin(op, a, b) if !["&&", "||", "==>"].contains(op) => {
            lift(a, false, n, out);
            lift(b, false, n, out);
        }
        _ => {}
    }
}

fn nested(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(_, args) => args.iter().any(has_call),
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => nested(a),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) | ExprKind::Part(_, a, b, _) => nested(a) || nested(b),
        _ => false,
    }
}

fn block(body: &mut Vec<Stmt>, n: &mut usize) {
    let old = std::mem::take(body);
    for mut s in old {
        let mut pre = vec![];
        match &mut s.kind {
            StmtKind::Return(e) if has_call(e) => lift(e, false, n, &mut pre),
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) if nested(e) => lift(e, matches!(e.kind, ExprKind::Call(..)), n, &mut pre),
            StmtKind::Store(_, i, v) if nested(i) || nested(v) => {
                lift(i, false, n, &mut pre);
                lift(v, false, n, &mut pre);
            }
            StmtKind::If(_, a, b) => {
                block(a, n);
                block(b, n);
            }
            StmtKind::While(_, _, _, b) => block(b, n),
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| block(b, n)),
            _ => {}
        }
        body.extend(pre);
        body.push(s);
    }
}

pub fn run(items: &mut [Item]) {
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            if f.ghost {
                continue;
            }
            if let Some(body) = f.body.as_mut() {
                block(body, &mut 0);
            }
        }
    }
}
