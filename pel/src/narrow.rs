use crate::syntax::{cast_modulus, Expr, ExprKind, Item, Stmt, StmtKind, Type};
use std::collections::HashMap;

type Limits = HashMap<String, i128>;

fn upper(e: &Expr, vars: &Limits, results: &Limits) -> Option<i128> {
    match &e.kind {
        ExprKind::Var(x) => vars.get(x).copied(),
        ExprKind::Call(name, _) => results.get(name).copied(),
        ExprKind::Cast(x, t) if t == "usize" || t == "u64" => upper(x, vars, results),
        ExprKind::Cast(_, t) => cast_modulus(t.trim_end_matches('!')),
        ExprKind::Bin("%", _, k) => match k.kind {
            ExprKind::Num(n) if n > 0 => Some(n),
            _ => None,
        },
        _ => None,
    }
}

fn trim(e: &mut Expr, vars: &Limits, results: &Limits) {
    let go = |x: &mut Expr| trim(x, vars, results);
    match &mut e.kind {
        ExprKind::Cast(x, t) => {
            go(x);
            if let Some(n @ (65536 | 4294967296)) = cast_modulus(t) {
                if upper(x, vars, results).is_some_and(|k| k <= n) {
                    t.push('!');
                }
            }
        }
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => {
            go(a);
            go(b);
        }
        ExprKind::Call(_, args) => args.iter_mut().for_each(go),
        ExprKind::Not(a) | ExprKind::Neg(a) => go(a),
        _ => {}
    }
}

fn block(body: &mut [Stmt], mut vars: Limits, results: &Limits) {
    for stmt in body {
        let go = |x: &mut Expr| trim(x, &vars, results);
        match &mut stmt.kind {
            StmtKind::Let(mutable, name, _, value) => {
                go(value);
                let bound = upper(value, &vars, results);
                vars.remove(name);
                if !*mutable {
                    if let Some(n) = bound {
                        vars.insert(name.clone(), n);
                    }
                }
            }
            StmtKind::Assign(name, value) => {
                go(value);
                vars.remove(name);
            }
            StmtKind::Return(e) => go(e),
            StmtKind::Call(_, args) => args.iter_mut().for_each(go),
            StmtKind::Store(_, i, x) => {
                go(i);
                go(x);
            }
            StmtKind::While(test, _, _, body) => {
                go(test);
                block(body, vars.clone(), results);
            }
            StmtKind::If(test, yes, no) => {
                go(test);
                block(yes, vars.clone(), results);
                block(no, vars.clone(), results);
            }
            _ => {}
        }
    }
}

pub(crate) fn simplify(items: &mut [Item], results: &Limits) {
    for item in items {
        let Item::Fn(f) = item else { continue };
        if f.ghost || f.given.is_some() {
            continue;
        }
        let Some(body) = &mut f.body else { continue };
        let mut vars = Limits::new();
        for (name, ty) in &f.params {
            if let Type::Name(t, None) = ty {
                if let Some(n) = cast_modulus(t) {
                    vars.insert(name.clone(), n);
                }
            }
        }
        block(body, vars, results);
    }
}
