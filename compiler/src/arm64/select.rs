use super::machine::*;
use std::collections::BTreeSet;

fn arm(ops: &[Inst], result: Arg) -> Option<Expr> {
    let mut value = Expr::Copy(result);
    for op in ops.iter().rev() {
        let &Inst::Set(r, e) = op else { return None };
        match e {
            Expr::Copy(_)
            | Expr::Math(Alu::Sub | Alu::Add | Alu::Or | Alu::Xor | Alu::And, _, _) => {}
            _ => return None,
        }
        if value == Expr::Copy(Var(r)) {
            value = e;
        } else {
            let mut substituted = true;
            value.visit(&mut |x| {
                if *x == Var(r) {
                    if let Expr::Copy(a) = e {
                        *x = a;
                    } else {
                        substituted = false;
                    }
                }
            });
            if !substituted {
                return None;
            }
        }
    }
    if let Expr::Math(Alu::Add | Alu::Sub, Var(_), b @ Num(_)) = value {
        return super::encode::arithmetic_immediate(b).map(|_| value);
    }
    let mut cheap = true;
    value.visit(&mut |a| cheap &= matches!(a, Var(_) | Num(0..=4095)));
    cheap.then_some(value)
}

#[derive(Clone, Copy)]
enum Target {
    Return,
    Join(Label, Reg),
}

fn choices(
    body: &Body,
    y: Label,
    n: Label,
    live: &[BTreeSet<Reg>],
) -> Option<(Target, Expr, Expr)> {
    let a = &body.blocks[y];
    let b = &body.blocks[n];
    let (join, left, right) = match (&a.end, &b.end) {
        (Exit::Return(xs), Exit::Return(ys)) if xs.len() == 1 && ys.len() == 1 => {
            return Some((Target::Return, arm(&a.ops, xs[0])?, arm(&b.ops, ys[0])?));
        }
        (Exit::Jump(j), _) if *j == n => (n, a.ops.as_slice(), &[][..]),
        (_, Exit::Jump(j)) if *j == y => (y, &[][..], b.ops.as_slice()),
        (Exit::Jump(j), Exit::Jump(k)) if j == k => (*j, a.ops.as_slice(), b.ops.as_slice()),
        _ => return None,
    };
    let mut output = None;
    for op in left.iter().chain(right) {
        let Inst::Set(r, _) = *op else { return None };
        if live[join].contains(&r) && output.replace(r).is_some_and(|old| old != r) {
            return None;
        }
    }
    let r = output?;
    Some((
        Target::Join(join, r),
        arm(left, Var(r))?,
        arm(right, Var(r))?,
    ))
}

fn input(body: &mut Body, e: Expr) -> Arg {
    match e {
        Expr::Copy(x) => x,
        _ => body.value(e),
    }
}

fn alternate(e: Expr) -> Option<(Arg, Alternative)> {
    match e {
        Expr::Math(Alu::Add, x, Num(1)) => Some((x, Alternative::Increment)),
        Expr::Math(Alu::Sub, Num(0), x) => Some((x, Alternative::Negate)),
        _ => None,
    }
}

fn select(body: &mut Body, test: Test, a: Expr, b: Expr) -> Expr {
    if a == b {
        return a;
    }
    let Test(cc, l, r) = test;
    let inverted = Test(cc.invert(), l, r);
    if let (Expr::Math(Alu::Sub, x, y), Expr::Math(Alu::Sub, u, v)) = (a, b) {
        if x == v && y == u {
            let difference = input(body, a);
            return Expr::Select(test, difference, difference, Alternative::Negate);
        }
    }
    if let Some((x, op)) = alternate(b) {
        return Expr::Select(test, input(body, a), x, op);
    }
    if let Some((x, op)) = alternate(a) {
        return Expr::Select(inverted, input(body, b), x, op);
    }
    match (input(body, a), input(body, b)) {
        (Num(0), Num(n)) => Expr::Flag(inverted, n),
        (Num(n), Num(0)) => Expr::Flag(test, n),
        (x, y) => Expr::Select(test, x, y, Alternative::Same),
    }
}

pub(super) fn run(body: &mut Body) {
    if body.blocks.len() < 3 {
        return;
    }
    let live = super::allocate::discard_unused(body);
    let saved = body.at;
    for id in body.order() {
        let Exit::If(test, yes, no) = body.blocks[id].end else {
            continue;
        };
        if yes == no || yes == id || no == id {
            continue;
        }
        let Some((target, a, b)) = choices(body, yes, no, &live) else {
            continue;
        };
        body.at = id;
        let value = select(body, test, a, b);
        match target {
            Target::Return => {
                let x = input(body, value);
                body.end(Exit::Return(vec![x]));
            }
            Target::Join(join, r) => {
                body.set(r, value);
                body.end(Exit::Jump(join));
            }
        }
    }
    body.at = saved;
}
