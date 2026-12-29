use crate::model::{Cmp, Part, Width};
use crate::parse::{literal, Condition, Expr, Function, Guard, Line, Stmt};

fn sum(at: &Expr, n: u64) -> Expr {
    match (at, n) {
        (_, 0) => at.clone(),
        (Expr::Num(k), _) => Expr::Num(k.saturating_add(n)),
        _ => Expr::Plus(Box::new(at.clone()), Box::new(Expr::Num(n))),
    }
}

fn spelled(line: usize, name: &str, at: &Expr, bytes: &[u8]) -> Guard {
    let len = Expr::Length(name.into());
    let size = Expr::Num(bytes.len() as u64);
    let mut all = Vec::new();
    if matches!(at, Expr::Num(0)) {
        all.push(Condition(len, Cmp::Ge, size));
    } else {
        let left = Expr::Minus(Box::new(len.clone()), Box::new(at.clone()));
        all.push(Condition(at.clone(), Cmp::Le, len));
        all.push(Condition(left, Cmp::Ge, size));
    }
    for (offset, word, size) in literal::words(bytes) {
        let read = Expr::At(name.into(), Box::new(sum(at, offset)), Part::Wide(size));
        all.push(Condition(read, Cmp::Eq, Expr::Num(word)));
    }
    let mut all = all.into_iter().rev().map(|c| Guard::Test(line, c));
    let last = all.next().expect("a test of the length");
    all.fold(last, |rest, c| Guard::And(Box::new(c), Box::new(rest)))
}

fn truth(e: &Expr) -> Option<bool> {
    match e {
        Expr::Num(n) | Expr::Variant(Width::Bool, n) if *n < 2 => Some(*n == 1),
        _ => None,
    }
}

pub(crate) fn guard(g: &mut Guard) {
    match g {
        Guard::Test(line, Condition(a, op @ (Cmp::Eq | Cmp::Ne), b)) => {
            let (found, other) = match (&a, &b) {
                (Expr::Matches(name, at, bytes), other)
                | (other, Expr::Matches(name, at, bytes)) => {
                    (spelled(*line, name, at, bytes), truth(other))
                }
                _ => return,
            };
            if let Some(wanted) = other {
                *g = match wanted == (*op == Cmp::Eq) {
                    true => found,
                    false => Guard::Not(Box::new(found)),
                };
            }
        }
        Guard::Test(..) => {}
        Guard::And(a, b) | Guard::Or(a, b) => {
            guard(a);
            guard(b);
        }
        Guard::Not(a) => guard(a),
        Guard::Do(inner, a) => {
            lines(inner);
            guard(a);
        }
    }
}

fn lines(all: &mut Vec<Line>) {
    for Line(line, stmt) in std::mem::take(all) {
        let mut stmt = stmt;
        match &mut stmt {
            Stmt::If(g, a, b) => {
                guard(g);
                lines(a);
                lines(b);
            }
            Stmt::For(_, _, _, a) | Stmt::While(_, a) | Stmt::Loop(a) => lines(a),
            Stmt::Inline(inline) => {
                lines(&mut inline.head);
                lines(&mut inline.body);
            }
            Stmt::Return(Expr::Matches(name, at, bytes)) => {
                let g = spelled(line, name, at, bytes);
                let answer = |v| vec![Line(line, Stmt::Return(Expr::Variant(Width::Bool, v)))];
                stmt = Stmt::If(g, answer(1), answer(0));
            }
            Stmt::Let(own, Expr::Matches(name, at, bytes), _, width) => {
                let g = spelled(line, name, at, bytes);
                let answer = |v| Expr::Variant(Width::Bool, v);
                let first = Stmt::Let(own.clone(), answer(0), true, *width);
                all.push(Line(line, first));
                let set = vec![Line(line, Stmt::Set(own.clone(), answer(1)))];
                stmt = Stmt::If(g, set, Vec::new());
            }
            Stmt::Set(own, Expr::Matches(name, at, bytes)) => {
                let g = spelled(line, name, at, bytes);
                let set = |v| {
                    let value = Expr::Variant(Width::Bool, v);
                    vec![Line(line, Stmt::Set(own.clone(), value))]
                };
                stmt = Stmt::If(g, set(1), set(0));
            }
            _ => {}
        }
        all.push(Line(line, stmt));
    }
}

pub(super) fn expand(function: &mut Function) {
    lines(&mut function.body);
    for helper in &mut function.helpers {
        lines(&mut helper.body);
    }
}
