use crate::model::{Cmp, Part, Width};
use crate::parse::{literal, Claim, Condition, Expr, Function, Guard, Line, Stmt};

fn sum(at: &Expr, n: u64) -> Expr {
    match (at, n) {
        (_, 0) => at.clone(),
        (Expr::Num(k), _) if *k <= u64::MAX - n => Expr::Num(*k + n),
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

#[derive(Clone)]
pub(super) struct Pattern<C> {
    pub hit: bool,
    pub bytes: Vec<u8>,
    pub parts: Vec<C>,
}

pub(super) fn clauses(c: &Claim) -> Option<Pattern<Claim>> {
    let Condition(Expr::Matches(name, at, bytes), Cmp::Eq, other) = &c.goal else {
        return None;
    };
    let hit = truth(other)?;
    if bytes.is_empty() {
        return None;
    }
    let end = sum(at, bytes.len() as u64);
    let fit = Condition(end, Cmp::Le, Expr::Length(name.clone()));
    let mut words = literal::words(bytes)
        .into_iter()
        .map(|(offset, word, size)| {
            let read = Expr::At(name.clone(), Box::new(sum(at, offset)), Part::Wide(size));
            Condition(read, Cmp::Eq, Expr::Num(word))
        });
    let mut part = c.clone();
    let mut parts = Vec::new();
    if hit {
        part.goal = fit.clone();
        parts.push(part.clone());
        part.guards.push(fit);
        for word in words {
            part.goal = word;
            parts.push(part.clone());
        }
    } else {
        let Condition(read, _, value) = words.next_back()?;
        part.guards.push(fit);
        part.guards.extend(words);
        part.goal = Condition(read, Cmp::Ne, value);
        parts.push(part);
    }
    Some(Pattern {
        hit,
        bytes: bytes.clone(),
        parts,
    })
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
            Stmt::Let(own, Expr::Matches(name, at, bytes), mutable, width) => {
                let g = spelled(line, name, at, bytes);
                let answer = |v| Expr::Variant(Width::Bool, v);
                let temp = format!("#matched.{own}");
                let first = Stmt::Let(temp.clone(), answer(0), true, None);
                all.push(Line(line, first));
                let set = vec![Line(line, Stmt::Set(temp.clone(), answer(1)))];
                all.push(Line(line, Stmt::If(g, set, Vec::new())));
                stmt = Stmt::Let(own.clone(), Expr::Name(temp), *mutable, *width);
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

pub(super) fn source(src: &str) -> Result<Function, String> {
    let mut function = crate::parse::parse(src)?;
    expand(&mut function);
    Ok(function)
}
