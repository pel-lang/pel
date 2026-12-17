use super::{
    concrete, eligible, public, Expr, ExprKind as E, FnDef, Item, Stmt, StmtKind, Unit, MAX_DEPTH,
    MAX_OPS, NAME,
};
use std::collections::HashSet;

fn cost(e: &Expr, inputs: &HashSet<&str>, depth: usize) -> Option<usize> {
    if depth > MAX_DEPTH {
        return None;
    }
    let n = match &e.kind {
        E::Var(x) if inputs.contains(x.as_str()) => 0,
        E::Num(n) if (0..=65535).contains(n) => 1,
        E::Bin(op, x, y) => {
            let work = match *op {
                "+" | "-" | "*" => 1,
                "/" | "%" if matches!(y.kind, E::Num(1..=65535)) => 3,
                _ => return None,
            };
            work + cost(x, inputs, depth + 1)? + cost(y, inputs, depth + 1)?
        }
        _ => return None,
    };
    (n <= MAX_OPS).then_some(n)
}

fn solve(f: &FnDef, result: &str, inputs: &HashSet<&str>) -> Option<Expr> {
    f.ensures
        .iter()
        .filter_map(|e| {
            let E::Bin("==", x, y) = &e.kind else {
                return None;
            };
            let value = |side: &Expr, rhs: &Expr| {
                let target = |v: &Expr| matches!(&v.kind, E::Var(name) if name == result);
                if target(side) {
                    return Some((cost(rhs, inputs, 0)?, rhs.clone()));
                }
                let E::Bin("+", a, b) = &side.kind else {
                    return None;
                };
                let addend = if target(a) {
                    b
                } else if target(b) {
                    a
                } else {
                    return None;
                };
                let total = 1 + cost(rhs, inputs, 1)? + cost(addend, inputs, 1)?;
                (total <= MAX_OPS).then(|| {
                    (
                        total,
                        Expr {
                            line: e.line,
                            kind: E::Bin("-", Box::new(rhs.clone()), addend.clone()),
                        },
                    )
                })
            };
            value(x, y).or_else(|| value(y, x))
        })
        .min_by_key(|(n, _)| *n)
        .map(|(_, e)| e)
}

fn returned(value: Expr) -> Stmt {
    Stmt {
        line: value.line,
        kind: StmtKind::Return(value),
    }
}

fn variable(e: &Expr) -> Option<&str> {
    if let E::Var(x) = &e.kind {
        Some(x)
    } else {
        None
    }
}

fn choice<'a>(result: &str, eq: &'a Expr) -> Option<&'a Expr> {
    let E::Bin("==", x, y) = &eq.kind else {
        return None;
    };
    match (variable(x)?, variable(y)?) {
        (a, _) if a == result => Some(y),
        (_, b) if b == result => Some(x),
        _ => None,
    }
}

fn extremum(f: &FnDef, result: &str, inputs: &HashSet<&str>) -> Option<Vec<Stmt>> {
    let mut above = HashSet::new();
    let mut below = HashSet::new();
    for e in &f.ensures {
        let (x, y) = match &e.kind {
            E::Bin("<=", x, y) => (x, y),
            E::Bin(">=", x, y) => (y, x),
            _ => continue,
        };
        if let (Some(a), Some(b)) = (variable(x), variable(y)) {
            if a == result {
                above.insert(b);
            }
            if b == result {
                below.insert(a);
            }
        }
    }
    f.ensures.iter().find_map(|e| {
        let E::Bin("||", first, second) = &e.kind else {
            return None;
        };
        let (x, y) = (choice(result, first)?, choice(result, second)?);
        let (a, b) = (variable(x)?, variable(y)?);
        if a == b || !inputs.contains(a) || !inputs.contains(b) {
            return None;
        }
        let (yes, no) = if below.contains(a) && below.contains(b) {
            (y, x)
        } else if above.contains(a) && above.contains(b) {
            (x, y)
        } else {
            return None;
        };
        let test = Expr {
            line: e.line,
            kind: E::Bin("<", Box::new(x.clone()), Box::new(y.clone())),
        };
        let branch = Stmt {
            line: e.line,
            kind: StmtKind::If(test, vec![returned(yes.clone())], vec![]),
        };
        Some(vec![branch, returned(no.clone())])
    })
}

fn body(f: &FnDef) -> Option<Vec<Stmt>> {
    let result = &f.result.as_ref()?.0;
    let inputs = f
        .params
        .iter()
        .map(|(k, _)| k.as_str())
        .collect::<HashSet<_>>();
    if inputs.len() != f.params.len() || inputs.contains(result.as_str()) {
        return None;
    }
    solve(f, result, &inputs)
        .map(|e| vec![returned(e)])
        .or_else(|| extremum(f, result, &inputs))
}

pub(super) fn propose(units: &[Unit]) -> Option<Unit> {
    let main = units.last()?;
    if main.name != "main"
        || main.calls.is_empty()
        || !units.iter().all(|u| {
            concrete(u)
                && public(&u.items)
                    .first()
                    .is_some_and(|f| eligible(f) && f.body.is_some())
                && public(&u.face).first().is_some_and(|f| eligible(f))
        })
    {
        return None;
    }
    let mut face = public(&main.face).first().copied()?.clone();
    let mut candidate = public(&main.items).first().copied()?.clone();
    if candidate.params != face.params || candidate.result != face.result {
        return None;
    }
    let proposed = body(&face)?;
    face.name = NAME.into();
    candidate.name = NAME.into();
    candidate.body = Some(proposed);
    let mut unit = main.clone();
    unit.name = NAME.into();
    unit.generated = true;
    unit.items = vec![Item::Fn(candidate)];
    unit.face = vec![Item::Fn(face)];
    unit.calls.clear();
    Some(unit)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(spec: &str) -> Unit {
        let text = format!("pub fn main(a: usize, b: usize) -> (v: usize) ensures {spec} {{ return helper(a, b); }}");
        super::super::super::unit("main", "main.pel", &text, None, None, &[], &[]).unwrap()
    }

    #[test]
    fn a_result_equation_can_propose_but_never_changes_the_contract() {
        let original = unit("a % 32 + b % 8 == v, v < 40");
        let candidate = propose(std::slice::from_ref(&original)).unwrap();
        assert!(candidate.generated && candidate.calls.is_empty());
        let before = public(&original.face)[0];
        let f = public(&candidate.items)[0];
        assert_eq!(f.ensures, before.ensures);
        assert_eq!(f.requires, before.requires);
        let E::Bin("==", expected, _) = &before.ensures[0].kind else {
            panic!()
        };
        let StmtKind::Return(got) = &f.body.as_ref().unwrap()[0].kind else {
            panic!()
        };
        assert_eq!(got, expected.as_ref());
        assert_eq!(original.calls, ["helper"]);
        assert!(propose(&[unit("v == 3")]).is_some());
    }

    #[test]
    fn the_result_must_be_determined_by_every_branch() {
        for spec in [
            "b + v == a",
            "a == v + b",
            "a <= v, v >= b, v == b || a == v",
            "v <= a, b >= v, v == a || v == b",
        ] {
            assert!(propose(&[unit(spec)]).is_some(), "{spec}");
        }
        for spec in [
            "v == a || v == b",
            "b <= v, v == a || v == b",
            "a <= v, v <= b, a == v || b == v",
            "v + v == a",
            "v + a == v + b",
            "v <= a, v <= b, v == a || b == a",
        ] {
            assert!(propose(&[unit(spec)]).is_none(), "{spec}");
        }
    }

    #[test]
    fn bounds_cycles_and_partial_equations_are_not_executable() {
        for spec in [
            "v < 42",
            "a == b",
            "v == v + 2",
            "v == a / b",
            "v == a % 0",
            "v == g(a)",
            "a < b ==> v == b",
        ] {
            assert!(propose(&[unit(spec)]).is_none(), "{spec}");
        }
        let mut generated = unit("v == a");
        generated.generated = true;
        assert!(propose(&[generated]).is_none());
        let mut recursive = unit("v == a");
        recursive.again = true;
        assert!(propose(&[recursive]).is_none());
        let mut external = unit("v == a");
        external.trusted = true;
        assert!(propose(&[external]).is_none());
    }
}
