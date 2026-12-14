use super::{public, Unit};
use crate::syntax::{Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use std::collections::HashMap;

pub(super) const NAME: &str = "combined_entry";
const MAX_OPS: usize = 24;
const MAX_CALLS: usize = 16;
const MAX_DEPTH: usize = 8;

#[derive(Clone)]
struct Value {
    expr: Expr,
    cost: usize,
    depth: usize,
}

type Scope = HashMap<String, Value>;

struct Expansion<'a> {
    functions: HashMap<String, &'a FnDef>,
    active: Vec<String>,
    calls: usize,
    work: usize,
}

fn scalar(t: &Type) -> bool {
    matches!(t, Type::Name(name, None) if name == "usize")
}

fn eligible(f: &FnDef) -> bool {
    f.public
        && !f.ghost
        && (!f.trusted || f.body.is_none())
        && f.given.is_none()
        && f.door.is_none()
        && f.conv.is_none()
        && f.signed_abi.is_none()
        && f.reads.is_none()
        && f.free.is_empty()
        && f.stack.is_none()
        && f.measure.is_none()
        && f.within.is_none()
        && f.checks.is_empty()
        && f.uses.is_empty()
        && f.params.len() <= 8
        && f.params.iter().all(|(_, ty)| scalar(ty))
        && f.result.as_ref().is_some_and(|(_, ty)| scalar(ty))
}

impl Expansion<'_> {
    fn expr(&mut self, scope: &Scope, e: &Expr) -> Option<Value> {
        self.work += 1;
        if self.work > 192 {
            return None;
        }
        match &e.kind {
            ExprKind::Num(n) if (0..=65535).contains(n) => Some(Value {
                expr: e.clone(),
                cost: 1,
                depth: 0,
            }),
            ExprKind::Var(x) => scope.get(x).cloned(),
            ExprKind::Bin(op, lhs, rhs) if matches!(*op, "+" | "-" | "*") => {
                let left = self.expr(scope, lhs)?;
                let right = self.expr(scope, rhs)?;
                let cost = left.cost + right.cost + 1;
                let depth = left.depth.max(right.depth) + 1;
                if cost > MAX_OPS || depth > MAX_DEPTH {
                    return None;
                }
                let kind = ExprKind::Bin(op, Box::new(left.expr), Box::new(right.expr));
                Some(Value {
                    expr: Expr { line: e.line, kind },
                    cost,
                    depth,
                })
            }
            ExprKind::Call(name, args) => {
                let values = args
                    .iter()
                    .map(|arg| self.expr(scope, arg))
                    .collect::<Option<_>>()?;
                self.call(name, values)
            }
            _ => None,
        }
    }

    fn call(&mut self, name: &str, args: Vec<Value>) -> Option<Value> {
        let f = *self.functions.get(name)?;
        self.calls += 1;
        if args.len() != f.params.len()
            || self.calls > MAX_CALLS
            || self.active.len() >= MAX_DEPTH
            || self.active.iter().any(|n| n == name)
        {
            return None;
        }
        self.active.push(name.to_owned());
        let mut scope: Scope = f.params.iter().map(|(x, _)| x.clone()).zip(args).collect();
        let (last, prefix) = f.body.as_ref()?.split_last()?;
        for stmt in prefix {
            let StmtKind::Let(false, x, annotation, rhs) = &stmt.kind else {
                return None;
            };
            if annotation.as_ref().is_some_and(|ty| ty != "usize") {
                return None;
            }
            let value = self.expr(&scope, rhs)?;
            if scope.insert(x.clone(), value).is_some() {
                return None;
            }
        }
        let StmtKind::Return(result) = &last.kind else {
            return None;
        };
        let out = self.expr(&scope, result)?;
        self.active.pop();
        Some(out)
    }
}

fn expand(units: &[Unit]) -> Option<Unit> {
    if units.len() < 2 || units.len() > MAX_CALLS {
        return None;
    }
    let mut functions = HashMap::new();
    for u in units {
        if u.name == NAME
            || u.again
            || u.given.is_some()
            || u.trusted
            || u.back.is_some()
            || !u.cycle.is_empty()
            || u.items.len() != 1
            || u.face.len() != 1
        {
            return None;
        }
        let f = *public(&u.items).first()?;
        if !eligible(f) || !eligible(public(&u.face).first()?) {
            return None;
        }
        functions.insert(u.name.clone(), f);
    }
    let main = units.iter().find(|u| u.name == "main")?;
    let mut face = public(&main.face).first().copied()?.clone();
    let mut implementation = functions.get("main").copied()?.clone();
    let inputs = implementation
        .params
        .iter()
        .map(|(name, _)| Value {
            expr: Expr {
                line: implementation.line,
                kind: ExprKind::Var(name.clone()),
            },
            cost: 0,
            depth: 0,
        })
        .collect();
    let mut engine = Expansion {
        functions,
        active: vec![],
        calls: 0,
        work: 0,
    };
    let result = engine.call("main", inputs)?;
    if engine.calls < 2 {
        return None;
    }
    implementation.name = NAME.into();
    implementation.body = Some(vec![Stmt {
        line: result.expr.line,
        kind: StmtKind::Return(result.expr),
    }]);
    face.name = NAME.into();
    let mut unit = main.clone();
    unit.name = NAME.into();
    unit.generated = true;
    unit.items = vec![Item::Fn(implementation)];
    unit.face = vec![Item::Fn(face)];
    unit.calls.clear();
    Some(unit)
}

pub(super) fn append(
    units: &mut Vec<Unit>,
    order: &mut Vec<String>,
    vocab: &[Item],
) -> Option<&'static str> {
    let entry = expand(units)?;
    if !crate::direct::supported(&entry.face, &entry.items, vocab) {
        return None;
    }
    order.push(entry.name.clone());
    units.push(entry);
    Some(NAME)
}

pub(super) fn clear(prover: &super::Prover) {
    let out = &prover.out;
    if out.join(format!("{NAME}_face.thy")).exists() {
        prover.forget_users(&format!("{NAME}_face"));
        for kind in ["body", "code", "face", "facts", "shape", "steps"] {
            super::forget(out, &format!("{NAME}_{kind}"));
            let _ = std::fs::remove_file(out.join(format!("{NAME}_{kind}.thy")));
        }
        let _ = std::fs::remove_file(out.join(format!("{NAME}.freedom.json")));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make(name: &str, body: &str) -> Unit {
        let src = format!(
            "pub fn {name}(a: usize, b: usize) -> (r: usize) ensures r == a + b {{ {body} }}"
        );
        super::super::unit(name, "unit.pel", &src, None, None, &[], &[]).unwrap()
    }

    fn eval(expr: &Expr, a: u64, b: u64) -> u64 {
        match &expr.kind {
            ExprKind::Num(n) => *n as u64,
            ExprKind::Var(v) => match v.as_str() {
                "a" => a,
                "b" => b,
                other => panic!("free variable {other}"),
            },
            ExprKind::Bin(op, x, y) => {
                let x = eval(x, a, b);
                let y = eval(y, a, b);
                match *op {
                    "+" => x.wrapping_add(y),
                    "-" => x.wrapping_sub(y),
                    "*" => x.wrapping_mul(y),
                    _ => unreachable!(),
                }
            }
            _ => panic!("expected a pure arithmetic expression"),
        }
    }

    #[test]
    fn preserves_argument_order_and_scopes() {
        let units = [
            make("first", "let z = a - b; return z * a;"),
            make("second", "let z = first(b, a); return z + b;"),
            make(
                "main",
                "let z = second(a, b); let y = first(a, b); return z + y;",
            ),
        ];
        let folded = expand(&units).unwrap();
        assert!(folded.generated);
        assert!(units.iter().all(|u| !u.generated));
        assert!(folded.calls.is_empty());
        assert_eq!(units[2].calls, ["first", "second"]);
        let entry = public(&folded.items)[0];
        assert_eq!(entry.name, NAME);
        assert_eq!(entry.ensures, public(&units[2].items)[0].ensures);
        let body = entry.body.as_deref().unwrap();
        let [Stmt {
            kind: StmtKind::Return(expr),
            ..
        }] = body
        else {
            panic!("expected one expression")
        };
        let first = |a: u64, b: u64| a.wrapping_sub(b).wrapping_mul(a);
        for a in [0, 1, 2, u64::MAX / 2, u64::MAX] {
            for b in [0, 1, 2, 7, u64::MAX / 2, u64::MAX] {
                let expected = first(b, a).wrapping_add(b).wrapping_add(first(a, b));
                assert_eq!(eval(expr, a, b), expected);
            }
        }
    }

    #[test]
    fn compiled_helper_may_have_a_declared_interface() {
        let body =
            "pub fn plus(a: usize, b: usize) -> (r: usize) ensures r == a + b { return a + b; }";
        let interface = "pub trust fn plus(a: usize, b: usize) -> (r: usize) ensures r == a + b;";
        let helper = super::super::unit(
            "plus",
            "plus.pel",
            body,
            Some(("plus.peli", interface)),
            None,
            &[],
            &[],
        )
        .unwrap();
        let entry = make("main", "return plus(b, a);");
        assert!(expand(&[helper.clone(), entry.clone()]).is_some());
        let mut trusted = helper;
        trusted.trusted = true;
        assert!(expand(&[trusted, entry]).is_none());
    }

    #[test]
    fn respects_effects_recursion_and_growth_limits() {
        let main = make("main", "return f(a, b);");
        let plus = make("f", "return a + b;");
        assert!(expand(&[plus.clone(), main.clone()]).is_some());
        for body in [
            "if a < b { return a; } return b;",
            "let mut i = a; i = b; return i;",
            "return main(b, a);",
            "return f(b, a);",
            "return unknown(b, a);",
            "return a / b;",
            "return a + 65536;",
            "let c = a + b; let d = c + c; let e = d + d; let g = e + e; return g + g;",
        ] {
            assert!(expand(&[make("f", body), main.clone()]).is_none(), "{body}");
        }
        for index in 0..6 {
            let mut units = [plus.clone(), main.clone()];
            let mut f = units[0].clone();
            match index {
                0 => f.given = Some("body".into()),
                1 => f.trusted = true,
                2 => f.name = NAME.into(),
                3 => f.back = Some("main".into()),
                4 => f.cycle.push("main".into()),
                5 => f.again = true,
                _ => unreachable!(),
            }
            units[0] = f;
            assert!(expand(&units).is_none());
        }
        let repeated = "let extra = f(a, b);";
        let text = (0..MAX_CALLS)
            .map(|i| repeated.replace("extra", &format!("x{i}")))
            .collect::<Vec<_>>()
            .join(" ");
        let too_many = make("main", &(text + " return a;"));
        assert!(expand(&[plus, too_many]).is_none());
    }
}
