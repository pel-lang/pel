use super::{public, Unit};
use crate::syntax::{Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use std::collections::HashMap;

mod equation;
mod transfer;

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

fn ordinary(f: &FnDef, verified_body: bool) -> bool {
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
        && (verified_body || f.checks.is_empty())
        && f.uses.is_empty()
        && f.params.len() <= 8
}

fn eligible(f: &FnDef) -> bool {
    ordinary(f, false)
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

fn passes(expr: &Expr, from: &(String, Type), to: &Type) -> bool {
    let var = |e: &Expr| matches!(&e.kind, ExprKind::Var(x) if x == &from.0);
    if var(expr) {
        return &from.1 == to;
    }
    let (ExprKind::Cast(e, name), Type::Name(src, None), Type::Name(dst, None)) =
        (&expr.kind, &from.1, to)
    else {
        return false;
    };
    var(e)
        && name == dst
        && matches!(src.as_str(), "u64" | "usize")
        && matches!(dst.as_str(), "u64" | "usize")
}

fn forwards(f: &FnDef, target: &FnDef, narrow: bool) -> Option<()> {
    let expr = match f.body.as_deref()? {
        [Stmt {
            kind: StmtKind::Return(e),
            ..
        }] => e,
        [Stmt {
            kind: StmtKind::Let(false, x, _, e),
            ..
        }, Stmt {
            kind: StmtKind::Return(r),
            ..
        }] if matches!(&r.kind, ExprKind::Var(y) if x == y) => e,
        _ => return None,
    };
    let ExprKind::Call(name, args) = &expr.kind else {
        return None;
    };
    if name != &target.name
        || f.result.as_ref()?.1 != target.result.as_ref()?.1
        || args.len() != f.params.len()
        || args.len() != target.params.len()
    {
        return None;
    }
    let (mut args, mut params, mut other) = (&args[..], &f.params[..], &target.params[..]);
    if narrow {
        let ExprKind::Cast(e, cast) = &args.last()?.kind else {
            return None;
        };
        let (x, Type::Name(from, None)) = params.last()? else {
            return None;
        };
        let (_, Type::Name(to, None)) = other.last()? else {
            return None;
        };
        if !matches!(from.as_str(), "usize" | "u64")
            || to != "u8"
            || cast != to
            || !matches!(&e.kind, ExprKind::Var(y) if y == x)
        {
            return None;
        }
        args = &args[..args.len() - 1];
        params = &params[..params.len() - 1];
        other = &other[..other.len() - 1];
    }
    args.iter()
        .zip(params)
        .zip(other)
        .all(|((expr, from), (_, to))| passes(expr, from, to))
        .then_some(())
}

fn byte_face(unit: &Unit, reorder: bool) -> Option<(String, String)> {
    let mut face = unit.face.clone();
    let [Item::Fn(f)] = &mut face[..] else {
        return None;
    };
    let at = crate::modular::byte_guard(f)?;
    if !reorder && at != 0 {
        return None;
    }
    f.requires.remove(at);
    f.params.last_mut()?.1 = Type::Name("u8".into(), None);
    let item = crate::modular::interface(&face, &[]).ok()?;
    let layout = crate::modular::shape(&face, &item).ok()?;
    Some((item, layout))
}

pub(super) fn forward<'a>(
    units: &'a [Unit],
    faces: &[String],
    shapes: &[String],
    graph: &HashMap<&str, crate::modular::Component>,
) -> Option<&'a str> {
    candidate(units, faces, shapes, graph, false)
}

pub(super) fn candidate<'a>(
    units: &'a [Unit],
    faces: &[String],
    shapes: &[String],
    graph: &HashMap<&str, crate::modular::Component>,
    narrow: bool,
) -> Option<&'a str> {
    let [leaf, _] = units else { return None };
    if !leaf.calls.is_empty() || graph.get(leaf.name.as_str())?.frame.is_some() {
        return None;
    }
    same_entry(units, faces, shapes, graph, narrow, false)
}

pub(super) fn framed<'a>(
    units: &'a [Unit],
    faces: &[String],
    shapes: &[String],
    graph: &HashMap<&str, crate::modular::Component>,
) -> Option<&'a str> {
    if graph.len() != units.len()
        || units.iter().any(|u| {
            !concrete(u)
                || graph
                    .get(u.name.as_str())
                    .is_none_or(|c| c.calls != u.calls)
                || u.calls.iter().any(|n| !graph.contains_key(n.as_str()))
        })
        || graph
            .values()
            .any(|c| c.depth != 0 || c.cycle || c.events || c.convention.is_some())
    {
        return None;
    }
    same_entry(units, faces, shapes, graph, false, true)
        .or_else(|| same_entry(units, faces, shapes, graph, true, true))
}

fn same_entry<'a>(
    units: &'a [Unit],
    faces: &[String],
    shapes: &[String],
    graph: &HashMap<&str, crate::modular::Component>,
    narrow: bool,
    framed: bool,
) -> Option<&'a str> {
    let (main, rest) = units.split_last()?;
    let [name] = main.calls.as_slice() else {
        return None;
    };
    if main.name != "main" || faces.len() != units.len() || shapes.len() != units.len() {
        return None;
    }
    let at = rest.iter().position(|u| u.name == *name)?;
    let leaf = &rest[at];
    for u in [leaf, main] {
        let info = graph.get(u.name.as_str())?;
        if !concrete(u)
            || info.cycle
            || info.depth != 0
            || info.events
            || info.convention.is_some()
            || !ordinary(public(&u.items).first()?, framed && u.name != "main")
            || !ordinary(public(&u.face).first()?, framed && u.name != "main")
        {
            return None;
        }
    }
    forwards(
        public(&main.items).first()?,
        public(&leaf.items).first()?,
        narrow,
    )?;
    let prefix = format!("pel_{}_", leaf.name);
    let (physical, logical) = (&faces[at], faces.last()?);
    let (layout, shape) = (&shapes[at], shapes.last()?);
    let adjusted;
    let (target, region) = if narrow {
        if !super::values(main).ok()?.is_empty()
            || !super::values(leaf).ok()?.is_empty()
            || *logical != crate::modular::interface(&main.face, &[]).ok()?
            || *shape != crate::modular::shape(&main.face, logical).ok()?
        {
            return None;
        }
        adjusted = byte_face(main, framed)?;
        (&adjusted.0, &adjusted.1)
    } else {
        (logical, shape)
    };
    (physical.replace(&prefix, "pel_main_") == *target
        && layout.replace(&prefix, "pel_main_") == *region)
        .then_some(leaf.name.as_str())
}

fn concrete(u: &Unit) -> bool {
    u.name != NAME
        && !u.generated
        && !u.again
        && u.given.is_none()
        && !u.trusted
        && u.back.is_none()
        && u.cycle.is_empty()
        && u.items.len() == 1
        && u.face.len() == 1
}

fn expand(units: &[Unit]) -> Option<Unit> {
    if units.len() < 2 || units.len() > MAX_CALLS {
        return None;
    }
    let mut functions = HashMap::new();
    for u in units {
        if !concrete(u) {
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

pub(super) fn common_scope(units: &[Unit]) -> Option<Vec<String>> {
    let mut scopes = units.iter().filter_map(|u| crate::modular::proof_scope(&[&u.items]));
    let mut common = scopes.next()?.to_vec();
    for names in scopes {
        common.retain(|n| names.contains(n));
    }
    Some(common)
}

pub(super) enum Strategy {
    Expand,
    Transfer,
    Equation,
}

pub(super) fn append(
    units: &mut Vec<Unit>,
    order: &mut Vec<String>,
    vocab: &[Item],
    strategy: Strategy,
) -> Option<&'static str> {
    let mut entry = match strategy {
        Strategy::Expand => expand(units)?,
        Strategy::Transfer => transfer::propose(units)?,
        Strategy::Equation => equation::propose(units)?,
    };
    let [Item::Fn(implementation)] = entry.items.as_mut_slice() else { return None };
    implementation.proof_scope = common_scope(units);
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
            for suffix in ["thy", "holproof.part"] {
                let _ = std::fs::remove_file(out.join(format!("{NAME}_{kind}.{suffix}")));
            }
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
    fn an_inlined_proof_can_only_open_shared_inputs() {
        let scoped = |name: &str, names: &str, body: &str| {
            let src = format!(
                "pub fn {name}(a: usize, b: usize) -> (r: usize) ensures r == a + b using ({names}) {{ {body} }}"
            );
            super::super::unit(name, "unit.pel", &src, None, None, &[], &[]).unwrap()
        };
        let mut units = vec![
            scoped("first", "a_law, common", "return a + b;"),
            make("second", "return first(a, b);"),
            scoped("main", "common, b_law", "return second(a, b);"),
        ];
        let mut order = units.iter().map(|u| u.name.clone()).collect();
        assert_eq!(append(&mut units, &mut order, &[], Strategy::Expand), Some(NAME));
        assert_eq!(public(&units.last().unwrap().items)[0].proof_scope, Some(vec!["common".into()]));
        units[0] = scoped("first", "", "return a + b;");
        assert_eq!(common_scope(&units), Some(vec![]));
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
    fn shared_and_mutable_views_need_identical_forwarding() {
        fn pair(body: &str) -> [Unit; 2] {
            let make_unit = |name: &str, body: &str| {
                let src = format!(
                    "pub fn {name}(s: &mut [u8], src: &[u8], i: usize, n: usize) -> (r: usize)
                     requires i < s.len(), i < src.len()
                     ensures r == n, s[i] == src[i] {{ {body} }}"
                );
                super::super::unit(name, "unit.pel", &src, None, None, &[], &[]).unwrap()
            };
            [
                make_unit("assign", "s[i] = src[i]; return n;"),
                make_unit("main", body),
            ]
        }

        let valid = pair("let value = assign(s, src, i, n); return value;");
        let interface = valid
            .each_ref()
            .map(|u| crate::modular::interface(&u.face, &[]).unwrap());
        let layout = [0, 1].map(|i| crate::modular::shape(&valid[i].face, &interface[i]).unwrap());
        let mut graph = HashMap::from_iter(valid.iter().map(|u| {
            (
                u.name.as_str(),
                crate::modular::Component {
                    eight_args: false,
                    calls: u.calls.clone(),
                    frame: (u.name == "main").then_some(0),
                    depth: 0,
                    cycle: false,
                    events: false,
                    convention: None,
                },
            )
        }));
        assert_eq!(forward(&valid, &interface, &layout, &graph), Some("assign"));
        assert_eq!(
            forward(
                &pair("return assign(s, src, i, n);"),
                &interface,
                &layout,
                &graph
            ),
            Some("assign")
        );
        for call in [
            "return assign(s, src, n, i);",
            "return assign(s, src, i, i);",
            "return assign(s, src, i, n + 1);",
            "let value = assign(s, src, i, n); return n;",
            "let value = assign(s, src, i, n); s[i] = 0; return value;",
        ] {
            assert!(
                forward(&pair(call), &interface, &layout, &graph).is_none()
                    && framed(&pair(call), &interface, &layout, &graph).is_none(),
                "{call}"
            );
        }
        let mut other = layout.clone();
        other[0].push('x');
        assert!(forward(&valid, &interface, &other, &graph).is_none());
        assert!(framed(&valid, &interface, &other, &graph).is_none());
        let mut contract = interface.clone();
        contract[1].push('x');
        assert!(forward(&valid, &contract, &layout, &graph).is_none());
        assert!(framed(&valid, &contract, &layout, &graph).is_none());
        for n in 0..6 {
            let mut modified = valid.clone();
            match n {
                0 => modified[0].given = Some("machine".into()),
                1 => modified[0].trusted = true,
                2 => modified[1].again = true,
                3 => modified[1].generated = true,
                4 => modified[0].calls.push("other".into()),
                _ => modified[0].back = Some("main".into()),
            }
            assert!(forward(&modified, &interface, &layout, &graph).is_none());
            assert!(framed(&modified, &interface, &layout, &graph).is_none());
        }
        graph.get_mut("assign").unwrap().frame = Some(0);
        assert!(forward(&valid, &interface, &layout, &graph).is_none());
        assert_eq!(framed(&valid, &interface, &layout, &graph), Some("assign"));
        graph.get_mut("assign").unwrap().frame = Some(32);
        assert_eq!(framed(&valid, &interface, &layout, &graph), Some("assign"));
        graph.get_mut("assign").unwrap().frame = None;
        graph.get_mut("main").unwrap().events = true;
        assert!(framed(&valid, &interface, &layout, &graph).is_none());
        assert!(forward(&valid, &interface, &layout, &graph).is_none());
    }

    #[test]
    fn framed_dependencies_require_replayable_calls() {
        let units = [
            make("add", "return a + b;"),
            make("call", "return add(a, b);"),
            make("main", "return call(a, b);"),
        ];
        let faces = units
            .each_ref()
            .map(|u| crate::modular::interface(&u.face, &[]).unwrap());
        let shapes = [0, 1, 2].map(|i| crate::modular::shape(&units[i].face, &faces[i]).unwrap());
        let mut graph = HashMap::from_iter(units.iter().map(|u| {
            (
                u.name.as_str(),
                crate::modular::Component {
                    eight_args: false,
                    calls: u.calls.clone(),
                    frame: (u.name == "add").then_some(32),
                    depth: 0,
                    cycle: false,
                    events: false,
                    convention: None,
                },
            )
        }));
        assert_eq!(framed(&units, &faces, &shapes, &graph), Some("call"));
        assert!(forward(&units, &faces, &shapes, &graph).is_none());
        for n in 0..7 {
            let mut altered = units.clone();
            match n {
                0 => altered[0].given = Some("machine".into()),
                1 => altered[0].trusted = true,
                2 => altered[0].again = true,
                3 => altered[0].generated = true,
                4 => altered[0].calls.push("unknown".into()),
                5 => altered[0].back = Some("main".into()),
                _ => altered[0].cycle.push("add".into()),
            }
            assert!(framed(&altered, &faces, &shapes, &graph).is_none());
        }
        for n in 0..5 {
            let info = graph.get_mut("add").unwrap();
            info.events = n == 0;
            info.cycle = n == 1;
            info.depth = usize::from(n == 2);
            info.convention = (n == 3).then(|| "other".to_owned());
            if n == 4 {
                info.calls.push("missing".to_owned());
            }
            assert!(framed(&units, &faces, &shapes, &graph).is_none());
        }
        graph.remove("add");
        assert!(framed(&units, &faces, &shapes, &graph).is_none());
    }

    #[test]
    fn narrowing_requires_the_same_value_and_a_matching_range() {
        fn forwarded(guard: &str, value: &str, parameter: &str, result: &str) -> bool {
            let unit = |name: &str, ty: &str, requires: &str, ensures: &str, body: &str| {
                let src = format!(
                    "pub fn {name}(dst: &mut [u8], i: usize, v: {ty}) -> (r: usize)
                     requires {requires}
                     ensures {ensures} {{ {body} }}"
                );
                super::super::unit(name, "unit.pel", &src, None, None, &[], &[]).unwrap()
            };
            let leaf = unit(
                "put",
                "u8",
                "i < dst.len()",
                "r == i, dst[i] == v",
                "dst[i] = v; return i;",
            );
            let main = unit(
                "main",
                parameter,
                guard,
                result,
                &format!("return put(dst, i, {value});"),
            );
            let units = [leaf, main];
            let faces = units
                .each_ref()
                .map(|u| crate::modular::interface(&u.face, &[]).unwrap());
            let shapes = [0, 1].map(|i| crate::modular::shape(&units[i].face, &faces[i]).unwrap());
            let graph = HashMap::from_iter(units.iter().map(|u| {
                (
                    u.name.as_str(),
                    crate::modular::Component {
                    eight_args: false,
                        calls: u.calls.clone(),
                        frame: (u.name == "main").then_some(0),
                        depth: 0,
                        cycle: false,
                        events: false,
                        convention: None,
                    },
                )
            }));
            assert!(forward(&units, &faces, &shapes, &graph).is_none());
            let mut wrong = shapes.clone();
            wrong[1].push_str("extra");
            assert!(candidate(&units, &faces, &wrong, &graph, true).is_none());
            let before = candidate(&units, &faces, &shapes, &graph, true);
            let after = framed(&units, &faces, &shapes, &graph);
            if guard == "i < dst.len(), v < 256" {
                assert!(before.is_none());
            } else {
                assert_eq!(before, after);
            }
            after == Some("put")
        }

        let guard = "v < 256, i < dst.len()";
        let expr = "v as u8";
        let result = "r == i, dst[i] == v";
        for ty in ["usize", "u64"] {
            assert!(forwarded(guard, expr, ty, result));
            assert!(forwarded("i < dst.len(), v < 256", expr, ty, result));
            for wrong in [
                "i < dst.len()",
                "v <= 256, i < dst.len()",
                "v < 257, i < dst.len()",
                "i < 256, i < dst.len()",
                "v < 256, i < dst.len(), i < v",
            ] {
                assert!(!forwarded(wrong, expr, ty, result), "{wrong}");
            }
            for other in ["i as u8", "(v + 1) as u8", "0 as u8"] {
                assert!(!forwarded(guard, other, ty, result), "{other}");
            }
            assert!(!forwarded(guard, expr, ty, "r == i, dst[i] == 0"));
        }
    }

    #[test]
    fn forwarding_casts_preserve_all_bits() {
        let var = Expr {
            line: 1,
            kind: ExprKind::Var("x".into()),
        };
        let make = |name: &str| Type::Name(name.into(), None);
        let cast = |name: &str| Expr {
            line: 1,
            kind: ExprKind::Cast(Box::new(var.clone()), name.into()),
        };
        for (src, dst) in [("usize", "u64"), ("u64", "usize")] {
            let arg = ("x".into(), make(src));
            assert!(passes(&cast(dst), &arg, &make(dst)));
            assert!(!passes(&cast("u8"), &arg, &make(dst)));
            assert!(!passes(&cast("u8"), &arg, &make("u8")));
            assert!(!passes(&var, &arg, &make(dst)));
        }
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
