use super::machine::*;
use crate::ir::Graph;
use crate::object::Object;
use crate::range::synthesis::{plans, Operand, Plan, Predicate, Value};
use crate::tree::{Binary, Type};

struct Cost {
    size: usize,
    shortest: usize,
    longest: usize,
}

fn measure(mut body: Body) -> Option<Cost> {
    super::ssa::run(&mut body, true);
    let mut image = Object::default();
    let mut blocks = vec![None; body.blocks.len()];
    super::encode::observe(&mut image, body, |id, exit, next, bytes| {
        blocks[id] = Some((exit.clone(), next, bytes));
    })
    .ok()?;
    let mut cost = Cost {
        size: image.text.len(),
        shortest: usize::MAX,
        longest: 0,
    };
    let mut pending = vec![(0, 0)];
    let mut visits = 0;
    while let Some((id, before)) = pending.pop() {
        visits += 1;
        if visits > 128 {
            return None;
        }
        let (end, next, bytes) = blocks[id].as_ref()?;
        let after = before + bytes;
        match *end {
            Exit::Return(_) => {
                cost.shortest = cost.shortest.min(after);
                cost.longest = cost.longest.max(after);
            }
            Exit::Jump(to) => pending.push((to, after)),
            Exit::If(_, yes, no) => {
                let jump = *next != Some(yes) && *next != Some(no);
                pending.push((yes, after - if jump { 4 } else { 0 }));
                pending.push((no, after));
            }
            Exit::Trap => {}
        }
    }
    (cost.longest != 0).then_some(cost)
}

fn replace(mut body: Body, (block, pos): (Label, usize), args: &[Arg], plan: Plan) -> Option<Body> {
    let arg = |x| match x {
        Operand::Input(i) => args.get(i).copied(),
        Operand::Literal(n) => Some(Num(n)),
    };
    body.at = block;
    body.blocks[block].ops.truncate(pos);
    let mut values = Vec::new();
    let mut emit = |v| {
        if let Some(&(_, a)) = values.iter().find(|(old, _)| *old == v) {
            return Some(a);
        }
        let a = match v {
            Value::Read(x) => arg(x)?,
            Value::Add(x, y) => body.math(Alu::Add, arg(x)?, arg(y)?),
            Value::Sub(x, y) => body.math(Alu::Sub, arg(x)?, arg(y)?),
        };
        values.push((v, a));
        Some(a)
    };
    let result = match plan {
        Plan::Return(v) => emit(v)?,
        Plan::Select(Predicate(op, a, b), yes, no) => {
            let cc = match op {
                Binary::Eq => Cc::Eq,
                Binary::Ne => Cc::Ne,
                Binary::Lt => Cc::Lo,
                Binary::Le => Cc::Ls,
                Binary::Gt => Cc::Hi,
                Binary::Ge => Cc::Hs,
                _ => return None,
            };
            let test = Test(cc, emit(a)?, emit(b)?);
            let (yes, no) = (emit(yes)?, emit(no)?);
            body.value(Expr::Select(test, yes, no, Alternative::Same))
        }
    };
    body.end(Exit::Return(vec![result]));
    Some(body)
}

pub(super) fn improve(g: &Graph, body: &mut Body, entry: super::lower::Entry) {
    if body.frame != 0 || body.params.len() > 8 {
        return;
    }
    let Some(plans) = plans(g) else { return };
    if plans.is_empty() {
        return;
    }
    let args = entry
        .inputs
        .iter()
        .zip(&g.sig.inputs)
        .map(|(pair, ty)| pair[usize::from(matches!(ty, Type::View(..)))])
        .collect::<Vec<_>>();
    let Some(base) = measure(body.clone()) else {
        return;
    };
    let mut best = (base.size, base.longest);
    let mut chosen = None;
    for plan in plans {
        let Some(candidate) = replace(body.clone(), entry.at, &args, plan) else {
            continue;
        };
        let Some(cost) = measure(candidate.clone()) else {
            continue;
        };
        let score = (cost.size, cost.longest);
        if cost.size < base.size && cost.longest <= base.shortest && score < best {
            best = score;
            chosen = Some(candidate);
        }
    }
    if let Some(selected) = chosen {
        *body = selected;
    }
}
