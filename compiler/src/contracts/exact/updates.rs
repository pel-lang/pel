use super::*;
use crate::contracts::{forward_offset, same};
use crate::ir::{checked_success, Block, Comparison, Iteration, Label, Value};
use crate::tree::Unit;

pub(super) fn ordered(test: &Term, pair: &impl Fn(&Term, &Term) -> bool) -> bool {
    use Binary::*;
    match &test.node {
        Node::Binary(And, a, b) => ordered(a, pair) || ordered(b, pair),
        Node::Binary(Le | Lt, a, b) => pair(a, b),
        Node::Binary(Ge | Gt, a, b) => pair(b, a),
        Node::Binary(Eq, a, b) => pair(a, b) || pair(b, a),
        _ => false,
    }
}

fn window(c: &Contract, extent: &Term, start: Option<&Term>, length: Option<&Term>) -> bool {
    let fits = |bound: &Term| {
        matches!(bound.node, Node::Length(_)) && length.is_none_or(|length| same(length, bound))
    };
    let other = |t: &Term| start.is_none_or(|offset| same(offset, t));
    let parts = |a: &Term, b: &Term| same(extent, a) && other(b) || same(extent, b) && other(a);
    let within = |a: &Term, b: &Term| {
        if fits(b) {
            if start.is_none() && same(a, extent) {
                return true;
            }
            if let Node::Binary(Binary::Add, x, y) = &a.node {
                return parts(x, y);
            }
        }
        if let Node::Binary(Binary::Sub, size, offset) = &b.node {
            return fits(size) && parts(a, offset) && counted::covers(c, offset, size);
        }
        false
    };
    length.is_some_and(|size| start.is_none() && same(extent, size))
        || c.pre.iter().any(|test| ordered(test, &within))
}

fn possible_bits(term: &Term) -> u64 {
    match &term.node {
        Node::Literal(n) => *n,
        Node::Binary(Binary::Band, x, y) => possible_bits(x) & possible_bits(y),
        Node::Binary(Binary::Bor | Binary::Xor, x, y) => possible_bits(x) | possible_bits(y),
        _ => term.ty.maximum(),
    }
}

pub(super) fn fill_input(g: &Graph, dest: usize, value: &Term) -> bool {
    let (Type::View(unit, true), Node::Input(position)) = (g.sig.inputs[dest], &value.node) else {
        return false;
    };
    g.sig.inputs.iter().enumerate().all(|(i, &ty)| {
        if i == *position {
            ty == unit.value_type()
        } else {
            ty == WORD || matches!(ty, Type::View(..))
        }
    })
}

pub(super) fn byte_adjustment(g: &Graph, extent: &Term, value: &Term) -> bool {
    let ([Type::View(Unit::BYTE, true)], Node::Length(data), Node::Binary(op, a, b)) =
        (g.sig.inputs.as_slice(), &extent.node, &value.node)
    else {
        return false;
    };
    let (old, amount) = match (op, &a.node, &b.node) {
        (Binary::Add | Binary::Sub, Node::Old(x), Node::Literal(n))
        | (Binary::Add, Node::Literal(n), Node::Old(x)) => (x, *n),
        _ => return false,
    };
    let Ok(amount) = u8::try_from(amount) else {
        return false;
    };
    let current = |x: &Term| matches!(&x.node, Node::Index(v, i) if same(v, data) && matches!(i.node, Node::Bound(0)));
    if !current(old) {
        return false;
    }
    g.contract.pre.iter().any(|clause| {
        let Node::Forall(_, lo, hi, body) = &clause.node else {
            return false;
        };
        if !matches!(lo.node, Node::Literal(0)) || !same(hi, extent) {
            return false;
        }
        let Node::Binary(test, left, right) = &body.node else {
            return false;
        };
        let Some(test) = Comparison::from_binary(*test) else {
            return false;
        };
        let (test, bound) = match (&left.node, &right.node) {
            (_, Node::Literal(n)) if current(left) => (test, *n),
            (Node::Literal(n), _) if current(right) => (test.swap(), *n),
            _ => return false,
        };
        let mut bytes = (0..=u8::MAX)
            .filter(|&x| test.test(x.into(), bound))
            .peekable();
        bytes.peek().is_some()
            && bytes.all(|x| match op {
                Binary::Add => x.checked_add(amount).is_some(),
                Binary::Sub => x.checked_sub(amount).is_some(),
                _ => false,
            })
    })
}

fn stored(g: &Graph, tail: &Block, next: Label, id: Value, unit: Unit) -> Result<Value> {
    let [Step {
        op: Op::Write(cell, lane, value),
        error: None,
        value: None,
        ..
    }] = tail.steps.as_slice()
    else {
        return Err(UNSUPPORTED);
    };
    let ty = g.regs[*value].ty;
    if *cell != id
        || lane.unit != unit
        || lane.offset != 0
        || lane.order.is_some()
        || !matches!(tail.end, End::Jump(to) if to == next)
        || !ty.number()
        || ty.maximum() > unit.value_type().maximum()
    {
        return Err(UNSUPPORTED);
    }
    Ok(*value)
}

pub(super) fn element(
    g: &Graph,
    it: Iteration,
    mut path: Path,
    extent: &Expr,
    out: &mut Output,
    dest: usize,
) -> Result<Expr> {
    if g.blocks
        .iter()
        .flat_map(|b| &b.steps)
        .any(|s| matches!(s.op, Op::Bind(p, _) if !g.places[p].ty.scalar()))
    {
        return Err(UNSUPPORTED);
    }
    let mut at = it.first;
    for _ in 0..=g.blocks.len() {
        let block = &g.blocks[at];
        let End::Branch(test, yes, no) = block.end else {
            return Err(UNSUPPORTED);
        };
        let step = checked_success(block, test).ok_or(UNSUPPORTED)?;
        let fail = &g.blocks[no];
        if !fail.steps.is_empty() || !matches!(fail.end, End::Fail(v) if Some(v) == step.error) {
            return Err(UNSUPPORTED);
        }
        counted::pure(&mut path, g, &block.steps[..block.steps.len() - 3], out)?;
        let id = step.value.ok_or(UNSUPPORTED)?;
        let ty = g.regs[id].ty;
        match step.op {
            Op::Binary(op @ (Binary::Add | Binary::Sub), a, b) if ty == WORD => {
                let value = path.get(a)?.binary(op, &path.get(b)?, ty)?;
                let offset = forward_offset(&value.term)
                    .is_some_and(|start| window(&g.contract, &extent.term, Some(start), None));
                if !offset && !byte_adjustment(g, &extent.term, &value.term) {
                    return Err(UNSUPPORTED);
                }
                path.values[id] = Some(value);
            }
            Op::Fits(v) if ty.number() && g.regs[v].ty.number() => {
                let value = path.get(v)?;
                if possible_bits(&value.term) > ty.maximum()
                    && !(ty == Type::Number(Unit::BYTE)
                        && byte_adjustment(g, &extent.term, &value.term))
                {
                    return Err(UNSUPPORTED);
                }
                path.values[id] = Some(value);
            }
            Op::Locate(v, i, access) if access.extent == 1 => {
                let view = path.get(v)?;
                let index = path.get(i)?;
                let Node::Input(place) = view.term.node else {
                    return Err(UNSUPPORTED);
                };
                let Type::View(unit, mutable) = view.term.ty else {
                    return Err(UNSUPPORTED);
                };
                let length = view.length()?;
                let offset = match &index.term.node {
                    Node::Bound(0) => None,
                    _ if !access.write => Some(forward_offset(&index.term).ok_or(UNSUPPORTED)?),
                    _ => return Err(UNSUPPORTED),
                };
                if !window(&g.contract, &extent.term, offset, Some(&length.term))
                    || ty != Type::Cell(unit, access.write)
                {
                    return Err(UNSUPPORTED);
                }
                if access.write {
                    if place != dest || !mutable {
                        return Err(UNSUPPORTED);
                    }
                    return path.get(stored(g, &g.blocks[yes], it.next, id, unit)?);
                }
                let mut value = view.pair(&index, unit.value_type(), Node::Index)?;
                if mutable {
                    let size = value.size + 1;
                    value = Expr::new(value.term.ty, Node::Old(value.child()));
                    value.size = size;
                }
                path.cells[id] = Some(Cell::Element(value));
            }
            _ => return Err(UNSUPPORTED),
        }
        at = yes;
    }
    Err(LIMIT)
}
