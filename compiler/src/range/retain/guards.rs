use super::*;
use crate::contracts::{Node, Term as Clause};
use std::collections::BTreeSet;

fn predicate(clause: &Clause) -> Option<(Comparison, u64)> {
    let Node::Forall(_, lo, hi, condition) = &clause.node else {
        return None;
    };
    let Node::Length(view) = &hi.node else {
        return None;
    };
    let Node::Binary(op, left, right) = &condition.node else {
        return None;
    };
    let op = Comparison::from_binary(*op)?;
    let (byte, bound, op) = if matches!(left.node, Node::Index(..)) {
        (left, right, op)
    } else {
        (right, left, op.swap())
    };
    let (Node::Index(data, index), Node::Literal(n)) = (&byte.node, &bound.node) else {
        return None;
    };
    (matches!(lo.node, Node::Literal(0))
        && matches!(view.node, Node::Input(0))
        && matches!(data.node, Node::Input(0))
        && matches!(index.node, Node::Bound(0))
        && view.ty == VIEW
        && data.ty == VIEW
        && bound.ty.number())
    .then_some((op, *n))
}

fn checked_predicate(
    g: &Graph,
    entry: Label,
    input: InputCheck,
    checks: &mut BTreeSet<Label>,
) -> Option<(Comparison, u64)> {
    let gate = g.blocks.get(entry)?;
    let it = input.iteration;
    if !gate.steps.is_empty()
        || !matches!(gate.end, End::Jump(to) if to == it.enter)
        || unit_stride(g, it)? != input.exit
    {
        return None;
    }
    let head = evaluate::full_range(g, it)?;
    let mut body = Body::default();
    body.locals.insert(it.cursor, Term::Cursor);
    let Access::Read(at) = body.access(g, it.first)? else {
        return None;
    };
    let block = body.region.block(g, at)?;
    let [steps @ .., Step {
        op: Op::Guard(test),
        value: None,
        error: None,
        ..
    }] = block.steps.as_slice()
    else {
        return None;
    };
    if !matches!(block.end, End::Jump(to) if to == it.next) {
        return None;
    }
    body.steps(g, steps)?;
    let Term::Test(_, op, Scalar::Literal(n)) = *body.values.get(test)? else {
        return None;
    };
    for at in [entry, it.enter, head, it.first, it.next, at] {
        if !checks.insert(at) {
            return None;
        }
    }
    Some((op, n))
}

pub(super) fn domain(
    g: &Graph,
    it: Iteration,
    checks: &mut BTreeSet<Label>,
) -> Option<[bool; 256]> {
    if g.contract.selected.is_some()
        || g.contract.pre.len() != g.input_checks.len()
        || g.body != (it.enter, 0)
    {
        return None;
    }
    let mut admitted = [true; 256];
    let mut entry = 0;
    for (i, clause) in g.contract.pre.iter().enumerate() {
        let input = *g.input_checks.get(&entry)?;
        let (op, bound) = predicate(clause)?;
        if input.clause != i || checked_predicate(g, entry, input, checks)? != (op, bound) {
            return None;
        }
        for (byte, allowed) in admitted.iter_mut().enumerate() {
            *allowed &= op.test(byte as u64, bound);
        }
        entry = input.exit;
    }
    (entry == it.enter && !checks.contains(&entry)).then_some(admitted)
}
