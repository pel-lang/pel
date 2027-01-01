use crate::contracts::{Node, Term};
use crate::ir::{Actual, Graph, Label, Module, Op, Slot, Value};
use crate::tree::{Effects, Type};
use std::collections::BTreeSet;

fn same(term: &Term, fact: &Term, inputs: &[Option<Slot>]) -> bool {
    if term.ty != fact.ty {
        return false;
    }
    let equal = |a: &Term, b: &Term| same(a, b, inputs);
    match (&term.node, &fact.node) {
        (Node::Input(i), Node::Input(j)) => inputs.get(*i) == Some(&Some(*j)),
        (Node::Bound(i), Node::Bound(j)) => i == j,
        (Node::Literal(i), Node::Literal(j)) => i == j,
        (Node::Length(x), Node::Length(y)) | (Node::Not(x), Node::Not(y)) => equal(x, y),
        (Node::Index(x, i), Node::Index(y, j)) => equal(x, y) && equal(i, j),
        (Node::Binary(op, x, y), Node::Binary(other, a, b)) => {
            op == other && equal(x, a) && equal(y, b)
        }
        (Node::Forall(_, lo, hi, body), Node::Forall(_, a, b, predicate)) => {
            equal(lo, a) && equal(hi, b) && equal(body, predicate)
        }
        _ => false,
    }
}

pub(super) fn immutable(g: &Graph, i: Slot) -> bool {
    let Some(&ty) = g.sig.inputs.get(i) else {
        return false;
    };
    let p = &g.places[i];
    !g.sig.by_address[i]
        && !p.mutable
        && p.address.is_none()
        && p.home.is_none()
        && (ty.scalar() || matches!(ty,Type::View(u,false) if u.unsigned()))
}

fn local_view(g: &Graph, i: Slot) -> bool {
    let p = &g.places[i];
    i >= g.sig.inputs.len()
        && p.parent.is_some()
        && !p.mutable
        && p.address.is_none()
        && p.home.is_none()
        && matches!(p.ty, Type::View(u, false) if u.unsigned())
}

fn output(g: &Graph, value: Value) -> bool {
    let Some(slot) = g.regs[value].from else {
        return false;
    };
    matches!(g.sig.inputs.get(slot), Some(Type::View(u, true)) if u.unsigned())
        && !g.sig.by_address[slot]
        && g.places[slot].address.is_none()
        && g.places[slot].home.is_none()
}

pub(super) fn stable(g: &Graph, target: Option<usize>) -> bool {
    g.sig.effects == Effects::Pure
        && g.interface.is_none()
        && g.sig.inputs.len() == g.sig.parameters.len()
        && g.cleanup.is_empty()
        && g.blocks.iter().flat_map(|b| &b.steps).all(|s| match s.op {
            Op::Load(_)
            | Op::Constant(_)
            | Op::Len(_)
            | Op::Read(..)
            | Op::Fits(_)
            | Op::Binary(..)
            | Op::Not(_)
            | Op::Guard(_)
            | Op::Assert(_)
            | Op::Part(..) => true,
            Op::Locate(view, _, footprint) => !footprint.write || output(g, view),
            Op::Write(cell, _, _) => output(g, cell),
            Op::Bind(p, _) => {
                p >= g.sig.inputs.len()
                    && g.places[p].address.is_none()
                    && g.places[p].home.is_none()
            }
            Op::Call(id, ref args) => {
                Some(id) == target && args.iter().all(|a| matches!(a, Actual::Value(_)))
            }
            _ => false,
        })
}

pub(crate) fn reusable(
    module: &Module,
    caller: &Graph,
    at: (Label, usize),
    target: usize,
) -> BTreeSet<Label> {
    let callee = &module.graphs[target];
    let mut skipped = BTreeSet::new();
    if (caller.input_checks.is_empty() && caller.iterations.is_empty())
        || callee.input_checks.is_empty()
        || caller.interface.is_some()
        || !stable(callee, None)
    {
        return skipped;
    }
    let Op::Call(id, args) = &caller.blocks[at.0].steps[at.1].op else {
        return skipped;
    };
    if *id != target || args.len() != callee.sig.inputs.len() {
        return skipped;
    }
    let mut loads = vec![None; caller.regs.len()];
    for s in caller.blocks.iter().flat_map(|b| &b.steps) {
        if let (Some(v), Op::Load(slot)) = (s.value, &s.op) {
            if immutable(caller, *slot) || local_view(caller, *slot) {
                loads[v] = Some(*slot);
            }
        }
    }
    let inputs = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let Actual::Value(v) = *a else { return None };
            let slot = loads[v]?;
            (immutable(callee, i) && caller.places[slot].ty == callee.sig.inputs[i]).then_some(slot)
        })
        .collect::<Vec<_>>();
    if !caller.input_checks.is_empty() && stable(caller, Some(target)) {
        for (&entry, check) in &callee.input_checks {
            let term = &callee.contract.pre[check.clause];
            if caller
                .input_checks
                .values()
                .any(|fact| same(term, &caller.contract.pre[fact.clause], &inputs))
            {
                skipped.insert(entry);
            }
        }
    }
    if skipped.len() < callee.input_checks.len() {
        super::sequence::reuse(module, caller, at, callee, &inputs, &mut skipped);
    }
    skipped
}
