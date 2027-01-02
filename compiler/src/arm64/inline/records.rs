use super::{compact, expand, Comparison, Trials};
use crate::arm64::{allocate, machine::*, promote, simplify, Object};
use std::collections::{BTreeMap, BTreeSet};

const MAX_TRIALS: usize = 4;

fn small(body: &Body) -> bool {
    !body.public && !body.local_arrays && body.registers <= 384 && body.blocks.len() <= 96
}

fn calls(body: &Body) -> impl Iterator<Item = (&str, &[Arg], bool)> {
    body.blocks
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| match op {
            Inst::Call(name, args, _, _, site) => {
                Some((name.as_str(), args.as_slice(), site.is_some()))
            }
            _ => None,
        })
}

pub(super) fn call_counts(bodies: &[Body], ids: &BTreeMap<String, usize>) -> Vec<usize> {
    let mut uses = vec![0; bodies.len()];
    for (name, _, _) in bodies.iter().flat_map(calls) {
        if let Some(&id) = ids.get(name) {
            uses[id] += 1;
        }
    }
    uses
}

pub(super) fn fields(mut candidate: Body) -> Option<Body> {
    simplify::run(&mut candidate);
    if small(&candidate) && candidate.blocks.len() >= 3 {
        crate::arm64::thread::run(&mut candidate);
    } else {
        allocate::discard_unused(&mut candidate);
    }
    compact(&mut candidate);
    promote::fields(candidate)
}

pub(super) fn promote_leaves(
    image: &mut Object,
    trials: &mut Trials<'_>,
    bodies: &mut [Body],
    uses: &mut [usize],
) {
    for (body, count) in bodies.iter_mut().zip(uses) {
        if *count == 0 || body.frame == 0 || !small(body) || calls(body).next().is_some() {
            continue;
        }
        let copies = std::mem::take(count) - 1;
        let Some(candidate) = fields(body.clone()) else {
            continue;
        };
        if super::cost(&candidate).is_some_and(|size| size.saturating_mul(copies) <= super::BUDGET)
            && trials.accepts(image, Comparison::Projection, body, &candidate)
        {
            *body = candidate;
        }
    }
}

pub(super) fn run(
    image: &mut Object,
    trials: &mut Trials<'_>,
    bodies: &mut [Body],
    ids: &BTreeMap<String, usize>,
    budget: &mut [usize],
    expanded: &mut BTreeSet<String>,
    inlined: &mut [bool],
) {
    let uses = call_counts(bodies, ids);
    let helper = |name: &str| -> Option<usize> {
        let id = *ids.get(name)?;
        (uses[id] == 1 && small(&bodies[id]) && bodies[id].frame == 0).then_some(id)
    };
    let mut pairs = Vec::new();
    for &id in ids.values() {
        let body = &bodies[id];
        if body.public || body.frame == 0 || body.registers > 2048 || body.blocks.len() > 384 {
            continue;
        }
        for (name, args, site) in calls(body) {
            if !site || !args.iter().any(|a| matches!(a, Stack(_))) {
                continue;
            }
            let Some(child) = helper(name) else { continue };
            if calls(&bodies[child]).next().is_none() {
                continue;
            }
            for (target, _, source) in calls(&bodies[child]) {
                if let Some(leaf) = helper(target).filter(|&n| source && n != child) {
                    pairs.push((child, leaf));
                }
            }
            pairs.push((id, child));
        }
    }
    let mut attempts = vec![0; bodies.len()];
    for (id, child) in pairs {
        let callee = &bodies[child];
        let size =
            callee.params.len() + callee.blocks.iter().map(|b| b.ops.len() + 1).sum::<usize>();
        if attempts[id] == MAX_TRIALS || size > budget[id] || inlined[id] || inlined[child] {
            continue;
        }
        let body = &bodies[id];
        let Some((label, at)) = body.blocks.iter().enumerate().find_map(|(label, b)| {
            b.ops
                .iter()
                .position(|op| matches!(op, Inst::Call(n, .., Some(_)) if *n == callee.name))
                .map(|at| (label, at))
        }) else {
            continue;
        };
        attempts[id] += 1;
        let mut proposal = body.clone();
        expand(&mut proposal, label, at, callee, true);
        simplify::run(&mut proposal);
        allocate::discard_unused(&mut proposal);
        compact(&mut proposal);
        promote::run(&mut proposal);
        if trials.accepts(image, Comparison::Call(callee), body, &proposal) {
            expanded.insert(callee.name.clone());
            inlined[child] = true;
            bodies[id] = proposal;
            budget[id] -= size;
        }
    }
}
