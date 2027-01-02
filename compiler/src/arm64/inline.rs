mod constants;
mod records;
use super::machine::*;
use super::trials::{Comparison, Trials};
use std::collections::{BTreeMap, BTreeSet};

const BUDGET: usize = 448;

fn cost(b: &Body) -> Option<usize> {
    if b.public || b.frame != 0 {
        return None;
    }
    let mut size = b.params.len();
    for block in &b.blocks {
        if block.ops.iter().any(|op| matches!(op, Inst::Call(..))) {
            return None;
        }
        size += 1 + block.ops.len();
    }
    (size <= 224).then_some(size)
}

fn public_shape(body: &Body) -> bool {
    body.public
        && body.frame == 0
        && body.params.len() <= 8
        && body.input_bits == [64; 8]
        && body.blocks.len() <= 96
        && body.registers <= 384
}

fn reader(body: &Body) -> Option<Body> {
    if !public_shape(body) {
        return None;
    }
    let mut scans = false;
    for op in body.blocks.iter().flat_map(|block| &block.ops) {
        let Inst::Set(_, expr) = op else {
            return None;
        };
        scans |= matches!(
            expr,
            Expr::Probe(_) | Expr::Bitmap { .. } | Expr::Tally { .. }
        );
    }
    if !scans {
        return None;
    }
    let mut local = body.clone();
    local.public = false;
    prepare(&mut local);
    compact(&mut local);
    Some(local)
}

fn projection_copy(callee: &Body, op: &Inst) -> Option<Inst> {
    let [Block {
        ops,
        end: Exit::Return(values),
    }] = callee.blocks.as_slice()
    else {
        return None;
    };
    let Inst::Call(_, args, outputs, _, Some(_)) = op else {
        return None;
    };
    let ([Var(input)], [Some(output)]) = (values.as_slice(), outputs.as_slice()) else {
        return None;
    };
    if !ops.is_empty()
        || callee.public
        || callee.frame != 0
        || callee.params.len() != args.len()
        || callee.input_bits != [64; 8]
    {
        return None;
    }
    let i = callee.params.iter().position(|r| *r == Some(*input))?;
    Some(Inst::Set(*output, Expr::Copy(args[i])))
}

fn expand(caller: &mut Body, i: Label, at: usize, callee: &Body, specialize: bool) {
    let source = &mut caller.blocks[i];
    let tail = Block {
        ops: source.ops.split_off(at + 1),
        end: std::mem::take(&mut source.end),
    };
    let Some(Inst::Call(_, args, out, ..)) = source.ops.pop() else {
        unreachable!()
    };
    let start = caller.registers;
    caller.registers += callee.registers;
    assert_eq!(args.len(), callee.params.len());
    for (reg, v) in callee.params.iter().zip(args) {
        if let Some(r) = reg {
            source.ops.push(Inst::Set(r + start, Expr::Copy(v)));
        }
    }
    let after = caller.blocks.len();
    let base = after + 1;
    caller.blocks[i].end = Exit::Jump(base);
    caller.blocks.push(tail);
    let mut rename = |x: &mut Arg| {
        if let Var(r) = x {
            *r += start;
        }
    };
    for mut b in callee.blocks.iter().cloned() {
        for op in &mut b.ops {
            op.visit(&mut rename);
            match op {
                Inst::Set(r, _) => *r += start,
                Inst::Call(_, _, results, _, site) => {
                    for r in results.iter_mut().flatten() {
                        *r += start;
                    }
                    *site = None;
                }
                Inst::Store(..) => {}
            }
        }
        b.end.visit(&mut rename);
        match &mut b.end {
            Exit::Jump(j) => *j += base,
            Exit::If(_, y, n) => {
                *y += base;
                *n += base;
            }
            Exit::Return(args) => {
                for (dest, value) in out.iter().zip(args) {
                    if let Some(r) = dest {
                        b.ops.push(Inst::Set(*r, Expr::Copy(*value)));
                    }
                }
                b.end = Exit::Jump(after);
                if specialize {
                    super::thread::continuation(&mut b, &caller.blocks[after]);
                }
            }
            Exit::Trap => {}
        }
        caller.blocks.push(b);
    }
}

pub(super) fn compact(body: &mut Body) {
    let mut live = body.order();
    if live.len() == body.blocks.len() {
        return;
    }
    live.sort_unstable();
    let mut labels = vec![0; body.blocks.len()];
    for (label, &old) in live.iter().enumerate() {
        labels[old] = label;
    }
    for (label, old) in live.iter().copied().enumerate() {
        body.blocks.swap(old, label);
        match &mut body.blocks[label].end {
            Exit::Jump(to) => *to = labels[*to],
            Exit::If(_, yes, no) => {
                *yes = labels[*yes];
                *no = labels[*no];
            }
            Exit::Trap | Exit::Return(_) => {}
        }
    }
    body.blocks.truncate(live.len());
    body.at = 0;
}

fn prepare(body: &mut Body) {
    if !body.public && body.frame == 0 {
        super::simplify::run(body);
        super::allocate::discard_unused(body);
    }
}

fn arithmetic(body: &Body) -> Option<Body> {
    if !body.public
        || body.frame != 0
        || body.input_bits != [64; 8]
        || body.params.len() > 8
        || body.registers > 96
        || body.blocks.len() > 32
    {
        return None;
    }
    let mut scalar = body.clone();
    super::ssa::run(&mut scalar, true);
    super::encode::prepare(&mut scalar, true);
    compact(&mut scalar);
    let entry = &scalar.blocks[0];
    (entry.ops.len() <= 12
        && matches!(&entry.end, Exit::Return(out) if out.len() == 1)
        && entry.ops.iter().all(|op| {
            matches!(
                op,
                Inst::Set(
                    _,
                    Expr::Copy(_)
                        | Expr::Math(..)
                        | Expr::Select(..)
                        | Expr::Flag(..)
                        | Expr::SubProduct(..)
                        | Expr::Reverse(..)
                        | Expr::Extend(..)
                        | Expr::Leading(_)
                        | Expr::Trailing(_)
                )
            )
        }))
    .then_some(scalar)
}

fn projection(
    id: usize,
    bodies: &[Body],
    ids: &BTreeMap<String, usize>,
    used: &mut BTreeSet<String>,
) -> Option<Body> {
    let callee = &bodies[id];
    if callee.public || callee.frame != 0 || callee.registers > 384 || callee.blocks.len() > 96 {
        return None;
    }
    let mut local = callee.clone();
    for (i, block) in callee.blocks.iter().enumerate() {
        for (at, op) in block.ops.iter().enumerate().rev() {
            if let Inst::Call(name, _, _, _, Some(_)) = op {
                let scalar = arithmetic(&bodies[*ids.get(name)?])?;
                used.insert(name.clone());
                expand(&mut local, i, at, &scalar, false);
            }
        }
    }
    prepare(&mut local);
    compact(&mut local);
    Some(local)
}

fn project_fields(
    caller: usize,
    bodies: &[Body],
    ids: &BTreeMap<String, usize>,
    mut budget: usize,
    used: &mut BTreeSet<String>,
) -> Option<(Body, Vec<usize>)> {
    let body = &bodies[caller];
    if body.frame == 0 || body.public || body.registers > 2048 || body.blocks.len() > 384 {
        return None;
    }
    let mut candidate = body.clone();
    let mut helpers = Vec::new();
    for (i, block) in body.blocks.iter().enumerate() {
        for (at, op) in block.ops.iter().enumerate().rev() {
            let Inst::Call(name, args, _, _, Some(_)) = op else {
                continue;
            };
            if !args.iter().any(|a| matches!(a, Stack(_))) {
                continue;
            }
            let id = *ids.get(name)?;
            let local = projection(id, bodies, ids, used)?;
            budget = budget.checked_sub(cost(&local)?)?;
            expand(&mut candidate, i, at, &local, true);
            helpers.push(id);
        }
    }
    Some((records::fields(candidate)?, helpers))
}

pub(super) fn repeated(body: &Body, at: Label) -> bool {
    let mut seen = vec![false; body.blocks.len()];
    let mut next = body.blocks[at].end.targets().collect::<Vec<_>>();
    while let Some(i) = next.pop() {
        if i == at {
            return true;
        }
        if !seen[i] {
            seen[i] = true;
            next.extend(body.blocks[i].end.targets());
        }
    }
    false
}

fn inline_loop_calls(
    caller: &Body,
    bodies: &[Body],
    ids: &BTreeMap<String, usize>,
    remaining: usize,
) -> Option<(Body, Vec<usize>)> {
    if remaining == BUDGET
        || caller.public
        || caller.frame != 0
        || caller.blocks.len() > 384
        || caller.registers > 2048
    {
        return None;
    }
    let mut calls = Vec::new();
    let mut budget = remaining + BUDGET;
    for (i, block) in caller.blocks.iter().enumerate() {
        let start = calls.len();
        for (at, op) in block.ops.iter().enumerate().rev() {
            if let Inst::Call(name, ..) = op {
                let id = *ids.get(name)?;
                budget = budget.checked_sub(cost(&bodies[id])?)?;
                calls.push((i, at, id));
            }
        }
        if start != calls.len() && !repeated(caller, i) {
            return None;
        }
    }
    if calls.is_empty() {
        return None;
    }
    let mut candidate = caller.clone();
    let mut helpers = Vec::new();
    for (block, at, id) in calls {
        expand(&mut candidate, block, at, &bodies[id], true);
        helpers.push(id);
    }
    super::promote::after_expansion(&mut candidate);
    compact(&mut candidate);
    Some((candidate, helpers))
}

pub fn run(
    mut bodies: Vec<Body>,
    shared: bool,
    entry: Option<&str>,
    project: Option<(&mut super::Object, &mut Trials<'_>)>,
    keep: impl Fn(&str) -> bool,
    expanded: &mut BTreeSet<String>,
    mut specialize: impl FnMut(usize, (Label, usize), usize) -> Result<Option<Body>, String>,
) -> Result<Vec<Body>, String> {
    for body in &mut bodies {
        prepare(body);
    }
    let mut budget = vec![BUDGET; bodies.len()];
    let mut inlined = bodies
        .iter()
        .map(|b| !b.public && expanded.contains(&b.name))
        .collect::<Vec<_>>();
    let readers = bodies
        .iter()
        .map(|b| {
            project
                .as_ref()
                .filter(|_| !keep(&b.name))
                .and_then(|_| reader(b))
        })
        .collect::<Vec<_>>();
    let mut search = project.map(|(image, trials)| {
        let ids = bodies
            .iter()
            .enumerate()
            .filter(|(_, b)| !keep(&b.name))
            .map(|(i, b)| (b.name.clone(), i))
            .collect();
        let uses = records::call_counts(&bodies, &ids);
        (image, trials, ids, uses)
    });
    for _ in 0..6 {
        if let Some((image, trials, _, uses)) = &mut search {
            records::promote_leaves(image, trials, &mut bodies, uses);
        }
        let leaves = bodies
            .iter()
            .enumerate()
            .filter(|(_, body)| !keep(&body.name))
            .filter_map(|(i, b)| {
                let leaf = readers[i].as_ref().unwrap_or(b);
                Some((b.name.clone(), (i, cost(leaf)?)))
            })
            .collect::<BTreeMap<_, _>>();
        let mut changed = false;
        for i in 0..bodies.len() {
            let initial = budget[i];
            for block in 0..bodies[i].blocks.len() {
                let n = bodies[i].blocks[block].ops.len();
                for at in (0..n).rev() {
                    let Inst::Call(name, .., site) = &bodies[i].blocks[block].ops[at] else {
                        continue;
                    };
                    let Some(&(id, size)) = leaves.get(name) else {
                        continue;
                    };
                    if size > budget[i] {
                        continue;
                    }
                    let public_reader = readers[id].as_ref();
                    if public_reader.is_some() && (site.is_none() || bodies[i].public) {
                        continue;
                    }
                    let mut chosen = match site {
                        Some(site) => specialize(i, *site, id)?,
                        None => None,
                    };
                    let [caller, original] = bodies.get_disjoint_mut([i, id]).unwrap();
                    if public_reader.is_some() {
                        chosen = chosen.as_ref().and_then(reader);
                    } else if let Some(local) = &mut chosen {
                        prepare(local);
                        compact(local);
                    }
                    let (callee, charge) = chosen
                        .as_ref()
                        .and_then(|local| {
                            let charge = cost(local)?;
                            (charge <= size).then_some((local, charge))
                        })
                        .unwrap_or((public_reader.unwrap_or(original), size));
                    expanded.insert(callee.name.clone());
                    let copy = search
                        .as_ref()
                        .filter(|_| !caller.public && !keep(&caller.name))
                        .and_then(|_| projection_copy(callee, &caller.blocks[block].ops[at]));
                    if let Some(copy) = copy {
                        caller.blocks[block].ops[at] = copy;
                    } else {
                        expand(caller, block, at, callee, search.is_some());
                    }
                    budget[i] -= charge;
                    inlined[id] = public_reader.is_none();
                    changed = true;
                }
            }
            if budget[i] != initial {
                super::promote::after_expansion(&mut bodies[i]);
            }
        }
        if !changed {
            break;
        }
    }
    if let Some((image, trials, ids, _)) = search {
        for i in 0..bodies.len() {
            if let Some((candidate, helpers)) =
                inline_loop_calls(&bodies[i], &bodies, &ids, budget[i])
            {
                if trials.accepts(image, Comparison::Frame, &bodies[i], &candidate) {
                    for id in helpers {
                        expanded.insert(bodies[id].name.clone());
                        inlined[id] = true;
                    }
                    bodies[i] = candidate;
                    budget[i] = 0;
                }
            }
        }
        constants::run(&mut bodies, &ids, &mut budget, expanded);
        for i in 0..bodies.len() {
            let mut used = BTreeSet::new();
            if let Some((candidate, helpers)) =
                project_fields(i, &bodies, &ids, budget[i], &mut used)
            {
                if !trials.accepts(image, Comparison::Projection, &bodies[i], &candidate) {
                    continue;
                }
                expanded.extend(used);
                bodies[i] = candidate;
                for id in helpers {
                    inlined[id] = true;
                }
            }
        }
        records::run(
            image,
            trials,
            &mut bodies,
            &ids,
            &mut budget,
            expanded,
            &mut inlined,
        );
    }
    for body in &mut bodies {
        for op in body.blocks.iter_mut().flat_map(|b| &mut b.ops) {
            if let Inst::Call(.., site) = op {
                *site = None;
            }
        }
    }
    if shared {
        return Ok(bodies);
    }
    let retained = bodies
        .iter()
        .flat_map(|b| &b.blocks)
        .flat_map(|b| &b.ops)
        .filter_map(|i| {
            if let Inst::Call(name, ..) = i {
                Some(name.as_str())
            } else {
                None
            }
        })
        .collect::<BTreeSet<_>>();
    for (b, drop) in bodies.iter().zip(&mut inlined) {
        *drop &= entry != Some(b.name.as_str()) && !retained.contains(b.name.as_str());
    }
    Ok(bodies
        .into_iter()
        .zip(inlined)
        .filter_map(|(body, drop)| (!drop).then_some(body))
        .collect())
}

#[test]
fn only_an_empty_projection_can_replace_a_call_with_a_copy() {
    let mut callee = Body::new("project", false);
    callee.argument();
    let second = callee.argument();
    callee.end(Exit::Return(vec![second]));
    let op = Inst::Call(
        callee.name.clone(),
        vec![Var(3), Var(4)],
        vec![Some(5)],
        2,
        Some((0, 0)),
    );
    assert_eq!(
        projection_copy(&callee, &op),
        Some(Inst::Set(5, Expr::Copy(Var(4))))
    );
    callee.public = true;
    assert_eq!(projection_copy(&callee, &op), None);
    callee.public = false;
    callee.end(Exit::Return(vec![second, Num(0)]));
    assert_eq!(projection_copy(&callee, &op), None);
    callee.end(Exit::Return(vec![second]));
    callee.store(second, 0, 8, Num(1));
    assert_eq!(projection_copy(&callee, &op), None);
}
