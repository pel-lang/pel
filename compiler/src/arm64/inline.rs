use super::machine::*;
use std::collections::BTreeMap;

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

fn expand(caller: &mut Body, i: Label, at: usize, callee: &Body) {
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
            if let Inst::Set(r, _) = op {
                *r += start;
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
            }
            Exit::Trap => {}
        }
        caller.blocks.push(b);
    }
}

fn prepare(body: &mut Body) {
    if !body.public && body.frame == 0 {
        super::simplify::run(body);
        super::allocate::discard_unused(body);
    }
}

pub fn run(
    mut bodies: Vec<Body>,
    shared: bool,
    entry: Option<&str>,
    mut specialize: impl FnMut(usize, (Label, usize), usize) -> Result<Option<Body>, String>,
) -> Result<Vec<Body>, String> {
    for body in &mut bodies {
        prepare(body);
    }
    let mut budget = vec![448usize; bodies.len()];
    let mut inlined = vec![false; bodies.len()];
    for _ in 0..6 {
        let leaves = bodies
            .iter()
            .enumerate()
            .filter_map(|(i, b)| Some((b.name.clone(), (i, cost(b)?))))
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
                    let mut chosen = match site {
                        Some(site) => specialize(i, *site, id)?,
                        None => None,
                    };
                    let [caller, callee] = bodies.get_disjoint_mut([i, id]).unwrap();
                    if let Some(local) = &mut chosen {
                        prepare(local);
                    }
                    let (callee, charge) = chosen
                        .as_ref()
                        .and_then(|local| {
                            let charge = cost(local)?;
                            (charge <= size).then_some((local, charge))
                        })
                        .unwrap_or((callee, size));
                    expand(caller, block, at, callee);
                    budget[i] -= charge;
                    inlined[id] = true;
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
        .collect::<std::collections::BTreeSet<_>>();
    for (b, drop) in bodies.iter().zip(&mut inlined) {
        *drop &= entry != Some(b.name.as_str()) && !retained.contains(b.name.as_str());
    }
    Ok(bodies
        .into_iter()
        .zip(inlined)
        .filter_map(|(body, drop)| (!drop).then_some(body))
        .collect())
}
