use super::{allocate, machine::*};
use std::collections::BTreeMap;

struct Phi {
    block: Label,
    original: Reg,
    reg: Reg,
}

fn fresh(next: &mut Reg) -> Reg {
    let r = *next;
    *next += 1;
    r
}

fn resolve(mut value: Arg, aliases: &[Option<Arg>]) -> Arg {
    while let Var(r) = value {
        if let Some(v) = aliases[r] {
            value = v;
        } else {
            break;
        }
    }
    value
}

type Edge = (Label, Label);
fn insert(body: &mut Body, changes: BTreeMap<Edge, Vec<Inst>>) {
    for ((i, j), mut ops) in changes {
        let tail = body.blocks.len();
        match &mut body.blocks[i].end {
            Exit::If(_, y, n) => {
                if *y == j {
                    *y = tail;
                }
                if *n == j {
                    *n = tail;
                }
                body.blocks.push(Block {
                    ops,
                    end: Exit::Jump(j),
                });
            }
            Exit::Jump(_) => body.blocks[i].ops.append(&mut ops),
            _ => unreachable!(),
        }
    }
}

pub fn run(body: &mut Body) {
    let order = body.order();
    let mut preds = vec![Vec::new(); body.blocks.len()];
    for &i in &order {
        for to in body.blocks[i].end.targets() {
            if preds[to].last() != Some(&i) {
                preds[to].push(i);
            }
        }
    }
    if !preds[0].is_empty() {
        return;
    }
    let live = allocate::discard_unused(body);
    let inputs = body.params.iter().flatten().copied().collect();
    assert!(
        live[0].is_subset(&inputs),
        "uninitialized register in {}",
        body.name
    );
    let mut values = vec![Num(0); body.registers];
    let mut outputs = vec![BTreeMap::new(); body.blocks.len()];
    let mut next = 0;
    let mut phis = Vec::new();
    for p in body.params.iter_mut().flatten() {
        let r = fresh(&mut next);
        values[*p] = Var(r);
        *p = r;
    }
    for &i in &order {
        if i != 0 {
            for &old in &live[i] {
                values[old] = if let [from] = preds[i][..] {
                    outputs[from][&old]
                } else {
                    let reg = fresh(&mut next);
                    phis.push(Phi {
                        block: i,
                        original: old,
                        reg,
                    });
                    Var(reg)
                };
            }
        }
        let b = &mut body.blocks[i];
        let read = |a: &mut Arg, values: &[Arg]| {
            if let Var(r) = *a {
                *a = values[r];
            }
        };
        b.ops.retain_mut(|op| {
            op.visit(&mut |a| read(a, &values));
            if let Inst::Set(d, Expr::Copy(v)) = *op {
                values[d] = v;
                return false;
            }
            let mut define = |r: &mut Reg| {
                let new = fresh(&mut next);
                values[*r] = Var(new);
                *r = new;
            };
            match op {
                Inst::Set(r, _) => define(r),
                Inst::Call(_, _, out, ..) => out.iter_mut().flatten().for_each(define),
                Inst::Store(..) => {}
            }
            true
        });
        b.end.visit(&mut |a| read(a, &values));
        for to in b.end.targets() {
            for &r in &live[to] {
                outputs[i].insert(r, values[r]);
            }
        }
    }
    body.registers = next;
    let mut aliases = vec![None; next];
    for _ in 0..12 {
        let mut changed = false;
        for p in &phis {
            if aliases[p.reg].is_some() {
                continue;
            }
            let mut source = None;
            for &from in &preds[p.block] {
                let v = resolve(outputs[from][&p.original], &aliases);
                if v != Var(p.reg) {
                    if source.is_some_and(|x| x != v) {
                        source = None;
                        break;
                    }
                    source = Some(v);
                }
            }
            if let Some(v) = source {
                aliases[p.reg] = Some(v);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut rename = |a: &mut Arg| *a = resolve(*a, &aliases);
    for &i in &order {
        let b = &mut body.blocks[i];
        for op in &mut b.ops {
            op.visit(&mut rename);
        }
        b.end.visit(&mut rename);
    }
    let mut moves = BTreeMap::<Edge, Vec<Inst>>::new();
    let mut joins = BTreeMap::<Label, Vec<Inst>>::new();
    for p in phis {
        if aliases[p.reg].is_some() {
            continue;
        }
        let incoming = body.reg();
        joins
            .entry(p.block)
            .or_default()
            .push(Inst::Set(p.reg, Expr::Copy(Var(incoming))));
        for &i in &preds[p.block] {
            let v = resolve(outputs[i][&p.original], &aliases);
            if v != Var(p.reg) {
                moves
                    .entry((i, p.block))
                    .or_default()
                    .push(Inst::Set(incoming, Expr::Copy(v)));
            }
        }
    }
    for (id, mut prefix) in joins {
        let ops = &mut body.blocks[id].ops;
        prefix.append(ops);
        *ops = prefix;
    }
    insert(body, moves);
}
