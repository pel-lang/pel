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

fn postorder(users: &[Vec<usize>]) -> Vec<usize> {
    let mut seen = vec![false; users.len()];
    let mut order = Vec::with_capacity(users.len());
    let mut stack = Vec::new();
    for root in 0..users.len() {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        stack.push((root, users[root].iter()));
        while let Some((i, edges)) = stack.last_mut() {
            if let Some(&j) = edges.next() {
                if !seen[j] {
                    seen[j] = true;
                    stack.push((j, users[j].iter()));
                }
            } else {
                order.push(*i);
                stack.pop();
            }
        }
    }
    order
}

fn collapse_cycles(
    phis: &[Phi],
    preds: &[Vec<Label>],
    outputs: &[BTreeMap<Reg, Arg>],
    aliases: &mut [Option<Arg>],
) {
    let pending = phis
        .iter()
        .filter(|p| aliases[p.reg].is_none())
        .collect::<Vec<_>>();
    let n = pending.len();
    if n < 2 {
        return;
    }
    let mut index = vec![n; aliases.len()];
    for (i, p) in pending.iter().enumerate() {
        index[p.reg] = i;
    }
    let node = |v| match v {
        Var(r) if index[r] < n => Some(index[r]),
        _ => None,
    };
    let inputs = |i: usize| {
        let p = pending[i];
        preds[p.block]
            .iter()
            .map(move |&from| outputs[from][&p.original])
    };
    let mut users = vec![Vec::new(); n];
    for i in 0..n {
        for arg in inputs(i) {
            if let Some(j) = node(resolve(arg, aliases)) {
                users[j].push(i);
            }
        }
    }
    let mut component = vec![n; n];
    let mut members = Vec::new();
    for root in postorder(&users).into_iter().rev() {
        if component[root] != n {
            continue;
        }
        members.clear();
        members.push(root);
        component[root] = root;
        let mut source = None;
        let mut same = true;
        let mut next = 0;
        while next < members.len() {
            let i = members[next];
            next += 1;
            for arg in inputs(i) {
                let value = resolve(arg, aliases);
                if let Some(j) = node(value) {
                    if component[j] == n {
                        component[j] = root;
                        members.push(j);
                    }
                    if component[j] == root {
                        continue;
                    }
                }
                same &= source.replace(value).is_none_or(|prior| prior == value);
            }
        }
        if let Some(value) = source.filter(|_| same) {
            for &i in &members {
                aliases[pending[i].reg] = Some(value);
            }
        }
    }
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

pub fn run(body: &mut Body, search: bool) {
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
    if search {
        collapse_cycles(&phis, &preds, &outputs, &mut aliases);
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

#[test]
fn a_large_cycle_needs_one_external_definition() {
    let n = 4096;
    let phis = (0..n)
        .map(|reg| Phi {
            block: 2,
            original: reg,
            reg,
        })
        .collect::<Vec<_>>();
    let preds = [vec![], vec![], vec![0, 1]];
    let back = (0..n)
        .map(|i| (i, Var((i + 1) % n)))
        .collect::<BTreeMap<_, _>>();
    let mut edges = [back.clone(), back];
    let solve = |edges: &[BTreeMap<Reg, Arg>]| {
        let mut aliases = vec![None; n];
        collapse_cycles(&phis, &preds, edges, &mut aliases);
        aliases
    };
    assert!(solve(&edges).iter().all(Option::is_none));
    edges[0].insert(0, Num(42));
    edges[0].insert(n / 2, Num(42));
    assert!(solve(&edges).iter().all(|&v| v == Some(Num(42))));
    edges[0].insert(n / 2, Num(41));
    assert!(solve(&edges).iter().all(Option::is_none));
}
