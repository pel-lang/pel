use super::machine::*;
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    Cpu(u32),
    Spill(usize),
}

#[derive(Debug)]
pub struct Frame {
    pub homes: Vec<Option<Home>>,
    pub saved: Vec<u32>,
    pub outgoing: usize,
    pub bytes: usize,
}

fn read(live: &mut BTreeSet<Reg>, arg: Arg) {
    if let Var(r) = arg {
        live.insert(r);
    }
}

fn at_exit(block: &mut Block, ins: &[BTreeSet<Reg>]) -> BTreeSet<Reg> {
    let mut live = BTreeSet::new();
    for b in block.end.targets() {
        live.extend(&ins[b]);
    }
    block.end.visit(&mut |a| read(&mut live, *a));
    live
}

fn used(op: &Inst, live: &BTreeSet<Reg>) -> bool {
    !matches!(op,Inst::Set(d,_) if !live.contains(d))
}

fn liveness(body: &mut Body, order: &[Label]) -> Vec<BTreeSet<Reg>> {
    let n = body.blocks.len();
    let mut pred = vec![vec![]; n];
    let mut pending = vec![false; n];
    for &i in order {
        pending[i] = true;
        for j in body.blocks[i].end.targets() {
            pred[j].push(i);
        }
    }
    let mut queue = order.iter().rev().copied().collect::<VecDeque<_>>();
    let mut ins = vec![BTreeSet::new(); n];
    while let Some(i) = queue.pop_front() {
        pending[i] = false;
        let b = &mut body.blocks[i];
        let mut live = at_exit(b, &ins);
        for op in b.ops.iter_mut().rev() {
            if !used(op, &live) {
                continue;
            }
            op.defs(|r| {
                live.remove(&r);
            });
            op.visit(&mut |a| read(&mut live, *a));
        }
        if live != ins[i] {
            ins[i] = live;
            for &p in &pred[i] {
                if !pending[p] {
                    queue.push_back(p);
                    pending[p] = true;
                }
            }
        }
    }
    ins
}

pub(super) fn discard_unused(body: &mut Body) -> Vec<BTreeSet<Reg>> {
    let order = body.order();
    let ins = liveness(body, &order);
    for i in order {
        let b = &mut body.blocks[i];
        let mut live = at_exit(b, &ins);
        b.ops.reverse();
        b.ops.retain_mut(|op| {
            if !used(op, &live) {
                return false;
            }
            op.defs(|r| {
                live.remove(&r);
            });
            op.visit(&mut |a| read(&mut live, *a));
            true
        });
        b.ops.reverse();
    }
    ins
}

#[derive(Default)]
struct Node {
    neighbors: BTreeSet<Reg>,
    across: bool,
    weight: usize,
    preferred: Option<u32>,
    copies: Vec<Reg>,
}

impl Node {
    fn unavailable(&self, homes: &[Option<Home>]) -> u32 {
        let mut mask = if self.across { (1u32 << 19) - 1 } else { 0 };
        for &other in &self.neighbors {
            if let Some(Home::Cpu(k)) = homes[other] {
                mask |= 1u32 << k;
            }
        }
        mask
    }

    fn coalesce(&self, current: u32, homes: &[Option<Home>]) -> u32 {
        if self.preferred.is_some() || self.copies.is_empty() {
            return current;
        }
        let mut votes = [0usize; 32];
        for &other in &self.copies {
            if let Some(Home::Cpu(k)) = homes[other] {
                votes[k as usize] += 1;
            }
        }
        let mut best = current as usize;
        if votes[best] < self.copies.len().div_ceil(2) {
            let mask = self.unavailable(homes);
            for k in 0..votes.len() {
                if votes[k] > votes[best] && mask & (1 << k) == 0 {
                    best = k;
                }
            }
        }
        best as u32
    }
}

fn define(nodes: &mut [Node], d: Reg, live: &BTreeSet<Reg>) {
    nodes[d].weight += 1;
    for &r in live {
        if r != d {
            nodes[r].neighbors.insert(d);
            nodes[d].neighbors.insert(r);
        }
    }
}

fn prefer(nodes: &mut [Node], values: &[Arg]) {
    for (i, v) in values.iter().take(8).enumerate() {
        if let Var(r) = *v {
            nodes[r].preferred.get_or_insert(i as u32);
        }
    }
}

fn results(nodes: &mut [Node], values: &mut [Option<Reg>], live: &mut BTreeSet<Reg>) {
    for (i, out) in values.iter_mut().enumerate() {
        let Some(r) = *out else {
            continue;
        };
        if live.remove(&r) {
            define(nodes, r, live);
            if i < 8 {
                nodes[r].preferred = Some(i as u32);
            }
        } else {
            *out = None;
        }
    }
}

impl Frame {
    pub fn allocate(body: &mut Body, order: &[Label], search: bool) -> Self {
        let ins = liveness(body, order);
        let mut nodes: Vec<Node> = (0..body.registers).map(|_| Node::default()).collect();
        let mut outgoing = 0;
        let mut calls = false;
        for &i in order {
            let block = &mut body.blocks[i];
            let mut live = at_exit(block, &ins);
            if let Exit::Return(args) = &block.end {
                prefer(&mut nodes, args);
            }
            let mut kept = Vec::new();
            for mut op in std::mem::take(&mut block.ops).into_iter().rev() {
                if !used(&op, &live) {
                    continue;
                }
                match &mut op {
                    Inst::Set(d, expr) => {
                        live.remove(d);
                        define(&mut nodes, *d, &live);
                        if let Expr::Copy(Var(r)) = *expr {
                            nodes[*d].copies.push(r);
                            nodes[r].copies.push(*d);
                        }
                    }
                    Inst::Call(_, args, out, regs, _) => {
                        calls = true;
                        outgoing = outgoing.max((args.len() - *regs) * 8);
                        results(&mut nodes, out, &mut live);
                        for &r in &live {
                            nodes[r].across = true;
                        }
                        prefer(&mut nodes, &args[..*regs]);
                    }
                    Inst::Store(..) => {}
                }
                op.visit(&mut |a| {
                    if let Var(r) = *a {
                        nodes[r].weight += 1;
                    }
                    read(&mut live, *a);
                });
                kept.push(op);
            }
            kept.reverse();
            block.ops = kept;
        }
        let mut inputs = ins[0].clone();
        results(&mut nodes, &mut body.params, &mut inputs);
        debug_assert!(
            inputs.is_empty(),
            "{} reads undefined registers {inputs:?}",
            body.name
        );
        Self::assign(nodes, outgoing, body.frame, calls, search)
    }

    fn assign(nodes: Vec<Node>, outgoing: usize, locals: usize, calls: bool, search: bool) -> Self {
        let mut regs = (0..nodes.len())
            .filter(|&r| nodes[r].weight != 0)
            .collect::<Vec<_>>();
        regs.sort_by_key(|&r| {
            (
                std::cmp::Reverse(nodes[r].across),
                std::cmp::Reverse(nodes[r].weight),
                std::cmp::Reverse(nodes[r].neighbors.len()),
            )
        });
        let mut homes = vec![None; nodes.len()];
        let mut saved = BTreeSet::new();
        let mut size = outgoing + locals;
        for r in regs {
            let node = &nodes[r];
            let mask = node.unavailable(&homes);
            let related = node.copies.iter().filter_map(|&q| match homes[q] {
                Some(Home::Cpu(k)) => Some(k),
                _ => None,
            });
            let choice = node
                .preferred
                .into_iter()
                .chain(related)
                .chain(0..12)
                .chain(19..29)
                .find(|k| mask & (1 << k) == 0);
            homes[r] = Some(if let Some(k) = choice {
                if k >= 19 {
                    saved.insert(k);
                }
                Home::Cpu(k)
            } else {
                size += 8;
                Home::Spill(size - 8)
            });
        }
        if search {
            for (r, node) in nodes.iter().enumerate().rev() {
                if let Some(Home::Cpu(k)) = homes[r] {
                    homes[r] = Some(Home::Cpu(node.coalesce(k, &homes)));
                }
            }
        }
        let mut saved: Vec<_> = saved.into_iter().collect();
        if saved.len() % 2 != 0 {
            saved.push(31);
        }
        if calls {
            saved.extend([29, 30]);
        }
        let bytes = (size + saved.len() * 8).next_multiple_of(16);
        Self {
            homes,
            saved,
            outgoing,
            bytes,
        }
    }
}

#[test]
fn a_join_prefers_the_loop_register_when_it_is_available() {
    use Home::*;
    let homes = [
        Some(Cpu(2)),
        Some(Cpu(4)),
        Some(Cpu(4)),
        Some(Cpu(4)),
        Some(Spill(0)),
    ];
    let mut join = Node {
        copies: vec![0, 1, 2, 4],
        ..Node::default()
    };
    assert_eq!(join.coalesce(2, &homes), 4);
    join.neighbors.insert(3);
    assert_eq!(join.coalesce(2, &homes), 2);
    join.neighbors.clear();
    join.preferred = Some(1);
    assert_eq!(join.coalesce(2, &homes), 2);
    join.preferred = None;
    join.copies = vec![0, 1];
    assert_eq!(join.coalesce(2, &homes), 2);
    join.across = true;
    assert_eq!(join.coalesce(19, &homes), 19);
    assert_eq!(join.coalesce(19, &[Some(Cpu(0)), Some(Cpu(20))]), 20);
}
