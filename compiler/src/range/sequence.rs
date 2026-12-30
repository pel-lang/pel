use super::scan::{Index, Other, Scan};
use super::transfer::Scalar;
use crate::ir::{Comparison, End, Graph, Iteration, Label, Op, Slot, Value};
use crate::tree::Unit;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub(crate) struct Lookup {
    pub table: Slot,
    pub unit: Unit,
    pub needle: Scalar,
    pub skip: Comparison,
    pub exact: bool,
    pub full: bool,
    pub start: Option<u64>,
}

fn definition(g: &Graph, it: Iteration, value: Value) -> Option<&Op> {
    g.blocks[it.enter]
        .steps
        .iter()
        .find(|s| s.value == Some(value))
        .map(|s| &s.op)
}

fn full_length(g: &Graph, it: Iteration, table: Slot) -> bool {
    let Some(&Op::Len(v)) = definition(g, it, it.high) else {
        return false;
    };
    matches!(definition(g, it, v), Some(&Op::Load(p)) if p == table)
}

fn dominates(g: &Graph, it: Iteration, lookup: Label) -> bool {
    let End::Jump(head) = g.blocks[it.enter].end else {
        return false;
    };
    let mut work = vec![0];
    let mut seen = vec![false; g.blocks.len()];
    while let Some(at) = work.pop() {
        if at == lookup {
            return false;
        }
        if std::mem::replace(&mut seen[at], true) {
            continue;
        }
        match g.blocks[at].end {
            End::Jump(to) => work.push(to),
            End::Branch(_, yes, no) => {
                work.push(yes);
                if at != head {
                    work.push(no);
                }
            }
            _ => {}
        }
    }
    true
}

#[derive(Clone, Copy)]
struct Order {
    table: Slot,
    failure: Comparison,
    iteration: Iteration,
}

impl Order {
    fn checked(g: &Graph, scan: &Scan) -> Option<Self> {
        let it = scan.iteration;
        let Other::Stream(other) = scan.right else {
            return None;
        };
        let table = scan.left.at.storage;
        if table != other.at.storage
            || table >= g.sig.inputs.len()
            || g.places[table].mutable
            || !matches!(definition(g, it, it.low), Some(Op::Constant(1)))
            || !full_length(g, it, table)
            || scan
                .action
                .is_some_and(|to| !matches!(g.blocks[to].end, End::Fail(_) | End::Return(..)))
        {
            return None;
        }
        let failure = match (scan.left.at.index, other.at.index) {
            (Index::Current, Index::Behind(Scalar::Literal(1))) => scan.active,
            (Index::Behind(Scalar::Literal(1)), Index::Current) => scan.active.swap(),
            _ => return None,
        };
        if matches!(failure, Comparison::Eq | Comparison::Ne) {
            return None;
        }
        Some(Self {
            table,
            failure,
            iteration: it,
        })
    }

    fn covers(self, needed: Self) -> bool {
        use Comparison::*;
        self.failure == needed.failure
            || matches!((self.failure, needed.failure), (Ls, Lo) | (Hs, Hi))
    }

    fn earlier(self) -> Comparison {
        match self.failure {
            Comparison::Lo | Comparison::Ls => Comparison::Lo,
            Comparison::Hi | Comparison::Hs => Comparison::Hi,
            _ => unreachable!(),
        }
    }
}

pub(super) fn reuse(
    caller: &Graph,
    at: Label,
    callee: &Graph,
    inputs: &[Option<Slot>],
    skipped: &mut BTreeSet<Label>,
) {
    let source = super::scan::collect(caller);
    let facts = source
        .values()
        .filter_map(|s| Order::checked(caller, s))
        .collect::<Vec<_>>();
    if facts.is_empty() {
        return;
    }
    let target = super::scan::collect(callee);
    for (&entry, check) in &callee.input_checks {
        let Some(required) = target
            .get(&check.iteration.enter)
            .and_then(|s| Order::checked(callee, s))
        else {
            continue;
        };
        if facts.iter().any(|&p| {
            inputs[required.table] == Some(p.table)
                && p.covers(required)
                && dominates(caller, p.iteration, at)
        }) {
            skipped.insert(entry);
        }
    }
}

pub(crate) fn lookups(g: &Graph, scans: &BTreeMap<Label, Scan>) -> BTreeMap<Label, Lookup> {
    let mut result = BTreeMap::new();
    if scans.len() < 2 || !super::inputs::stable(g, None) {
        return result;
    }
    let known = scans
        .values()
        .filter_map(|a| Order::checked(g, a))
        .collect::<Vec<_>>();
    if known.is_empty() {
        return result;
    }
    for &it in &g.iterations {
        let Some(s) = scans.get(&it.enter) else {
            continue;
        };
        let (Other::Scalar(needle), Index::Current) = (s.right, s.left.at.index) else {
            continue;
        };
        let table = s.left.at.storage;
        let Some(order) = known
            .iter()
            .find(|p| p.table == table && dominates(g, p.iteration, it.enter))
        else {
            continue;
        };
        use Comparison::*;
        let skip = match (order.earlier(), s.active) {
            (c, Eq) => c,
            (Lo, Hs | Hi) | (Hi, Ls | Lo) => s.active.invert(),
            _ => continue,
        };
        result.insert(
            it.enter,
            Lookup {
                table,
                unit: s.left.at.unit,
                needle,
                skip,
                exact: s.active == Eq,
                full: full_length(g, it, table),
                start: match definition(g, it, it.low) {
                    Some(&Op::Constant(x)) => Some(x),
                    _ => None,
                },
            },
        );
    }
    result
}
