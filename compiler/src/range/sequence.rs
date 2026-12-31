use super::scan::{Index, Other, Scan};
use super::transfer::Scalar;
use crate::ir::{Comparison, End, Graph, Iteration, Label, Module, Op, Slot, Value, WORD};
use crate::tree::{ResultType, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
pub(crate) struct Lookup {
    pub order: Label,
    pub table: Slot,
    pub unit: Unit,
    pub needle: Scalar,
    pub skip: Comparison,
    pub exact: bool,
    pub returns_index: bool,
    pub full: bool,
    pub start: Option<u64>,
}

fn definition(g: &Graph, at: Label, value: Value) -> Option<&Op> {
    g.blocks[at]
        .steps
        .iter()
        .find(|s| s.value == Some(value))
        .map(|s| &s.op)
}

fn full_length(g: &Graph, it: Iteration, table: Slot) -> bool {
    let Some(&Op::Len(v)) = definition(g, it.enter, it.high) else {
        return false;
    };
    matches!(definition(g, it.enter, v), Some(&Op::Load(p)) if p == table)
}

fn returned(g: &Graph, at: Label) -> Option<&Op> {
    let block = &g.blocks[at];
    let End::Return(Some(v), None) = block.end else {
        return None;
    };
    if block.unwind.is_some()
        || !block
            .steps
            .iter()
            .all(|s| matches!(s.op, Op::Load(_) | Op::Len(_)) && s.error.is_none())
    {
        return None;
    }
    definition(g, at, v)
}

fn returns_index(g: &Graph, scan: &Scan, table: Slot) -> bool {
    let it = scan.iteration;
    if g.sig.result != ResultType::Value(WORD) || !super::inputs::immutable(g, table) {
        return false;
    }
    let Some(hit) = scan.action else {
        return false;
    };
    let End::Jump(head) = g.blocks[it.enter].end else {
        return false;
    };
    let End::Branch(_, first, miss) = g.blocks[head].end else {
        return false;
    };
    let Some(&Op::Len(v)) = returned(g, miss) else {
        return false;
    };
    first == it.first
        && matches!(returned(g, hit), Some(&Op::Load(p)) if p == it.cursor)
        && matches!(definition(g, miss, v), Some(&Op::Load(p)) if p == table)
}

fn reaches(g: &Graph, mut work: Vec<Label>, target: Label, omit_exit: Option<Label>) -> bool {
    let mut seen = vec![false; g.blocks.len()];
    while let Some(at) = work.pop() {
        if at == target {
            return true;
        }
        if std::mem::replace(&mut seen[at], true) {
            continue;
        }
        match g.blocks[at].end {
            End::Branch(_, yes, _) if Some(at) == omit_exit => work.push(yes),
            end => work.extend(end.targets()),
        }
    }
    false
}

fn dominates(g: &Graph, it: Iteration, lookup: Label) -> bool {
    let End::Jump(head) = g.blocks[it.enter].end else {
        return false;
    };
    !reaches(g, vec![0], lookup, Some(head))
}

#[derive(Clone, Copy)]
struct Order {
    table: Slot,
    failure: Comparison,
    iteration: Iteration,
    action: Option<Label>,
}

impl Order {
    fn adjacent(g: &Graph, scan: &Scan) -> Option<Self> {
        let it = scan.iteration;
        let Other::Stream(other) = scan.right else {
            return None;
        };
        let table = scan.left.at.storage;
        if table != other.at.storage
            || g.places[table].mutable
            || !matches!(definition(g, it.enter, it.low), Some(Op::Constant(1)))
            || !full_length(g, it, table)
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
            action: scan.action,
        })
    }

    fn checked(g: &Graph, scan: &Scan) -> Option<Self> {
        let order = Self::adjacent(g, scan)?;
        if order.table >= g.sig.inputs.len()
            || order
                .action
                .is_some_and(|to| !matches!(g.blocks[to].end, End::Fail(_) | End::Return(..)))
        {
            return None;
        }
        Some(order)
    }

    fn holds(self, module: &Module, g: &Graph, at: (Label, usize)) -> bool {
        let End::Jump(head) = g.blocks[self.iteration.enter].end else {
            return false;
        };
        if self
            .action
            .is_some_and(|to| reaches(g, vec![to], head, None))
        {
            return false;
        }
        let mut unchecked = vec![0];
        for (label, block) in g.blocks.iter().enumerate() {
            if let Some(i) = block
                .steps
                .iter()
                .position(|step| crate::regions::invalidates_view(module, g, step, self.table))
            {
                if label == at.0 && i < at.1 {
                    return false;
                }
                unchecked.extend(block.end.targets());
            }
        }
        !reaches(g, unchecked, at.0, Some(head))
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
    module: &Module,
    caller: &Graph,
    at: (Label, usize),
    callee: &Graph,
    inputs: &[Option<Slot>],
    skipped: &mut BTreeSet<Label>,
) {
    let source = super::scan::collect(caller);
    let facts = source
        .values()
        .filter_map(|s| Order::adjacent(caller, s))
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
                && p.holds(module, caller, at)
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
        let full = full_length(g, it, table);
        let start = match definition(g, it.enter, it.low) {
            Some(&Op::Constant(x)) => Some(x),
            _ => None,
        };
        result.insert(
            it.enter,
            Lookup {
                order: order.iteration.enter,
                table,
                unit: s.left.at.unit,
                needle,
                skip,
                exact: s.active == Eq,
                returns_index: full && start == Some(0) && returns_index(g, s, table),
                full,
                start,
            },
        );
    }
    result
}
