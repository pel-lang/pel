use super::{Form, State};
use crate::ir::*;
use crate::tree::{Type, Unit};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn select(
    g: &Graph,
    fresh: &BTreeSet<Value>,
    safe: &BTreeSet<Value>,
) -> BTreeSet<Value> {
    if fresh.is_empty() || g.iterations.is_empty() {
        return BTreeSet::new();
    }
    let loops: BTreeMap<_, _> = g.iterations.iter().map(|&it| (it.enter, it)).collect();
    g.blocks
        .iter()
        .filter_map(|b| {
            let End::Branch(test, enter, _) = b.end else {
                return None;
            };
            let resize = checked_success(b, test)?;
            let Op::Resize(p, n) = resize.op else {
                return None;
            };
            let status = resize.error?;
            let it = *loops.get(&enter)?;
            let Type::Buffer(unit) = g.places[p].ty else {
                return None;
            };
            if !unit.unsigned() || g.root(p) != p || !fresh.contains(&status) {
                return None;
            }
            let [before @ .., new, _, _, _] = b.steps.as_slice() else {
                return None;
            };
            if !matches!(new.op, Op::New(q) if p == q) {
                return None;
            }
            if !covers(g, it, before, p, n) {
                return None;
            }
            body(g, it, p, unit, safe)?;
            Some(status)
        })
        .collect()
}

fn simple_load(g: &Graph, q: Slot) -> bool {
    g.places[q].address.is_none()
        && g.places[q].reborrow.is_none()
        && !g.alternatives.contains_key(&q)
}

fn covers(g: &Graph, it: Iteration, before: &[Step], p: Slot, n: Value) -> bool {
    let [bounds @ .., bind] = g.blocks[it.enter].steps.as_slice() else {
        return false;
    };
    let simple = |s: &Step| {
        s.error.is_none()
            && match s.op {
                Op::Constant(_) | Op::Len(_) => true,
                Op::Load(q) => simple_load(g, q),
                _ => false,
            }
    };
    if !matches!(bind.op, Op::Bind(q, v) if q == it.cursor && v == it.low)
        || !bounds.iter().all(simple)
    {
        return false;
    }
    let mut state = State::default();
    let start = before.iter().rposition(|s| !simple(s)).map_or(0, |i| i + 1);
    for s in &before[start..] {
        state.simple(s);
    }
    let length = state.get(n);
    state.places.insert(p, length.clone());
    for s in bounds {
        state.simple(s);
    }
    state.get(it.low) == Form::lit(0) && state.get(it.high) == length
}

fn body(g: &Graph, it: Iteration, p: Slot, unit: Unit, safe: &BTreeSet<Value>) -> Option<()> {
    let mut loads = BTreeMap::new();
    let mut sources = BTreeSet::new();
    let mut target = None;
    let mut written = false;
    let mut at = it.first;
    let mut seen = BTreeSet::new();
    while at != it.next {
        if !seen.insert(at) {
            return None;
        }
        let b = &g.blocks[at];
        for s in &b.steps {
            if s.error.is_some_and(|v| !safe.contains(&v)) {
                return None;
            }
            match s.op {
                Op::Constant(_) | Op::Len(_) | Op::Fits(_) | Op::Binary(..) | Op::Not(_) => {}
                Op::Load(q) if simple_load(g, q) => {
                    loads.insert(s.value?, q);
                }
                Op::Locate(v, i, access) => {
                    let q = *loads.get(&v)?;
                    if access.write {
                        if q != p
                            || loads.get(&i) != Some(&it.cursor)
                            || access.extent != 1
                            || target.is_some()
                        {
                            return None;
                        }
                        target = Some(s.value?);
                    } else {
                        if g.may_alias(q, p) {
                            return None;
                        }
                        sources.insert(s.value?);
                    }
                }
                Op::Read(place, lane) if sources.contains(&place) && lane.unit.unsigned() => {}
                Op::Write(place, lane, _)
                    if target == Some(place)
                        && lane.unit == unit
                        && lane.offset == 0
                        && !written =>
                {
                    written = true;
                }
                _ => return None,
            }
        }
        at = match b.end {
            End::Jump(to) => to,
            End::Branch(test, to, _) if checked_success(b, test).is_some() => to,
            _ => return None,
        };
    }
    written.then_some(())
}
