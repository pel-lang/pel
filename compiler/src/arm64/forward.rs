use super::machine::{Body, Inst};
use crate::ir::{Actual, End, Graph, Label, Module, Op, Payload, Slot, Step, Value};
use crate::layout::Layout;
use crate::tree::Type;
use std::collections::{BTreeMap, BTreeSet};

fn loaded(step: &Step, slot: Slot, value: Value) -> bool {
    matches!(step.op, Op::Load(p) if p == slot) && step.value == Some(value) && step.error.is_none()
}

pub(super) fn source_target(g: &Graph, (block, step): (Label, usize)) -> Option<usize> {
    let Op::Call(id, _) = g.blocks.get(block)?.steps.get(step)?.op else {
        return None;
    };
    Some(id)
}

fn target(module: &Module, g: &Graph) -> Option<usize> {
    let [block] = g.blocks.as_slice() else {
        return None;
    };
    let End::Return(value, error) = block.end else {
        return None;
    };
    let sig = &g.sig;
    if !g.cleanup.is_empty()
        || block.unwind.is_some()
        || sig.cleanup.is_some()
        || sig.inputs.len() != sig.by_address.len()
    {
        return None;
    }
    let count = sig.by_address.iter().filter(|&&a| !a).count();
    let (loads, rest) = block.steps.split_at_checked(count)?;
    let (call, result) = rest.split_first()?;
    let Op::Call(id, args) = &call.op else {
        return None;
    };
    let other = &module.graphs[*id].sig;
    if sig.parameters != other.parameters
        || sig.inputs != other.inputs
        || sig.by_address != other.by_address
        || sig.output != other.output
        || sig.result != other.result
        || sig.effects != other.effects
        || other.cleanup.is_some()
        || call.value != value
        || call.error != error
    {
        return None;
    }
    let (inputs, outputs) = args.split_at_checked(sig.inputs.len())?;
    let mut loads = loads.iter();
    for (i, arg) in inputs.iter().enumerate() {
        match *arg {
            Actual::Edit(p) if sig.by_address[i] && p == i => {}
            Actual::Value(v) if !sig.by_address[i] && loaded(loads.next()?, i, v) => {}
            _ => return None,
        }
    }
    let Some(layout) = &sig.output else {
        return (outputs.is_empty()
            && result.is_empty()
            && value.is_some() == sig.result.value().is_some()
            && error.is_some() == sig.result.fails())
        .then_some(*id);
    };
    if value.is_some() || error.is_some() || sig.result.fails() {
        return None;
    }
    published(g, layout, outputs, result).then_some(*id)
}

fn published(g: &Graph, layout: &Layout, outputs: &[Actual], result: &[Step]) -> bool {
    let [reads @ .., publish] = result else {
        return false;
    };
    let Op::Publish(fields) = &publish.op else {
        return false;
    };
    if publish.value.is_some()
        || publish.error.is_some()
        || outputs.is_empty()
        || outputs.len() != layout.leaves.len()
        || reads.len() != outputs.len()
        || fields.len() != outputs.len()
        || g.places.len() < g.sig.inputs.len() + layout.groups.len() + outputs.len()
    {
        return false;
    }
    let first = g.places.len() - outputs.len();
    let root = first - layout.groups.len();
    let record = matches!(layout.ty, Type::Record(..));
    if record && g.places[root].ty != layout.ty {
        return false;
    }
    for (i, field) in fields.iter().enumerate() {
        let (Actual::Out(p), Payload::Value(v)) = (outputs[i], *field) else {
            return false;
        };
        let slot = &g.places[first + i];
        if p != first + i
            || slot.home != record.then_some((root, i))
            || slot.address.is_some()
            || slot.ty != layout.leaves[i].ty
            || !(slot.ty.scalar() || matches!(slot.ty, Type::View(..)))
            || !loaded(&reads[i], p, v)
        {
            return false;
        }
    }
    true
}

fn aliases<'a>(
    module: &'a Module,
    ids: &[usize],
    keep: impl Fn(&str) -> bool,
) -> BTreeMap<&'a str, &'a str> {
    let entry = module.entry("main");
    let mut private = vec![false; module.graphs.len()];
    let mut callers = vec![Vec::new(); module.graphs.len()];
    let mut pending = vec![0; module.graphs.len()];
    let mut ready = Vec::new();
    for &id in ids {
        let g = &module.graphs[id];
        private[id] = !g.sig.public
            && g.interface.is_none()
            && g.workers.is_none()
            && g.contract.selected.is_none()
            && g.contract.pre.is_empty()
            && g.contract.post.is_empty()
            && g.retained_entry().is_none()
            && !keep(g.symbol());
        for child in g.calls() {
            callers[child].push(id);
            pending[id] += 1;
        }
        if pending[id] == 0 {
            ready.push(id);
        }
    }
    let mut aliases = BTreeMap::new();
    while let Some(id) = ready.pop() {
        for &parent in &callers[id] {
            pending[parent] -= 1;
            if pending[parent] == 0 {
                ready.push(parent);
            }
        }
        if Some(id) == entry
            || !private[id]
            || callers[id].is_empty()
            || callers[id].iter().any(|&p| !private[p])
        {
            continue;
        }
        let g = &module.graphs[id];
        if let Some(next) = target(module, g).filter(|&n| private[n]) {
            let name = module.graphs[next].symbol();
            aliases.insert(g.symbol(), aliases.get(name).copied().unwrap_or(name));
        }
    }
    aliases
}

pub(super) fn run(
    module: &Module,
    ids: &mut Vec<usize>,
    bodies: &mut Vec<Body>,
    keep: impl Fn(&str) -> bool,
    inlined: &mut BTreeSet<String>,
) {
    let aliases = aliases(module, ids, keep);
    if aliases.is_empty() {
        return;
    }
    let mut replacements = Vec::new();
    for (&id, body) in ids.iter().zip(bodies.iter_mut()) {
        for op in body.blocks.iter_mut().flat_map(|b| &mut b.ops) {
            let Inst::Call(name, .., site) = op else {
                continue;
            };
            let Some(&target) = aliases.get(name.as_str()) else {
                continue;
            };
            let Some(source) = site.and_then(|at| source_target(&module.graphs[id], at)) else {
                return;
            };
            if module.graphs[source].symbol() != name {
                return;
            }
            replacements.push((name, target));
        }
    }
    for (name, target) in replacements {
        *name = target.to_owned();
    }
    ids.retain(|&id| !aliases.contains_key(module.graphs[id].symbol()));
    bodies.retain(|b| !aliases.contains_key(b.name.as_str()));
    inlined.extend(aliases.keys().map(|&name| name.to_owned()));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build;

    const SOURCE: &str = "
        fn take_first(a:usize,b:usize)->usize with alloc { return a; }
        fn relay(x:usize,y:usize)->usize with alloc { return take_first(x,y); }
        fn main()->error with alloc { return relay(0,1); }
    ";

    fn selected(m: &Module) -> BTreeMap<&str, &str> {
        aliases(m, &(0..m.graphs.len()).collect::<Vec<_>>(), |_| false)
    }

    #[test]
    fn only_a_private_identity_edge_can_disappear() {
        let module = build(SOURCE).unwrap();
        assert_eq!(selected(&module)["pel_local.relay"], "pel_local.take_first");
        for source in [
            SOURCE.replace("x,y", "y,x"),
            SOURCE.replace("x,y", "x,x"),
            SOURCE.replace("x,y", "x+1,y"),
            SOURCE.replace("a:usize", "a:&usize"),
            format!("{SOURCE} pub fn exposed()->usize with alloc {{return relay(1,2);}}"),
            SOURCE.replace("return take_first(x,y);", "return take_first(x,y)+1;"),
            SOURCE.replace("return a;", "return relay(a,b);"),
            SOURCE.replace("take_first(x,y)", "relay(x,y)"),
            SOURCE.replace("fn relay", "pub fn relay"),
            SOURCE.replace("fn take_first", "pub fn take_first"),
            SOURCE.replace(" with alloc", ""),
            SOURCE.replace(
                "with alloc { return take_first",
                "with alloc requires x<=y { return take_first",
            ),
            SOURCE.replace(
                "with alloc { return a;",
                "with alloc ensures result==b { return a;",
            ),
            SOURCE.replace("with alloc { return a;", "{ return a;"),
        ] {
            let m = build(&source).unwrap_or_else(|e| panic!("{source}: {e}"));
            assert!(selected(&m).is_empty(), "{source}");
        }
    }

    #[test]
    fn untracked_calls_prevent_removing_their_target() {
        let m = build(SOURCE).unwrap();
        let root = m.entry("main").unwrap();
        let at = m.graphs[root].blocks[0]
            .steps
            .iter()
            .position(|s| matches!(s.op, Op::Call(..)))
            .unwrap();
        for stale in [None, Some((0, 0)), Some((0, at + 1))] {
            let mut ids = (0..m.graphs.len()).collect::<Vec<_>>();
            let mut bodies = m
                .graphs
                .iter()
                .map(|g| Body::new(g.symbol(), false))
                .collect::<Vec<_>>();
            for site in [Some((0, at)), stale] {
                bodies[root].call_at("pel_local.relay", vec![], &[], 0, site);
            }
            let original = bodies.clone();
            let mut inlined = BTreeSet::new();
            run(&m, &mut ids, &mut bodies, |_| false, &mut inlined);
            assert_eq!(bodies, original);
            assert_eq!(ids.len(), m.graphs.len());
            assert!(inlined.is_empty());
        }
    }

    #[test]
    fn fresh_products_need_distinct_slots_and_unchanged_field_order() {
        let mut m = build(
            "
            struct Pair { left:usize, right:usize }
            fn pair(x:usize,y:usize)->Pair with alloc {return Pair{left:x,right:y};}
            fn relay(x:usize,y:usize)->Pair with alloc {return pair(x,y);}
            fn main()->error with alloc {let p=relay(0,1);return p.left;}
        ",
        )
        .unwrap();
        let id = m
            .graphs
            .iter()
            .position(|g| g.symbol() == "pel_local.relay")
            .unwrap();
        assert_eq!(selected(&m)["pel_local.relay"], "pel_local.pair");
        let swap = |m: &mut Module| {
            let last = m.graphs[id].blocks[0].steps.last_mut().unwrap();
            let Op::Publish(fields) = &mut last.op else {
                panic!()
            };
            fields.swap(0, 1);
        };
        swap(&mut m);
        assert!(selected(&m).is_empty());
        swap(&mut m);
        let Op::Call(_, args) = &mut m.graphs[id].blocks[0].steps[2].op else {
            panic!()
        };
        args[3] = args[2];
        assert!(selected(&m).is_empty());
    }
}
