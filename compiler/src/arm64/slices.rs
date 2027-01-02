use super::machine::{Body, Expr, Inst, Var};
use super::trials::{Comparison, Trials};
use crate::calling::{Argument, Parameters};
use crate::ir::{checked_success, Actual, End, Graph, Label, Module, Op, Slot, Step, Value};
use crate::range::Choices;
use crate::tree::Type;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Fresh {
    pub pointer: usize,
    pub length: usize,
    pub width: usize,
}

#[derive(Default)]
pub(super) struct Shape {
    equal: BTreeMap<usize, usize>,
    zeroed: BTreeMap<usize, usize>,
}

impl Shape {
    fn intersect(&mut self, other: &Self) {
        self.equal.retain(|p, n| other.equal.get(p) == Some(n));
        self.zeroed.retain(|p, w| other.zeroed.get(p) == Some(w));
    }

    pub(super) fn apply(&self, image: &mut super::Object, b: &mut Body, trials: &mut Trials<'_>) {
        if b.public
            || b.blocks
                .iter()
                .any(|block| block.end.targets().any(|i| i == 0))
        {
            return;
        }
        let mut trial = b.clone();
        for (&slot, &same) in &self.equal {
            if let (Some(dest), Some(src)) = (b.params[slot], b.params[same]) {
                trial.params[slot] = None;
                trial.blocks[0]
                    .ops
                    .insert(0, Inst::Set(dest, Expr::Copy(Var(src))));
            }
        }
        for (&pointer, &width) in &self.zeroed {
            let length = self
                .equal
                .get(&(pointer + 1))
                .copied()
                .unwrap_or(pointer + 1);
            trial.fresh.push(Fresh {
                pointer,
                length,
                width,
            });
        }
        if self.equal.is_empty() || trials.accepts(image, Comparison::Slice, b, &trial) {
            *b = trial;
        }
    }
}

fn transparent(steps: &[Step]) -> bool {
    steps.iter().all(|s| {
        matches!(
            s.op,
            Op::Constant(_) | Op::Binary(..) | Op::LocalArray(..) | Op::Load(_) | Op::Len(_)
        )
    })
}

fn load(steps: &[Step], value: Value) -> Option<Slot> {
    let Op::Load(p) = steps.iter().find(|s| s.value == Some(value))?.op else {
        return None;
    };
    Some(p)
}

struct Allocation {
    source: Option<Slot>,
    zeroed: bool,
}

fn allocations(
    g: &Graph,
    choices: &Choices,
    hooks: bool,
    from: &[Vec<Label>],
    mut next: Label,
) -> Option<BTreeMap<Slot, Allocation>> {
    let mut buffers = BTreeMap::new();
    while next != 0 && buffers.len() < 8 {
        let [pred] = from[next][..] else { break };
        let b = &g.blocks[pred];
        let End::Branch(test, yes, _) = b.end else {
            break;
        };
        if yes != next {
            break;
        }
        let Some(step) = checked_success(b, test) else {
            break;
        };
        let Op::Resize(p, n) = step.op else { break };
        let [prefix @ .., open, _, _, _] = b.steps.as_slice() else {
            break;
        };
        let place = &g.places[p];
        if !matches!(open.op,Op::New(slot) if slot==p)
            || p < g.sig.inputs.len()
            || place.address.is_some()
            || place.parent.is_some()
            || place.home.is_some()
            || place.reborrow.is_some()
            || !matches!(place.ty, Type::Buffer(_))
            || !transparent(prefix)
        {
            break;
        }
        let source = prefix.iter().find(|s| s.value == Some(n)).and_then(|s| {
            let Op::Len(view) = s.op else { return None };
            let q = load(prefix, view)?;
            let ty = *g.sig.inputs.get(q)?;
            (!hooks || !g.sig.by_address[q] && matches!(ty, Type::View(..))).then_some(q)
        });
        let status = step.error?;
        let zeroed = (!hooks || buffers.is_empty())
            && choices.fresh(status)
            && !choices.overwrites.contains(&status);
        if buffers.insert(p, Allocation { source, zeroed }).is_some() {
            return None;
        }
        next = pred;
    }
    (!buffers.is_empty()).then_some(buffers)
}

fn site(
    steps: &[Step],
    args: &[Actual],
    inputs: &[Type],
    buffers: &BTreeMap<Slot, Allocation>,
) -> Option<Shape> {
    if !transparent(steps) || args.len() != inputs.len() {
        return None;
    }
    let mut shape = Shape::default();
    let mut owners = BTreeSet::new();
    let mut names = BTreeMap::new();
    let mut base = 0;
    for (arg, ty) in args.iter().zip(inputs) {
        if let Type::View(unit, mutable) = *ty {
            let Actual::Value(v) = *arg else { return None };
            let slot = load(steps, v)?;
            if !owners.insert(slot) {
                return None;
            }
            let buffer = buffers.get(&slot);
            let length = buffer.and_then(|b| b.source).unwrap_or(slot);
            let first = *names.entry(length).or_insert(base + 1);
            if first != base + 1 {
                shape.equal.insert(base + 1, first);
            }
            if mutable && unit.value_type().scalar() && buffer.is_some_and(|b| b.zeroed) {
                shape.zeroed.insert(base, unit.width());
            }
            base += 1;
        }
        base += 1;
    }
    Some(shape)
}

fn eligible(g: &Graph, params: &Parameters) -> bool {
    !g.sig.public
        && g.interface.is_none()
        && g.contract.selected.is_none()
        && g.workers.is_none()
        && !g.sig.by_address.contains(&true)
        && g.sig
            .inputs
            .iter()
            .any(|t| matches!(t, Type::View(_, true)))
        && g.sig
            .inputs
            .iter()
            .all(|t| t.scalar() || matches!(t, Type::View(..)))
        && params.inputs.len() == g.sig.inputs.len()
        && params
            .inputs
            .iter()
            .enumerate()
            .all(|(i, p)| matches!(p,Argument::Field(j) if *j==i))
}

pub(super) fn collect<'a, 'b>(
    module: &'a Module,
    params: &[Parameters],
    hooks: bool,
    choices: impl Fn(usize) -> &'b Choices,
) -> BTreeMap<&'a str, Shape> {
    let mut shapes = BTreeMap::<_, Shape>::new();
    let mut candidates = module
        .graphs
        .iter()
        .zip(params)
        .map(|(g, p)| eligible(g, p))
        .collect::<Vec<_>>();
    for id in module.graphs.iter().filter_map(|g| g.workers).flatten() {
        candidates[id] = false;
    }
    for (i, g) in module.graphs.iter().enumerate() {
        if !g.calls().any(|id| candidates[id]) {
            continue;
        }
        let mut from = vec![Vec::new(); g.blocks.len()];
        for (k, b) in g.blocks.iter().enumerate() {
            match b.end {
                End::Branch(_, yes, no) => {
                    from[yes].push(k);
                    from[no].push(k);
                }
                End::Jump(j) => from[j].push(k),
                _ => {}
            }
        }
        for (k, b) in g.blocks.iter().enumerate() {
            for (j, s) in b.steps.iter().enumerate() {
                let Op::Call(id, args) = &s.op else { continue };
                if !candidates[*id] {
                    continue;
                }
                let target = &module.graphs[*id];
                let actual = allocations(g, choices(i), hooks, &from, k)
                    .and_then(|buffers| site(&b.steps[..j], args, &target.sig.inputs, &buffers))
                    .unwrap_or_default();
                shapes
                    .entry(target.symbol())
                    .and_modify(|s| s.intersect(&actual))
                    .or_insert(actual);
            }
        }
    }
    shapes.retain(|_, s| !s.equal.is_empty() || !s.zeroed.is_empty());
    shapes
}
