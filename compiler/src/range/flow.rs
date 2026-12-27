use super::{plan, Form, State};
use crate::ir::*;
use crate::tree::Type;
use std::collections::{BTreeMap, BTreeSet};

type Input = (usize, Slot);

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
enum Origin {
    Empty,
    Input(Slot),
    Unknown,
}

#[derive(Default, Debug)]
pub(super) struct Flow {
    calls: Vec<(Input, Origin)>,
    requests: Vec<(Value, Slot)>,
}

impl State {
    pub(super) fn inputs(&mut self, g: &Graph) {
        if !g.sig.public {
            for (i, ty) in g.sig.inputs.iter().enumerate() {
                if matches!(ty, Type::Buffer(_) | Type::Edit(_)) {
                    self.original.insert(i, i);
                }
            }
        }
    }

    fn source(&self, g: &Graph, p: Slot) -> Origin {
        if let Some(i) = self.original.get(&p) {
            Origin::Input(*i)
        } else if g.places[p].ty.owned() && self.places.get(&p) == Some(&Form::lit(0)) {
            Origin::Empty
        } else {
            Origin::Unknown
        }
    }
}

impl super::Plan {
    pub(super) fn observe(&mut self, g: &Graph, s: &Step, state: &State) {
        match &s.op {
            Op::Resize(p, _) => {
                let status = s.error.unwrap();
                match state.source(g, *p) {
                    Origin::Empty => {
                        self.fresh.insert(status);
                    }
                    Origin::Input(i) => self.flow.requests.push((status, i)),
                    Origin::Unknown => {}
                }
            }
            Op::Call(to, args) => {
                for (i, arg) in args.iter().enumerate() {
                    if let Actual::Edit(p) | Actual::Transfer(p) = arg {
                        if matches!(g.places[*p].ty, Type::Buffer(_) | Type::Edit(_)) {
                            self.flow.calls.push(((*to, i), state.source(g, *p)));
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

pub(crate) enum SliceCheck {
    End,
    Order,
}

#[derive(Default)]
pub(crate) struct Choices {
    pub removed: BTreeSet<Value>,
    pub quotients: BTreeMap<Value, super::Quotient>,
    pub transfers: BTreeMap<Label, super::transfer::Transfer>,
    pub slices: BTreeMap<Value, SliceCheck>,
    pub local: BTreeSet<Value>,
    pub inferred: BTreeSet<Value>,
    flow: Flow,
}

impl Choices {
    fn compile(g: &Graph) -> Self {
        let p = plan(g);
        Self {
            removed: p.removable(),
            quotients: p
                .decisions
                .iter()
                .filter_map(|d| Some((d.status, d.quotient?)))
                .collect(),
            transfers: p.transfers,
            slices: p
                .decisions
                .iter()
                .filter_map(|d| {
                    let [end, order] = d.reasons.as_slice() else {
                        return None;
                    };
                    let remaining = match (d.proved(end), d.proved(order)) {
                        (false, true) => SliceCheck::End,
                        (true, false) => SliceCheck::Order,
                        _ => return None,
                    };
                    Some((d.status, remaining))
                })
                .collect(),
            local: p.fresh,
            inferred: BTreeSet::new(),
            flow: p.flow,
        }
    }

    pub fn fresh(&self, status: Value) -> bool {
        self.local.contains(&status) || self.inferred.contains(&status)
    }
}

pub(crate) struct Selection {
    pub bodies: Vec<Choices>,
    inputs: BTreeSet<Input>,
    enabled: bool,
}

impl Selection {
    pub fn new(module: &Module, enabled: bool) -> Self {
        let bodies = module
            .graphs
            .iter()
            .map(|g| {
                if enabled {
                    Choices::compile(g)
                } else {
                    Choices::default()
                }
            })
            .collect();
        let mut result = Self {
            bodies,
            inputs: BTreeSet::new(),
            enabled,
        };
        if enabled {
            result.inputs = result.propagate(module);
            for i in 0..result.bodies.len() {
                result.refresh(i);
            }
        }
        result
    }

    fn propagate(&self, module: &Module) -> BTreeSet<Input> {
        let mut pending = BTreeMap::<Input, usize>::new();
        let mut uses = BTreeMap::<Input, Vec<Input>>::new();
        for (caller, source) in self.bodies.iter().enumerate() {
            for &(target, origin) in &source.flow.calls {
                if module.graphs[target.0].sig.public {
                    continue;
                }
                let count = pending.entry(target).or_default();
                if origin != Origin::Empty {
                    *count += 1;
                    if let Origin::Input(arg) = origin {
                        uses.entry((caller, arg)).or_default().push(target);
                    }
                }
            }
        }
        let mut ready = pending
            .iter()
            .filter_map(|(&input, &n)| (n == 0).then_some(input))
            .collect::<Vec<_>>();
        let mut known = BTreeSet::new();
        while let Some(input) = ready.pop() {
            known.insert(input);
            if let Some(edges) = uses.get(&input) {
                for target in edges {
                    let left = pending.get_mut(target).unwrap();
                    *left -= 1;
                    if *left == 0 {
                        ready.push(*target);
                    }
                }
            }
        }
        known
    }

    fn refresh(&mut self, id: usize) -> bool {
        let body = &mut self.bodies[id];
        let applied = body
            .flow
            .requests
            .iter()
            .filter_map(|&(status, arg)| self.inputs.contains(&(id, arg)).then_some(status))
            .collect();
        let changed = body.inferred != applied;
        body.inferred = applied;
        changed
    }

    pub fn update(&mut self, module: &Module, changed: &[usize]) -> BTreeSet<usize> {
        let mut dirty = changed.iter().copied().collect::<BTreeSet<_>>();
        if !self.enabled || dirty.is_empty() {
            return dirty;
        }
        let mut modified = false;
        for &id in changed {
            let body = Choices::compile(&module.graphs[id]);
            modified |= body.flow.calls != self.bodies[id].flow.calls;
            self.bodies[id] = body;
        }
        if modified {
            let inputs = self.propagate(module);
            let affected = self
                .inputs
                .symmetric_difference(&inputs)
                .map(|k| k.0)
                .collect::<BTreeSet<_>>();
            self.inputs = inputs;
            for id in affected {
                if self.refresh(id) {
                    dirty.insert(id);
                }
            }
        }
        for &id in changed {
            self.refresh(id);
        }
        dirty
    }
}
