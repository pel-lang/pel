use super::context::Context;
use super::{under, Form, Obligations, Plan, Results, State};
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
    sites: BTreeMap<(Label, usize), Context>,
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
    pub(super) fn observe(&mut self, g: &Graph, at: (Label, usize), s: &Step, state: &State) {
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
                if let Some(context) = Context::capture(g, state, *to, args) {
                    self.flow.sites.insert(at, context);
                }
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
    pub overwrites: BTreeSet<Value>,
    pub inferred: BTreeSet<Value>,
    flow: Flow,
    refinable: bool,
}

impl Choices {
    fn compile(g: &Graph, known: &Results) -> Self {
        Self::from_plan(g, under(g, Vec::new(), known, Obligations::default()))
    }

    fn from_plan(g: &Graph, p: Plan) -> Self {
        let refinable = p.decisions.iter().any(|d| {
            !d.justified()
                || d.quotient.is_none()
                    && g.blocks[d.block].steps.iter().any(|s| {
                        s.error == Some(d.status)
                            && matches!(
                                s.op,
                                Op::Binary(crate::tree::Binary::Div | crate::tree::Binary::Mod, ..)
                            )
                    })
        });
        let removed = p.removable();
        let overwrites = super::overwrite::select(g, &p.fresh, &removed);
        Self {
            refinable,
            removed,
            overwrites,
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

    fn specialized(
        &self,
        at: (Label, usize),
        id: usize,
        g: &Graph,
        base: &Self,
        known: &Results,
    ) -> Option<Self> {
        if !base.refinable || g.sig.public || g.interface.is_some() {
            return None;
        }
        let facts = self.flow.sites.get(&at)?.project(id, g);
        if facts.is_empty() {
            return None;
        }
        let mut result = Self::from_plan(g, under(g, facts, known, Obligations::default()));
        if result.removed.len() <= base.removed.len()
            && result.quotients.len() <= base.quotients.len()
            && result.slices.len() <= base.slices.len()
        {
            return None;
        }
        result.inferred.clone_from(&base.inferred);
        Some(result)
    }

    pub fn fresh(&self, status: Value) -> bool {
        self.local.contains(&status) || self.inferred.contains(&status)
    }
}

pub(crate) struct Selection {
    pub bodies: Vec<Choices>,
    inputs: BTreeSet<Input>,
    known: Results,
    enabled: bool,
}

pub(crate) struct Checked<'a> {
    base: &'a Selection,
    changes: BTreeMap<usize, Choices>,
    known: Results,
}

impl Checked<'_> {
    pub(crate) fn body(&self, id: usize) -> &Choices {
        self.changes.get(&id).unwrap_or(&self.base.bodies[id])
    }

    pub(crate) fn specialized(
        &self,
        module: &Module,
        caller: usize,
        at: (Label, usize),
        id: usize,
    ) -> Option<Choices> {
        self.body(caller)
            .specialized(at, id, &module.graphs[id], self.body(id), &self.known)
    }
}

impl Selection {
    pub fn new(module: &Module, enabled: bool) -> Self {
        let known = if enabled {
            Results::collect(module)
        } else {
            Results::default()
        };
        let bodies = module
            .graphs
            .iter()
            .map(|g| {
                if enabled {
                    Choices::compile(g, &known)
                } else {
                    Choices::default()
                }
            })
            .collect();
        let mut result = Self {
            bodies,
            known,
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

    pub(crate) fn checked(
        &self,
        module: &Module,
        coverage: &BTreeMap<usize, crate::contracts::Coverage>,
    ) -> Checked<'_> {
        let known = self.known.with_success(module, coverage);
        let mut changes = BTreeMap::new();
        for &id in coverage.keys() {
            let g = &module.graphs[id];
            if known.useful(g) {
                let mut body = Choices::compile(g, &known);
                body.inferred.clone_from(&self.bodies[id].inferred);
                changes.insert(id, body);
            }
        }
        Checked {
            base: self,
            changes,
            known,
        }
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
        self.known.update(module, &mut dirty);
        let mut modified = false;
        for &id in &dirty {
            let body = Choices::compile(&module.graphs[id], &self.known);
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
        for &id in &dirty {
            self.refresh(id);
        }
        dirty
    }
}
