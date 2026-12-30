use super::relation::comparisons;
use super::{derive, under, Atom, Form, State};
use crate::contracts::{Node, Term};
use crate::ir::{Actual, Block, End, Graph, Module, Op, Payload, Step};
use crate::tree::{Binary, ResultType, Type};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Default)]
pub(super) struct Obligations {
    goals: Vec<Form>,
    exits: usize,
}

#[derive(Default)]
pub(super) struct Results {
    returns: BTreeMap<usize, Vec<Form>>,
    success: BTreeMap<usize, Vec<Form>>,
}

pub(super) fn candidates(g: &Graph, clause: &Term, positive: bool, out: &mut Vec<Form>) {
    match &clause.node {
        Node::Binary(Binary::And | Binary::Or, a, b) => {
            candidates(g, a, positive, out);
            candidates(g, b, positive, out);
        }
        Node::Not(f) => candidates(g, f, !positive, out),
        _ => {
            for (_, condition) in comparisons(g, clause).into_iter().flatten() {
                out.extend(condition.facts(positive));
            }
        }
    }
}

impl Obligations {
    fn proposed(g: &Graph) -> Option<Self> {
        if g.sig.public
            || g.interface.is_some()
            || g.contract.post.is_empty()
            || !matches!(
                g.sig.result,
                ResultType::Value(Type::Number(_) | Type::View(..))
            )
        {
            return None;
        }
        let mut goals = Vec::new();
        for term in &g.contract.post {
            candidates(g, term, true, &mut goals);
        }
        goals.retain(|f| f.factors.contains_key(&Atom::Result));
        goals.sort_unstable();
        goals.dedup();
        let exits = g
            .blocks
            .iter()
            .filter(|b| matches!(b.end, End::Return(..)))
            .count();
        (!goals.is_empty() && exits > 0).then_some(Self { goals, exits })
    }

    pub(super) fn observe(&mut self, state: &State, block: &Block) {
        if self.goals.is_empty() {
            return;
        }
        let value = match block.end {
            End::Return(Some(value), None) => value,
            End::Return(None, None) => match block.steps.last().map(|s| &s.op) {
                Some(Op::Publish(values)) => match values.as_slice() {
                    [Payload::Value(v)] => *v,
                    _ => return,
                },
                _ => return,
            },
            _ => return,
        };
        self.exits -= 1;
        let result = state.get(value);
        self.goals.retain(|f| {
            f.instantiate(&result, |i| Some(Form::argument(Atom::Input(i))))
                .is_some_and(|goal| derive(&state.facts, &goal).is_some())
        });
    }
}

impl Results {
    pub(super) fn collect(module: &Module) -> Self {
        let mut pending = module
            .graphs
            .iter()
            .enumerate()
            .filter_map(|(id, g)| Some((id, Obligations::proposed(g)?)))
            .collect::<BTreeMap<_, _>>();
        let mut uses = BTreeMap::<_, Vec<_>>::new();
        let mut count = BTreeMap::new();
        let mut ready = VecDeque::new();
        for &id in pending.keys() {
            let mut n = 0;
            for target in module.graphs[id]
                .calls()
                .filter(|t| pending.contains_key(t))
            {
                uses.entry(target).or_default().push(id);
                n += 1;
            }
            if n == 0 {
                ready.push_back(id);
            } else {
                count.insert(id, n);
            }
        }
        let mut known = Self {
            returns: pending.keys().map(|&id| (id, Vec::new())).collect(),
            ..Self::default()
        };
        while let Some(id) = ready.pop_front() {
            let request = pending.remove(&id).unwrap();
            let analysis = under(&module.graphs[id], Vec::new(), &known, request);
            let result = analysis.results;
            if result.exits == 0 && !result.goals.is_empty() {
                known.returns.insert(id, result.goals);
            }
            for &caller in uses.get(&id).into_iter().flatten() {
                let n = count.get_mut(&caller).unwrap();
                *n -= 1;
                if *n == 0 {
                    ready.push_back(caller);
                }
            }
        }
        known
    }

    pub(super) fn update(&mut self, module: &Module, changed: &mut BTreeSet<usize>) {
        if !changed.iter().any(|id| {
            self.returns.contains_key(id) || Obligations::proposed(&module.graphs[*id]).is_some()
        }) {
            return;
        }
        let next = Self::collect(module);
        if next.returns != self.returns {
            for (i, g) in module.graphs.iter().enumerate() {
                if g.calls()
                    .any(|id| self.returns.get(&id) != next.returns.get(&id))
                {
                    changed.insert(i);
                }
            }
            *self = next;
        }
    }

    pub(super) fn with_success(
        &self,
        module: &Module,
        coverage: &BTreeMap<usize, crate::contracts::Coverage>,
    ) -> Self {
        let mut success = BTreeMap::new();
        for (&id, checks) in coverage {
            let facts = super::exits::shared(&module.graphs[id], checks);
            if !facts.is_empty() {
                success.insert(id, facts);
            }
        }
        Self {
            returns: self.returns.clone(),
            success,
        }
    }

    pub(super) fn useful(&self, caller: &Graph) -> bool {
        !self.success.is_empty()
            && caller
                .calls()
                .any(|target| self.success.contains_key(&target))
    }

    pub(super) fn apply(&self, step: &Step, state: &mut State) {
        let Op::Call(target, args) = &step.op else {
            return;
        };
        let map = if step.error.is_some() {
            &self.success
        } else {
            &self.returns
        };
        let Some(facts) = map.get(target) else {
            return;
        };
        if facts.is_empty() {
            return;
        }
        let result = match (step.value, args.last()) {
            (Some(v), _) => state.get(v),
            (None, _) if step.error.is_some() => Form::lit(0),
            (None, Some(Actual::Out(p))) => {
                let value = Form::argument(Atom::Returned(*p));
                state.places.insert(*p, value.clone());
                value
            }
            _ => return,
        };
        for fact in facts {
            if let Some(bound) = fact.instantiate(&result, |i| match args.get(i)? {
                Actual::Value(a) => Some(state.get(*a)),
                _ => None,
            }) {
                state.bound(bound);
            }
        }
    }
}
