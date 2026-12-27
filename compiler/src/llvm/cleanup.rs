use super::abi::{Parameters, Plan};
use crate::ir::*;
use crate::storage::Memory;
use crate::tree::Type;
use std::collections::BTreeMap;
use std::ops::Range;

#[cfg(test)]
mod checks;

const DESCRIPTOR: usize = 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Location {
    Formal(usize, usize),
    Frame(Slot, usize),
    Local,
}

impl Location {
    fn follows(self, other: Self) -> bool {
        match (self, other) {
            (Self::Local, Self::Local) => true,
            (Self::Frame(x, j), Self::Frame(y, i)) | (Self::Formal(x, j), Self::Formal(y, i)) => {
                x == y && j == i + DESCRIPTOR
            }
            _ => false,
        }
    }
}

fn location(parameters: &Parameters, plan: &Plan, p: Slot) -> Location {
    if let Some(&Some((arg, offset))) = parameters.locations.get(p) {
        Location::Formal(arg, offset)
    } else if let Some(&(var, offset)) = plan.fields.get(&p) {
        Location::Frame(var, offset)
    } else {
        Location::Local
    }
}

struct Groups(Vec<Slot>);

impl Groups {
    fn map(g: &Graph, memory: &Memory, parameters: &Parameters, plan: &mut Plan) -> Self {
        let n = g.places.len();
        let mut edges = vec![0isize; n];
        let obligations = &g.obligations;
        for span in obligations
            .exits
            .values()
            .flatten()
            .chain(obligations.local.values().flatten().map(|(_, span)| span))
        {
            edges[span.start] += 1;
            edges[span.end - 1] -= 1;
        }
        let compatible = |p: Slot, q: Slot, plan: &Plan| {
            let Type::Buffer(a) = g.places[p].ty else {
                return false;
            };
            let Type::Buffer(b) = g.places[q].ty else {
                return false;
            };
            memory.managed(a) == memory.managed(b)
                && location(parameters, plan, q).follows(location(parameters, plan, p))
        };
        let mut next = vec![0; n];
        let mut level = 0;
        let mut first = 0;
        for (p, delta) in edges.into_iter().enumerate() {
            level += delta;
            if level > 0 && compatible(p, p + 1, plan) {
                continue;
            }
            next[first..=p].fill(p + 1);
            if first < p && location(parameters, plan, first) == Location::Local {
                plan.storage.insert(first, (p + 1 - first) * DESCRIPTOR);
                for i in first..=p {
                    plan.fields.insert(i, (first, (i - first) * DESCRIPTOR));
                }
            }
            first = p + 1;
        }
        Self(next)
    }

    fn split(&self, mut span: Range<Slot>) -> impl Iterator<Item = Range<Slot>> + '_ {
        std::iter::from_fn(move || {
            if span.is_empty() {
                return None;
            }
            let start = span.start;
            span.start = self.0[start].min(span.end);
            Some(start..span.start)
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Edge {
    pub id: usize,
    pub count: usize,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Source {
    Block(Label),
    Tail(usize),
}

#[derive(Debug)]
pub(super) struct Tail {
    pub first: Slot,
    pub next: Option<Edge>,
    pub paths: Vec<(Source, usize)>,
}

#[derive(Default)]
pub(super) struct Cleanup {
    pub locals: BTreeMap<(Label, usize), Vec<Range<Slot>>>,
    pub exits: BTreeMap<Label, Edge>,
    pub tails: Vec<Tail>,
}

impl Cleanup {
    pub fn new(g: &Graph, memory: &Memory, parameters: &Parameters, plan: &mut Plan) -> Self {
        let mut result = Self::default();
        if g.obligations.exits.is_empty() && g.obligations.local.is_empty() {
            return result;
        }
        let groups = Groups::map(g, memory, parameters, plan);
        for (&block, releases) in &g.obligations.local {
            for (at, span) in releases {
                result
                    .locals
                    .insert((block, *at), groups.split(span.clone()).collect());
            }
        }
        let mut known = BTreeMap::new();
        for (&block, ranges) in &g.obligations.exits {
            let mut next: Option<Edge> = None;
            for run in ranges.iter().flat_map(|span| groups.split(span.clone())) {
                let first = run.start;
                let id = *known.entry((first, next)).or_insert_with(|| {
                    let id = result.tails.len();
                    if let Some(edge) = next {
                        result.tails[edge.id]
                            .paths
                            .push((Source::Tail(id), edge.count));
                    }
                    result.tails.push(Tail {
                        first,
                        next,
                        paths: Vec::new(),
                    });
                    id
                });
                next = Some(Edge {
                    id,
                    count: run.len(),
                });
            }
            if let Some(edge) = next {
                result.tails[edge.id]
                    .paths
                    .push((Source::Block(block), edge.count));
                result.exits.insert(block, edge);
            }
        }
        result
    }
}
