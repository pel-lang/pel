use crate::ir::*;
use crate::tree::Type;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Project(usize, usize);

#[derive(Clone, Copy)]
enum Source<'a> {
    Inactive,
    Call(usize, usize, &'a [Actual]),
}

type Returned<'a> = BTreeMap<Slot, Source<'a>>;

#[derive(PartialEq)]
struct Fact {
    formals: BTreeSet<usize>,
    requires: BTreeSet<Project>,
}

#[derive(Default)]
pub(crate) struct Summary {
    facts: BTreeMap<Project, Fact>,
}

fn measure(
    g: &Graph,
    output: usize,
    returned: &Returned<'_>,
    mut ask: impl FnMut(Project) -> Result<BTreeSet<usize>>,
) -> Result<Fact> {
    let mut requires = BTreeSet::new();
    let mut formals = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let ty = g.sig.output.as_ref().unwrap().leaves[output].ty;
    let mut published = false;
    for s in g.blocks.iter().flat_map(|b| &b.steps) {
        let Op::Publish(fields) = &s.op else {
            continue;
        };
        published = true;
        let Payload::Value(v) = fields[output] else {
            unreachable!()
        };
        let mut pending = vec![g.regs[v].from.ok_or("missing return provenance")?];
        while let Some(p) = pending.pop() {
            let root = g.root(p);
            if !visited.insert(root) || g.data == StaticData::Local(root) {
                continue;
            }
            if let Some(&source) = returned.get(&root) {
                if let Source::Call(callee, index, args) = source {
                    let child = Project(callee, index);
                    requires.insert(child);
                    for formal in ask(child)? {
                        pending.push(actual(g, args[formal])?);
                    }
                }
                continue;
            }
            if root >= g.sig.inputs.len() || g.sig.inputs[root].owned() {
                return Err(format!(
                    "line {}: returned view escapes local storage '{}'",
                    s.line, g.places[root].name
                ));
            }
            formals.insert(root);
            if formals.len() > 1 && matches!(ty, Type::View(_, true)) {
                return Err(format!(
                    "line {}: mutable result has different origins across returns",
                    s.line
                ));
            }
        }
    }
    if !published {
        return Err(format!("missing success path for '{}'", g.symbol()));
    }

    Ok(Fact { formals, requires })
}

struct Analysis<'a> {
    module: &'a Module,
    returned: &'a [Returned<'a>],
    solved: Summary,
    stack: Vec<Project>,
}

impl Analysis<'_> {
    fn sources(&mut self, node: Project) -> Result<BTreeSet<usize>> {
        if let Some(solution) = self.solved.facts.get(&node) {
            return Ok(solution.formals.clone());
        }
        let Project(id, output) = node;
        let graph = &self.module.graphs[id];
        if self.stack.contains(&node) || self.stack.len() >= 256 {
            return Err(format!(
                "cannot infer a finite return loan for '{}'",
                graph.symbol()
            ));
        }
        self.stack.push(node);
        let calls = &self.returned[id];
        let fact = measure(graph, output, calls, |child| self.sources(child))?;
        self.stack.pop();
        let answer = fact.formals.clone();
        self.solved.facts.insert(node, fact);
        Ok(answer)
    }
}

fn actual(g: &Graph, arg: Actual) -> Result<Slot> {
    match arg {
        Actual::Value(v) => g.regs[v]
            .from
            .ok_or_else(|| "missing argument provenance".to_string()),
        Actual::Edit(p) => Ok(p),
        Actual::Transfer(_) => Err("a callee cannot return a loan from transferred storage".into()),
        Actual::Out(_) => Err("output storage cannot originate an argument".into()),
    }
}

fn calls<'a>(module: &Module, g: &'a Graph) -> Result<Returned<'a>> {
    let mut calls = BTreeMap::new();
    for s in g.blocks.iter().flat_map(|b| &b.steps) {
        if let Op::Vacant(p) = s.op {
            calls.insert(p, Source::Inactive);
        } else if let Op::Call(id, args) = &s.op {
            let (inputs, dests) = args.split_at(module.graphs[*id].sig.inputs.len());
            for (index, item) in dests.iter().enumerate() {
                let Actual::Out(p) = item else {
                    return Err("expected return storage".into());
                };
                if matches!(g.places[*p].ty, Type::View(..)) {
                    calls.insert(*p, Source::Call(*id, index, inputs));
                }
            }
        }
    }

    Ok(calls)
}

fn loans(g: &Graph) -> impl Iterator<Item = usize> + '_ {
    g.sig
        .output
        .iter()
        .flat_map(|layout| layout.leaves.iter().enumerate())
        .filter_map(|(i, leaf)| matches!(leaf.ty, Type::View(..)).then_some(i))
}

struct Link {
    slot: Slot,
    origins: Vec<Origin>,
}

impl Link {
    fn install(self, g: &mut Graph) {
        if let [origin] = self.origins.as_slice() {
            let to = &mut g.places[self.slot];
            to.parent = Some(origin.parent);
            to.reborrow = origin.via;
        } else {
            let mut choices = BTreeSet::new();
            for origin in self.origins {
                if let Some(parents) = g.alternatives.get(&g.root(origin.parent)) {
                    choices.extend(parents.iter().copied());
                } else {
                    choices.insert(origin);
                }
            }
            g.alternatives
                .insert(self.slot, choices.into_iter().collect());
        }
    }
}

impl Summary {
    fn links(&self, g: &Graph, calls: &Returned<'_>) -> Result<Vec<Link>> {
        let mut links = Vec::new();
        for (&p, &source) in calls {
            let Source::Call(callee, index, args) = source else {
                continue;
            };
            let fact = self
                .facts
                .get(&Project(callee, index))
                .ok_or("unknown result source")?;
            if fact.formals.is_empty() {
                continue;
            }
            let mut origins = Vec::new();
            for &formal in &fact.formals {
                let parent = actual(g, args[formal])?;
                if parent >= p {
                    return Err("borrow ordering cycle".into());
                }
                let via = match args[formal] {
                    Actual::Value(v) => Some(v),
                    _ => None,
                };
                origins.push(Origin { parent, via });
            }
            links.push(Link { slot: p, origins });
        }
        Ok(links)
    }

    pub fn reconnect(&self, m: &Module, id: usize, g: &mut Graph) -> Result<()> {
        let returned = calls(m, g)?;
        for i in loans(g) {
            let candidate = measure(g, i, &returned, |child| {
                self.facts
                    .get(&child)
                    .map(|f| f.formals.clone())
                    .ok_or_else(|| "new result dependency".into())
            })?;
            if self.facts.get(&Project(id, i)) != Some(&candidate) {
                return Err("result provenance changed".into());
            }
        }
        let updates = self.links(g, &returned)?;
        for link in updates {
            link.install(g);
        }
        Ok(())
    }
}

pub(crate) fn analyze(module: &mut Module) -> Result<Summary> {
    let returned = module
        .graphs
        .iter()
        .map(|g| calls(module, g))
        .collect::<Result<Vec<_>>>()?;
    let mut origin = Analysis {
        module,
        returned: &returned,
        solved: Summary::default(),
        stack: Vec::new(),
    };
    for (id, g) in module.graphs.iter().enumerate() {
        for i in loans(g) {
            origin.sources(Project(id, i))?;
        }
    }
    let summary = origin.solved;
    let updates = returned
        .iter()
        .zip(&module.graphs)
        .map(|(calls, g)| summary.links(g, calls))
        .collect::<Result<Vec<_>>>()?;
    for (graph, links) in module.graphs.iter_mut().zip(updates) {
        for link in links {
            link.install(graph);
        }
    }
    Ok(summary)
}

pub fn connect(module: &mut Module) -> Result<()> {
    analyze(module).map(|_| ())
}
