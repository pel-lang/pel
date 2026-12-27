use crate::ir::*;
use crate::tree::Type;
use std::collections::BTreeMap;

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
    formal: Option<usize>,
    requires: std::collections::BTreeSet<Project>,
}

#[derive(Default)]
pub(crate) struct Summary {
    facts: BTreeMap<Project, Fact>,
}

fn measure(
    g: &Graph,
    output: usize,
    returned: &Returned<'_>,
    mut ask: impl FnMut(Project) -> Result<Option<usize>>,
) -> Result<Fact> {
    let mut requires = std::collections::BTreeSet::new();
    let mut previous = None;
    let mut published = false;
    'returns: for s in g.blocks.iter().flat_map(|b| &b.steps) {
        let Op::Publish(fields) = &s.op else {
            continue;
        };
        published = true;
        let Payload::Value(v) = fields[output] else {
            unreachable!()
        };
        let p = g.regs[v].from.ok_or("missing return provenance")?;
        let mut root = g.root(p);
        while let Some(&source) = returned.get(&root) {
            let Source::Call(callee, index, args) = source else {
                continue 'returns;
            };
            let child = Project(callee, index);
            requires.insert(child);
            let Some(formal) = ask(child)? else {
                continue 'returns;
            };
            root = g.root(actual(g, args[formal])?);
        }
        if g.data == StaticData::Local(root) {
            continue;
        }
        if root >= g.sig.inputs.len() || g.sig.inputs[root].owned() {
            return Err(format!(
                "line {}: returned view escapes local storage '{}'",
                s.line, g.places[root].name
            ));
        }
        if previous.replace(root).is_some_and(|old| old != root) {
            return Err(format!(
                "line {}: borrowed result has different origins across returns",
                s.line
            ));
        }
    }
    if !published {
        return Err(format!("missing success path for '{}'", g.symbol()));
    }

    Ok(Fact {
        formal: previous,
        requires,
    })
}

struct Origin<'a> {
    module: &'a Module,
    returned: &'a [Returned<'a>],
    solved: Summary,
    stack: Vec<Project>,
}

impl Origin<'_> {
    fn source(&mut self, node: Project) -> Result<Option<usize>> {
        if let Some(solution) = self.solved.facts.get(&node) {
            return Ok(solution.formal);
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
        let fact = measure(graph, output, calls, |child| self.source(child))?;
        self.stack.pop();
        let answer = fact.formal;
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
    parent: Slot,
    via: Option<Value>,
}

impl Link {
    fn install(self, g: &mut Graph) {
        let to = &mut g.places[self.slot];
        to.parent = Some(self.parent);
        to.reborrow = self.via;
    }
}

impl Summary {
    fn links(&self, g: &Graph, calls: &Returned<'_>) -> Result<Vec<Link>> {
        let mut links = Vec::new();
        for (&p, &source) in calls {
            let Source::Call(callee, index, args) = source else {
                continue;
            };
            let Some(formal) = self
                .facts
                .get(&Project(callee, index))
                .ok_or("unknown result source")?
                .formal
            else {
                continue;
            };
            let parent = actual(g, args[formal])?;
            if parent >= p {
                return Err("borrow ordering cycle".into());
            }
            let via = if let Actual::Value(v) = args[formal] {
                Some(v)
            } else {
                None
            };
            links.push(Link {
                slot: p,
                parent,
                via,
            });
        }
        Ok(links)
    }

    pub fn reconnect(&self, m: &Module, id: usize, g: &mut Graph) -> Result<()> {
        let returned = calls(m, g)?;
        for i in loans(g) {
            let candidate = measure(g, i, &returned, |child| {
                self.facts
                    .get(&child)
                    .map(|f| f.formal)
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
    let mut origin = Origin {
        module,
        returned: &returned,
        solved: Summary::default(),
        stack: Vec::new(),
    };
    for (id, g) in module.graphs.iter().enumerate() {
        for i in loans(g) {
            origin.source(Project(id, i))?;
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
