use super::{bound, build, literals::Tables, plain, Execution, Flow, Render, Slot, Terms};
use crate::flow::Term;
use crate::module::rename;
use crate::parse::Function;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod inline;
pub(super) use inline::expand;

pub(in crate::flow) struct Source {
    names: Vec<String>,
    bodies: Vec<(build::Body, Tables)>,
    rules: String,
    exits: Vec<Exit>,
    vectors: bool,
    plain_contract: bool,
}

struct Exit {
    inputs: usize,
    results: usize,
    statement: String,
    intro: BTreeMap<(usize, usize), usize>,
}

pub(super) struct Family<'a> {
    pub(super) tag: String,
    exits: &'a [Exit],
    earlier: &'a [(build::Body, Tables)],
    pub(super) tables: &'a Tables,
}

impl Source {
    pub(in crate::flow) fn new(f: &Function) -> Result<Self, String> {
        let mut bodies = Vec::new();
        for (i, part) in f.helpers.iter().chain([f]).enumerate() {
            if !part.signature.beside.all.is_empty() {
                return Err(
                    "an execution statement needs constants inside the function image".into(),
                );
            }
            if part.decreases.is_some()
                || part.system.is_some()
                || part.team.is_some()
                || !part.pages.is_empty()
                || (!part.tables.is_empty() && i < f.helpers.len())
                || part.effects
                || part.signature.cleared
                || !part.signature.returned.is_empty()
                || part.signature.stacked() != 0
                || part.signature.buffers.iter().any(|s| s.shade())
                || part.signature.scalars.iter().any(|s| s.shade())
            {
                return Err("an execution statement needs register results and no recursion, system effects, clearing or ghost parameters".into());
            }
            let private = i < f.helpers.len();
            if private && !part.locals.is_empty() {
                return Err(
                    "a called execution with a private array needs a local memory projection"
                        .into(),
                );
            }
            let body = build::unoptimized(part, &f.helpers[..i], private)?;
            let tables = Tables::of(part, &body.graph)?;
            bodies.push((body, tables));
        }
        Ok(Self {
            names: f
                .helpers
                .iter()
                .chain([f])
                .map(|part| part.name.clone())
                .collect(),
            bodies,
            rules: String::new(),
            exits: Vec::new(),
            vectors: false,
            plain_contract: f.plain_contract(),
        })
    }

    pub(in crate::flow) fn member(
        &mut self,
        code: Option<&Flow>,
        fused: &BTreeSet<usize>,
    ) -> Result<Execution, String> {
        let index = self.exits.len();
        let (body, tables) = self.bodies.get(index).ok_or("missing source function")?;
        let tag = if index + 1 == self.bodies.len() {
            String::new()
        } else {
            format!("_{}", index + 1)
        };
        let family = Family {
            tag,
            exits: &self.exits,
            earlier: &self.bodies[..index],
            tables,
        };
        let mut paths = match code {
            Some(flow) => Execution::for_code(body, flow, fused, &family)?,
            None => Execution::of(body, fused, None, &family)?,
        };
        self.vectors |= body.graph.laned();
        if index + 1 < self.bodies.len() {
            self.rules.push_str(&paths.rules);
            paths.rules.clear();
        } else {
            paths.rules.insert_str(0, &self.rules);
            if self.plain_contract && paths.rules.contains("spec_") {
                super::super::proof::library::execution_imports(
                    &mut paths.rules,
                    &body.graph.library(),
                    "spec_",
                )?;
            }
            if self.vectors {
                super::super::proof::library::execution_vectors(&mut paths.rules)?;
            }
        }
        self.exits.push(Exit {
            inputs: body.graph.entry_slots,
            results: body.graph.answers,
            statement: paths.finish.clone(),
            intro: std::mem::take(&mut paths.intro),
        });
        Ok(paths)
    }

    pub(super) fn single(&self) -> Result<(&build::Body, Execution), String> {
        let [(body, tables)] = self.bodies.as_slice() else {
            return Err("a tree proof needs a single function".into());
        };
        let family = Family {
            tag: String::new(),
            exits: &[],
            earlier: &[],
            tables,
        };
        let paths = Execution::of(body, &BTreeSet::new(), Some(&body.graph), &family)?;
        Ok((body, paths))
    }

    pub(in crate::flow) fn compiled(
        &mut self,
        name: &str,
        flow: &Flow,
        fused: &BTreeSet<usize>,
    ) -> Result<Execution, String> {
        while let Some(next) = self.names.get(self.exits.len()) {
            if next == name {
                return self.member(Some(flow), fused);
            }
            self.member(None, &BTreeSet::new())?;
        }
        Err("the ordinary function has no matching source definition".into())
    }

    pub(super) fn selected(&mut self) -> Result<(Execution, &Flow), String> {
        let fused = BTreeSet::new();
        for _ in 1..self.bodies.len() {
            self.member(None, &fused)?;
        }
        let paths = self.member(None, &fused)?;
        Ok((paths, &self.bodies.last().unwrap().0.graph))
    }
}

impl Family<'_> {
    pub(super) fn call(
        &self,
        text: &Terms<'_>,
        args: &[Term],
        exit: usize,
        site: (usize, usize),
        scope: &[usize],
        guards: &mut Vec<String>,
    ) -> Result<(String, String), String> {
        let flow = text.graph;
        let (from, next) = site;
        let block = &flow.blocks[from];
        let landing = &flow.blocks[next];
        let before = block.left.ok_or("missing memory before call")?;
        let mut used = BTreeSet::new();
        flow.mentions(before, &mut used);
        for &arg in args {
            flow.mentions(arg, &mut used);
        }
        bound(scope, used)?;
        let before = text.show(before, &plain);
        for (i, &arg) in args.iter().enumerate() {
            guards.push(format!("sent {i} = {}", text.show(arg, &plain)));
        }
        let mut typed = " (sent:num -> num)".to_string();
        let mut actual = " \"q\"".to_string();
        let mut names = vec![
            ("r".to_string(), "sent".to_string()),
            ("h".into(), before.clone()),
        ];
        for (index, &p) in landing.params.iter().enumerate() {
            let slot = plain(Slot::Param(p));
            write!(typed, " ({slot}:num)").unwrap();
            write!(actual, " \"{}\"", super::super::proof::answer(index)).unwrap();
            names.push((plain(Slot::Answer(index)), slot));
        }
        let after = match landing.fresh {
            Some(p) => plain(Slot::Param(p)),
            None => {
                guards.push(format!("returned = {before}"));
                "returned".to_string()
            }
        };
        write!(typed, " ({after}:num -> num)").unwrap();
        actual.push_str(" \"m\"");
        names.push(("after".to_string(), after));
        let names = names.iter().map(|(k, v)| (k.as_str(), v.clone())).collect();
        let exit = self
            .exits
            .get(exit)
            .ok_or("execution requires a previously declared callee")?;
        if exit.inputs != args.len() || exit.results != landing.params.len() {
            return Err("call arguments and results must match the source signature".into());
        }
        guards.push(rename(&names, &exit.statement));
        let mut available = scope.to_vec();
        available.extend(landing.params.iter().copied());
        available.extend(landing.fresh);
        available.sort_unstable();
        for claim in landing.raised.iter().skip(exit.results) {
            bound(&available, flow.claim_scope(claim))?;
            guards.push(text.announce(claim, &plain));
        }
        Ok((typed, actual))
    }
}

pub(super) fn received(flow: &Flow, next: usize, state: &str) -> String {
    let block = &flow.blocks[next];
    let mut entries = block
        .params
        .iter()
        .enumerate()
        .map(|(i, &p)| (plain(Slot::Param(p)), super::super::proof::answer(i)))
        .collect::<Vec<_>>();
    if let Some(p) = block.fresh {
        entries.push((plain(Slot::Param(p)), "m".to_string()));
    }
    let names = entries
        .iter()
        .map(|(k, v)| (k.as_str(), v.clone()))
        .collect();
    rename(&names, state)
}
