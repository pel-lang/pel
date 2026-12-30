use super::{
    bound, build, literals::Tables, plain, Execution, Flow, Introductions, Render, Slot, Terms,
};
use crate::flow::Term;
use crate::model::Signature;
use crate::module::rename;
use crate::parse::Function;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

mod inline;
pub(super) use inline::expand;

pub(in crate::flow) struct Source {
    declarations: Vec<(String, Signature)>,
    retained: Vec<usize>,
    bodies: Vec<(build::Body, Tables)>,
    frames: BTreeMap<usize, Signature>,
    rules: String,
    exits: Vec<Exit>,
    vectors: bool,
    plain_contract: bool,
}

struct Exit {
    events: bool,
    inputs: usize,
    results: usize,
    statement: String,
    intro: Introductions,
}

pub(super) struct Family<'a> {
    signature: &'a Signature,
    pub(super) events: bool,
    pub(super) tag: String,
    exits: &'a [Exit],
    retained: &'a [usize],
    pub(super) earlier: &'a [(build::Body, Tables)],
    pub(super) tables: &'a Tables,
}

#[derive(Default)]
pub(in crate::flow) struct EventPaths {
    exits: Vec<Exit>,
    bodies: Vec<(build::Body, Tables)>,
    pub(in crate::flow) retained: Vec<usize>,
}

impl EventPaths {
    pub(in crate::flow) fn graph(&self, index: usize) -> &Flow {
        &self.bodies[index].0.graph
    }

    pub(in crate::flow) fn system(&mut self, f: &Function, graph: Flow) {
        self.retained.push(self.exits.len());
        let body = build::Body {
            graph,
            evaluation: BTreeMap::new(),
            local_reads: BTreeMap::new(),
            local_outputs: BTreeSet::new(),
        };
        self.bodies.push((body, Tables::default()));
        let tag = self.exits.len() + 1;
        self.exits.push(Exit {
            events: true,
            inputs: f.signature.slots(),
            results: f.results().len(),
            intro: Introductions::default(),
            statement: format!("emitted{tag} log r h answer answer1 after later"),
        });
    }

    pub(in crate::flow) fn member(
        &mut self,
        f: &Function,
        body: build::Body,
        private: bool,
        code: Option<&Flow>,
        fused: &BTreeSet<usize>,
    ) -> Result<Execution, String> {
        let tables = Tables::of(f, &body.graph)?;
        let tag = if private {
            format!("_{}", self.exits.len() + 1)
        } else {
            String::new()
        };
        let family = Family {
            tag,
            events: f.effects,
            signature: &f.signature,
            exits: &self.exits,
            retained: &self.retained,
            earlier: &self.bodies,
            tables: &tables,
        };
        let mut path = match code {
            Some(emitted) => Execution::for_code(&body, emitted, fused, &family)?,
            None => Execution::of(&body, fused, None, &family)?,
        };
        if code.is_some() {
            self.retained.push(self.exits.len());
        }
        if private {
            let histories = [("prior", "log".to_string()), ("log", "later".to_string())]
                .into_iter()
                .collect();
            self.exits.push(Exit {
                events: f.effects,
                inputs: body.graph.entry_slots,
                results: body.graph.answers,
                statement: rename(&histories, &path.finish),
                intro: std::mem::take(&mut path.intro),
            });
        }
        self.bodies.push((body, tables));
        Ok(path)
    }
}

impl Source {
    pub(in crate::flow) fn new(f: &Function) -> Result<Self, String> {
        let mut bodies = Vec::new();
        let mut frames = BTreeMap::new();
        for (i, part) in f.helpers.iter().chain([f]).enumerate() {
            let private = i < f.helpers.len();
            if !part.signature.beside.all.is_empty() {
                return Err(
                    "an execution statement needs constants inside the function image".into(),
                );
            }
            if part.decreases.is_some()
                || part.system.is_some()
                || part.team.is_some()
                || !part.pages.is_empty()
                || part.effects
                || part.signature.cleared
                || (!private && !part.signature.returned.is_empty())
                || part.signature.buffers.iter().any(|s| s.shade())
                || part.signature.scalars.iter().any(|s| s.shade())
            {
                return Err("an execution statement needs register results and no recursion, system effects, clearing or ghost parameters".into());
            }
            if part.signature.stacked() > 0 {
                if private {
                    part.signature.validate()?;
                } else {
                    part.signature.called(false)?;
                }
            }
            if private && !part.locals.is_empty() {
                let mut frame = part.signature.clone();
                frame.stack = frame.stack.or(f.signature.stack);
                frames.insert(i, frame);
            }
            let mut body = build::unoptimized(part, &f.helpers[..i], private)?;
            if !part.locals.is_empty() && !part.signature.addressed {
                super::stack::outputs(&mut body, &f.helpers[..i], &bodies);
            }
            let tables = Tables::of(part, &body.graph)?;
            bodies.push((body, tables));
        }
        Ok(Self {
            declarations: f
                .helpers
                .iter()
                .chain([f])
                .map(|part| (part.name.clone(), part.signature.clone()))
                .collect(),
            bodies,
            frames,
            retained: Vec::new(),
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
            events: false,
            signature: &self.declarations[index].1,
            tag,
            exits: &self.exits,
            retained: &self.retained,
            earlier: &self.bodies[..index],
            tables,
        };
        let mut paths = match code {
            Some(flow) => Execution::for_code(body, flow, fused, &family)?,
            None => Execution::of(body, fused, None, &family)?,
        };
        let (inputs, statement) = match self.frames.get(&index) {
            Some(frame) => (
                frame.slots(),
                paths.project_frame(frame, &body.graph, &family.tag)?,
            ),
            None => (body.graph.entry_slots, paths.finish.clone()),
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
            events: false,
            inputs,
            results: body.graph.answers,
            statement,
            intro: std::mem::take(&mut paths.intro),
        });
        Ok(paths)
    }

    pub(super) fn single(&self) -> Result<(&build::Body, Execution), String> {
        let [(body, tables)] = self.bodies.as_slice() else {
            return Err("a tree proof needs a single function".into());
        };
        let family = Family {
            events: false,
            signature: &self.declarations[0].1,
            tag: String::new(),
            exits: &[],
            retained: &[],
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
        while let Some((next, _)) = self.declarations.get(self.exits.len()) {
            if next == name {
                let index = self.exits.len();
                let paths = self.member(Some(flow), fused)?;
                self.retained.push(index);
                return Ok(paths);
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
    ) -> Result<(String, String, bool), String> {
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
            let slot = crate::arm::cell("sent", crate::arm::input(i));
            guards.push(format!("{slot} = {}", text.show(arg, &plain)));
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
        if exit.events {
            if !self.events {
                return Err("a pure function cannot call a function with io".into());
            }
            typed.push_str(" (later:journal)");
            actual.push_str(" \"later\"");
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
        Ok((typed, actual, exit.events))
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
