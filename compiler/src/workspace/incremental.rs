use super::document::{Contracts, Item, Kind};
use super::{Snapshot, Workspace};
use crate::ir::Module;
use crate::{lower, origins, regions, specialize, tree};
use std::collections::BTreeMap;
use std::sync::Arc;

pub(super) struct Patch {
    base: Arc<u64>,
    module: String,
    new: Arc<Item>,
}

fn height(source: &str) -> usize {
    source.bytes().filter(|&c| c == b'\n').count()
}

impl Patch {
    pub fn between(
        base: &Arc<u64>,
        module: &str,
        before: &Arc<Item>,
        after: &Arc<Item>,
        contracts: Option<&Contracts>,
    ) -> Option<Self> {
        let before = before.bind(contracts).ok()?;
        let after = after.bind(contracts).ok()?;
        let old = &before.raw[before.begin..];
        let new = &after.raw[after.begin..];
        if before.kind != after.kind || before.name != after.name {
            return None;
        }
        match before.kind {
            Kind::Function => {
                if before.raw[before.begin..before.members[0].header]
                    != after.raw[after.begin..after.members[0].header]
                    || height(old) != height(new)
                {
                    return None;
                }
                let prev = before.uses().ok()?;
                let curr = after.uses().ok()?;
                if prev.names != curr.names || prev.locals != curr.locals {
                    return None;
                }
            }
            Kind::Constant => {}
            _ => return None,
        }
        Some(Self {
            base: Arc::clone(base),
            module: module.into(),
            new: after,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Update {
    pub revision: u64,
    pub reused: bool,
    pub declarations: usize,
    pub selected_bytes: usize,
    pub changed: Vec<usize>,
    pub rebuilt: bool,
}

struct Rejected {
    version: Arc<u64>,
    module: String,
    name: String,
    reason: String,
}

type Rebuild = Result<Vec<(usize, crate::ir::Graph)>, String>;

struct Position {
    translation: super::select::Translation,
    line: usize,
    bytes: usize,
}

struct Active {
    share_brands: bool,
    erased: bool,
    rejected: Option<Rejected>,
    version: Arc<u64>,
    module: String,
    entry: String,
    positions: BTreeMap<(String, String), Position>,
    selected_bytes: usize,
    choices: specialize::Book,
    records: Vec<tree::Record>,
    signatures: lower::Instances,
    connections: origins::Summary,
    program: Module,
}

impl Active {
    fn new(request: Snapshot, share_brands: bool) -> Result<Self, String> {
        let mut parsed =
            crate::parse_bound(request.source(), &request.interfaces(), &request.claims())?;
        let erased = if share_brands
            && parsed
                .records
                .iter()
                .filter(|r| matches!(r.representation, tree::Representation::Brand { .. }))
                .nth(1)
                .is_some()
        {
            let (_, branded_values) = crate::check(&parsed)?;
            crate::collapse_brands(&mut parsed, branded_values)
        } else {
            false
        };
        let (concrete, choices) = specialize::tracked(&parsed)?;
        let (mut program, signatures) = lower::make(&concrete)?;
        let connections = origins::analyze(&mut program)?;
        regions::check(&mut program)?;
        let mut positions = BTreeMap::new();
        let mut line = 1;
        let mut cursor = 0;
        for def in request.declarations() {
            line += height(&request.source()[cursor..def.source.start]);
            cursor = def.source.start;
            positions.insert(
                (def.module.clone(), def.name.clone()),
                Position {
                    line,
                    translation: def.translation.clone(),
                    bytes: def.source.len(),
                },
            );
        }
        Ok(Self {
            share_brands,
            erased,
            module: request.entry().module.clone(),
            entry: request.entry().name.clone(),
            selected_bytes: request.source().len(),
            version: request.version,
            records: concrete.records,
            program,
            signatures,
            choices,
            connections,
            positions,
            rejected: None,
        })
    }

    fn query(&self, module: &str, entry: &str) -> bool {
        self.module == module && self.entry == entry
    }

    fn update(&self, changed: Vec<usize>, rebuilt: bool) -> Update {
        Update {
            revision: *self.version,
            reused: changed.is_empty(),
            declarations: self.positions.len(),
            selected_bytes: self.selected_bytes,
            changed,
            rebuilt,
        }
    }

    fn prepare(&self, source: &str, line: usize, contract: Option<&str>) -> Option<Rebuild> {
        let bodies = self.choices.replay(source, line, contract)?;
        let mut updates = Vec::with_capacity(bodies.len());
        for (id, f) in bodies {
            match lower::rebuild(&self.records, &self.program, &self.signatures, id, &f)? {
                Ok(graph) => updates.push((id, graph)),
                Err(reason) => return Some(Err(reason)),
            }
        }
        for (id, graph) in &mut updates {
            if !self.program.graphs[*id].calls().eq(graph.calls()) {
                return None;
            }
            self.connections.reconnect(&self.program, *id, graph).ok()?;
        }
        for (_, graph) in &mut updates {
            graph.obligations = match regions::unit(&self.program, graph) {
                Ok(obligations) => obligations,
                Err(reason) => return Some(Err(reason)),
            };
        }
        Some(Ok(updates))
    }

    fn apply(&mut self, workspace: &Workspace) -> Option<Result<Update, String>> {
        if Arc::ptr_eq(&self.version, &workspace.version) {
            return Some(Ok(self.update(Vec::new(), false)));
        }
        let patch = workspace.patch.as_ref()?;
        match &self.rejected {
            Some(failed) if Arc::ptr_eq(&failed.version, &workspace.version) => {
                return Some(Err(failed.reason.clone()))
            }
            Some(failed)
                if Arc::ptr_eq(&patch.base, &failed.version)
                    && failed.module == patch.module
                    && failed.name == patch.new.name => {}
            None if Arc::ptr_eq(&patch.base, &self.version) => {}
            _ => return None,
        };
        let key = (patch.module.clone(), patch.new.name.clone());
        let mut changed = Vec::new();
        if let Some(pos) = self.positions.get(&key) {
            if self.erased || patch.new.kind == Kind::Constant {
                return None;
            }
            let (body, _) = pos
                .translation
                .render(&patch.new, &patch.new.members[0])
                .ok()?;
            let contract = patch.new.contracts.get(&patch.new.name).map(AsRef::as_ref);
            let updates = match self.prepare(&body, pos.line, contract)? {
                Ok(updates) => updates,
                Err(reason) => {
                    self.rejected = Some(Rejected {
                        version: workspace.version.clone(),
                        module: patch.module.clone(),
                        name: patch.new.name.clone(),
                        reason: reason.clone(),
                    });
                    return Some(Err(reason));
                }
            };
            for (id, graph) in updates {
                self.program.graphs[id] = graph;
                changed.push(id);
            }
            self.selected_bytes = self.selected_bytes - pos.bytes + body.len();
            self.positions.get_mut(&key).unwrap().bytes = body.len();
        }
        self.version = Arc::clone(&workspace.version);
        self.rejected = None;
        Some(Ok(self.update(changed, false)))
    }
}

#[derive(Default)]
pub struct SnapshotSession {
    previous: Option<(Snapshot, Active)>,
}

impl SnapshotSession {
    fn changes(before: &Snapshot, after: &Snapshot, active: &Active) -> Option<Rebuild> {
        if before.same_inputs(after) {
            return Some(Ok(Vec::new()));
        }
        if active.erased
            || before.data.entry != after.data.entry
            || before.policies() != after.policies()
            || before.contracts() != after.contracts()
            || before.declarations().len() != after.declarations().len()
        {
            return None;
        }
        let old = before.source();
        let new = after.source();
        let mut changed = None;
        for (a, b) in before.declarations().iter().zip(after.declarations()) {
            if a.module != b.module
                || a.name != b.name
                || a.resolved != b.resolved
                || a.requirements != b.requirements
            {
                return None;
            }
            if old[a.source.clone()] != new[b.source.clone()] {
                if changed.is_some() {
                    return None;
                }
                changed = Some((a, b));
            }
        }
        let (a, b) = changed?;
        if [a, b]
            .iter()
            .any(|d| d.record || d.signature || d.constant || d.sealed)
            || old[..a.interface_end] != new[..b.interface_end]
            || old[a.source.end..] != new[b.source.end..]
            || height(&old[a.source.clone()]) != height(&new[b.source.clone()])
        {
            return None;
        }
        let pos = active.positions.get(&(b.module.clone(), b.name.clone()))?;
        let contract = after
            .contracts()
            .iter()
            .find(|p| p.module == b.module && p.name == b.name);
        active.prepare(
            &new[b.source.clone()],
            pos.line,
            contract.map(|p| p.text.as_ref()),
        )
    }

    pub fn check(&mut self, request: &Snapshot) -> Result<&Module, String> {
        let updates = self
            .previous
            .as_ref()
            .and_then(|(prev, active)| Self::changes(prev, request, active));
        if let Some(updates) = updates {
            let (prev, active) = self.previous.as_mut().unwrap();
            for (i, graph) in updates? {
                active.program.graphs[i] = graph;
            }
            *prev = request.clone();
        } else {
            self.previous = Some((request.clone(), Active::new(request.clone(), true)?));
        }
        Ok(&self.previous.as_ref().unwrap().1.program)
    }
}

#[derive(Default)]
pub struct Session {
    active: Option<Active>,
}

impl Session {
    pub fn analyze(
        &mut self,
        workspace: &mut Workspace,
        module: &str,
        entry: &str,
    ) -> Result<Update, String> {
        self.analyze_with(workspace, module, entry, false)
    }
    pub fn analyze_with(
        &mut self,
        workspace: &mut Workspace,
        module: &str,
        entry: &str,
        share_brands: bool,
    ) -> Result<Update, String> {
        if let Some(current) = self
            .active
            .as_mut()
            .filter(|a| a.query(module, entry) && a.share_brands == share_brands)
        {
            if let Some(update) = current.apply(workspace) {
                return update;
            }
        }
        self.active = None;
        let active = Active::new(workspace.snapshot(module, entry)?, share_brands)?;
        let reply = active.update((0..active.program.graphs.len()).collect(), true);
        self.active = Some(active);
        Ok(reply)
    }

    pub fn program(&self, workspace: &Workspace, module: &str, entry: &str) -> Option<&Module> {
        self.active
            .as_ref()
            .filter(|a| a.query(module, entry) && Arc::ptr_eq(&a.version, &workspace.version))
            .map(|a| &a.program)
    }
}
