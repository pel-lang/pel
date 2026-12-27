mod document;
mod generate;
mod incremental;
mod project;
pub use generate::{Emission, Generator, Settings};
pub use incremental::{Session, SnapshotSession, Update};
pub use project::{Project, ProjectLoader};
mod select;
pub mod server;

use crate::ir::Module;
pub use document::Change;
use document::{identifier, Contracts, Document};
use select::Selection;
pub use select::{Binding, Policy, Source};
use std::collections::{BTreeMap, VecDeque};
use std::ops::Range;
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct Snapshot {
    version: Arc<u64>,
    data: Arc<Selection>,
}

impl Snapshot {
    pub fn revision(&self) -> u64 {
        *self.version
    }
    pub fn source(&self) -> &str {
        &self.data.program
    }
    pub fn declarations(&self) -> &[Binding] {
        &self.data.declarations
    }
    pub fn entry(&self) -> &Binding {
        &self.declarations()[self.data.entry]
    }
    pub fn inputs(&self) -> &[Source] {
        &self.data.inputs
    }
    pub fn policies(&self) -> &[Policy] {
        &self.data.policies
    }
    pub fn contracts(&self) -> &[Policy] {
        &self.data.contracts
    }
    fn claims(&self) -> Vec<&str> {
        self.contracts().iter().map(|p| p.text.as_ref()).collect()
    }
    fn interfaces(&self) -> Vec<&str> {
        self.policies().iter().map(|p| p.text.as_ref()).collect()
    }
    pub fn compile(&self, share_brands: bool) -> Result<Module, String> {
        crate::implement(
            self.source(),
            &self.interfaces(),
            &self.claims(),
            share_brands,
        )
    }
    pub fn same_inputs(&self, other: &Snapshot) -> bool {
        if Arc::ptr_eq(&self.data, &other.data) {
            return true;
        }
        self.data.entry == other.data.entry
            && self.data.inputs == other.data.inputs
            && self.policies() == other.policies()
            && self.contracts() == other.contracts()
            && self.source() == other.source()
            && self.declarations().len() == other.declarations().len()
            && self
                .declarations()
                .iter()
                .zip(other.declarations())
                .all(|(a, b)| {
                    a.module == b.module && a.name == b.name && a.requirements == b.requirements
                })
    }
}

type Answer = Result<Arc<Selection>, String>;

#[derive(Default)]
pub struct Workspace {
    version: Arc<u64>,
    files: BTreeMap<String, Document>,
    contracts: BTreeMap<String, Contracts>,
    last: Option<(String, String, Answer)>,
    patch: Option<incremental::Patch>,
}

impl Workspace {
    pub fn revision(&self) -> u64 {
        *self.version
    }
    pub fn current(&self, request: &Snapshot) -> bool {
        Arc::ptr_eq(&self.version, &request.version)
    }

    fn verify(&self, base: u64, name: &str) -> Result<(), String> {
        if base != self.revision() {
            return Err("stale base revision".into());
        }
        if base == u64::MAX {
            return Err("exhausted revisions".into());
        }
        if !identifier(name) {
            return Err("invalid module name".into());
        }
        Ok(())
    }
    fn complete(&mut self, change: Change) -> Change {
        if change.changed {
            self.last = None;
            self.patch = None;
            self.version = Arc::new(self.revision() + 1);
        }
        change
    }

    pub fn set(&mut self, base: u64, name: &str, text: &str) -> Result<Change, String> {
        self.replace(base, name, text, false)
    }
    pub fn policy(&mut self, base: u64, name: &str, text: &str) -> Result<Change, String> {
        self.replace(base, name, text, true)
    }
    pub fn bind(
        &mut self,
        base: u64,
        module: &str,
        function: &str,
        text: &str,
    ) -> Result<Change, String> {
        self.replace_binding(base, module, function, Some(text))
    }
    pub fn unbind(&mut self, base: u64, module: &str, function: &str) -> Result<Change, String> {
        self.replace_binding(base, module, function, None)
    }
    fn replace_binding(
        &mut self,
        base: u64,
        module: &str,
        function: &str,
        text: Option<&str>,
    ) -> Result<Change, String> {
        self.verify(base, module)?;
        if !identifier(function) {
            return Err("invalid function name".into());
        }
        let previous = self
            .contracts
            .get(module)
            .and_then(|items| items.get(function))
            .map(AsRef::as_ref);
        if previous == text {
            return Ok(Change::default());
        }
        if let Some(body) = text {
            self.contracts
                .entry(module.into())
                .or_default()
                .insert(function.into(), Arc::from(body));
        } else if let Some(items) = self.contracts.get_mut(module) {
            items.remove(function);
            if items.is_empty() {
                self.contracts.remove(module);
            }
        }
        Ok(self.complete(Change {
            changed: true,
            reindexed: usize::from(text.is_some()),
            bytes: text.map_or(0, str::len),
        }))
    }
    fn replace(
        &mut self,
        base: u64,
        name: &str,
        text: &str,
        policy: bool,
    ) -> Result<Change, String> {
        self.verify(base, name)?;
        if self
            .files
            .get(name)
            .is_some_and(|d| d.policy == policy && d.identical(text))
        {
            return Ok(Change::default());
        }
        Ok(self.install(name, Document::new(text, policy)))
    }

    fn install(&mut self, name: &str, file: Document) -> Change {
        let change = Change {
            changed: true,
            reindexed: file.count(),
            bytes: file.size(),
        };
        self.files.insert(name.to_owned(), file);
        self.complete(change)
    }

    pub fn edit(
        &mut self,
        base: u64,
        name: &str,
        replace: Range<usize>,
        text: &str,
    ) -> Result<Change, String> {
        self.verify(base, name)?;
        let file = self.files.get_mut(name).ok_or("unknown document")?;
        let mut patch = None;
        let delta = file.revise(replace, text, |old, new| {
            patch = incremental::Patch::between(
                &self.version,
                name,
                old,
                new,
                self.contracts.get(name),
            );
        })?;
        let applied = self.complete(delta);
        if applied.changed {
            self.patch = patch;
        }
        Ok(applied)
    }

    pub fn remove(&mut self, base: u64, name: &str) -> Result<Change, String> {
        self.verify(base, name)?;
        let changed = self.files.remove(name).is_some();
        Ok(self.complete(Change {
            changed,
            ..Change::default()
        }))
    }

    pub fn snapshot(&mut self, module: &str, name: &str) -> Result<Snapshot, String> {
        if self
            .last
            .as_ref()
            .is_none_or(|(m, n, _)| m != module || n != name)
        {
            self.last = Some((
                module.into(),
                name.into(),
                select::capture(&self.files, &self.contracts, module, name),
            ));
        }
        self.last.as_ref().unwrap().2.clone().map(|data| Snapshot {
            version: self.version.clone(),
            data,
        })
    }
}

#[derive(Clone)]
pub struct Checked {
    pub request: Snapshot,
    pub reused: bool,
    pub result: Arc<Result<Module, String>>,
}

pub struct Analyzer {
    entries: VecDeque<Checked>,
    max: usize,
}

impl Analyzer {
    pub fn new(capacity: usize) -> Self {
        Self {
            entries: VecDeque::new(),
            max: capacity,
        }
    }
    pub fn check(&mut self, request: Snapshot) -> Checked {
        let (result, reused) = if let Some(at) = self
            .entries
            .iter()
            .position(|c| c.request.same_inputs(&request))
        {
            (self.entries.remove(at).unwrap().result, true)
        } else {
            (Arc::new(request.compile(false)), false)
        };
        let reply = Checked {
            request,
            reused,
            result,
        };
        if self.max > 0 {
            self.entries.push_front(reply.clone());
            self.entries.truncate(self.max);
        }
        reply
    }
}
