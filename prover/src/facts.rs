use crate::script::Reserved;
use crate::simp::Deferred;
use pel_hol::thm::Thm;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub struct Reads {
    pub names: BTreeSet<String>,
    pub(crate) delayed: BTreeMap<String, Arc<Deferred>>,
    pub(crate) counter: usize,
    ordinary: bool,
}

impl Reads {
    pub fn retain_ordinary(&mut self) {
        self.ordinary = true;
    }

    pub(crate) fn needs(&self, name: &str, simp: bool) -> bool {
        self.names.contains(name)
            || crate::arith::registered(name)
            || crate::compute::registered(name)
            || (simp || self.ordinary) && !self.delayed.contains_key(name)
    }
}

impl super::Context {
    pub fn observe(&mut self) -> impl Drop {
        let mut interests = crate::simp::Interests::default();
        if !self.thms.hidden.is_empty() {
            for (_, law) in &self.deferred {
                interests.hide(law, &self.thms.missed);
            }
            return interests.enter();
        }
        let mut reads = Reads {
            names: BTreeSet::new(),
            delayed: BTreeMap::new(),
            counter: crate::derive::counter(),
            ordinary: false,
        };
        let mut remaining = 1usize << 20;
        for th in &self.simpset {
            let pel_hol::thm::Step::Named(name) = th.step() else {
                continue;
            };
            let Some(law) = Deferred::describe(th) else {
                continue;
            };
            let Some(rest) = remaining.checked_sub(192 + name.len() + law.bytes()) else {
                break;
            };
            remaining = rest;
            interests.observe(&law, th);
            reads.delayed.insert(name.to_string(), Arc::new(law));
        }
        *self.thms.reads.get_mut() = Some(reads);
        interests.enter()
    }

    pub fn reads(&self) -> Option<Reads> {
        let mut reads = self.thms.reads.take()?;
        for (name, law) in &reads.delayed {
            if law.needed() {
                record(&mut reads.names, name)?;
            }
        }
        Some(reads)
    }
}

fn record(names: &mut BTreeSet<String>, name: &str) -> Option<()> {
    if name.len() > 256 || names.len() >= 4096 {
        return None;
    }
    names.insert(name.to_owned());
    Some(())
}

#[derive(Default)]
pub struct Facts {
    known: BTreeMap<String, Thm>,
    hidden: Vec<Reserved>,
    pub(crate) vocabulary: Option<Arc<pel_hol::trace::Vocabulary>>,
    reads: RefCell<Option<Reads>>,
    pub(super) missed: std::rc::Rc<Cell<bool>>,
}

impl Facts {
    pub(crate) fn hide(&mut self, names: Reserved) {
        self.hidden.push(names);
    }

    pub(super) fn definition(&self, name: &str) -> Option<Thm> {
        let constant = name.strip_suffix("_def")?;
        if self.vocabulary.as_ref().is_some_and(|v| v.has_constant(constant)) {
            self.complete();
        }
        crate::replay::definition(name)
    }

    pub(crate) fn prepared(&self) -> bool {
        !self.hidden.is_empty() || self.reads.borrow().is_some()
    }

    pub(crate) fn check(&self) -> crate::Res<()> {
        match self.missed.get() {
            true => Err("proof requires complete imports".into()),
            false => Ok(()),
        }
    }

    pub(crate) fn complete(&self) {
        self.reads.take();
        if !self.hidden.is_empty() {
            self.missed.set(true);
        }
    }

    fn hidden(&self, name: &str) -> bool {
        self.hidden.iter().any(|names| names.contains(name))
    }

    pub fn contains_key(&self, name: &str) -> bool {
        self.known.contains_key(name) || self.hidden(name)
    }

    pub fn get(&self, name: &str) -> Option<&Thm> {
        let value = self.known.get(name);
        if value.is_some() {
            let mut log = self.reads.borrow_mut();
            if let Some(reads) = log.as_mut() {
                if record(&mut reads.names, name).is_none() {
                    *log = None;
                }
            }
        } else if self.hidden(name) {
            self.missed.set(true);
        }
        value
    }

    pub fn insert(&mut self, name: String, th: Thm) -> Option<Thm> {
        self.known.insert(name, th)
    }
}

impl std::ops::Deref for Facts {
    type Target = BTreeMap<String, Thm>;

    fn deref(&self) -> &Self::Target {
        self.complete();
        &self.known
    }
}
