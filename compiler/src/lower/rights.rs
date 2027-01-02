use super::*;
use crate::regions::Capture;
use std::collections::VecDeque;

#[derive(Default)]
pub(super) struct Rights {
    places: BTreeMap<Slot, Option<Slot>>,
    captures: BTreeMap<Slot, Capture>,
    pub(super) call: Vec<Capture>,
    events: BTreeMap<Label, Vec<Event>>,
}

#[derive(Clone, Copy)]
enum Access {
    Start,
    Use,
    Move,
}

struct Event {
    slot: Slot,
    line: usize,
    access: Access,
}

impl Rights {
    fn snapshot(&self, mut p: Slot) -> Option<Capture> {
        loop {
            if let Some(c) = self.captures.get(&p) {
                return Some(*c);
            }
            p = (*self.places.get(&p)?)?;
        }
    }

    fn contains(&self, group: Slot, mut field: Slot) -> bool {
        while group != field {
            let Some(Some(parent)) = self.places.get(&field) else {
                return false;
            };
            field = *parent;
        }
        true
    }

    fn overlap(&self, p: Slot, q: Slot) -> bool {
        self.contains(p, q) || self.contains(q, p)
    }

    pub(super) fn verify(&self, graph: &Graph) -> Result<()> {
        if self.events.is_empty() {
            return Ok(());
        }
        let mut entries = vec![None; graph.blocks.len()];
        entries[0] = Some(BTreeSet::new());
        let mut work = VecDeque::from([0]);
        let mut queued = vec![false; entries.len()];
        while let Some(at) = work.pop_front() {
            queued[at] = false;
            let mut moved = entries[at].clone().unwrap();
            for event in self.events.get(&at).into_iter().flatten() {
                let p = event.slot;
                if matches!(event.access, Access::Start) {
                    moved.remove(&p);
                    continue;
                }
                if let Some(&q) = moved.iter().find(|&&q| self.overlap(p, q)) {
                    return Err(format!(
                        "line {}: cannot use '{}' after '{}' was moved",
                        event.line, graph.places[p].name, graph.places[q].name
                    ));
                }
                if matches!(event.access, Access::Move) {
                    moved.insert(p);
                }
            }
            for next in graph.blocks[at].end.targets() {
                let fresh = entries[next].is_none();
                let state = entries[next].get_or_insert_with(BTreeSet::new);
                let size = state.len();
                state.extend(moved.iter().copied());
                if (fresh || size != state.len()) && !queued[next] {
                    queued[next] = true;
                    work.push_back(next);
                }
            }
        }
        Ok(())
    }
}

impl Build<'_, '_> {
    fn right(&mut self, p: Slot, access: Access) {
        self.rights
            .events
            .entry(self.at.unwrap())
            .or_default()
            .push(Event {
                slot: p,
                line: self.line,
                access,
            });
    }
    pub(super) fn start_value(&mut self, p: Slot) {
        let ty = self.graph.places[p].ty;
        if self.instances.affine(ty) {
            self.rights.places.insert(p, None);
            if matches!(ty, Type::Record(_, Mode::Owned)) {
                self.right(p, Access::Start);
            }
        }
    }

    pub(super) fn link_fields(&mut self, p: Slot) -> Result<()> {
        let place = &self.graph.places[p];
        let Type::Record(id, _) = place.ty else {
            return Ok(());
        };
        let base = place.name.clone();
        for (field, _) in &self.records[id].fields {
            let q = self.slot(&format!("{base}.{field}"))?;
            self.rights.places.insert(q, Some(p));
            self.link_fields(q)?;
        }
        Ok(())
    }

    pub(super) fn link_value(&mut self, p: Slot) -> Result<()> {
        if self.instances.affine(self.graph.places[p].ty) {
            self.link_fields(p)?;
        }
        Ok(())
    }

    pub(super) fn observe(&mut self, p: Slot) {
        if self.rights.places.contains_key(&p) {
            self.right(p, Access::Use);
            if let Some(c) = self.rights.snapshot(p) {
                self.graph.captures.read(self.here(), c);
            }
        }
    }
    pub(super) fn consume(&mut self, p: Slot) {
        if self.instances.affine(self.graph.places[p].ty) {
            self.right(p, Access::Move);
        }
    }
    pub(super) fn check_product_loans(&mut self, base: &str, id: usize) -> Result<()> {
        let point = self.here();
        for (path, ty, _) in &self.memory.frames[id].fields {
            if matches!(ty, Type::View(..)) {
                let field = self.slot(&format!("{base}{path}"))?;
                self.graph.captures.keep_live(point, field);
            }
        }
        Ok(())
    }
    fn here(&self) -> (Label, usize) {
        let block = self.at.unwrap();
        (block, self.graph.blocks[block].steps.len())
    }
    pub(super) fn capture(&mut self, root: Slot) -> Result<Option<Capture>> {
        if let Some(c) = self.rights.snapshot(root) {
            return Ok(Some(c));
        }
        let place = &self.graph.places[root];
        let Type::Record(id, _) = place.ty else {
            return Ok(None);
        };
        if !self.instances.affine(place.ty) {
            return Ok(None);
        }
        let mut slots = Vec::new();
        for (field, ty, _) in &self.memory.frames[id].fields {
            if ty.scalar() {
                slots.push(self.slot(&format!("{}{field}", place.name))?);
            }
        }
        if slots.is_empty() {
            return Ok(None);
        }
        Ok(Some(self.graph.captures.begin(self.here(), slots)))
    }

    pub(super) fn complete_call(&mut self) {
        let point = self.here();
        for c in self.rights.call.drain(..) {
            self.graph.captures.read(point, c);
        }
    }

    pub(super) fn loan_payload(&mut self, p: Slot, source: Slot) -> Result<()> {
        if self.rights.places.contains_key(&source) {
            self.rights.places.insert(p, Some(source));
            if let Some(c) = self.capture(source)? {
                self.rights.captures.insert(p, c);
            }
        }
        Ok(())
    }

    pub(super) fn loans_ready(&mut self, loans: &[(Slot, Mode)]) -> Result<()> {
        for (i, &(p, access)) in loans.iter().enumerate() {
            if !self.rights.places.contains_key(&p) {
                continue;
            }
            self.observe(p);
            for &(q, other) in &loans[..i] {
                if (access == Mode::Unique || other == Mode::Unique) && self.rights.overlap(p, q) {
                    return Err(self.error("overlapping loans of an affine value"));
                }
            }
        }
        Ok(())
    }
}
