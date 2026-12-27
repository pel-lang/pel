use super::abi::{Parameters, Plan};
use crate::ir::*;
use crate::storage::Memory;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Moves {
    renames: BTreeMap<Slot, Slot>,
    outputs: BTreeMap<Slot, usize>,
}

impl Moves {
    pub fn plan(g: &Graph, memory: &Memory, params: &Parameters, plan: &mut Plan) -> Self {
        let mut result = Self::default();
        if g.cleanup.is_empty() {
            return result;
        }
        let mut moved = BTreeMap::new();
        let mut frames: BTreeMap<Slot, Vec<Slot>> = BTreeMap::new();
        for (&slot, &(root, _)) in &plan.fields {
            frames.entry(root).or_default().push(slot);
        }
        for step in g.blocks.iter().flat_map(|b| &b.steps) {
            if let Op::Move(p, q) = step.op {
                if g.cleanup.contains_key(&p)
                    && p < q
                    && g.places[p].ty == g.places[q].ty
                    && !g.obligations.conditional.contains(p)
                    && !g.obligations.conditional.contains(q)
                {
                    if plan.fields.contains_key(&q) {
                        moved.insert(q, p);
                    } else {
                        result.renames.insert(q, p);
                    }
                }
            }
        }
        for (&root, fields) in &frames {
            let mut source = None;
            if fields.iter().all(|q| {
                let Some(&p) = moved.get(q) else {
                    return false;
                };
                let Some(&(other, off)) = plan.fields.get(&p) else {
                    return false;
                };
                other != root && off == plan.fields[q].1 && *source.get_or_insert(other) == other
            }) {
                plan.storage.remove(&root);
                for &q in fields {
                    result.renames.insert(q, moved[&q]);
                }
            }
        }
        result.output(g, memory, params, plan, &frames);
        result
    }

    fn origin(&self, mut slot: Slot) -> Slot {
        while let Some(p) = self.from(slot) {
            slot = p;
        }
        slot
    }

    fn output(
        &mut self,
        g: &Graph,
        memory: &Memory,
        params: &Parameters,
        plan: &mut Plan,
        frames: &BTreeMap<Slot, Vec<Slot>>,
    ) {
        if g.sig.public || g.sig.output.is_none() {
            return;
        }
        let mut publish = None;
        let mut fresh = BTreeSet::new();
        for step in g.blocks.iter().flat_map(|b| &b.steps) {
            match &step.op {
                Op::Publish(data) => {
                    if publish.replace(data).is_some() {
                        return;
                    }
                }
                Op::New(p) => {
                    fresh.insert(*p);
                }
                _ => {}
            }
        }
        let Some(fields) = publish else {
            return;
        };
        let mut home = BTreeMap::new();
        for (i, field) in fields.iter().enumerate() {
            if let Payload::Owner(p) = field {
                let root = self.origin(*p);
                if g.obligations.conditional.contains(root) {
                    continue;
                }
                if fresh.contains(&root) && home.insert(root, i).is_some() {
                    return;
                }
            }
        }
        for (&p, &i) in &home {
            if !plan.fields.contains_key(&p) {
                self.outputs.insert(p, i);
            }
        }
        let Some(id) = params.output else {
            return;
        };
        let output = &memory.frames[id].fields;
        for (root, slots) in frames {
            if !plan.storage.contains_key(root) {
                continue;
            }
            let mut base = None;
            if slots.iter().all(|slot| {
                let Some(&index) = home.get(slot) else {
                    return false;
                };
                let Some(start) = output[index].2.checked_sub(plan.fields[slot].1) else {
                    return false;
                };
                *base.get_or_insert(start) == start
            }) {
                plan.storage.remove(root);
                for &p in slots {
                    self.outputs.insert(p, home[&p]);
                }
            }
        }
    }

    pub fn out(&self, p: Slot) -> Option<usize> {
        self.outputs.get(&p).copied()
    }
    pub fn placed(&self, p: Slot, i: usize) -> bool {
        self.out(self.origin(p)) == Some(i)
    }

    pub fn from(&self, slot: Slot) -> Option<Slot> {
        self.renames.get(&slot).copied()
    }
}
