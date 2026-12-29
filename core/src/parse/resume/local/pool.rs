use super::super::Tokens;
use crate::parse::{literal, table};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone, Default, PartialEq)]
pub(super) struct Pool {
    pub(super) current: Option<usize>,
    pub(super) owners: BTreeSet<usize>,
    pub(super) active: Option<Arc<[u8]>>,
    inputs: Vec<(Option<usize>, Vec<u8>)>,
    uses: Vec<Read>,
    watching: bool,
    pub(super) latest: Option<usize>,
}

#[derive(Clone, PartialEq)]
struct Read {
    owner: Option<usize>,
    slot: Option<usize>,
    from: usize,
    bytes: Vec<u8>,
}

impl Tokens<'_> {
    pub(in crate::parse) fn quoted(&mut self, at: usize) -> bool {
        self.record(at, at + 1);
        let token = self.words[at].1;
        if token == "fn" {
            if let Some(pool) = &mut self.watch.pool {
                pool.latest = Some(token.as_ptr() as usize);
            }
        }
        token.starts_with("b\"")
    }

    fn slot(&self, at: usize) -> Option<usize> {
        self.watch
            .marks
            .iter()
            .find(|m| m.at == at && !m.blocked.get())
            .map(|m| m.slot)
    }

    pub(in crate::parse) fn text_item(&mut self, at: usize) -> Result<Vec<u8>, String> {
        self.record(at, at + 1);
        let bytes = literal::decode(self.words[at].1)?;
        let site = self.slot(at);
        if let Some(pool) = &mut self.watch.pool {
            pool.inputs.push((site, bytes.clone()));
            pool.watching |= site.is_some();
            if pool.watching {
                if let Some(owner) = pool.latest.take() {
                    pool.owners.insert(owner);
                }
            }
        }
        Ok(bytes)
    }

    pub(in crate::parse) fn quoted_at(&mut self, at: usize, from: usize, bytes: &[u8]) {
        let slot = self.slot(at);
        if let Some(pool) = &mut self.watch.pool {
            pool.uses.push(Read {
                owner: pool.current,
                slot,
                from,
                bytes: bytes.into(),
            });
        }
    }

    pub(in crate::parse) fn untracked_table(&mut self) {
        self.watch.untracked = true;
        self.watch.pool = None;
    }
}

impl Pool {
    pub(super) fn replay(index: usize) -> Box<Self> {
        Box::new(Self {
            current: Some(index),
            ..Self::default()
        })
    }

    pub(super) fn same_reads(&self, index: usize, read: &Self) -> bool {
        let own = self.uses.iter().filter(|u| u.owner == Some(index));
        own.eq(read.uses.iter())
    }

    pub(super) fn affected(&self, index: usize) -> bool {
        self.watching && self.uses.iter().any(|u| u.owner == Some(index))
    }

    pub(super) fn update(
        &mut self,
        slot: usize,
        token: &str,
        affected: &mut BTreeSet<usize>,
    ) -> Option<bool> {
        if !self.inputs.iter().any(|(at, _)| *at == Some(slot)) {
            return (!self.uses.iter().any(|u| u.slot == Some(slot))).then_some(false);
        }
        let replacement = literal::decode(token).ok()?;
        let mut bytes = Vec::new();
        for (at, text) in &mut self.inputs {
            if *at == Some(slot) {
                text.clone_from(&replacement);
            }
            table::include(&mut bytes, text);
            if bytes.len() > table::TEXT_LIMIT {
                return None;
            }
        }
        for read in &mut self.uses {
            if read.slot == Some(slot) {
                read.bytes.clone_from(&replacement);
                affected.insert(read.owner?);
            }
            let from = table::text_offset(&bytes, &read.bytes)?;
            if read.from != from {
                affected.insert(read.owner?);
                read.from = from;
            }
        }
        self.active = Some(Arc::from(bytes));
        Some(true)
    }
}
