use super::{declaration, Cache, Digest, FxMap, Index};
use std::cell::Cell;

pub(super) struct Entry {
    kind: char,
    name: String,
    hashes: [Cell<Option<Digest>>; 2],
}

pub(super) struct Imports<'a> {
    libraries: Vec<(&'a str, Option<Index<'a>>)>,
    declarations: FxMap<(char, &'a str), (usize, Option<&'a Entry>)>,
    repeated: Option<&'a str>,
}

impl<'a> Imports<'a> {
    pub(super) fn new(used: &'a [(&String, String)], cache: Option<&'a Cache>) -> Self {
        let mut result = Self {
            libraries: Vec::with_capacity(used.len()),
            declarations: FxMap::default(),
            repeated: None,
        };
        for (i, (path, text)) in used.iter().enumerate() {
            let mut add = |id: (char, &'a str), entry| {
                if result.declarations.insert(id, (i, entry)).is_some() {
                    result.repeated = Some(id.1);
                }
            };
            let mut index = None;
            if let Some(entries) = cache.and_then(|books| books.entries(path, text)) {
                let entries = entries.get_or_init(|| {
                    let table = Index::new(text);
                    let items = table
                        .declared()
                        .map(|(kind, name)| Entry {
                            kind,
                            name: name.to_owned(),
                            hashes: Default::default(),
                        })
                        .collect();
                    index = Some(table);
                    items
                });
                for entry in entries {
                    add((entry.kind, &entry.name), Some(entry));
                }
            } else {
                let raw = Index::new(text);
                for id in raw.declared() {
                    add(id, None);
                }
                index = Some(raw);
            }
            result.libraries.push((text, index));
        }
        result
    }

    pub(super) fn duplicate<'b>(&'b self, local: &'b Index) -> Option<&'b str> {
        self.repeated.or_else(|| {
            local
                .declared()
                .find(|id| self.declarations.contains_key(id))
                .map(|id| id.1)
        })
    }

    pub(super) fn has(&self, kind: char, name: &str) -> bool {
        self.declarations.contains_key(&(declaration(kind), name))
    }

    pub(super) fn get(&mut self, kind: char, name: &str) -> Option<Digest> {
        let &(i, entry) = self.declarations.get(&(declaration(kind), name))?;
        let slot = entry.map(|item| &item.hashes[usize::from(kind == 'c')]);
        if let Some(hash) = slot.and_then(Cell::get) {
            return Some(hash);
        }
        let (text, index) = &mut self.libraries[i];
        let hash = index
            .get_or_insert_with(|| Index::new(text))
            .item(kind, name)?;
        if let Some(slot) = slot {
            slot.set(Some(hash));
        }
        Some(hash)
    }
}
