use super::{generate, Body, Encoding, Module, Object, Options, Symbol};
use crate::object::Relocation;
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Cache {
    fragments: BTreeMap<String, Fragment>,
}

pub struct Emitted {
    pub object: Vec<u8>,
    pub total: usize,
    pub reused: usize,
}

struct Fragment {
    body: Body,
    optimize: bool,
    bytes: Vec<u8>,
    references: Vec<Relocation>,
}

impl Fragment {
    fn assemble(image: &mut Object, body: Body, optimize: bool) -> Result<Self, String> {
        let begin = image.text.len();
        let first = image.relocations.len();
        generate(image, body.clone(), optimize)?;
        let bytes = image.text[begin..].to_vec();
        let references = image.relocations[first..]
            .iter()
            .map(|r| Relocation {
                name: r.name.clone(),
                offset: r.offset - begin,
                kind: r.kind,
            })
            .collect();
        Ok(Self {
            body,
            optimize,
            bytes,
            references,
        })
    }

    fn append(&self, image: &mut Object) {
        let offset = image.text.len();
        image.text.extend_from_slice(&self.bytes);
        image.functions.push(Symbol {
            name: self.body.name.clone(),
            public: self.body.public,
            offset,
            size: self.bytes.len(),
        });
        image
            .relocations
            .extend(self.references.iter().map(|r| Relocation {
                name: r.name.clone(),
                offset: offset + r.offset,
                kind: r.kind,
            }));
    }
}

impl Cache {
    pub fn emit(&mut self, module: &Module, options: &Options<'_>) -> Result<Emitted, String> {
        let plan = Encoding::new(module, options)?;
        let mut next = BTreeMap::new();
        let mut reused = 0;
        let image = plan.group(
            module,
            options,
            0..module.graphs.len(),
            |image, body, optimize| {
                let saved = self
                    .fragments
                    .remove(&body.name)
                    .filter(|f| f.optimize == optimize && f.body == body);
                let piece = match saved {
                    Some(piece) => {
                        reused += 1;
                        piece.append(image);
                        piece
                    }
                    None => Fragment::assemble(image, body, optimize)?,
                };
                next.insert(piece.body.name.clone(), piece);
                Ok(())
            },
        )?;
        let object = image.encode(options.linux)?;
        self.fragments = next;
        Ok(Emitted {
            object,
            total: image.functions.len(),
            reused,
        })
    }
}
