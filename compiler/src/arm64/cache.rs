use super::{generate, Body, Encoding, Module, Object, Options, Pipeline, Symbol};
use crate::object::Relocation;
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Cache {
    fragments: BTreeMap<String, Fragment>,
    trials: super::trials::History,
}

pub struct Emitted {
    pub object: Vec<u8>,
    pub total: usize,
    pub reused: usize,
    pub inlined: std::collections::BTreeSet<String>,
    pub direct: BTreeMap<String, usize>,
    pub entries: BTreeMap<String, String>,
    pub compositions: Vec<super::Composition>,
}

struct Fragment {
    body: Body,
    pipeline: Pipeline,
    bytes: Vec<u8>,
    references: Vec<Relocation>,
}

impl Fragment {
    fn assemble(image: &mut Object, body: Body, pipeline: Pipeline) -> Result<Self, String> {
        let begin = image.text.len();
        let first = image.relocations.len();
        generate(image, body.clone(), pipeline)?;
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
            pipeline,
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
        super::attempt(options.ranges, |search| {
            self.assemble(module, options, &plan, search)
        })
    }

    pub fn emit_without_search(
        &mut self,
        module: &Module,
        options: &Options<'_>,
    ) -> Result<Emitted, String> {
        let plan = Encoding::new(module, options)?;
        self.assemble(module, options, &plan, false)
    }

    fn assemble(
        &mut self,
        module: &Module,
        options: &Options<'_>,
        plan: &Encoding,
        search: bool,
    ) -> Result<Emitted, String> {
        let mut next = BTreeMap::new();
        let mut reused = 0;
        let image = plan.group(
            module,
            options,
            0..module.graphs.len(),
            search,
            Some(&mut self.trials),
            |image, body, pipeline| {
                let saved = self
                    .fragments
                    .remove(&body.name)
                    .filter(|f| f.pipeline == pipeline && f.body == body);
                let piece = match saved {
                    Some(piece) => {
                        reused += 1;
                        piece.append(image);
                        piece
                    }
                    None => Fragment::assemble(image, body, pipeline)?,
                };
                next.insert(piece.body.name.clone(), piece);
                Ok(())
            },
        )?;
        let emitted = image.encode(options.linux, reused)?;
        self.fragments = next;
        Ok(emitted)
    }
}
