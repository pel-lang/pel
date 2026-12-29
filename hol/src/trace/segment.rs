use super::{FxMap, Name, Recorder, Recording, Res, RECORDER};
use std::collections::BTreeSet;
use std::mem::size_of;

#[derive(Default)]
pub struct Aliases(Vec<Box<str>>);

impl Aliases {
    pub fn capture() -> Self {
        RECORDER.with_borrow(|state| {
            let Some(Recording::Proof(rec)) = state else {
                return Self::default();
            };
            let names = &rec.variables.names;
            if names.len() > 16384 || names.iter().map(|n| n.len()).sum::<usize>() > 1 << 20 {
                return Self::default();
            }
            Self(names.iter().map(|n| Box::from(&**n)).collect())
        })
    }

    pub fn reserve(&self) {
        RECORDER.with_borrow_mut(|state| {
            if let Some(Recording::Proof(rec)) = state {
                for name in &self.0 {
                    rec.variables.number(name);
                }
            }
        });
    }
}

pub struct Start {
    blocks: usize,
    sealed: usize,
    events: usize,
}

enum Target {
    Seal(usize),
    Variable(usize),
}

struct Patch {
    from: usize,
    to: usize,
    target: Target,
}

struct Section {
    text: String,
    patches: Vec<Patch>,
    uses: Vec<usize>,
    reads: Vec<usize>,
}

pub struct Segment {
    base: usize,
    inputs: Vec<usize>,
    names: Vec<String>,
    reads: Vec<(char, String)>,
    sections: Vec<Section>,
}

pub fn start() -> Res<Option<Start>> {
    RECORDER.with_borrow_mut(|state| {
        let Some(Recording::Proof(rec)) = state else {
            return Ok(None);
        };
        rec.flush(None)?;
        Ok(Some(Start {
            blocks: rec.blocks.len(),
            sealed: rec.sealed,
            events: rec.events,
        }))
    })
}

impl Start {
    pub fn capture(self, limit: usize) -> Res<Option<Segment>> {
        RECORDER.with_borrow_mut(|state| {
            let Some(Recording::Proof(rec)) = state else {
                return Ok(None);
            };
            self.take(rec, limit)
        })
    }

    fn take(self, rec: &mut Recorder, limit: usize) -> Res<Option<Segment>> {
        if self.events != rec.events
            || self.blocks >= rec.blocks.len()
            || rec.end - rec.blocks[self.blocks].start > limit as u64
        {
            return Ok(None);
        }
        let mut result = Segment {
            base: self.sealed,
            inputs: vec![],
            names: vec![],
            reads: vec![],
            sections: vec![],
        };
        let mut inputs = BTreeSet::new();
        let mut names = FxMap::default();
        let mut reads = FxMap::default();
        for at in self.blocks..rec.blocks.len() {
            let text = rec.content(at)?;
            let block = &rec.blocks[at];
            if block.id != Some(self.sealed + result.sections.len() + 1) {
                return Ok(None);
            }
            let uses: Vec<_> = block.uses.iter().copied().collect();
            inputs.extend(uses.iter().copied().filter(|&id| id <= self.sealed));
            let mut patches = vec![];
            let mut offset = 0;
            for line in text.split_inclusive('\n') {
                let start = offset;
                offset += line.len();
                let (skip, variable) = if line.starts_with("v %") {
                    (3, true)
                } else if line.starts_with("SEALED ") {
                    (7, false)
                } else if line.starts_with("seal ") {
                    (5, false)
                } else {
                    continue;
                };
                let digits = line[skip..]
                    .split_ascii_whitespace()
                    .next()
                    .unwrap_or_default();
                let Ok(id) = digits.parse::<usize>() else {
                    return Ok(None);
                };
                if line.starts_with("SEALED ") && !block.uses.contains(&id)
                    || line.starts_with("seal ") && block.id != Some(id)
                {
                    return Ok(None);
                }
                let target = if variable {
                    let Some(long) = rec.variables.names.get(id) else {
                        return Ok(None);
                    };
                    let slot = names.entry(id).or_insert_with(|| {
                        result.names.push(long.to_string());
                        result.names.len() - 1
                    });
                    Target::Variable(*slot)
                } else {
                    Target::Seal(id)
                };
                patches.push(Patch {
                    from: start + skip,
                    to: start + skip + digits.len(),
                    target,
                });
            }
            let mut dependencies = vec![];
            for (kind, name) in &block.reads {
                let n = *reads.entry((*kind, name.clone())).or_insert_with(|| {
                    result.reads.push((*kind, name.to_string()));
                    result.reads.len() - 1
                });
                dependencies.push(n);
            }
            dependencies.sort_unstable();
            dependencies.dedup();
            result.sections.push(Section {
                text,
                patches,
                uses,
                reads: dependencies,
            });
        }
        result.inputs.extend(inputs);
        Ok(Some(result))
    }
}

impl Segment {
    pub fn base(&self) -> usize {
        self.base
    }

    pub fn count(&self) -> usize {
        self.sections.len()
    }

    pub fn inputs(&self) -> &[usize] {
        &self.inputs
    }

    pub fn reads(&self) -> &[(char, String)] {
        &self.reads
    }

    pub fn bytes(&self) -> usize {
        let mut size = size_of::<Self>() + self.sections.capacity() * size_of::<Section>();
        size += self.inputs.capacity() * size_of::<usize>();
        size += self.names.capacity() * size_of::<String>();
        size += self.names.iter().map(String::capacity).sum::<usize>();
        size += self.reads.capacity() * size_of::<(char, String)>();
        size += self.reads.iter().map(|x| x.1.capacity()).sum::<usize>();
        for s in &self.sections {
            size += s.text.capacity() + s.patches.capacity() * size_of::<Patch>();
            size += (s.uses.capacity() + s.reads.capacity()) * size_of::<usize>();
        }
        size
    }

    pub fn dependencies(&self, part: usize) -> (&[usize], &[usize]) {
        let section = &self.sections[part];
        (&section.uses, &section.reads)
    }

    pub fn append(&self, replace: &[usize]) -> Res<Option<usize>> {
        self.restore(None, replace)
    }

    pub fn append_one(&self, part: usize, replace: &[usize]) -> Res<Option<usize>> {
        self.restore(Some(part), replace)
    }

    fn restore(&self, part: Option<usize>, replace: &[usize]) -> Res<Option<usize>> {
        RECORDER.with_borrow_mut(|state| {
            let Some(Recording::Proof(rec)) = state else {
                return Ok(None);
            };
            self.write(rec, part, replace)
        })
    }

    fn write(
        &self,
        rec: &mut Recorder,
        part: Option<usize>,
        replace: &[usize],
    ) -> Res<Option<usize>> {
        use std::fmt::Write;

        let base = rec.sealed;
        let (sections, previous, inputs) = match part {
            Some(n) => {
                let Some(section) = self.sections.get(n) else {
                    return Ok(None);
                };
                (
                    std::slice::from_ref(section),
                    self.base + n,
                    section.uses.as_slice(),
                )
            }
            None => (self.sections.as_slice(), self.base, self.inputs.as_slice()),
        };
        if replace.len() != inputs.len() || replace.iter().any(|&n| n == 0 || n > base) {
            return Ok(None);
        }
        rec.flush(None)?;
        let relocate = |id: usize| {
            if id > previous {
                base + (id - previous)
            } else {
                replace[inputs.binary_search(&id).unwrap()]
            }
        };
        let symbols = self
            .reads
            .iter()
            .map(|(kind, n)| (*kind, Name::from(n.as_str())))
            .collect::<Vec<_>>();
        for section in sections {
            let mut w = rec.writer();
            let mut pos = 0;
            for patch in &section.patches {
                let number = match patch.target {
                    Target::Seal(id) => relocate(id),
                    Target::Variable(at) => w.variables.number(&self.names[at]),
                };
                w.out.push_str(&section.text[pos..patch.from]);
                let _ = write!(w.out, "{number}");
                pos = patch.to;
            }
            w.out.push_str(&section.text[pos..]);
            w.uses.extend(section.uses.iter().map(|&n| relocate(n)));
            w.reads
                .extend(section.reads.iter().map(|&n| symbols[n].clone()));
            rec.sealed += 1;
            rec.block(w, Some(rec.sealed))?;
        }
        Ok(Some(base))
    }
}
