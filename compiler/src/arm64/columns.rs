use crate::ir::{End, Graph, Module, Op};
use crate::storage::Frame;
use crate::tree::{Type, Unit};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Columns(BTreeMap<Unit, Split>);

pub(super) struct Split {
    pub owners: usize,
    pub scalars: usize,
    descriptors: Vec<usize>,
}

impl Split {
    fn new(frame: &Frame) -> Option<Self> {
        let mut descriptors = Vec::new();
        for &(_, ty, offset) in &frame.fields {
            match ty {
                Type::Buffer(u) if u.integer() || u == Unit::BOOL => descriptors.push(offset),
                _ if ty.scalar() => {}
                _ => return None,
            }
        }
        let owners = descriptors.len() * 16;
        let scalars = frame.bytes.checked_sub(owners)?;
        if !owners.is_power_of_two() || !scalars.is_power_of_two() || scalars > owners {
            return None;
        }
        Some(Self {
            owners,
            scalars,
            descriptors,
        })
    }

    pub fn field(&self, offset: usize) -> (usize, usize) {
        match self.descriptors.binary_search(&offset) {
            Ok(i) => (0, i * 16),
            Err(i) => (1, offset - i * 16),
        }
    }
}

fn repeated(g: &Graph, start: usize, budget: &mut usize) -> bool {
    let mut visited = BTreeSet::new();
    let mut pending = vec![start];
    while let Some(at) = pending.pop() {
        if !visited.insert(at) {
            if at == start {
                return true;
            }
            continue;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match g.blocks[at].end {
            End::Branch(_, a, b) => pending.extend([a, b]),
            End::Jump(a) => pending.push(a),
            _ => {}
        }
    }
    false
}

impl Columns {
    pub fn get(&self, unit: Unit) -> Option<&Split> {
        self.0.get(&unit)
    }

    pub fn cell(&self, ty: Type) -> Option<&Split> {
        if let Type::Cell(unit, _) = ty {
            self.get(unit)
        } else {
            None
        }
    }

    pub fn choose(module: &Module, live: &[bool]) -> Self {
        let memory = &module.memory;
        let mut candidates = BTreeMap::new();
        for (row, frame) in memory.frames.iter().enumerate() {
            let unit = Unit::row(row);
            if memory.sealed(unit) && memory.managed(unit).is_some() {
                if let Some(shape) = Split::new(frame) {
                    candidates.insert(unit, shape);
                }
            }
        }
        if candidates.is_empty() {
            return Self::default();
        }
        let mut exposed = Vec::new();
        let mut reads = BTreeSet::new();
        let mut budget = 8192;
        for (g, _) in module.graphs.iter().zip(live).filter(|(_, used)| **used) {
            if g.sig.public || g.interface.is_some() {
                exposed.extend(&g.sig.inputs);
                exposed.extend(g.sig.result.value());
            }
            for (i, block) in g.blocks.iter().enumerate() {
                for s in &block.steps {
                    match s.op {
                        Op::Part(view, ..) => exposed.push(g.regs[view].ty),
                        Op::Project(p) if g.places[p].ty.scalar() => {
                            if let Some((cell, _)) = g.places[p].address {
                                exposed.push(g.regs[cell].ty);
                            }
                        }
                        Op::Read(cell, _) => {
                            if let Type::Cell(unit, _) = g.regs[cell].ty {
                                if candidates.contains_key(&unit)
                                    && !reads.contains(&unit)
                                    && repeated(g, i, &mut budget)
                                {
                                    reads.insert(unit);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(ty) = exposed.pop() {
            let index = match ty {
                Type::View(u, _) | Type::Buffer(u) | Type::Edit(u) | Type::Cell(u, _) => {
                    u.base_record()
                }
                Type::Record(i, _) => Some(i),
                _ => None,
            };
            if let Some(i) = index.filter(|&i| seen.insert(i)) {
                candidates.remove(&Unit::row(i));
                exposed.extend(memory.frames[i].fields.iter().map(|f| f.1));
            }
        }
        candidates.retain(|unit, _| reads.contains(unit));
        Self(candidates)
    }
}

#[test]
fn public_or_foreign_storage_reachable_through_an_owner_is_fixed() {
    let mut m = crate::build(
        "seal {
           zero struct Row { score: usize, body: Buffer[u8] }
           zero struct Table { items: Buffer[Row] }
           fn sum(q:&[Row])->usize {
               let mut n=0;
               for i in 0..q.len() { n=n+q[i].score; }
               return n;
           }
           fn count(q:&[Table])->usize {return q.len();}
         }",
    )
    .unwrap();
    let live = vec![true; m.graphs.len()];
    let selected = |m: &Module| Columns::choose(m, &live).0.len();
    assert_eq!(selected(&m), 1);
    let i = m
        .graphs
        .iter()
        .position(|g| g.symbol().ends_with(".count"))
        .unwrap();
    m.graphs[i].sig.public = true;
    assert_eq!(selected(&m), 0);
    m.graphs[i].sig.public = false;
    m.graphs[i].interface = Some(crate::ir::Interface {
        name: "consume".into(),
        abi: crate::tree::ForeignAbi::Adapter,
        args: Default::default(),
        policy: None,
        stack: None,
    });
    assert_eq!(selected(&m), 0);
}
