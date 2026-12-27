use crate::tree::{Mode, Record, Representation, Type, Unit};

type Result<T> = std::result::Result<T, String>;

#[derive(Debug)]
pub struct Storage {
    pub ty: Type,
    pub stride: usize,
    pub align: usize,
    fields: Vec<(String, usize, Storage)>,
}

#[derive(Debug)]
pub(crate) struct Frame {
    pub bytes: usize,
    pub fields: Vec<(String, Type, usize)>,
}
#[derive(Debug)]
pub struct Memory {
    pub(crate) frames: Vec<Frame>,
    rows: Vec<Result<Storage>>,
    names: std::collections::BTreeMap<String, usize>,
    drops: std::collections::BTreeMap<usize, Destruction>,
    sealed: Vec<bool>,
}

#[derive(Debug)]
pub(crate) struct Destruction {
    pub name: String,
    pub fields: Vec<(usize, Unit)>,
}

fn aligned(n: usize, width: usize) -> usize {
    n.next_multiple_of(width)
}

impl Storage {
    fn permits(&self, records: &[Record], default: bool) -> bool {
        if let Type::Record(id, _) = self.ty {
            if records[id].affine {
                return false;
            }
            match records[id].representation {
                Representation::Open => {}
                Representation::Sealed { zero: true, .. } if default => {}
                Representation::Sum { zero: true, .. } if default => return true,
                _ => return false,
            }
        }
        self.fields
            .iter()
            .all(|(_, _, child)| child.permits(records, default))
    }

    fn shape(ty: Type, records: &[Record]) -> Result<Self> {
        let mut fields = Vec::new();
        let (stride, align) = match ty {
            Type::Number(u) => (u.width(), u.width()),
            Type::Buffer(_) | Type::View(..) => (16, 8),
            Type::Bool => (8, 8),
            Type::Record(id, Mode::Owned) => {
                let mut len = 0;
                let mut alignment = 1;
                for (name, ty) in &records[id].fields {
                    let value = Storage::shape(*ty, records)
                        .map_err(|why| format!("{}.{}: {why}", records[id].name, name))?;
                    let offset = aligned(len, value.align);
                    len = offset + value.stride;
                    alignment = alignment.max(value.align);
                    fields.push((name.clone(), offset, value));
                }
                (aligned(len, alignment), alignment)
            }
            _ => return Err("stored records require unsigned fields or owning buffers".into()),
        };
        Ok(Self {
            ty,
            stride,
            align,
            fields,
        })
    }

    pub fn field(&self, name: &str) -> Option<(usize, &Storage)> {
        self.fields
            .iter()
            .find(|(n, _, _)| n == name)
            .map(|(_, off, node)| (*off, node))
    }

    pub(crate) fn visit(&self, base: usize, path: &str, out: &mut Vec<(String, Type, usize)>) {
        if self.fields.is_empty() {
            out.push((path.to_owned(), self.ty, base));
        } else {
            for (name, offset, child) in &self.fields {
                child.visit(base + offset, &format!("{path}.{name}"), out);
            }
        }
    }
}

impl Memory {
    pub(crate) fn new(records: &[Record]) -> Result<Self> {
        let mut rows: Vec<_> = records
            .iter()
            .enumerate()
            .map(|(id, _)| Storage::shape(Unit::Row(id).value_type(), records))
            .collect();
        let mut drops = std::collections::BTreeMap::new();
        let mut frames = Vec::new();
        let mut sealed = Vec::new();
        for (id, result) in rows.iter_mut().enumerate() {
            let row = result.as_ref().map_err(Clone::clone)?;
            sealed.push(!row.permits(records, false));
            let mut leaves = Vec::new();
            row.visit(0, "", &mut leaves);
            let invalid = leaves
                .iter()
                .any(|(_, ty, _)| !matches!(ty, Type::Number(_) | Type::Buffer(_)));
            frames.push(Frame {
                bytes: row.stride,
                fields: leaves,
            });
            if !row.permits(records, true) {
                let subject = if matches!(records[id].representation, Representation::Sum { .. }) {
                    "an enum"
                } else {
                    "a sealed value"
                };
                *result = Err(format!(
                    "'{}' contains {subject} without a zero constructor",
                    records[id].name
                ));
                continue;
            }
            if invalid {
                *result = Err("stored records require unsigned fields or owning buffers".into());
                continue;
            }
            let fields: Vec<_> = frames[id]
                .fields
                .iter()
                .rev()
                .filter_map(|&(_, ty, offset)| {
                    if let Type::Buffer(inner) = ty {
                        Some((offset, inner))
                    } else {
                        None
                    }
                })
                .collect();
            if !fields.is_empty() {
                drops.insert(
                    id,
                    Destruction {
                        name: records[id].name.clone(),
                        fields,
                    },
                );
            }
        }
        let mut users = vec![Vec::new(); rows.len()];
        for (&owner, drop) in &drops {
            for &(_, unit) in &drop.fields {
                if let Unit::Row(id) = unit {
                    users[id].push(owner);
                }
            }
        }
        let mut invalid: Vec<_> = rows
            .iter()
            .enumerate()
            .filter_map(|(i, row)| row.is_err().then_some(i))
            .collect();
        while let Some(id) = invalid.pop() {
            for &p in &users[id] {
                if rows[p].is_ok() {
                    rows[p] = Err(format!(
                        "{} owns an invalid element type {}",
                        records[p].name, records[id].name
                    ));
                    drops.remove(&p);
                    invalid.push(p);
                }
            }
        }
        let names = records
            .iter()
            .enumerate()
            .map(|(i, r)| (r.name.clone(), i))
            .collect();
        Ok(Self {
            rows,
            drops,
            names,
            frames,
            sealed,
        })
    }

    pub(crate) fn releases(&self, units: impl Iterator<Item = Unit>) -> Vec<(usize, &Destruction)> {
        let mut work = units.collect::<Vec<_>>();
        let mut selected = std::collections::BTreeMap::new();
        while let Some(unit) = work.pop() {
            let Unit::Row(id) = unit else {
                continue;
            };
            let Some(drop) = self.drops.get(&id) else {
                continue;
            };
            if selected.insert(drop.name.as_str(), (id, drop)).is_none() {
                work.extend(drop.fields.iter().map(|&(_, u)| u));
            }
        }
        selected.into_values().collect()
    }

    pub(crate) fn managed(&self, unit: Unit) -> Option<&str> {
        match unit {
            Unit::Row(id) => self.drops.get(&id).map(|d| d.name.as_str()),
            _ => None,
        }
    }

    pub(crate) fn sealed(&self, unit: Unit) -> bool {
        matches!(unit, Unit::Row(id) if self.sealed[id])
    }

    pub fn frame_bytes(&self, name: &str) -> Result<usize> {
        self.names
            .get(name)
            .map(|&i| self.frames[i].bytes)
            .ok_or_else(|| format!("no instance of '{name}'"))
    }

    pub fn layout(&self, name: &str) -> Result<&Storage> {
        self.row(
            *self
                .names
                .get(name)
                .ok_or_else(|| format!("no instance of '{name}'"))?,
        )
    }

    pub fn row(&self, id: usize) -> Result<&Storage> {
        self.rows
            .get(id)
            .ok_or("unknown element layout")?
            .as_ref()
            .map_err(Clone::clone)
    }

    pub(crate) fn validate(&self, ty: Type) -> Result<()> {
        if let Type::View(Unit::Row(id), _)
        | Type::Edit(Unit::Row(id))
        | Type::Buffer(Unit::Row(id)) = ty
        {
            self.row(id)?;
        }
        Ok(())
    }

    pub(crate) fn stride(&self, unit: Unit) -> usize {
        match unit {
            Unit::Row(id) => self.row(id).unwrap().stride,
            _ => unit.width(),
        }
    }
}
