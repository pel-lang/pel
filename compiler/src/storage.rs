use crate::tree::{Mode, Record, Representation, Type, Unit};
use std::borrow::Cow;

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
    pub loans: bool,
    copyable: bool,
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

#[derive(Clone, Debug)]
pub(crate) struct Destruction {
    pub name: String,
    pub fields: Vec<(usize, Unit)>,
}

fn aligned(n: usize, width: usize) -> usize {
    n.next_multiple_of(width)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Access {
    Public,
    Element,
    Copy,
}

impl Storage {
    fn permits(&self, records: &[Record], access: Access) -> bool {
        if let Type::Record(id, _) = self.ty {
            if records[id].affine {
                return false;
            }
            match records[id].representation {
                Representation::Open => {}
                Representation::Sealed { zero: true, .. } if access != Access::Public => {}
                Representation::Sum { zero: true, .. } if access == Access::Element => return true,
                _ => return false,
            }
        }
        self.fields
            .iter()
            .all(|(_, _, child)| child.permits(records, access))
    }

    fn shape(ty: Type, records: &[Record]) -> Result<Self> {
        let mut fields = Vec::new();
        let (stride, align) = match ty {
            Type::Number(u) => (u.width(), u.width()),
            Type::Buffer(_) | Type::View(..) => (16, 8),
            Type::Bool => (1, 1),
            Type::Record(id, Mode::Owned) => {
                if records[id].groups_loans() {
                    return Err(format!(
                        "'{}' groups loans for a call and cannot be stored",
                        records[id].label()
                    ));
                }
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
            _ => return Err("stored records require scalar fields or owning buffers".into()),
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
            .map(|(id, _)| Storage::shape(Unit::row(id).value_type(), records))
            .collect();
        let mut drops = std::collections::BTreeMap::new();
        let mut frames = Vec::new();
        let mut sealed = Vec::new();
        for (id, result) in rows.iter_mut().enumerate() {
            let record = &records[id];
            if record.groups_loans() {
                if record.affine
                    || !record
                        .fields
                        .iter()
                        .all(|(_, ty)| ty.requires_place() || matches!(ty, Type::View(..)))
                {
                    return Err(format!(
                        "'{}' must group only borrowed fields",
                        record.label()
                    ));
                }
                sealed.push(true);
                frames.push(Frame {
                    bytes: 0,
                    loans: true,
                    copyable: false,
                    fields: Vec::new(),
                });
                continue;
            }
            let row = result.as_ref().map_err(Clone::clone)?;
            sealed.push(!row.permits(records, Access::Public));
            let mut leaves = Vec::new();
            row.visit(0, "", &mut leaves);
            let invalid = leaves.iter().any(|(_, ty, _)| !ty.scalar() && !ty.owned());
            frames.push(Frame {
                bytes: row.stride,
                loans: false,
                copyable: leaves.iter().all(|(_, ty, _)| ty.scalar())
                    && row.permits(records, Access::Copy),
                fields: leaves,
            });
            if !row.permits(records, Access::Element) {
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
                *result = Err("stored records require scalar fields or owning buffers".into());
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
                if let Some(id) = unit.base_record() {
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
        let mut names = std::collections::BTreeMap::new();
        for (id, record) in records.iter().enumerate() {
            if names.insert(record.name.clone(), id).is_some() {
                return Err(format!("duplicate record instance '{}'", record.name));
            }
        }
        Ok(Self {
            rows,
            drops,
            names,
            frames,
            sealed,
        })
    }

    pub(crate) fn releases(
        &self,
        units: impl Iterator<Item = Unit>,
    ) -> Vec<(Unit, Cow<'_, Destruction>)> {
        let mut work = units.collect::<Vec<_>>();
        let mut selected = std::collections::BTreeMap::new();
        while let Some(unit) = work.pop() {
            if selected.contains_key(&unit) {
                continue;
            }
            let drop = if let Some(inner) = unit.inner() {
                Cow::Owned(Destruction {
                    name: self.release_name(unit).unwrap().into_owned(),
                    fields: vec![(0, inner)],
                })
            } else if let Some(drop) = unit.base_record().and_then(|id| self.drops.get(&id)) {
                Cow::Borrowed(drop)
            } else {
                continue;
            };
            work.extend(drop.fields.iter().map(|&(_, u)| u));
            selected.insert(unit, drop);
        }
        let mut entries = selected.into_iter().collect::<Vec<_>>();
        entries.sort_unstable_by(|a, b| a.1.name.cmp(&b.1.name));
        entries
    }

    pub(crate) fn managed(&self, unit: Unit) -> Option<Unit> {
        (unit.inner().is_some()
            || unit
                .base_record()
                .is_some_and(|id| self.drops.contains_key(&id)))
        .then_some(unit)
    }

    pub(crate) fn release_name(&self, unit: Unit) -> Option<Cow<'_, str>> {
        if unit.inner().is_some() {
            let leaf = Unit::leaf(unit.atom);
            let tail = if let Some(row) = leaf.base_record() {
                format!("r{row}")
            } else if leaf.unsigned() {
                leaf.width().to_string()
            } else {
                leaf.scalar_symbol()
            };
            Some(format!("buffer.{}.{tail}", unit.layers).into())
        } else {
            self.drops
                .get(&unit.base_record()?)
                .map(|d| d.name.as_str().into())
        }
    }

    pub(crate) fn copyable_record(&self, id: usize) -> bool {
        self.frames[id].copyable
    }

    pub(crate) fn needs_drop(&self, ty: Type) -> bool {
        match ty {
            Type::Record(id, Mode::Owned) => self.frames[id]
                .fields
                .iter()
                .any(|(_, field, _)| field.owned()),
            _ => ty.owned(),
        }
    }

    pub(crate) fn sealed(&self, unit: Unit) -> bool {
        unit.base_record().is_some_and(|id| self.sealed[id])
    }

    pub fn frame_bytes(&self, name: &str) -> Result<usize> {
        self.names
            .get(name)
            .ok_or_else(|| format!("no instance of '{name}'"))
            .and_then(|&i| {
                if self.frames[i].loans {
                    Err(format!("'{name}' has no stored layout"))
                } else {
                    Ok(self.frames[i].bytes)
                }
            })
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
        if let Type::View(u, _) | Type::Edit(u) | Type::Buffer(u) = ty {
            if let Some(id) = u.base_record() {
                self.row(id)?;
            }
        }
        Ok(())
    }
    pub(crate) fn stride(&self, unit: Unit) -> usize {
        if unit.inner().is_some() {
            16
        } else if let Some(id) = unit.base_record() {
            self.row(id).unwrap().stride
        } else {
            unit.width()
        }
    }
}
