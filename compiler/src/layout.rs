use crate::tree::{Mode, Record, Type};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Leaf {
    pub path: String,
    pub ty: Type,
    pub address: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    pub ty: Type,
    pub groups: Vec<(String, Type)>,
    pub leaves: Vec<Leaf>,
}

impl Layout {
    pub fn of(ty: Type, records: &[Record]) -> Result<Self, String> {
        let mut result = Layout {
            ty,
            groups: vec![],
            leaves: vec![],
        };
        result.place(String::new(), ty, Mode::Owned, records, &mut Vec::new())?;
        Ok(result)
    }

    fn place(
        &mut self,
        path: String,
        ty: Type,
        outer: Mode,
        types: &[Record],
        active: &mut Vec<usize>,
    ) -> Result<(), String> {
        if let Type::Record(id, m) = ty {
            let r = &types[id];
            if active.contains(&id) {
                return Err(format!("recursive record '{}' needs indirection", r.name));
            }
            if active.len() >= 96 {
                return Err("layout nesting too deep".into());
            }
            let mode = if outer == Mode::Owned { m } else { outer };
            self.groups.push((path.clone(), Type::Record(id, mode)));
            active.push(id);
            for (name, field) in &r.fields {
                self.place(format!("{path}.{name}"), *field, mode, types, active)?;
            }
            active.pop();
            return Ok(());
        }
        if self.leaves.len() >= 65535 {
            return Err("record layout too large".into());
        }
        let ty = match (outer, ty) {
            (Mode::Unique, Type::Buffer(u)) => Type::Edit(u),
            (Mode::Shared, Type::Buffer(u) | Type::View(u, _)) => Type::View(u, false),
            _ => ty,
        };
        let address = matches!(ty, Type::Edit(_)) || outer == Mode::Unique && ty.scalar();
        self.leaves.push(Leaf { path, ty, address });
        Ok(())
    }

    pub fn represented(&self) -> bool {
        matches!(self.ty, Type::Record(..)) || !self.ty.scalar()
    }
}

pub(crate) fn classify(records: &[Record]) -> Result<Vec<bool>, String> {
    let mut affine = Vec::with_capacity(records.len());
    for id in 0..records.len() {
        let layout = Layout::of(Type::Record(id, Mode::Owned), records)?;
        affine.push(
            layout
                .groups
                .iter()
                .any(|(_, ty)| matches!(ty,Type::Record(i,_) if records[*i].affine)),
        );
    }
    Ok(affine)
}

pub fn accepts(request: Type, actual: Type) -> bool {
    match (request, actual) {
        (Type::Record(a, mode), Type::Record(b, access)) if a == b => match mode {
            Mode::Owned => access == Mode::Owned,
            Mode::Unique => access != Mode::Shared,
            Mode::Shared => true,
        },
        _ => request == actual,
    }
}
