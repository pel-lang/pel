use super::*;

pub(super) struct Element {
    view: Value,
    encoding: Option<ByteField>,
    index: Value,
    pub(super) ty: Type,
    fields: Vec<(String, Type, usize)>,
}

impl Element {
    fn owns(&self) -> bool {
        self.fields.iter().any(|(_, ty, _)| ty.owned())
    }
    fn matches(&self, ty: Type) -> bool {
        match ty {
            Type::Record(id, _) => self.ty == Type::Record(id, Mode::Owned),
            _ => self.ty == ty,
        }
    }
    fn scalar(&self) -> Option<Lane> {
        self.ty.scalar_unit().map(|unit| Lane {
            unit,
            offset: self.fields[0].2,
            order: self.encoding.map(|w| w.order),
        })
    }
}

impl Build<'_, '_> {
    fn locate(&mut self, access: &Element, write: bool) -> Result<Value> {
        let (view, index) = (access.view, access.index);
        let extent = access.encoding.map_or(1, |field| field.unit.width());
        let Type::View(unit, writable) = self.ty(view) else {
            return Err(self.error("index needs a view"));
        };
        if write && !writable {
            return Err(self.error("write through shared slice"));
        }
        self.checked(
            Op::Locate(view, index, Footprint { write, extent }),
            Type::Cell(unit, write),
            self.graph.regs[view].from,
        )
    }
    pub(super) fn indexed(&mut self, x: &Expr) -> Result<Option<Element>> {
        let mut path = Vec::new();
        let mut root = x;
        while let Kind::Field(base, field) = &root.kind {
            path.push(field.as_str());
            root = base;
        }
        let Kind::Index(base, at, encoding) = &root.kind else {
            return Ok(None);
        };
        let (view, unit, _) = self.slice(base)?;
        let index = self.word(at)?;
        let unit = if let Some(field) = encoding {
            if unit != Unit::BYTE || !field.unit.integer() {
                return Err(self.error("byte access needs a byte slice and an integer"));
            }
            field.unit
        } else {
            unit
        };
        self.element(view, index, unit, *encoding, path).map(Some)
    }

    fn element(
        &self,
        view: Value,
        index: Value,
        unit: Unit,
        encoding: Option<ByteField>,
        path: Vec<&str>,
    ) -> Result<Element> {
        let mut fields = Vec::new();
        let ty = match unit.value_type() {
            Type::Record(id, _) => {
                let mut layout = self.memory.row(id)?;
                let mut offset = 0;
                for name in path.into_iter().rev() {
                    self.inspect(layout.ty)?;
                    let (delta, member) = layout
                        .field(name)
                        .ok_or_else(|| self.error(format!("unknown element field '{name}'")))?;
                    offset += delta;
                    layout = member;
                }
                layout.visit(offset, "", &mut fields);
                layout.ty
            }
            ty if path.is_empty() => {
                fields.push((String::new(), ty, 0));
                ty
            }
            _ => return Err(self.error("only record elements have fields")),
        };
        Ok(Element {
            encoding,
            view,
            index,
            ty,
            fields,
        })
    }

    pub(super) fn lend_element(
        &mut self,
        name: &str,
        writable: bool,
        stored: Type,
        value: &Expr,
    ) -> Result<()> {
        let Type::View(expected, unique) = stored else {
            return Err(self.error("expected a single element loan"));
        };
        let missing = "expected an indexed element or a loan of one element";
        let Kind::Index(base, at, None) = &value.kind else {
            let src = match &value.kind {
                Kind::Call(f, _, args, q) => {
                    let Projection::Value(p, ty) = self.call_projection(f, args, *q)? else {
                        return Err(self.error(missing));
                    };
                    if !ty.requires_place() {
                        return Err(self.error(missing));
                    }
                    p
                }
                _ if value.path().is_some() => {
                    let p = self.place(value)?;
                    let src = *self.elements.get(&p).ok_or_else(|| self.error(missing))?;
                    if unique && !self.graph.places[p].mutable {
                        return Err(self.error("an exclusive payload needs a mutable element"));
                    }
                    src
                }
                _ => return Err(self.error(missing)),
            };
            let span = self.load(src);
            return self.bind_value(name, writable, Some(stored), span);
        };
        let (view, unit, edit) = self.slice(base)?;
        if expected != unit {
            return Err(self.error(self.mismatch(expected.value_type(), unit.value_type())));
        }
        if unique && !edit {
            return Err(self.error("an exclusive payload needs a mutable element"));
        }
        let lo = self.word(at)?;
        let hi = if let Kind::Number(n, _, _) = at.kind {
            self.num(n.wrapping_add(1))
        } else {
            let one = self.num(1);
            self.raw(
                Op::Binary(Binary::Word(WordOp::WrapAdd), lo, one),
                WORD,
                None,
            )
        };
        let span = self.checked(
            Op::Part(view, lo, hi),
            self.ty(view),
            self.graph.regs[view].from,
        )?;
        self.bind_value(name, writable, Some(stored), span)
    }

    pub(super) fn element_payload(&mut self, src: Slot, name: &str, edit: bool) -> Result<()> {
        let view = self.load(src);
        let Type::View(unit, writable) = self.ty(view) else {
            return Err(self.error("missing element loan"));
        };
        if edit && !writable {
            return Err(self.error("a shared element needs an immutable binding"));
        }
        let zero = self.num(0);
        let access = self.element(view, zero, unit, None, Vec::new())?;
        let ty = match access.ty {
            Type::Record(id, _) => Type::Record(id, if edit { Mode::Unique } else { Mode::Shared }),
            other => other,
        };
        let item = self.element_place(name, access, ty, edit)?;
        self.elements.insert(item, src);
        Ok(())
    }

    fn field_place(&mut self, name: &str, cell: Value, offset: usize, ty: Type) -> Result<Slot> {
        let writable = matches!(self.ty(cell), Type::Cell(_, true));
        let leaf = match ty {
            Type::Buffer(u) if writable => Type::Edit(u),
            Type::Buffer(u) => Type::View(u, false),
            Type::Number(_) | Type::Bool => ty,
            _ => return Err(self.error("expected a stored field")),
        };
        let p = self.bind(name, leaf, writable, self.graph.regs[cell].from)?;
        self.graph.places[p].address = Some((cell, offset));
        self.push(Op::Project(p), None, None);
        Ok(p)
    }

    pub(super) fn borrowed_place(&mut self, x: &Expr, edit: bool) -> Result<Option<Slot>> {
        if x.path().is_some() {
            return self.place(x).map(Some);
        }
        match &x.kind {
            Kind::Field(base, key) => {
                let Some(p) = self.borrowed_place(base, edit)? else {
                    return Ok(None);
                };
                let slot = self.member(p, key)?;
                self.observe(slot);
                Ok(Some(slot))
            }
            Kind::Call(f, _, _, q) if self.returns_element(f, *q) => {
                let name = self.temporary();
                self.declaration(&name, edit, None, x)?;
                self.slot(&name).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn scalar_place(&mut self, x: &Expr, u: Unit) -> Result<Slot> {
        let p = if let Some(p) = self.borrowed_place(x, true)? {
            p
        } else {
            let access = self
                .indexed(x)?
                .ok_or_else(|| self.error("a mutable scalar requires an editable place"))?;
            if access.encoding.is_some() {
                return Err(self.error("an encoded byte field cannot be borrowed for editing"));
            }
            if access.ty != u.value_type() {
                return Err(self.error("different borrowed element type"));
            }
            let addr = self.locate(&access, true)?;
            self.field_place("", addr, access.fields[0].2, access.ty)?
        };
        let place = &self.graph.places[p];
        if place.ty != u.value_type() {
            return Err(self.error(self.mismatch(Type::ScalarRef(u, Mode::Unique), place.ty)));
        }
        if !place.mutable {
            return Err(self.error("a mutable scalar requires an editable place"));
        }
        Ok(p)
    }

    pub(super) fn buffer_place(&mut self, x: &Expr) -> Result<Slot> {
        if let Some(p) = self.borrowed_place(x, true)? {
            return Ok(p);
        }
        let access = self
            .indexed(x)?
            .ok_or_else(|| self.error("expected a buffer place"))?;
        if !access.ty.owned() {
            return Err(self.error("expected a buffer field"));
        }
        let addr = self.locate(&access, true)?;
        self.field_place("", addr, access.fields[0].2, access.ty)
    }

    pub(super) fn read_value(&mut self, access: &Element) -> Result<Value> {
        let writable = matches!(self.ty(access.view), Type::View(_, true));
        if access.ty.owned() {
            let addr = self.locate(access, writable)?;
            let p = self.field_place("", addr, access.fields[0].2, access.ty)?;
            return Ok(self.load(p));
        }
        let lane = access
            .scalar()
            .ok_or_else(|| self.error("expected a scalar field of the element"))?;
        let addr = self.locate(access, false)?;
        Ok(self.raw(Op::Read(addr, lane), access.ty, None))
    }

    pub(super) fn read_element(
        &mut self,
        access: &Element,
        name: &str,
        mutable: bool,
        expected: Option<Type>,
        take: bool,
    ) -> Result<()> {
        if access.ty.owned() && !take {
            let v = self.read_value(access)?;
            return self.bind_value(name, mutable, expected, v);
        }
        if self.instances.affine(access.ty) && !take {
            return Err(self.error("use a loan or take the affine element"));
        }
        if access.owns() {
            if !take {
                return Err(self.error("use a loan or take the owning element"));
            }
            self.need(Effects::Alloc)?;
        }
        if !access.ty.number() && expected.is_some_and(|ty| ty != access.ty) {
            return Err(self.error("different element type"));
        }
        let cell = self.locate(access, take)?;
        if matches!(access.ty, Type::Record(..)) {
            let layout = Layout::of(access.ty, self.records)?;
            self.groups(name, &layout, mutable)?;
        }
        for (suffix, ty, offset) in &access.fields {
            let dest = format!("{name}{suffix}");
            if let Some(unit) = ty.scalar_unit() {
                let lane = Lane {
                    unit,
                    offset: *offset,
                    order: access.encoding.map(|w| w.order),
                };
                let val = self.raw(Op::Read(cell, lane), *ty, None);
                if take {
                    let zero = self.num(0);
                    self.push(Op::Write(cell, lane, zero), None, None);
                }
                let typ = if suffix.is_empty() {
                    expected.unwrap_or(*ty)
                } else {
                    *ty
                };
                let value = self.fit(val, typ)?;
                let p = self.bind(&dest, typ, mutable, None)?;
                self.push(Op::Bind(p, value), None, None);
            } else {
                let src = self.field_place("", cell, *offset, *ty)?;
                let p = self.bind(&dest, *ty, mutable, None)?;
                self.push(Op::Move(src, p), None, None);
            }
        }
        Ok(())
    }

    pub(super) fn element_place(
        &mut self,
        tmp: &str,
        access: Element,
        ty: Type,
        edit: bool,
    ) -> Result<Slot> {
        let cell = self.locate(&access, edit)?;
        let layout = Layout::of(ty, self.records)?;
        self.groups(tmp, &layout, edit)?;
        for (suffix, leaf, offset) in access.fields {
            self.field_place(&format!("{tmp}{suffix}"), cell, offset, leaf)?;
        }
        let p = self.slot(tmp)?;
        self.link_value(p)?;
        Ok(p)
    }

    pub(super) fn aggregate_place(&mut self, x: &Expr, ty: Type) -> Result<Slot> {
        if x.path().is_some() {
            return self.place(x);
        }
        let Type::Record(id, mode) = ty else {
            return Err(self.error("expected a record type"));
        };
        let tmp = self.temporary();
        if mode != Mode::Owned {
            if let Some(p) = self.borrowed_place(x, mode == Mode::Unique)? {
                return Ok(p);
            }
            if let Some(access) = self.indexed(x)? {
                if !access.matches(ty) {
                    return Err(self.error("different record element type"));
                }
                return self.element_place(&tmp, access, ty, mode == Mode::Unique);
            }
        }
        if mode == Mode::Unique {
            return Err(self.error("a mutable argument needs an editable place"));
        }
        self.declaration(&tmp, false, Some(Type::Record(id, Mode::Owned)), x)?;
        self.slot(&tmp)
    }

    pub(super) fn write_element(&mut self, access: &Element, x: &Expr) -> Result<()> {
        self.graph.regs[access.view].assignment_base = true;
        let moved = match &x.kind {
            Kind::Call(f, _, args, false) if f == "move" && args.len() == 1 => Some(&args[0]),
            _ => None,
        };
        let source = moved.unwrap_or(x);
        if let Some(lane) = access.scalar() {
            let v = self.eval(source)?;
            let val = self.fit(v, access.ty)?;
            let addr = self.locate(access, true)?;
            self.push(Op::Write(addr, lane, val), None, None);
            return Ok(());
        }
        let affine = self.instances.affine(access.ty);
        if affine && moved.is_none() && source.path().is_some() {
            return Err(self.error("use move to install an affine value"));
        }
        let root = if access.owns() {
            self.need(Effects::Alloc)?;
            if let Some(named) = moved {
                self.place(named)?
            } else if source.path().is_some() {
                return Err(self.error("use move to install owned storage"));
            } else {
                let tmp = self.temporary();
                self.declaration(&tmp, false, Some(access.ty), source)?;
                self.slot(&tmp)?
            }
        } else {
            self.aggregate_place(source, access.ty)?
        };
        let from = &self.graph.places[root];
        if !access.matches(from.ty) || (access.owns() || affine) && access.ty != from.ty {
            return Err(self.error("different record element type"));
        }

        let base = from.name.clone();
        let mut numbers = Vec::new();
        let mut owners = Vec::new();
        for (suffix, ty, offset) in &access.fields {
            let p = self.slot(&format!("{base}{suffix}"))?;
            match ty.scalar_unit() {
                Some(unit) => {
                    let v = self.load(p);
                    let value = self.fit(v, *ty)?;
                    numbers.push((
                        Lane {
                            unit,
                            offset: *offset,
                            order: access.encoding.map(|w| w.order),
                        },
                        value,
                    ));
                }
                None if ty.owned() && self.graph.places[p].ty == *ty => {
                    owners.push((*offset, *ty, p))
                }
                _ => return Err(self.error("cannot move a borrowed field")),
            }
        }
        let addr = self.locate(access, true)?;
        for (lane, value) in numbers {
            self.push(Op::Write(addr, lane, value), None, None);
        }
        for (offset, ty, src) in owners {
            let dst = self.field_place("", addr, offset, ty)?;
            self.push(Op::Install(dst, src), None, None);
        }
        self.consume(root);
        Ok(())
    }
}
