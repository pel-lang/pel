use super::*;
use crate::layout::accepts;

impl Build<'_, '_> {
    pub(super) fn groups(&mut self, base: &str, layout: &Layout, writable: bool) -> Result<()> {
        for (path, ty) in &layout.groups {
            self.bind(&format!("{base}{path}"), *ty, writable, None)?;
        }
        Ok(())
    }

    fn by_value_type(&self, ty: Type) -> Type {
        match ty {
            Type::Record(id, Mode::Shared | Mode::Unique)
                if self.memory.plain_record(id)
                    || crate::parse::callable::is_function(&self.records[id]) =>
            {
                Type::Record(id, Mode::Owned)
            }
            _ => ty,
        }
    }

    pub(super) fn actuals(
        &mut self,
        id: usize,
        args: &[Expr],
        q: bool,
        scoped: bool,
    ) -> Result<Vec<Actual>> {
        let sig = self.instances.signature(id);
        if sig.cleanup.is_some() != scoped {
            return Err(self.error("a scoped acquisition requires a using binding"));
        }
        if sig.parameters.len() != args.len() {
            return Err(self.error(format!("wrong number of inputs to '{}'", sig.symbol)));
        }
        if sig.result.fails() != q || q && !self.can_propagate() {
            return Err(self.error(format!(
                "check error propagation on call to '{}'",
                sig.symbol
            )));
        }
        self.need(sig.effects)?;
        let mut inputs = Vec::new();
        let mut loans = Vec::new();
        let mut captures = Vec::new();
        for (x, layout) in args.iter().zip(&sig.parameters) {
            match layout.ty {
                Type::Buffer(_) => {
                    let tmp = self.temporary();
                    self.declaration(&tmp, false, Some(layout.ty), x)?;
                    inputs.push(Actual::Transfer(self.slot(&tmp)?));
                }
                Type::Edit(u) => {
                    let (p, unit) = self.buffer(x)?;
                    if u != unit {
                        return Err(self.error("wrong buffer element type"));
                    }
                    inputs.push(Actual::Edit(p));
                    loans.push((p, Mode::Unique));
                }
                Type::Record(_, access) => {
                    if (layout.leaves.iter().any(|v| v.ty.owned())
                        || (access == Mode::Owned && self.instances.affine(layout.ty)))
                        && x.path().is_some()
                    {
                        return Err(
                            self.error("use move to transfer ownership of a named argument")
                        );
                    }
                    let root = self.aggregate_place(x, layout.ty)?;
                    if access != Mode::Owned {
                        loans.push((root, access));
                        if access == Mode::Shared {
                            captures.extend(self.capture(root)?);
                        }
                    }
                    let record = &self.graph.places[root];
                    let actual = if access == Mode::Owned {
                        self.by_value_type(record.ty)
                    } else {
                        record.ty
                    };
                    if !accepts(layout.ty, actual) {
                        return Err(self.error(format!(
                            "record type or access mode mismatch: expected {}, found {}",
                            self.describe(layout.ty),
                            self.describe(record.ty)
                        )));
                    }
                    if access == Mode::Unique && !record.mutable {
                        return Err(self.error("record is not editable"));
                    }
                    let base = record.name.clone();
                    for leaf in &layout.leaves {
                        let p = self.slot(&format!("{base}{}", leaf.path))?;
                        let item = &self.graph.places[p];
                        if leaf.ty.owned() {
                            inputs.push(Actual::Transfer(p));
                        } else if leaf.address {
                            let exact = item.ty == leaf.ty
                                || matches!((item.ty,leaf.ty),(Type::Buffer(x),Type::Edit(y)) if x==y);
                            if !item.mutable || !exact {
                                return Err(self.error(format!("cannot edit '{}'", item.name)));
                            }
                            inputs.push(Actual::Edit(p));
                        } else {
                            let value = self.load(p);
                            inputs.push(Actual::Value(self.fit(value, leaf.ty)?));
                        }
                    }
                }
                ty => {
                    let v = self.eval(x)?;
                    inputs.push(Actual::Value(self.fit(v, ty)?));
                }
            }
        }
        self.loans_ready(&loans)?;
        self.rights.call = captures;
        Ok(inputs)
    }

    pub(super) fn project_call(
        &mut self,
        id: usize,
        name: &str,
        writable: bool,
        args: &[Expr],
        q: bool,
        scoped: bool,
    ) -> Result<()> {
        let sig = self.instances.signature(id);
        let layout = sig.output.as_ref().unwrap();
        let mut inputs = self.actuals(id, args, q, scoped)?;
        self.groups(name, layout, writable)?;
        for leaf in &layout.leaves {
            let p = self.bind(&format!("{name}{}", leaf.path), leaf.ty, writable, None)?;
            if leaf.ty.owned() {
                self.push(Op::New(p), None, None);
            }
            inputs.push(Actual::Out(p));
        }
        self.emit(Op::Call(id, inputs), None, None, q)?;
        Ok(())
    }

    fn construct(
        &mut self,
        name: &str,
        writable: bool,
        ty: Type,
        fields: &[(String, Expr)],
    ) -> Result<()> {
        let Type::Record(id, Mode::Owned) = ty else {
            return Err(self.error("expected a record value"));
        };
        self.inspect(ty)?;
        let record = &self.records[id];
        if record.fields.len() != fields.len() {
            return Err(self.error(format!("expected all fields of '{}'", record.name)));
        }
        let start = self.graph.places.len();
        let tmp = format!("$building{start}");
        self.bind(&tmp, ty, writable, None)?;
        let mut used = BTreeSet::new();
        for (field, x) in fields {
            let Some((_, field_ty)) = record.fields.iter().find(|(k, _)| k == field) else {
                return Err(self.error(format!("unknown field '{field}'")));
            };
            if !used.insert(field) {
                return Err(self.error(format!("repeated field '{field}'")));
            }
            self.declaration(&format!("{tmp}.{field}"), writable, Some(*field_ty), x)?;
        }
        for p in &mut self.graph.places[start..] {
            if let Some(suffix) = p.name.strip_prefix(&tmp) {
                p.name = format!("{name}{suffix}");
            }
        }
        Ok(())
    }

    pub(super) fn transfer(
        &mut self,
        name: &str,
        writable: bool,
        src: Slot,
        ty: Type,
    ) -> Result<()> {
        if !matches!(ty, Type::Record(_, Mode::Owned)) {
            return Err(self.error("cannot move a borrowed record"));
        }
        let layout = Layout::of(ty, self.records)?;
        let from = self.graph.places[src].name.clone();
        self.groups(name, &layout, writable)?;
        for leaf in &layout.leaves {
            let p = self.slot(&format!("{from}{}", leaf.path))?;
            let parent = matches!(leaf.ty, Type::View(..)).then_some(p);
            let q = self.bind(&format!("{name}{}", leaf.path), leaf.ty, writable, parent)?;
            if leaf.ty.owned() {
                self.push(Op::Move(p, q), None, None);
            } else {
                let v = self.load(p);
                self.push(Op::Bind(q, v), None, None);
            }
        }
        self.consume(src);
        Ok(())
    }

    pub(super) fn product_binding(
        &mut self,
        name: &str,
        writable: bool,
        annotation: Option<Type>,
        x: &Expr,
    ) -> Result<bool> {
        let line = self.line;
        let check = |ty| {
            if let Some(expected) = annotation.filter(|t| *t != ty) {
                Err(format!(
                    "line {line}: incompatible record or returned value type: expected {}, found {}",
                    self.describe(expected), self.describe(ty)
                ))
            } else {
                Ok(())
            }
        };
        match &x.kind {
            Kind::Name(_) | Kind::Field(..) if x.path().is_some() => {
                let src = self.resolve_place(x)?;
                let ty = self.by_value_type(self.graph.places[src].ty);
                let Type::Record(id, access) = ty else {
                    return Ok(false);
                };
                if access != Mode::Owned {
                    return Err(self.error("cannot take ownership of a borrowed record"));
                }
                check(ty)?;
                let fields = &self.memory.frames[id].fields;
                if self.instances.affine(ty) || fields.iter().any(|(_, t, _)| !t.scalar()) {
                    return Err(
                        self.error("use move to transfer a record with non-copyable fields")
                    );
                }
                self.observe(src);
                self.transfer(name, writable, src, ty)?;
            }
            Kind::Variant(ty, case, value) => {
                check(*ty)?;
                self.variant(name, writable, *ty, case, value.as_deref())?;
            }
            Kind::Record(ty, fields) => {
                let ty = *ty;
                check(ty)?;
                self.construct(name, writable, ty, fields)?;
            }
            Kind::Call(f, _, args, false) if f == "move" && args.len() == 1 => {
                let from = self.resolve_place(&args[0])?;
                let ty = self.graph.places[from].ty;
                if !matches!(ty, Type::Record(..)) {
                    return Ok(false);
                }
                if matches!(ty, Type::Record(_, Mode::Shared | Mode::Unique)) {
                    return Err(self.error("cannot move a borrowed record"));
                }
                check(ty)?;
                self.observe(from);
                self.transfer(name, writable, from, ty)?;
            }
            Kind::Call(f, _, args, q) => {
                let Some(id) = self.instances.get(f) else {
                    return Ok(false);
                };
                let sig = self.instances.signature(id);
                let Some(layout) = &sig.output else {
                    return Ok(false);
                };
                check(layout.ty)?;
                self.project_call(id, name, writable, args, *q, false)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(super) fn assign(&mut self, dest: Slot, x: &Expr) -> Result<()> {
        let target = &self.graph.places[dest];
        if !target.mutable {
            return Err(self.error("assignment requires a mutable place"));
        }
        let ty = match target.ty {
            t if t.scalar() => {
                let v = self.eval(x)?;
                let v = self.fit(v, t)?;
                self.observe(dest);
                self.push(Op::Bind(dest, v), None, None);
                return Ok(());
            }
            Type::Record(id, Mode::Owned | Mode::Unique) => Type::Record(id, Mode::Owned),
            Type::Buffer(u) | Type::Edit(u) => Type::Buffer(u),
            _ => return Err(self.error("cannot reassign a borrowed view")),
        };
        let layout = Layout::of(ty, self.records)?;
        if self.instances.affine(ty)
            || layout
                .leaves
                .iter()
                .any(|l| !l.ty.owned() && !l.ty.scalar())
        {
            return Err(self.error("cannot replace an affine record or a record containing views"));
        }
        if layout.leaves.iter().any(|l| l.ty.owned()) {
            self.need(Effects::Alloc)?;
        }
        let base = target.name.clone();
        let temp = self.temporary();
        self.declaration(&temp, false, Some(ty), x)?;
        self.observe(dest);
        for leaf in &layout.leaves {
            let from = self.slot(&format!("{temp}{}", leaf.path))?;
            let to = self.slot(&format!("{base}{}", leaf.path))?;
            if leaf.ty.owned() {
                self.push(Op::Install(to, from), None, None);
            } else {
                let v = self.load(from);
                self.push(Op::Bind(to, v), None, None);
            }
        }
        Ok(())
    }

    pub(super) fn publish(&mut self, args: &[Expr]) -> Result<()> {
        let x = match (self.graph.sig.result, args) {
            (ResultType::Value(_), [x]) => x,
            (
                ResultType::Fallible(_),
                [x, Expr {
                    kind: Kind::Number(0, Unit::WORD, _),
                    ..
                }],
            ) => x,
            _ => return Err(self.error("return a complete value on success or use fail")),
        };
        let layout = self.graph.sig.output.clone().unwrap();
        let name = self.temporary();
        self.declaration(&name, false, Some(layout.ty), x)?;
        let mut payload = Vec::new();
        for leaf in &layout.leaves {
            let p = self.slot(&format!("{name}{}", leaf.path))?;
            payload.push(if leaf.ty.owned() {
                Payload::Owner(p)
            } else {
                Payload::Value(self.load(p))
            });
        }
        if !self.guards.is_empty() {
            let mut staged = 0;
            for field in &mut payload {
                if let Payload::Owner(owner) = field {
                    let dest = self.staged[staged];
                    self.push(Op::Install(dest, *owner), None, None);
                    *owner = dest;
                    staged += 1;
                }
            }
        }
        self.leave(0, Exit::Publish(payload))
    }
}
