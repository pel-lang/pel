use super::*;

pub(super) struct Handler {
    code: Slot,
    target: Label,
    mark: usize,
    reached: bool,
}

struct Outcome<'a> {
    ty: Type,
    ok_tag: usize,
    ok: Option<(&'a str, Type)>,
    error_field: &'a str,
    error_type: Type,
}

pub(super) enum Projection {
    Direct,
    Empty,
    Value(Slot, Type),
}

fn exhaustive<'a, 's>(
    line: usize,
    cases: impl Iterator<Item = (&'s str, bool)>,
    arms: &'a [Arm],
) -> Result<Vec<&'a Arm>> {
    let mut by_name = BTreeMap::new();
    for arm in arms {
        if by_name.insert(arm.name.as_str(), arm).is_some() {
            return Err(format!(
                "line {}: duplicate match arm '{}'",
                arm.line, arm.name
            ));
        }
    }
    let mut result = Vec::new();
    for (case, payload) in cases {
        let arm = by_name
            .remove(case)
            .ok_or_else(|| format!("line {line}: missing match arm '{case}'"))?;
        if arm.binding.is_some() != payload {
            return Err(format!(
                "line {}: wrong payload binding for '{case}'",
                arm.line
            ));
        }
        result.push(arm);
    }
    if let Some((name, arm)) = by_name.first_key_value() {
        return Err(format!("line {}: unknown match arm '{name}'", arm.line));
    }
    Ok(result)
}

impl<'a> Build<'a, '_> {
    pub(super) fn can_propagate(&self) -> bool {
        self.recover.is_some() || self.graph.sig.result.fails()
    }
    pub(super) fn propagate(&mut self, code: Value) -> Result<()> {
        if let Some(handler) = &mut self.recover {
            handler.reached = true;
            let (save, mark, target) = (handler.code, handler.mark, handler.target);
            self.push(Op::Bind(save, code), None, None);
            self.cleanup(mark);
            self.close(End::Jump(target));
        } else {
            self.failure(code)?;
        }
        Ok(())
    }

    pub(super) fn returns_record(&self) -> bool {
        matches!(self.graph.sig.result, ResultType::Value(Type::Record(..)))
    }

    pub(super) fn typed_status(&self) -> bool {
        self.recover.is_none() && self.returns_record()
    }

    fn start_recovery(&mut self) -> Result<(Slot, Label)> {
        let code = self.bind("", WORD, true, None)?;
        let target = self.block();
        self.recover = Some(Handler {
            code,
            target,
            mark: self.names.len(),
            reached: false,
        });
        Ok((code, target))
    }

    pub(super) fn lift_status<T>(
        &mut self,
        evaluate: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let outcome = self.outcome(self.graph.sig.result)?;
        if outcome.error_type != WORD {
            return Err(self.error(format!(
                "a numeric status carries usize, {}. Use 'match try' to convert the error",
                self.mismatch(outcome.error_type, WORD)
            )));
        }
        let (code, target) = self.start_recovery()?;
        let value = evaluate(self)?;
        let handler = self.recover.take().unwrap();
        if !handler.reached {
            return Err(self.error("expected a checked operation"));
        }
        let next = self.at.replace(target);
        let success = self.names.split_off(handler.mark);
        let status = self.load(code);
        self.lifted_failure(status)?;
        self.names.truncate(handler.mark);
        self.names.extend(success);
        self.at = next;
        Ok(value)
    }

    fn sum(&self, ty: Type) -> Result<(usize, Mode)> {
        let Type::Record(id, mode) = ty else {
            return Err(self.error("expected an enum"));
        };
        let r = &self.records[id];
        let Representation::Sum { scope, .. } = r.representation else {
            return Err(self.error(format!("'{}' is not an enum", r.name)));
        };
        if scope.is_some() && scope != self.seal {
            return Err(self.error(format!("variants of '{}' are sealed", r.name)));
        }
        Ok((id, mode))
    }

    fn outcome(&self, result: ResultType) -> Result<Outcome<'a>> {
        let expected = || {
            self.error(
                "typed propagation needs exactly two variants, error(E) and either ok or ok(T)",
            )
        };
        let ResultType::Value(ty @ Type::Record(id, Mode::Owned)) = result else {
            return Err(expected());
        };
        self.sum(ty)?;
        let r = &self.records[id];
        let [(first, i), (second, j)] = r.cases.as_slice() else {
            return Err(expected());
        };
        let (ok_tag, ok, error) = match (first.as_str(), i, second.as_str(), j) {
            ("ok", ok, "error", Some(error)) => (0, ok, *error),
            ("error", Some(error), "ok", ok) => (1, ok, *error),
            _ => return Err(expected()),
        };
        Ok(Outcome {
            ty,
            ok_tag,
            ok: ok.map(|i| (r.fields[i].0.as_str(), r.fields[i].1)),
            error_field: &r.fields[error].0,
            error_type: r.fields[error].1,
        })
    }

    fn error_value(&self, ty: Type, x: Expr) -> Expr {
        Expr {
            line: self.line,
            kind: Kind::Variant(ty, "error".into(), Some(Box::new(x))),
        }
    }

    fn publish_error(&mut self, target: &Outcome<'_>, x: Expr) -> Result<()> {
        if !self.guards.is_empty() && target.error_type == WORD {
            let name = self.temporary();
            self.declaration(&name, false, Some(WORD), &x)?;
            let code = self.load(self.slot(&name)?);
            return self.lifted_failure(code);
        }
        self.publish(&self.error_value(target.ty, x))
    }

    pub(super) fn cleanup_ok_tag(&self) -> Result<u64> {
        let outcome = self.outcome(self.graph.sig.result)?;
        if outcome.error_type != WORD {
            return Err(
                self.error("using needs a numeric status or an error(usize) variant for cleanup")
            );
        }
        Ok(outcome.ok_tag as u64)
    }

    pub(super) fn cleanup_error(&mut self, code: Value) -> Result<Vec<Payload>> {
        let outcome = self.outcome(self.graph.sig.result)?;
        let name = self.temporary();
        self.bind_value(&name, false, Some(WORD), code)?;
        let x = self.error_value(outcome.ty, self.case_value(self.slot(&name)?, WORD));
        self.result_payload(&x)
    }

    pub(super) fn typed_failure(&mut self, x: &Expr) -> Result<()> {
        let target = self.outcome(self.graph.sig.result)?;
        self.publish_error(&target, x.clone())
    }

    pub(super) fn case_value(&self, slot: Slot, ty: Type) -> Expr {
        let src = &self.graph.places[slot];
        let value = Expr {
            line: self.line,
            kind: Kind::Name(src.name.clone()),
        };
        if ty.requires_place() {
            let zero = Expr {
                line: self.line,
                kind: Kind::Number(0, Unit::WORD, NumberSource::Literal),
            };
            Expr {
                line: self.line,
                kind: Kind::Index(Box::new(value), Box::new(zero), None),
            }
        } else if matches!(src.ty, Type::Record(..) | Type::Buffer(_)) {
            Expr {
                line: self.line,
                kind: Kind::Call("move".into(), Arguments::default(), vec![value], false),
            }
        } else {
            value
        }
    }

    pub(super) fn returns_element(&self, name: &str, propagate: bool) -> bool {
        let Some(id) = self.instances.get(name) else {
            return false;
        };
        let result = self.instances.signature(id).result;
        result.value().is_some_and(Type::requires_place)
            || propagate
                && matches!(result, ResultType::Value(Type::Record(..)))
                && self
                    .outcome(result)
                    .is_ok_and(|o| o.ok.is_some_and(|(_, ty)| ty.requires_place()))
    }

    pub(super) fn call_projection(
        &mut self,
        name: &str,
        args: &[Expr],
        propagate: bool,
    ) -> Result<Projection> {
        let Some(id) = self.instances.get(name) else {
            return Ok(Projection::Direct);
        };
        let result = self.instances.signature(id).result;
        if let Some(ty) = result.value().filter(|t| t.requires_place()) {
            let tmp = self.temporary();
            self.project_call(id, &tmp, false, args, propagate, false)?;
            return Ok(Projection::Value(self.slot(&tmp)?, ty));
        }
        if !propagate || !matches!(result, ResultType::Value(Type::Record(..))) {
            return Ok(Projection::Direct);
        }
        let source = self.outcome(result)?;
        let target = self.outcome(self.graph.sig.result)?;
        if source.error_type != target.error_type {
            return Err(self.error(format!(
                "cannot propagate the error payload, {}",
                self.mismatch(target.error_type, source.error_type)
            )));
        }
        let tmp = self.temporary();
        self.project_call(id, &tmp, false, args, false, false)?;
        self.home(&tmp)?;
        let tag = self.load(self.slot(&format!("{tmp}.$tag"))?);
        let (good, bad) = self.branch_case(tag, source.ok_tag);
        self.at = Some(bad);
        let mark = self.names.len();
        let err = self.slot(&format!("{tmp}.{}", source.error_field))?;
        self.publish_error(&target, self.case_value(err, source.error_type))?;
        self.names.truncate(mark);
        self.at = Some(good);
        let Some((field, ty)) = source.ok else {
            return Ok(Projection::Empty);
        };
        Ok(Projection::Value(self.slot(&format!("{tmp}.{field}"))?, ty))
    }

    fn case_index(&self, id: usize, case: &str) -> Result<usize> {
        let record = &self.records[id];
        record
            .cases
            .iter()
            .position(|(name, _)| name == case)
            .ok_or_else(|| self.error(format!("unknown variant '{case}' of '{}'", record.name)))
    }
    fn inactive(&mut self, name: &str, ty: Type, writable: bool) -> Result<()> {
        let layout = Layout::of(ty, self.records)?;
        self.groups(name, &layout, writable)?;
        for leaf in layout.leaves {
            let p = self.bind(&format!("{name}{}", leaf.path), leaf.ty, writable, None)?;
            let op = match leaf.ty {
                Type::Buffer(_) => Op::New(p),
                Type::View(..) => Op::Vacant(p),
                _ => Op::Bind(p, self.num(0)),
            };
            self.push(op, None, None);
        }
        Ok(())
    }
    pub(super) fn variant(
        &mut self,
        name: &str,
        writable: bool,
        ty: Type,
        case: &str,
        value: Option<&Expr>,
    ) -> Result<()> {
        let (id, _) = self.sum(ty)?;
        let record = &self.records[id];
        let index = self.case_index(id, case)?;
        let chosen = record.cases[index].1;
        if chosen.is_some() != value.is_some() {
            return Err(self.error(format!("wrong payload for variant '{case}'")));
        }
        if self.memory.frames[id]
            .fields
            .iter()
            .any(|(_, ty, _)| ty.owned())
        {
            self.need(Effects::Alloc)?;
        }
        let start = self.graph.places.len();
        let tmp = format!("$choice{start}#");
        self.bind(&tmp, ty, writable, None)?;
        let tag = self.bind(&format!("{tmp}.$tag"), record.fields[0].1, writable, None)?;
        let v = self.num(index as u64);
        self.push(Op::Bind(tag, v), None, None);
        for (i, (field, ty)) in record.fields.iter().enumerate().skip(1) {
            let dest = format!("{tmp}.{field}");
            let stored = ty.field_storage()?;
            if chosen != Some(i) {
                self.inactive(&dest, stored, writable)?;
            } else if ty.requires_place() {
                self.lend_element(&dest, writable, stored, value.unwrap())?;
            } else {
                self.declaration(&dest, writable, Some(*ty), value.unwrap())?;
            }
        }
        for p in &mut self.graph.places[start..] {
            if let Some(suffix) = p.name.strip_prefix(&tmp) {
                p.name = format!("{name}{suffix}");
            }
        }
        Ok(())
    }

    fn subject(&mut self, x: &Expr, borrow: bool) -> Result<Slot> {
        let tmp = self.temporary();
        if x.path().is_some() {
            let src = self.place(x)?;
            let ty = self.graph.places[src].ty;
            let (id, mode) = self.sum(ty)?;
            if mode == Mode::Owned
                && (self.instances.affine(ty)
                    || self.memory.frames[id]
                        .fields
                        .iter()
                        .any(|(_, ty, _)| ty.owned()))
            {
                if !borrow {
                    self.transfer(&tmp, false, src, ty)?;
                    self.home(&tmp)?;
                    return self.slot(&tmp);
                }
                for (path, ty, _) in &self.memory.frames[id].fields {
                    if ty.owned() {
                        self.load(self.slot(&format!("{}{path}", self.graph.places[src].name))?);
                    }
                }
            }
            return Ok(src);
        }
        if borrow {
            if let Some(element) = self.indexed(x)? {
                let (id, _) = self.sum(element.ty)?;
                return self.element_place(&tmp, element, Type::Record(id, Mode::Shared), false);
            }
        }
        self.declaration(&tmp, false, None, x)?;
        self.slot(&tmp)
    }

    fn payload(&mut self, src: Slot, name: &str, writable: bool, shared: bool) -> Result<()> {
        self.case_payload(src, self.graph.places[src].ty, name, writable, shared)
    }

    fn case_payload(
        &mut self,
        src: Slot,
        ty: Type,
        name: &str,
        writable: bool,
        shared: bool,
    ) -> Result<()> {
        if name == "_" {
            return Ok(());
        }
        if shared && writable {
            return Err(self.error("a shared match needs an immutable binding"));
        }
        if name == "error" {
            return Err(self.error("reserved payload binding 'error'"));
        }
        if ty.requires_place() && matches!(self.graph.places[src].ty, Type::View(..)) {
            return self.element_payload(src, name, writable);
        }
        let ty = self.graph.places[src].ty;
        match ty {
            Type::Record(id, _) if shared => {
                let base = self.graph.places[src].name.clone();
                let layout = Layout::of(Type::Record(id, Mode::Shared), self.records)?;
                self.groups(name, &layout, false)?;
                for leaf in layout.leaves {
                    let p = self.slot(&format!("{base}{}", leaf.path))?;
                    let v = self.load(p);
                    self.bind_value(&format!("{name}{}", leaf.path), false, Some(leaf.ty), v)?;
                }
                self.home(name)?;
                self.loan_payload(self.slot(name)?, src)?;
            }
            Type::Record(..) => {
                self.transfer(name, writable, src, ty)?;
                self.home(name)?;
            }
            Type::Buffer(_) if !shared => {
                let dest = self.bind(name, ty, writable, None)?;
                self.push(Op::Move(src, dest), None, None);
            }
            _ => {
                let v = self.load(src);
                self.bind_value(name, writable, None, v)?;
            }
        }
        Ok(())
    }
    fn arm(&mut self, arm: &Arm, mark: usize, base: usize, exits: &mut Vec<Label>) -> Result<()> {
        self.scope(&arm.body)?;
        if self.at.is_some() {
            self.cleanup(mark);
            exits.push(self.at.take().unwrap());
        }
        self.names.truncate(base);
        Ok(())
    }
    fn capture_result(&mut self, x: &Expr) -> Result<Slot> {
        let message = "error(value, code) requires a call returning a scalar and error";
        let Kind::Call(name, spec, args, _) = &x.kind else {
            return Err(self.error(message));
        };
        let (callee, ty) = if matches!(name.as_str(), "read" | "write") {
            (None, WORD)
        } else {
            let id = self
                .instances
                .get(name)
                .ok_or_else(|| self.error(message))?;
            let sig = self.instances.signature(id);
            let ResultType::Fallible(ty) = sig.result else {
                return Err(self.error(message));
            };
            if !ty.scalar() || sig.output.is_some() {
                return Err(self.error(message));
            }
            (Some(id), ty)
        };
        let saved = self.bind("", ty, true, None)?;
        let zero = self.raw(Op::Constant(0), ty, None);
        self.push(Op::Bind(saved, zero), None, None);
        if let Some(id) = callee {
            let (value, status) = self.fallible_call(id, args)?;
            self.push(Op::Bind(saved, value.unwrap()), None, None);
            self.check_status(status)?;
        } else {
            let value = self
                .call(name, spec, args, true)?
                .ok_or_else(|| self.error(message))?;
            self.push(Op::Bind(saved, value), None, None);
        }
        Ok(saved)
    }

    fn attempt(
        &mut self,
        x: &Expr,
        arms: &[Arm],
        mark: usize,
        exits: &mut Vec<Label>,
    ) -> Result<()> {
        let mut expr = x.clone();
        let mut status = false;
        if let Kind::Call(f, spec, _, q) = &mut expr.kind {
            if let Some(result) = self.fallible_result(f, spec) {
                *q = true;
                status = result == ResultType::Status;
            }
        }
        let arms = exhaustive(x.line, [("ok", !status), ("error", true)].into_iter(), arms)?;
        let (ok, error) = (arms[0], arms[1]);
        let (code, target) = self.start_recovery()?;
        let base = self.names.len();
        let mut partial = None;
        if error.partial.is_some() {
            let saved = self.capture_result(x)?;
            let (name, writable) = ok.binding.as_ref().unwrap();
            self.payload(saved, name, *writable, false)?;
            partial = Some(saved);
        } else if let Some((name, writable)) = &ok.binding {
            let dest = if name == "_" {
                self.temporary()
            } else {
                name.clone()
            };
            self.declaration(&dest, *writable, None, &expr)?;
        } else if let Kind::Call(f, spec, args, q) = &expr.kind {
            self.call(f, spec, args, *q)?;
        }
        if !self.recover.take().unwrap().reached {
            return Err(self.error("try needs a checked operation"));
        }
        self.arm(ok, mark, base, exits)?;
        self.at = Some(target);
        self.line = error.line;
        if let (Some(saved), Some((name, mutable))) = (partial, &error.partial) {
            self.payload(saved, name, *mutable, false)?;
        }
        let (name, mutable) = error.binding.as_ref().unwrap();
        self.payload(code, name, *mutable, false)?;
        self.arm(error, mark, base, exits)
    }

    fn branch_case(&mut self, tag: Value, index: usize) -> (Label, Label) {
        let expected = self.num(index as u64);
        let test = self.raw(Op::Binary(Binary::Eq, tag, expected), Type::Bool, None);
        let yes = self.block();
        let no = self.block();
        self.close(End::Branch(test, yes, no));
        (yes, no)
    }

    pub(super) fn let_else(&mut self, binding: &LetElse) -> Result<()> {
        let p = self.subject(&binding.init, binding.borrow)?;
        let (id, mode) = self.sum(self.graph.places[p].ty)?;
        let index = self.case_index(id, &binding.case)?;
        let record = &self.records[id];
        let field = record.cases[index]
            .1
            .ok_or_else(|| self.error(format!("variant '{}' has no payload", binding.case)))?;
        let base = &self.graph.places[p].name;
        let src = self.slot(&format!("{base}.{}", record.fields[field].0))?;
        let tag = self.load(self.slot(&format!("{base}.$tag"))?);
        let split = self.at.unwrap();
        let (yes, no) = if record.cases.len() == 2 && index == 1 {
            let (first, second) = self.branch_case(tag, 0);
            (second, first)
        } else {
            self.branch_case(tag, index)
        };
        self.graph.structure.joins.insert(split, Some(yes));
        let line = self.line;
        self.at = Some(no);
        self.scope(&binding.fallback)?;
        self.line = line;
        if self.at.is_some() {
            return Err(self.error("the else block of a let binding must not fall through"));
        }
        self.at = Some(yes);
        let shared = binding.borrow || mode != Mode::Owned;
        self.case_payload(
            src,
            record.fields[field].1,
            &binding.name,
            binding.mutable,
            shared,
        )
    }

    fn alternatives(
        &mut self,
        x: &Expr,
        borrow: bool,
        arms: &[Arm],
        mark: usize,
        exits: &mut Vec<Label>,
    ) -> Result<()> {
        let p = self.subject(x, borrow)?;
        let (id, mode) = self.sum(self.graph.places[p].ty)?;
        let shared = borrow || mode != Mode::Owned;
        let record = &self.records[id];
        let arms = exhaustive(
            x.line,
            record.cases.iter().map(|(n, i)| (n.as_str(), i.is_some())),
            arms,
        )?;
        let base = self.graph.places[p].name.clone();
        let tag = self.load(self.slot(&format!("{base}.$tag"))?);
        let start = self.names.len();
        for (i, arm) in arms.into_iter().enumerate() {
            self.line = arm.line;
            let next = if i + 1 < record.cases.len() {
                let (yes, no) = self.branch_case(tag, i);
                self.at = Some(yes);
                Some(no)
            } else {
                None
            };
            if let Some((name, mutable)) = &arm.binding {
                let (field, ty) = &record.fields[record.cases[i].1.unwrap()];
                let src = self.slot(&format!("{base}.{field}"))?;
                self.case_payload(src, *ty, name, *mutable, shared)?;
            }
            self.arm(arm, mark, start, exits)?;
            self.at = next;
        }
        Ok(())
    }

    pub(super) fn matching(&mut self, kind: Subject, x: &Expr, arms: &[Arm]) -> Result<()> {
        let mark = self.names.len();
        let mut exits = Vec::new();
        match kind {
            Subject::Attempt => self.attempt(x, arms, mark, &mut exits)?,
            Subject::Borrow | Subject::Value => {
                self.alternatives(x, kind == Subject::Borrow, arms, mark, &mut exits)?
            }
        }
        self.names.truncate(mark);
        self.at = match exits.as_slice() {
            [] => None,
            [label] => Some(*label),
            _ => {
                let join = self.block();
                for exit in exits {
                    self.graph.blocks[exit].end = End::Jump(join);
                }
                Some(join)
            }
        };
        Ok(())
    }
}
