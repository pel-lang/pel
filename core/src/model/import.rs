use super::*;

impl Builder<'_> {
    pub(super) fn forward(
        &mut self,
        s: &State,
        name: &str,
        args: &[Expr],
        tail: bool,
    ) -> Result<Vec<Id>, String> {
        let import = self
            .import
            .ok_or_else(|| format!("missing declaration for '{name}'"))?;
        if import.name != name || self.function.name == name {
            return Err(format!("unresolved function '{name}'"));
        }
        if s.version != Version::Entry || s.phase != Phase::Entry {
            return Err("a call requires the entry memory and a forward path".into());
        }
        let input = &self.function.signature;
        let params = &import.signature;
        if (tail && self.function.result != import.result)
            || !self.function.enums.is_empty()
            || !import.enums.is_empty()
        {
            return Err("incompatible call result or enum definitions".into());
        }
        let mut words = Vec::new();
        let mut offsets = [self.term(Value::Num(0)); 8];
        for arg in args {
            let slot = words.len();
            if let Some(buf) = params.buffers.iter().find(|b| b.region.0 == slot) {
                let v = self
                    .view(s, arg, Mode::Runtime)?
                    .ok_or("expected slice argument")?;
                let src = input
                    .buffers
                    .iter()
                    .find(|b| b.region == v.region)
                    .ok_or("expected slice in scope")?;
                if src.region != buf.region || src.access != buf.access {
                    return Err("expected a forwarded slice with compatible permissions".into());
                }
                let base = self.term(Value::Argument(v.region.0));
                let address = self.shift(base, v.start);
                if !tail
                    && (address != base
                        || self.values[v.length.0] != Value::Argument(v.region.length()))
                {
                    return Err("a returning call currently requires the original arguments".into());
                }
                words.extend([address, v.length]);
                offsets[slot] = v.start;
            } else {
                let value = self.expr(s, arg, Mode::Runtime)?;
                if params.scalar(slot).is_none()
                    || input.scalar(slot) != params.scalar(slot)
                    || self.values[value.0] != Value::Argument(slot)
                {
                    return Err("expected a forwarded scalar argument".into());
                }
                words.push(value);
            }
        }
        if words.len() != params.slots() || (!tail && words.len() != input.slots()) {
            return Err("mismatched call arguments".into());
        }
        self.preconditions(s, import, &words, &offsets)?;
        Ok(words)
    }

    fn preconditions(
        &mut self,
        s: &State,
        import: &Declaration,
        words: &[Id],
        offsets: &[Id; 8],
    ) -> Result<(), String> {
        let mut ids = Vec::<Id>::new();
        for &v in &import.values {
            let id = |i: Id| ids[i.0];
            let mapped = match v {
                Value::Answer(_) => break,
                Value::Num(_) | Value::Variant(Width::Bool, _) => v,
                Value::Argument(i) => {
                    ids.push(words[i]);
                    continue;
                }
                Value::And(Test(a, cmp, b), tail) => Value::And(Test(id(a), cmp, id(b)), id(tail)),
                Value::Decide(Test(a, cmp, b)) => Value::Decide(Test(id(a), cmp, id(b))),
                Value::Same(a, b) if a.version == Version::Entry && b.version == Version::Entry => {
                    let mut remap = |view: View| View {
                        start: self.shift(offsets[view.region.0], id(view.start)),
                        length: id(view.length),
                        ..view
                    };
                    Value::Same(remap(a), remap(b))
                }
                Value::Plus(a, b) => Value::Plus(id(a), id(b)),
                Value::Minus(a, b) => Value::Minus(id(a), id(b)),
                Value::Read(Version::Entry, r, i, size) => {
                    Value::Read(Version::Entry, r, self.shift(offsets[r.0], id(i)), size)
                }
                _ => return Err("unsupported expression in entry condition".into()),
            };
            ids.push(self.term(mapped));
        }
        let map = |Test(x, cmp, y): Test| Test(ids[x.0], cmp, ids[y.0]);
        for check in &import.checks {
            let mut path = s.clone();
            path.path.extend(check.assumptions.iter().copied().map(map));
            self.need(&path, check.why, map(check.goal))?;
        }
        let mut path = s.clone();
        for requirement in import.requires.iter().copied().map(map) {
            self.need(&path, Reason::Precondition, requirement)?;
            path.path.push(requirement);
        }
        Ok(())
    }
}
