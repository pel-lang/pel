use super::*;

pub(super) type Signature = (Vec<Type>, ResultType, Effects);

#[derive(Default)]
pub(super) struct Signatures<'a> {
    pub starts: BTreeMap<&'a str, usize>,
    active: BTreeSet<usize>,
    remaining: usize,
}

impl Signatures<'_> {
    fn charge(&mut self, ty: Type, uses: &[Application], depth: usize) -> Checked<()> {
        if depth > 96 || self.remaining == 0 {
            return Err("expanded function signature is too large".into());
        }
        self.remaining -= 1;
        if let Some(id) = ty.part().and_then(Unit::base_record) {
            for &argument in &uses[id].arguments {
                self.charge(argument, uses, depth + 1)?;
            }
        }
        Ok(())
    }
}

impl Parser<'_> {
    pub(super) fn signature_declaration(
        &mut self,
        arguments: Option<Vec<Type>>,
    ) -> Checked<Signature> {
        let start = self.i;
        self.expect("type")?;
        let name = self.name()?;
        if self.constants.contains_key(&name) {
            return Err(self.error(format!("conflicting signature name '{name}'")));
        }
        if self.signatures.active.is_empty() {
            self.signatures.remaining = 65536;
        }
        if !self.signatures.active.insert(start) {
            return Err(self.error(format!("recursive function signature '{name}'")));
        }
        if self.signatures.active.len() > 96 || self.signatures.remaining == 0 {
            return Err(self.error("expanded function signature is too large"));
        }
        self.signatures.remaining -= 1;
        self.binders(false)?;
        if let Some(args) = arguments {
            if args.len() != self.parameters.len() {
                return Err(self.error(format!(
                    "signature '{name}' expects {} type arguments, got {}",
                    self.parameters.len(),
                    args.len()
                )));
            }
            for ((_, ty), argument) in self.parameters.iter_mut().zip(args) {
                *ty = argument;
            }
        }
        self.expect("=")?;
        let (inputs, result, effects) = self.signature()?;
        self.expect(";")?;
        for ty in inputs.iter().copied().chain(result.value()) {
            self.signatures
                .charge(ty, &self.uses, 0)
                .map_err(|why| format!("line {}: {why}", self.ts[start].line))?;
        }
        self.signatures.active.remove(&start);
        Ok((inputs, result, effects))
    }

    pub(super) fn signature(&mut self) -> Checked<Signature> {
        if self.eat("fn") {
            return self.operation_type();
        }
        if self.open_type() {
            self.unresolved_type(Role::Signature)?;
            return Ok((vec![], ResultType::Void, Effects::Pure));
        }
        let Some(&start) = self.signatures.starts.get(self.here().text) else {
            return Err(self.error("expected 'fn' or a named function signature"));
        };
        self.i += 1;
        let args = if self.at("[") {
            self.arguments()?
        } else {
            Vec::new()
        };
        let next = std::mem::replace(&mut self.i, start);
        let parameters = std::mem::take(&mut self.parameters);
        let operations = std::mem::take(&mut self.operations);
        let brands = std::mem::take(&mut self.brands);
        let signature = self.signature_declaration(Some(args));
        self.brands = brands;
        self.operations = operations;
        self.parameters = parameters;
        self.i = next;
        signature
    }
}
