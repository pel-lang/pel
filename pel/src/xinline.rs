use super::*;

impl Generator<'_> {
    pub(super) fn call(
        &mut self,
        scope: &mut Scope,
        line: u32,
        name: &str,
        args: &[Expr],
        held: &[u8],
    ) -> Res<Value> {
        let f = self
            .functions
            .get(name)
            .copied()
            .ok_or_else(|| format!("line {line}: x86_64 needs a compiled helper for {name}"))?;
        if self.active.contains(&name) {
            return Err(format!(
                "line {line}: x86_64 cannot inline recursive call to {name}"
            ));
        }
        if f.given.is_some()
            || f.conv.is_some()
            || f.signed_abi.is_some()
            || !matches!(&f.result, Some((_, Type::Name(t, None))) if crate::lower::limit(t).is_some())
        {
            return Err(format!("line {line}: x86_64 helper {name} needs a compiled unsigned result and the standard convention"));
        }
        if args.len() != f.params.len() {
            return Err(format!(
                "line {line}: {name} expects {} arguments",
                f.params.len()
            ));
        }
        self.expanded += 1;
        if self.expanded > 512 || self.code.len() > 512 {
            return Err(format!(
                "line {line}: x86_64 inlining exceeds 512 calls or code bytes"
            ));
        }
        let mut local = Scope::default();
        let mut used = held.to_vec();
        for ((param, ty), arg) in f.params.iter().zip(args) {
            match ty {
                Type::Name(t, None) if crate::lower::limit(t).is_some() => {
                    let value = self.expr(scope, arg, &used)?;
                    used.push(value.reg);
                    local.values.insert(param.clone(), value);
                }
                Type::Slice(write, t, _) if t == "u8" || t == "u64" => {
                    let slice = scope.slice(arg)?;
                    if slice.wide != (t == "u64") {
                        return Err(format!("line {}: {name} expects {param} to be a slice of {t}", arg.line));
                    }
                    if *write && (!slice.writable || matches!(&arg.kind, ExprKind::Var(x) if scope.shared.contains(x))) {
                        return Err(format!("line {}: {name} needs a writable slice for {param}", arg.line));
                    }
                    if local.slices.iter().any(|(x, s)| s.base == slice.base && (*write || !local.shared.contains(x))) {
                        return Err(format!("line {}: {name} has overlapping writable arguments", arg.line));
                    }
                    if !write {
                        local.shared.insert(param.clone());
                    }
                    local.slices.insert(param.clone(), slice);
                }
                _ => return Err(format!("line {line}: x86_64 helper {name} takes only unsigned integers and byte or word slices")),
            }
        }
        let saved: Vec<u8> = VOLATILE
            .into_iter()
            .filter(|&r| !scope.free(r, held))
            .collect();
        let body = f
            .body
            .as_deref()
            .ok_or_else(|| format!("line {line}: no body for {name}"))?;
        self.active.push(&f.name);
        let result = self.inline_body(local, body, &saved);
        self.active.pop();
        result.map_err(|e| format!("line {line}: in {name}.pel: {e}"))
    }

    fn inline_body(&mut self, mut scope: Scope, body: &[Stmt], held: &[u8]) -> Res<Value> {
        let mut names = Vec::new();
        for stmt in body {
            match &stmt.kind {
                StmtKind::Store(_, i, v) => {
                    crate::alias::names(i, &mut names);
                    crate::alias::names(v, &mut names);
                }
                StmtKind::Assert(e) | StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) => {
                    crate::alias::names(e, &mut names);
                }
                _ => {
                    return Err(format!(
                        "line {}: x86_64 inlines straight-line assignments, checks, slice writes and a return",
                        stmt.line
                    ))
                }
            }
        }
        for name in names {
            *scope.remaining.entry(name).or_default() += 1;
        }
        scope.values.retain(|x, _| scope.remaining.contains_key(x));
        for stmt in body {
            match &stmt.kind {
                StmtKind::Let(_, x, _, e) | StmtKind::Assign(x, e) => {
                    let value = self.expr(&mut scope, e, held)?;
                    if scope.remaining.get(x).is_some_and(|n| *n != 0) {
                        scope.values.insert(x.clone(), value);
                    } else {
                        scope.values.remove(x);
                    }
                }
                StmtKind::Assert(e) => self.check(&scope, stmt.line, e)?,
                StmtKind::Store(x, i, v) => {
                    self.write_element(&mut scope, stmt.line, x, i, v, held)?
                }
                StmtKind::Return(e) => return self.expr(&mut scope, e, held),
                _ => unreachable!(),
            }
        }
        Err("x86_64 helper needs a return value".into())
    }
}
