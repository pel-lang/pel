use super::*;

pub(in crate::syntax) struct Pending {
    line: u32,
    slot: String,
    name: String,
    pub(super) args: Vec<(bool, Expr)>,
    expected: Expr,
}

#[derive(Clone)]
pub(super) enum Release {
    Pool { line: u32, pool: String, owner: String },
    Call { line: u32, slot: String, call: Expr, expected: Expr, referenced: BTreeSet<String> },
}

impl Parser {
    pub(super) fn deferred_call(&mut self) -> Res<Source> {
        let line = self.line();
        let slot = self.allocation_local("cleanup_", true);
        self.need("defer")?;
        let name = self.name()?;
        let name = self.callee(line, name)?;
        let args = self.arguments(&name, |reference, arg| {
            if reference && !matches!(arg.kind, ExprKind::Var(_)) {
                return Err(format!("line {}: defer needs a named slice after & or &mut", arg.line));
            }
            Ok((reference, arg))
        })?;
        if !self.eat("==") {
            return Err(format!("line {line}: defer requires a checked result, write == followed by the success value"));
        }
        let expected = self.expr()?;
        if !matches!(expected.kind, ExprKind::Num(_) | ExprKind::Bool(_)) {
            return Err(format!("line {line}: expected a literal success value for defer"));
        }
        self.need(";")?;
        Ok(Source::Cleanup(Box::new(Pending { line, slot, name, args, expected })))
    }
}

impl State {
    pub(super) fn free(&mut self, line: u32, pool: &str, name: &str, out: &mut Vec<Stmt>) -> Res<()> {
        self.access(line, pool)?;
        if self.records.arena(pool).is_some() {
            self.pop_arena(line, pool, name, out)?;
        } else {
            self.consume(line, name, Some(pool), out)?;
        }
        Ok(())
    }

    pub(super) fn transferable(&self, line: u32, name: &str) -> Res<()> {
        self.unreserved(line, name)?;
        for release in &self.deferred {
            if let Release::Pool { line: at, owner, .. } = release {
                if owner == name {
                    return Err(format!("line {line}: {name} is already scheduled for release on line {at}"));
                }
            }
        }
        Ok(())
    }

    pub(super) fn unreserved(&self, line: u32, name: &str) -> Res<()> {
        for release in &self.deferred {
            if let Release::Call { line: at, referenced, .. } = release {
                if referenced.contains(name) {
                    return Err(format!("line {line}: {name} is needed by the deferred call on line {at}"));
                }
            }
        }
        Ok(())
    }

    pub(super) fn schedule(&mut self, pending: Pending, out: &mut Vec<Stmt>) -> Res<()> {
        let Pending { line, slot, name, args, expected } = pending;
        let mut values = Vec::with_capacity(args.len());
        let mut referenced = BTreeSet::new();
        for (index, (reference, arg)) in args.into_iter().enumerate() {
            if reference {
                let ExprKind::Var(x) = &arg.kind else { unreachable!() };
                self.access(arg.line, x)?;
                if self.element(x).is_none() && !self.owners.iter().any(|o| &o.name == x) {
                    return Err(format!("line {}: defer needs a live slice, got {x}", arg.line));
                }
                referenced.extend(self.path(x));
                values.push(arg);
            } else {
                self.scalar_value(arg.line, &arg)?;
                if let ExprKind::Var(x) = &arg.kind {
                    if self.element(x).is_some() {
                        return Err(format!("line {}: explicitly pass &{x} or &mut {x} to defer", arg.line));
                    }
                }
                if matches!(arg.kind, ExprKind::Num(_) | ExprKind::Bool(_)) {
                    values.push(arg);
                } else {
                    let saved = format!("{slot}_{index}");
                    values.push(var(arg.line, &saved));
                    out.push(Stmt { line: arg.line, kind: StmtKind::Let(false, saved, None, arg) });
                }
            }
        }
        let call = Expr { line, kind: ExprKind::Call(name, values) };
        self.deferred.push(Release::Call { line, slot, call, expected, referenced });
        Ok(())
    }

    pub(super) fn defer(&mut self, line: u32, pool: String, name: String) -> Res<()> {
        self.access(line, &pool)?;
        self.access(line, &name)?;
        self.transferable(line, &name)?;
        let storage = self.records.arena(&pool).and_then(|f| f.storage.as_deref()).unwrap_or(&pool);
        if !self.owners.iter().any(|o| o.name == name && o.pool == storage && !o.window) {
            return Err(format!("line {line}: {name} is not an allocation of {pool}"));
        }
        self.deferred.push(Release::Pool { line, pool, owner: name });
        Ok(())
    }

    pub(super) fn cleanup(&mut self, keep: usize, out: &mut Vec<Stmt>) -> Res<()> {
        while self.deferred.len() > keep {
            match self.deferred.pop().unwrap() {
                Release::Pool { line, pool, owner } => self.free(line, &pool, &owner, out)?,
                Release::Call { line, slot, call, expected, .. } => {
                    self.scalar_value(line, &call)?;
                    let fact = bin(line, "==", var(line, &slot), expected);
                    out.push(Stmt { line, kind: StmtKind::Let(false, slot, None, call) });
                    out.push(Stmt { line, kind: StmtKind::Assert(fact) });
                }
            }
        }
        Ok(())
    }

    pub(super) fn cleanup_return(&mut self, out: &mut Vec<Stmt>) -> Res<()> {
        if self.deferred.is_empty() || !matches!(out.last().map(|s| &s.kind), Some(StmtKind::Return(_) | StmtKind::ReturnUnit)) {
            return Ok(());
        }
        let Stmt { line, kind } = out.pop().unwrap();
        let kind = if let StmtKind::Return(e) = kind {
            let slot = "pel__cleanup_result";
            out.push(Stmt { line, kind: StmtKind::Let(false, slot.into(), self.result_type.clone(), e) });
            StmtKind::Return(var(line, slot))
        } else {
            kind
        };
        self.cleanup(0, out)?;
        out.push(Stmt { line, kind });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::syntax::{parse, FnDef, Item, Stmt, StmtKind};
    use crate::Res;

    fn body(text: &str) -> Res<FnDef> {
        let mut items = parse(&format!("pub fn test(a: &mut arena [u8], z: &mut arena [u8], n: usize) -> (r: usize) {{ {text} }}"))?;
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        Ok(f)
    }

    fn slices(text: &str) -> Res<FnDef> {
        let mut items = parse(&format!("pub fn test(a: &mut [u8], z: &mut [u8], n: usize) -> (r: usize) {{ {text} }}"))?;
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        Ok(f)
    }

    fn stores(list: &[Stmt]) -> usize {
        list.iter().map(|stmt| match &stmt.kind {
            StmtKind::Store(_, _, _) => 1,
            StmtKind::If(_, a, b) => stores(a) + stores(b),
            StmtKind::While(_, _, _, b) => stores(b),
            _ => 0,
        }).sum()
    }

    fn expect_stores(source: &str, count: usize) -> Res<()> {
        let f = body(source)?;
        assert_eq!(stores(f.body.as_ref().unwrap()), count, "{source}");
        Ok(())
    }

    #[test]
    fn captures_before_evaluation_and_reverses_calls() -> Res<()> {
        let f = slices("let mut i = n; defer outer(&mut a, i) == 1; i = 0; defer inner::<u8>(&mut z, i) == 0; return i;")?;
        let statements = f.body.unwrap();
        let mut steps = vec![];
        for s in &statements {
            match &s.kind {
                StmtKind::Let(_, x, _, e) if x.starts_with("pel__cleanup_") => {
                    steps.push(match &e.kind {
                        crate::syntax::ExprKind::Call(f, _) => f.as_str(),
                        crate::syntax::ExprKind::Var(_) if x == "pel__cleanup_result" => "result",
                        crate::syntax::ExprKind::Var(_) => "capture",
                        _ => "other",
                    });
                }
                StmtKind::Assign(_, _) => steps.push("change"),
                StmtKind::Assert(_) => steps.push("check"),
                StmtKind::Return(_) => steps.push("return"),
                _ => {}
            }
        }
        assert_eq!(steps, ["capture", "change", "capture", "result", "inner__pel_u8", "check", "outer", "check", "return"]);
        Ok(())
    }

    #[test]
    fn calls_reserve_their_bases_until_cleanup() -> Res<()> {
        body("with mut b = a.alloc(1, 1) {
            defer a.free(b);
            defer restore(&mut b, 0, b[0]) == 1;
            b[0] = 0;
            return n;
        } else { return 0; }")?;
        for inner in ["a.free(b);", "defer a.free(b);", "let c = move b;", "let c = f(move b);"] {
            let text = format!("with mut b = a.alloc(1, 1) {{
                let p = &b[0..1]; defer read(&p) == 1; {inner} return n;
            }} else {{ return 0; }}");
            let err = body(&text).unwrap_err();
            assert!(err.contains("needed by the deferred call"), "{inner}: {err}");
        }
        Ok(())
    }

    #[test]
    fn rejects_ambiguous_or_stale_cleanup_arguments() {
        for (step, reason) in [
            ("defer release(&mut a, n);", "checked result"),
            ("defer release(&mut a, n) == n;", "literal success"),
            ("defer release(a, n) == 0;", "explicitly pass"),
            ("defer release(&mut a[0..1]) == 0;", "named slice"),
            ("defer release(&mut n) == 0;", "live slice"),
            ("defer release(&later) == 0; let later = &a[0..n];", "live slice"),
            ("defer release(&a) == 0; let a = n;", "needed by the deferred call"),
            ("defer release(move a) == 1;", "move a can only"),
        ] {
            let error = slices(&format!("{step} return n;")).unwrap_err();
            assert!(error.contains(reason), "{step}: {error}");
        }
    }

    #[test]
    fn checks_each_written_reference_at_its_callee() -> Res<()> {
        let check = |text: &str| {
            let items = parse(&format!("pub trust fn set(a: &mut [u8]) -> (r: usize) ensures r == 1;
                pub trust fn get(a: &[u8]) -> (r: usize) ensures r == 1;
                pub fn go(a: &mut [u8]) -> (r: usize) {{ {text} return 0; }}"))?;
            crate::elab::check("ref_tests", &items)
        };
        check("defer get(&a) == 1; defer set(&mut a) == 1;")?;
        check("let x = get(&a); let y = set(&mut a);")?;
        for source in ["defer set(&a) == 1; defer set(&mut a) == 1;",
                       "defer get(&mut a) == 1;", "let x = set(&a);", "let x = get(&mut a);"] {
            let reason = check(source).unwrap_err();
            assert!(reason.contains("takes argument 1 as"), "{source}: {reason}");
        }
        Ok(())
    }

    #[test]
    fn deferred_slice_follows_a_record_by_value() -> Res<()> {
        let check = |body: &str| {
            let items = parse(&format!("struct Pair {{ x: usize, y: usize }}
                pub trust fn finish(p: Pair, a: &mut [u8]) -> (r: usize) ensures r == 0;
                pub fn go(p: Pair, a: &mut [u8]) -> (r: usize) {{ {body} return 0; }}"))?;
            crate::elab::check("cleanup", &items)
        };
        check("let t = finish(p, &mut a);")?;
        check("defer finish(p, &mut a) == 0;")?;
        for call in ["let t = finish(p, &a);", "defer finish(p, &a) == 0;"] {
            let reason = check(call).unwrap_err();
            assert!(reason.contains("finish takes argument 2 as &mut; write &mut a"), "{reason}");
        }
        Ok(())
    }

    #[test]
    fn early_and_normal_exits() -> Res<()> {
        expect_stores("with b = a.alloc(0, n) {
            defer a.free(b);
            if n == 0 { return 0; }
            with c = a.alloc(0, n) {
                defer a.free(c);
                return b.capacity() + c.capacity();
            } else { return b.capacity(); }
        } else { return 0; }", 6)?;
        expect_stores("with b = a.alloc(0, n) { defer a.free(b); } else {} return a.len();", 2)?;
        expect_stores("with b = a.alloc(1, 1) {
            defer a.free(b);
            with c = z.alloc(0, n) {
                defer z.free(c);
                if c.capacity() == 0 { return b[0] as usize; }
            } else {}
            return 0;
        } else { return 0; }", 6)?;
        Ok(())
    }

    #[test]
    fn loop_cleanup_respects_depth() -> Res<()> {
        body("with b = a.alloc(1, 1) { defer a.free(b);
            let mut i: usize = 0;
            while i < n invariant i <= n decreases n - i {
                with c = a.alloc(0, 1) { defer a.free(c);
                    if i == 0 { break; }
                    if i == 1 { return b.len(); }
                    i = i + 1;
                    continue;
                } else { break; }
            }
            return b[0] as usize;
        } else { return 0; }")?;
        Ok(())
    }

    #[test]
    fn reservation_cannot_be_consumed_twice() {
        for (inner, reason) in [
            ("defer a.free(b);", "scheduled for release"),
            ("a.free(b);", "scheduled for release"),
            ("let c = move b;", "scheduled for release"),
            ("if n == 1 { let c = move b; }", "scheduled for release"),
            ("with c = a.alloc(1, 1) { return 1; } else {}", "free the last allocation"),
            ("let c = later(move b);", "scheduled for release"),
        ] {
            let source = format!("with mut b = a.alloc(1, 1) {{ defer a.free(b); {inner} return 0; }} else {{ return 0; }}");
            let err = body(&source).unwrap_err();
            assert!(err.contains(reason), "{inner}: {err}");
        }
    }

    #[test]
    fn only_live_local_allocations_can_be_released() {
        for (steps, reason) in [
            ("defer z.free(b);", "not an allocation of z"),
            ("a.free(b); defer a.free(b);", "was freed"),
            ("let c = move b; defer a.free(b);", "was moved"),
            ("while n == 1 invariant n == 1 { defer a.free(b); break; }", "preserve ownership"),
            ("defer a.free(x);", "not an allocation"),
            ("if n == 1 { defer a.free(b); }", "inconsistent"),
        ] {
            let err = body(&format!("with b = a.alloc(0, 1) {{ {steps} return 0; }} else {{ return 0; }}")).unwrap_err();
            assert!(err.contains(reason), "{steps}: {err}");
        }
        let err = parse("fn f(a: &mut arena [u8]) -> (out: own a) {
            with b = a.alloc(0, 1) { defer a.free(b); return b; } else { return; }
        }").err().unwrap();
        assert!(err.contains("scheduled for release"), "{err}");
    }
}
