use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum FailureExit {
    Direct,
    Typed,
}

pub(super) struct Guard {
    mark: usize,
    failure: BTreeMap<(FailureExit, Option<Slot>), Label>,
    line: usize,
    finalizer: usize,
    args: Vec<Expr>,
}

pub(super) enum Exit {
    Next,
    Jump(Label),
    Return(Option<Value>, Option<Value>),
    Publish(Vec<Payload>),
}

fn scoped(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        Action::Using(..) => true,
        Action::LetElse(binding) => scoped(&binding.fallback),
        Action::Match(_, _, arms) => arms.iter().any(|arm| scoped(&arm.body)),
        Action::Block(b) | Action::While(_, b) | Action::For(_, _, _, b) => scoped(b),
        Action::Branch(_, a, b) => scoped(a) || scoped(b),
        _ => false,
    })
}

impl Build<'_, '_> {
    pub(super) fn stage_result(&mut self, body: &[Stmt]) -> Result<()> {
        if !scoped(body) {
            return Ok(());
        }
        self.failure_code = Some(self.bind("", WORD, true, None)?);
        if let Some(layout) = self.graph.sig.output.clone() {
            for leaf in layout.leaves {
                if leaf.ty.owned() {
                    let p = self.bind("", leaf.ty, true, None)?;
                    self.push(Op::New(p), None, None);
                    self.staged.push(p);
                }
            }
        }
        Ok(())
    }

    pub(super) fn acquire(&mut self, name: &str, x: &Expr) -> Result<()> {
        if self.returns_record() {
            self.cleanup_ok_tag()?;
        }
        let Kind::Call(f, _, args, true) = &x.kind else {
            return Err(self.error("using needs a fallible scoped call"));
        };
        let Some(id) = self.instances.get(f) else {
            return Err(self.error(format!("unknown acquisition '{f}'")));
        };
        let sig = self.instances.signature(id);
        let Some(finalizer) = sig.cleanup.as_ref().and_then(|n| self.instances.get(n)) else {
            return Err(self.error("using needs a function with a finalizer"));
        };
        let mut cleanup = Vec::new();
        if self.instances.signature(finalizer).parameters.len() == 2 {
            let Some(context) = args.first().filter(|x| x.path().is_some()) else {
                return Err(self.error("using needs a stable named context"));
            };
            cleanup.push(context.clone());
        }
        cleanup.push(Expr {
            line: x.line,
            kind: Kind::Name(name.into()),
        });
        self.project_call(id, name, true, args, true, true)?;
        self.home(name)?;
        for (path, ty) in &sig.output.as_ref().unwrap().groups {
            if let Type::Record(id, _) = ty {
                let p = self.slot(&format!("{name}{path}"))?;
                self.graph.places[p].ty = Type::Record(*id, Mode::Unique);
            }
        }
        self.guards.push(Guard {
            mark: self.names.len(),
            failure: BTreeMap::new(),
            line: x.line,
            finalizer,
            args: cleanup,
        });
        Ok(())
    }

    fn finalize(&mut self, index: usize) -> Result<Value> {
        let (line, callee, args) = {
            let g = &self.guards[index];
            (g.line, g.finalizer, g.args.clone())
        };
        let previous = std::mem::replace(&mut self.line, line);
        let inputs = self.actuals(callee, &args, true, false)?;
        let status = self.reg(WORD, None);
        self.push(Op::Call(callee, inputs), None, Some(status));
        self.line = previous;
        Ok(status)
    }

    fn enter_cleanup(&mut self, index: usize, exit: FailureExit, head: Option<Slot>) -> bool {
        if let Some(&target) = self.guards[index].failure.get(&(exit, head)) {
            self.close(End::Jump(target));
            return false;
        }
        let target = self.block();
        self.guards[index].failure.insert((exit, head), target);
        self.close(End::Jump(target));
        self.at = Some(target);
        true
    }

    fn unwind_to(&mut self, index: usize, exit: FailureExit) -> bool {
        let mark = self.guards[index].mark;
        let boundary = self.names[..mark].last().and_then(|&p| self.heads[p]);
        let mut head = self.head();
        if !self.enter_cleanup(index, exit, head) {
            return false;
        }
        while head != boundary {
            let slot = head.expect("the guard must be in scope");
            self.push(Op::Release(slot), None, None);
            head = self.graph.cleanup[&slot];
            if (head == boundary || self.guards[index].failure.contains_key(&(exit, head)))
                && !self.enter_cleanup(index, exit, head)
            {
                return false;
            }
        }
        self.names.truncate(mark);
        true
    }

    fn complete_result(&mut self, payload: Vec<Payload>) {
        self.push(Op::Publish(payload), None, None);
        self.close(End::Return(None, None));
    }

    fn complete_failure(&mut self, exit: FailureExit, code: Value) -> Result<()> {
        if exit == FailureExit::Typed {
            let mark = self.names.len();
            let fields = self.cleanup_error(code)?;
            self.complete_result(fields);
            self.names.truncate(mark);
        } else {
            self.close(End::Fail(code));
        }
        Ok(())
    }

    pub(super) fn failure(&mut self, code: Value) -> Result<()> {
        self.unwind(code, self.guards.len(), FailureExit::Direct)
    }

    pub(super) fn lifted_failure(&mut self, code: Value) -> Result<()> {
        self.unwind(code, self.guards.len(), FailureExit::Typed)
    }

    fn unwind(&mut self, code: Value, count: usize, exit: FailureExit) -> Result<()> {
        if count == 0 {
            return self.complete_failure(exit, code);
        }
        let slot = self.failure_code.unwrap();
        self.push(Op::Bind(slot, code), None, None);
        let saved = self.names.clone();
        for index in (0..count).rev() {
            if !self.unwind_to(index, exit) {
                self.names = saved;
                return Ok(());
            }
            self.finalize(index)?;
        }
        let original = self.load(slot);
        self.complete_failure(exit, original)?;
        self.names = saved;
        Ok(())
    }

    pub(super) fn leave(&mut self, mark: usize, exit: Exit) -> Result<()> {
        let first = self.guards.partition_point(|g| g.mark <= mark);
        let saved = (self.guards.len() > first).then(|| self.names.clone());
        for index in (first..self.guards.len()).rev() {
            self.trim(self.guards[index].mark);
            let status = self.finalize(index)?;
            let zero = self.num(0);
            let mut keep = self.raw(Op::Binary(Binary::Eq, status, zero), Type::Bool, None);
            let prior = match &exit {
                Exit::Return(_, Some(previous)) => Some((*previous, zero)),
                Exit::Publish(fields) if self.returns_record() => {
                    let Some(Payload::Value(tag)) = fields.first() else {
                        return Err(self.error("missing result tag for cleanup"));
                    };
                    Some((*tag, self.num(self.cleanup_ok_tag()?)))
                }
                _ => None,
            };
            if let Some((value, ok)) = prior {
                let failed = self.raw(Op::Binary(Binary::Ne, value, ok), Type::Bool, None);
                keep = self.raw(Op::Binary(Binary::Bor, keep, failed), Type::Bool, None);
            }
            let good = self.block();
            let bad = self.block();
            self.close(End::Branch(keep, good, bad));
            self.at = Some(bad);
            let failure = if self.returns_record() {
                FailureExit::Typed
            } else {
                FailureExit::Direct
            };
            self.unwind(status, index, failure)?;
            self.at = Some(good);
        }
        match exit {
            Exit::Next => self.cleanup(mark),
            Exit::Jump(target) => {
                self.cleanup(mark);
                self.close(End::Jump(target));
            }
            Exit::Return(value, status) => self.close(End::Return(value, status)),
            Exit::Publish(payload) => self.complete_result(payload),
        }
        if let Some(saved) = saved {
            self.names = saved;
        }
        Ok(())
    }
}
