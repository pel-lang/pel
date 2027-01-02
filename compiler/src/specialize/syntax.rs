use super::solve::Context;
use super::*;

pub(super) enum Binding<'a> {
    Local {
        annotation: Option<Type>,
        mutable: bool,
        output: bool,
    },
    Scoped,
    Index,
    Partial(bool),
    Arm(Subject, &'a str, bool),
}

pub(super) struct Call<'a> {
    pub name: &'a mut String,
    pub arguments: &'a mut Arguments,
    pub operands: &'a mut Vec<Expr>,
    pub line: usize,
    pub context: Context,
    pub propagate: bool,
}

pub(super) trait Visit {
    type Value: Default + Clone;

    fn annotation(&mut self, ty: &mut Type, line: usize) -> Result<()>;
    fn reserve(&mut self) -> usize;
    fn call(
        &mut self,
        index: usize,
        call: Call<'_>,
        inputs: Vec<Self::Value>,
    ) -> Result<Self::Value>;

    fn value(&self, _: &Kind, _: Self::Value) -> Self::Value {
        Self::Value::default()
    }
    fn binary(&self, _: Binary, _: Self::Value, _: Self::Value) -> Self::Value {
        Self::Value::default()
    }
    fn bind(&mut self, _: &str, _: Binding<'_>, _: Self::Value) {}
    fn depth(&self) -> usize {
        0
    }
    fn truncate(&mut self, _: usize) {}

    fn expression(&mut self, x: &mut Expr, context: Context) -> Result<Self::Value> {
        let line = x.line;
        let nested = if context == Context::Fresh {
            Context::Body
        } else {
            context
        };
        let mut base = Self::Value::default();
        match &mut x.kind {
            Kind::Call(name, arguments, children, propagate) => {
                let site = self.reserve();
                let inputs = children
                    .iter_mut()
                    .map(|arg| self.expression(arg, nested))
                    .collect::<Result<_>>()?;
                return self.call(
                    site,
                    Call {
                        name,
                        arguments,
                        operands: children,
                        context,
                        propagate: *propagate,
                        line,
                    },
                    inputs,
                );
            }
            Kind::Name(_) | Kind::Truth(_) | Kind::Number(..) | Kind::Bytes(_) => {}
            Kind::Field(a, _)
            | Kind::Length(a)
            | Kind::Not(a)
            | Kind::Neg(a)
            | Kind::Cast(_, a)
            | Kind::Zeros(_, a) => base = self.expression(a, nested)?,
            Kind::Index(a, index, encoding) => {
                base = self.expression(a, nested)?;
                self.expression(index, nested)?;
                if let Some(field) = encoding {
                    let mut ty = field.unit.value_type();
                    self.annotation(&mut ty, line)?;
                    field.unit = ty.element()?;
                    if !field.unit.integer() && !matches!(field.unit.atom, Atom::Param(_)) {
                        return Err(format!("line {line}: byte access needs an integer"));
                    }
                }
            }
            Kind::Range(view, lo, hi) => {
                base = self.expression(view, nested)?;
                for v in [lo, hi].into_iter().flatten() {
                    self.expression(v, nested)?;
                }
            }
            Kind::Binary(op, a, b) => {
                let left = self.expression(a, nested)?;
                let right = self.expression(b, nested)?;
                return Ok(self.binary(*op, left, right));
            }
            Kind::Forall(name, lo, hi, expr) => {
                self.expression(lo, nested)?;
                self.expression(hi, nested)?;
                let depth = self.depth();
                self.bind(name, Binding::Index, Self::Value::default());
                self.expression(expr, nested)?;
                self.truncate(depth);
            }
            Kind::Record(ty, fields) => {
                self.annotation(ty, line)?;
                for (_, child) in fields {
                    self.expression(child, nested)?;
                }
            }
            Kind::Variant(ty, _, payload) => {
                self.annotation(ty, line)?;
                if let Some(child) = payload {
                    self.expression(child, nested)?;
                }
            }
        }
        Ok(self.value(&x.kind, base))
    }

    fn initializer(&mut self, init: &mut Expr, introduces: bool) -> Result<Self::Value> {
        let context = if introduces {
            Context::Fresh
        } else {
            Context::Body
        };
        self.expression(init, context)
    }

    fn block(&mut self, body: &mut [Stmt]) -> Result<()> {
        let depth = self.depth();
        for stmt in body {
            match &mut stmt.kind {
                Action::LetElse(binding) => {
                    let subject = self.expression(&mut binding.init, Context::Body)?;
                    self.block(&mut binding.fallback)?;
                    if binding.name != "_" {
                        let kind = if binding.borrow {
                            Subject::Borrow
                        } else {
                            Subject::Value
                        };
                        self.bind(
                            &binding.name,
                            Binding::Arm(kind, &binding.case, binding.mutable),
                            subject,
                        );
                    }
                }
                Action::Let {
                    name,
                    annotation,
                    init,
                    mutable,
                    introduces,
                } => {
                    if let Some(t) = annotation {
                        self.annotation(t, stmt.line)?;
                    }
                    let value = self.initializer(init, *introduces)?;
                    self.bind(
                        name,
                        Binding::Local {
                            mutable: *mutable,
                            annotation: *annotation,
                            output: matches!(init.kind, Kind::Call(..)),
                        },
                        value,
                    );
                }
                Action::Using(name, init, introduces) => {
                    let value = self.initializer(init, *introduces)?;
                    self.bind(name, Binding::Scoped, value);
                }
                Action::Do(x) | Action::Fail(x) => {
                    self.expression(x, Context::Body)?;
                }
                Action::Put(a, b) => {
                    self.expression(a, Context::Body)?;
                    self.expression(b, Context::Body)?;
                }
                Action::Return(values) => {
                    for v in values {
                        self.expression(v, Context::Body)?;
                    }
                }
                Action::Match(kind, x, arms) => {
                    let subject = self.expression(x, Context::Body)?;
                    for arm in arms {
                        let base = self.depth();
                        if let Some((name, m)) = &arm.partial {
                            self.bind(name, Binding::Partial(*m), subject.clone());
                        }
                        if let Some((name, m)) = &arm.binding {
                            self.bind(name, Binding::Arm(*kind, &arm.name, *m), subject.clone());
                        }
                        self.block(&mut arm.body)?;
                        self.truncate(base);
                    }
                }
                Action::Block(body) => self.block(body)?,
                Action::Branch(test, yes, no) => {
                    self.expression(test, Context::Body)?;
                    self.block(yes)?;
                    self.block(no)?;
                }
                Action::While(test, loop_body) => {
                    self.expression(test, Context::Body)?;
                    self.block(loop_body)?;
                }
                Action::For(name, lo, hi, loop_body) => {
                    self.expression(lo, Context::Body)?;
                    self.expression(hi, Context::Body)?;
                    let base = self.depth();
                    self.bind(name, Binding::Index, Self::Value::default());
                    self.block(loop_body)?;
                    self.truncate(base);
                }
                Action::Break | Action::Continue => {}
            }
        }
        self.truncate(depth);
        Ok(())
    }

    fn result(&mut self, ty: &mut ResultType, line: usize) -> Result<()> {
        if let ResultType::Value(t) | ResultType::Fallible(t) = ty {
            self.annotation(t, line)?;
        }
        Ok(())
    }

    fn function(&mut self, f: &mut Function) -> Result<()> {
        if let Some(cleanup) = &mut f.cleanup {
            let site = self.reserve();
            self.call(
                site,
                Call {
                    name: &mut cleanup.name,
                    arguments: &mut cleanup.arguments,
                    operands: &mut Vec::new(),
                    context: Context::Cleanup,
                    propagate: false,
                    line: f.line,
                },
                vec![],
            )?;
        }
        for op in &mut f.operations {
            for ty in &mut op.inputs {
                self.annotation(ty, f.line)?;
            }
            self.result(&mut op.result, f.line)?;
        }
        for (_, ty) in &mut f.inputs {
            self.annotation(ty, f.line)?;
        }
        self.result(&mut f.result, f.line)?;
        for e in f.requires.iter_mut().chain(&mut f.ensures) {
            self.expression(e, Context::Contract)?;
        }
        self.block(&mut f.body)
    }
}
