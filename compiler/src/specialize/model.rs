use super::solve::Context;
use super::syntax::{Binding, Call, Visit};
use super::types::{Declarations, Selection, Shell, Signature, Ty, WORD};
use super::*;
use std::collections::VecDeque;

#[derive(PartialEq, Eq)]
pub(super) enum Use {
    Annotation(Ty),
    Call(Selection, Signature),
    Builtin(String, Option<Ty>),
}

pub(super) struct Site {
    pub line: usize,
    pub usage: Use,
}

pub(super) struct Plan(pub Vec<Site>);
impl Plan {
    pub fn same(&self, other: &Self) -> bool {
        self.0
            .iter()
            .map(|s| &s.usage)
            .eq(other.0.iter().map(|s| &s.usage))
    }
}

pub(super) struct Model {
    pub declarations: Declarations,
    pub bodies: Vec<Option<Plan>>,
}

impl Selection {
    fn enqueue(&self, queue: &mut VecDeque<usize>) {
        if let Symbol::Function(id) = self.symbol {
            queue.push_back(id);
            for op in &self.operations {
                op.enqueue(queue);
            }
        }
    }
}

impl Model {
    pub fn new(source: &Program) -> Result<Self> {
        let declarations = Declarations::collect(source)?;
        let mut bodies: Vec<_> = source.functions.iter().map(|_| None).collect();
        let mut queue: VecDeque<_> = source
            .functions
            .iter()
            .enumerate()
            .filter_map(|(id, f)| (!f.generic()).then_some(id))
            .collect();
        while let Some(id) = queue.pop_front() {
            if bodies[id].is_some() {
                continue;
            }
            let mut body = source.functions[id].clone();
            let plan = declarations.plan(id, &source.uses, &mut body)?;
            if let Some(&target) = source.lift_targets.get(&id) {
                queue.push_back(target);
            }
            for site in &plan.0 {
                if let Use::Call(call, _) = &site.usage {
                    call.enqueue(&mut queue);
                }
            }
            bodies[id] = Some(plan);
        }
        Ok(Self {
            declarations,
            bodies,
        })
    }
}

#[derive(Clone)]
struct Value {
    ty: Ty,
    writable: bool,
}

impl Value {
    fn new(ty: Ty) -> Self {
        let writable = matches!(
            ty,
            Ty::Layer(
                Shell::View(true) | Shell::Edit | Shell::Borrow(Mode::Unique),
                _
            )
        );
        Self { ty, writable }
    }
    fn access(mut self, mode: Mode) -> Self {
        self.ty = match (&self.ty, mode) {
            (_, Mode::Owned) => return self,
            (Ty::Record(..), _) => self.ty.wrap(Shell::Borrow(mode)),
            (Ty::Layer(Shell::Borrow(_), record), Mode::Shared) => {
                (**record).clone().wrap(Shell::Borrow(Mode::Shared))
            }
            (Ty::Layer(Shell::Buffer | Shell::View(_) | Shell::Edit, u), Mode::Shared) => {
                (**u).clone().wrap(Shell::View(false))
            }
            (Ty::Layer(Shell::Buffer, u), Mode::Unique) => (**u).clone().wrap(Shell::Edit),
            _ => self.ty,
        };
        self.writable = mode == Mode::Unique
            && !matches!(
                self.ty,
                Ty::Layer(Shell::Borrow(Mode::Shared) | Shell::View(false), _)
            );
        self
    }
}

struct Elaborate<'a> {
    owner: usize,
    decl: &'a Declarations,
    apps: &'a [Application],
    locals: Vec<(String, Option<Value>)>,
    sites: Vec<Option<Site>>,
}

impl Declarations {
    pub fn plan(&self, owner: usize, apps: &[Application], f: &mut Function) -> Result<Plan> {
        let header = &self.functions[owner];
        let locals = f
            .inputs
            .iter()
            .zip(&header.signature.inputs)
            .map(|((n, _), t)| (n.clone(), Some(Value::new(t.clone()))))
            .collect();
        let mut work = Elaborate {
            owner,
            decl: self,
            apps,
            locals,
            sites: Vec::new(),
        };
        work.function(f)?;
        Ok(Plan(work.sites.into_iter().map(Option::unwrap).collect()))
    }
}

impl Elaborate<'_> {
    fn read(&self, t: Type) -> Ty {
        Ty::read(Item::Function(self.owner), self.apps, t)
    }

    fn member(&self, value: Value, name: &str, variant: bool, shared: bool) -> Option<Value> {
        let Ty::Record(id, args) = value.ty.value() else {
            return None;
        };
        let record = &self.decl.records[*id];
        if record.arity != args.len() {
            return None;
        }
        let scope = self.decl.functions[self.owner].seal;
        let field = if variant {
            let Representation::Sum { scope: owner, .. } = record.access else {
                return None;
            };
            if owner.is_some() && owner != scope {
                return None;
            }
            record.cases.iter().find(|(n, _)| n == name)?.1?
        } else {
            if !record.access.visible(scope) {
                return None;
            }
            record.fields.iter().position(|(n, _)| n == name)?
        };
        let mut mode = match value.ty {
            Ty::Layer(Shell::Borrow(m), _) => m,
            _ => Mode::Owned,
        };
        if shared || variant && mode != Mode::Owned {
            mode = Mode::Shared;
        }
        let ty = record.fields[field].1.instance(Item::Record(*id), args);
        Some(
            Value {
                ty,
                writable: value.writable,
            }
            .access(mode),
        )
    }

    fn invocation(&self, call: &Call<'_>, inputs: &[Option<Ty>]) -> Result<(Use, Option<Ty>)> {
        let name = call.name.as_str();
        let spec = &call.arguments;
        if let Some(selected) = self.decl.resolve(self.owner, self.apps, call, inputs)? {
            let signature = selected.signature(self.decl);
            let mut output = signature.result.clone();
            if call.propagate && !signature.fallible {
                output = output
                    .and_then(|ty| self.member(Value::new(ty), "ok", true, false).map(|v| v.ty));
            }
            return Ok((Use::Call(selected, signature), output));
        }
        match call.context {
            Context::Fresh => return Err("brand needs a generative function".into()),
            Context::Cleanup => return Err(format!("unknown finalizer '{name}'")),
            _ => {}
        }
        let element = if matches!(name, "allocate" | "local_array" | "le_view" | "needs_drop")
            && spec.types.len() == 1
            && spec.operations.is_empty()
        {
            Some(self.read(spec.types[0]))
        } else if !spec.is_empty() {
            return Err(format!("unknown type application '{name}'"));
        } else {
            None
        };
        let output = match (name, inputs) {
            ("needs_drop", []) => Some(Ty::Bool),
            ("allocate", [_]) => element.clone().map(|x| x.wrap(Shell::Buffer)),
            ("local_array", [_]) => element.clone().map(|x| x.wrap(Shell::View(true))),
            ("le_view", [_]) => element.clone().map(|x| x.wrap(Shell::View(false))),
            ("take", [Some(Ty::Layer(Shell::Borrow(Mode::Unique), ty))]) => Some((**ty).clone()),
            ("take", [Some(Ty::Layer(Shell::Edit, ty))]) => {
                Some((**ty).clone().wrap(Shell::Buffer))
            }
            ("move" | "take", [ty]) => ty.clone(),
            ("read" | "write", _) => Some(WORD),
            _ => None,
        };
        Ok((Use::Builtin(name.into(), element), output))
    }
}

impl Visit for Elaborate<'_> {
    type Value = Option<Value>;
    fn annotation(&mut self, ty: &mut Type, line: usize) -> Result<()> {
        self.sites.push(Some(Site {
            line,
            usage: Use::Annotation(self.read(*ty)),
        }));
        Ok(())
    }
    fn reserve(&mut self) -> usize {
        let site = self.sites.len();
        self.sites.push(None);
        site
    }
    fn call(
        &mut self,
        index: usize,
        call: Call<'_>,
        actual: Vec<Self::Value>,
    ) -> Result<Self::Value> {
        let inputs = actual
            .into_iter()
            .map(|a| a.map(|v| v.ty))
            .collect::<Vec<_>>();
        let line = call.line;
        let (usage, output) = self
            .invocation(&call, &inputs)
            .map_err(|e| format!("line {line}: {e}"))?;
        self.sites[index] = Some(Site { line, usage });
        Ok(output.map(Value::new))
    }
    fn binary(&self, op: Binary, left: Self::Value, right: Self::Value) -> Self::Value {
        use Binary::*;
        let signed =
            |v: &Option<Value>| matches!(v, Some(Value { ty: Ty::Number(u), .. }) if u.signed());
        Some(Value::new(match op {
            Eq | Ne | Le | Lt | Ge | Gt | Or | And => Ty::Bool,
            _ if signed(&left) || signed(&right) => Ty::Number(Unit::I64),
            _ => WORD,
        }))
    }
    fn value(&self, node: &Kind, base: Self::Value) -> Self::Value {
        let ty = match node {
            Kind::Name(name) => {
                return self.locals.iter().rev().find(|(n, _)| n == name)?.1.clone()
            }
            Kind::Truth(_) | Kind::Forall(..) => Ty::Bool,
            Kind::Not(_) => match base?.ty {
                Ty::Number(u) if u.signed() => Ty::Number(Unit::I64),
                Ty::Number(_) => WORD,
                _ => Ty::Bool,
            },
            Kind::Number(_, u, _) | Kind::Cast(u, _) => Ty::Number(*u),
            Kind::Neg(_) => Ty::Number(Unit::I64),
            Kind::Bytes(_) => Ty::Number(Unit::BYTE).wrap(Shell::View(false)),
            Kind::Length(_) | Kind::Zeros(..) => WORD,
            Kind::Binary(..) => unreachable!(),
            Kind::Field(_, name) => return self.member(base?, name, false, false),
            Kind::Index(_, _, Some(field)) => self.read(field.unit.value_type()),
            Kind::Index(_, _, None) => {
                let base = base?;
                return Some(Value {
                    ty: base.ty.element()?.clone(),
                    writable: base.writable,
                });
            }
            Kind::Range(..) => {
                let base = base?;
                let edit = match &base.ty {
                    Ty::Layer(Shell::View(m), _) => *m,
                    Ty::Layer(Shell::Edit, _) => true,
                    _ => base.writable,
                };
                base.ty.element()?.clone().wrap(Shell::View(edit))
            }
            Kind::Record(ty, _) | Kind::Variant(ty, ..) => self.read(*ty),
            Kind::Call(..) => unreachable!(),
        };
        Some(Value::new(ty))
    }
    fn bind(&mut self, name: &str, form: Binding<'_>, value: Self::Value) {
        let (value, mutable) = match form {
            Binding::Index => (Some(Value::new(WORD)), false),
            Binding::Scoped => (value.map(|x| x.access(Mode::Unique)), true),
            Binding::Local {
                annotation,
                mutable,
                output,
            } => {
                let local = if let Some(t) = annotation {
                    Some(Value::new(self.read(t)))
                } else if output {
                    value
                } else {
                    value.map(|v| match v.ty.element() {
                        Some(u) => Value::new(u.clone().wrap(Shell::View(mutable))),
                        None => v,
                    })
                };
                (local, mutable)
            }
            Binding::Partial(m) => (value, m),
            Binding::Arm(kind, case, m) => {
                let local = match kind {
                    Subject::Attempt if case == "error" => Some(Value::new(WORD)),
                    Subject::Attempt => value,
                    _ => value.and_then(|v| self.member(v, case, true, kind == Subject::Borrow)),
                };
                (local, m)
            }
        };
        self.locals.push((
            name.into(),
            value.map(|v| Value {
                writable: mutable,
                ty: v.ty,
            }),
        ));
    }
    fn depth(&self) -> usize {
        self.locals.len()
    }
    fn truncate(&mut self, n: usize) {
        self.locals.truncate(n);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse;

    #[test]
    fn symbolic_use_keeps_its_enclosing_binder_and_selected_identity() {
        let program = parse::parse(include_str!("../../tests/typed.pel")).unwrap();
        let model = Model::new(&program).unwrap();
        let ids = &model.declarations.names;
        let owner = ids["again"];
        let x = Ty::Param((Item::Function(owner), 0));
        let packet = program
            .records
            .iter()
            .position(|r| r.name == "Packet")
            .unwrap();
        let mut calls = model.bodies[owner]
            .as_ref()
            .unwrap()
            .0
            .iter()
            .filter_map(|site| {
                if let Use::Call(call, signature) = &site.usage {
                    Some((call, signature))
                } else {
                    None
                }
            });
        let (call, signature) = calls.next().unwrap();
        assert!(calls.next().is_none());
        assert_eq!(call.symbol, Symbol::Function(ids["duplicate"]));
        assert_eq!(call.parameters, [x.clone(), WORD]);
        assert_eq!(call.operations.len(), 1);
        assert_eq!(call.operations[0].symbol, Symbol::Function(ids["counted"]));
        assert_eq!(call.operations[0].parameters, std::slice::from_ref(&x));
        assert_eq!(signature.inputs, [x.clone().wrap(Shell::View(false))]);
        assert_eq!(signature.result, Some(Ty::Record(packet, [x, WORD].into())));
        assert!(signature.fallible);
        assert_eq!(signature.effects, Effects::Alloc);
    }

    #[test]
    fn isolated_generic_body_needs_no_instance_for_call_diagnostics() {
        let source = "
            fn id[T](x:T)->T{return x;}
            fn choose[T,op:fn(T)->T]()->usize{return 0;}
            fn dormant[B](b:B)->usize{return choose[fn id]();}";
        let mut program = parse::parse(source).unwrap();
        let model = Model::new(&program).unwrap();
        assert!(model.bodies.iter().all(Option::is_none));
        let id = model.declarations.names["dormant"];
        let result = model
            .declarations
            .plan(id, &program.uses, &mut program.functions[id]);
        assert!(result
            .err()
            .unwrap()
            .contains("cannot infer type argument 1 of 'choose'"));
    }
}
