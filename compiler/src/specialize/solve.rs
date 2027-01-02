use super::syntax::Call;
use super::types::{Declarations, Selection, Shell, Symbol, Ty};
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Context {
    Body,
    Fresh,
    Cleanup,
    Contract,
}

#[derive(Clone, Copy)]
enum Site {
    Input(usize),
    OperationInput(usize, usize),
    OperationResult(usize),
}
impl std::fmt::Display for Site {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Input(i) => write!(f, "input {}", i + 1),
            Self::OperationInput(i, j) => write!(f, "operation {} input {}", i + 1, j + 1),
            Self::OperationResult(i) => write!(f, "operation {} result", i + 1),
        }
    }
}

struct Hole {
    function: usize,
    index: usize,
    binding: Option<(Ty, Site)>,
}

struct Equations<'a> {
    names: &'a Declarations,
    caller: usize,
    apps: &'a [Application],
    infer: bool,
    variables: Vec<Hole>,
}

impl Equations<'_> {
    fn fresh(&mut self, function: usize, index: usize) -> Ty {
        let id = self.variables.len();
        self.variables.push(Hole {
            function,
            index,
            binding: None,
        });
        Ty::Hole(id)
    }

    fn hint(&self, i: usize) -> String {
        let v = &self.variables[i];
        format!(
            "type argument {} of '{}'",
            v.index + 1,
            self.names.functions[v.function].name
        )
    }

    fn check_occurs(&self, v: usize, t: &Ty) -> Result<()> {
        let mut stack = vec![t];
        let mut seen = BTreeSet::new();
        let mut budget = 65535;
        while let Some(node) = stack.pop() {
            if budget == 0 {
                return Err("inferred type exceeds type expression limits".into());
            }
            budget -= 1;
            match node {
                Ty::Hole(id) if *id == v => {
                    return Err(format!("infinite type for {}", self.hint(v)))
                }
                Ty::Hole(id) if seen.insert(*id) => {
                    if let Some((bound, _)) = &self.variables[*id].binding {
                        stack.push(bound);
                    }
                }
                Ty::Record(_, args) => stack.extend(args.iter()),
                Ty::Layer(_, inner) => stack.push(inner),
                _ => {}
            }
        }
        Ok(())
    }

    fn root<'a>(&'a self, mut node: &'a Ty) -> (&'a Ty, Option<usize>) {
        let mut origin = None;
        while let Ty::Hole(i) = node {
            let Some((next, _)) = &self.variables[*i].binding else {
                break;
            };
            origin = Some(*i);
            node = next;
        }
        (node, origin)
    }

    fn equal(&mut self, a: &Ty, b: &Ty, site: Site) -> Result<()> {
        let mut work = vec![(a.clone(), b.clone(), None)];
        let mut budget = 65535;
        while let Some((x, y, parent)) = work.pop() {
            if budget == 0 {
                return Err("inferred type exceeds type expression limits".into());
            }
            budget -= 1;
            let (x, p) = self.root(&x);
            let (y, q) = self.root(&y);
            let origin = p.or(q).or(parent);
            match (x, y) {
                (Ty::Hole(i), Ty::Hole(j)) if i == j => {}
                (Ty::Hole(i), value) | (value, Ty::Hole(i)) => {
                    self.check_occurs(*i, value)?;
                    let index = *i;
                    let binding = value.clone();
                    self.variables[index].binding = Some((binding, site));
                }
                (Ty::Record(a, left), Ty::Record(b, right))
                    if a == b && left.len() == right.len() =>
                {
                    work.extend(
                        left.iter()
                            .zip(right.iter())
                            .rev()
                            .map(|(x, y)| (x.clone(), y.clone(), origin)),
                    );
                }
                (Ty::Layer(k, x), Ty::Layer(l, y)) if k == l => {
                    work.push(((**x).clone(), (**y).clone(), origin))
                }
                _ if x == y => {}
                _ => {
                    if let Some(i) = origin {
                        let first = self.variables[i].binding.as_ref().unwrap().1;
                        let mut reason = format!(
                            "conflicting types for {} from {first} and {site}",
                            self.hint(i)
                        );
                        if let (Some(a), Some(b)) = (x.scalar_name(), y.scalar_name()) {
                            reason.push_str(&format!(" ({a} and {b})"));
                        }
                        return Err(reason);
                    }
                }
            }
        }
        Ok(())
    }

    fn input(&mut self, formal: &Ty, actual: &Ty, site: Site) -> Result<()> {
        match formal {
            Ty::Layer(Shell::Borrow(_), t) => match actual.value() {
                value @ (Ty::Number(_)
                | Ty::Bool
                | Ty::Record(..)
                | Ty::Param(_)
                | Ty::Layer(Shell::Buffer, _)) => self.equal(t, value, site),
                Ty::Layer(Shell::Edit, u) => {
                    self.equal(t, &Ty::Layer(Shell::Buffer, u.clone()), site)
                }
                _ => Ok(()),
            },
            Ty::Layer(_, t) => match actual.element() {
                Some(value) => self.equal(t, value, site),
                None => Ok(()),
            },
            _ if matches!(actual, Ty::Layer(Shell::Edit, _)) => Ok(()),
            _ => self.equal(formal, actual.value(), site),
        }
    }

    fn freeze(&self, ty: &Ty, depth: usize, left: &mut usize) -> Result<Ty> {
        if depth > 96 || *left == 0 {
            return Err("inferred type exceeds type expression limits".into());
        }
        *left -= 1;
        Ok(match self.root(ty).0 {
            Ty::Hole(i) => {
                return Err(format!(
                    "cannot infer {} from inputs and operations. Supply explicit types",
                    self.hint(if let Ty::Hole(slot) = ty { *slot } else { *i })
                ))
            }
            Ty::Record(id, args) => Ty::Record(
                *id,
                args.iter()
                    .map(|t| self.freeze(t, depth + 1, left))
                    .collect::<Result<_>>()?,
            ),
            Ty::Layer(k, inner) => self.freeze(inner, depth + 1, left)?.wrap(*k),
            v => v.clone(),
        })
    }

    fn operations(&mut self, callee: &mut Selection, arguments: &Arguments) -> Result<()> {
        let Symbol::Function(id) = callee.symbol else {
            return Ok(());
        };
        let header = &self.names.functions[id];
        let arity = header.operations.len();
        if arguments.operations.len() != arity {
            let plural = if arity == 1 { "" } else { "s" };
            return Err(format!(
                "'{}' expects {arity} operation argument{plural}, got {}",
                header.name,
                arguments.operations.len()
            ));
        }
        for (i, (arg, (_, expected))) in arguments
            .operations
            .iter()
            .zip(&header.operations)
            .enumerate()
        {
            let symbol = self
                .names
                .lookup(self.caller, &arg.name)?
                .ok_or_else(|| format!("unknown operation '{}'", arg.name))?;
            let mut selection = self.selection(symbol, &arg.arguments);
            match symbol {
                Symbol::Slot { .. } if !arg.arguments.is_empty() => {
                    return Err(format!("operation '{}' is already specialized", arg.name))
                }
                Symbol::Slot { .. } => {}
                Symbol::Function(target) => {
                    let f = &self.names.functions[target];
                    let given = selection.parameters.len();
                    if f.generative || (f.arity != given && (!self.infer || given != 0)) {
                        return Err(format!("expected a concrete operation for '{}'", arg.name));
                    }
                    selection
                        .parameters
                        .extend((given..f.arity).map(|j| self.fresh(target, j)));
                    self.operations(&mut selection, &arg.arguments)?;
                }
            }
            let wanted = expected.instance(Item::Function(id), &callee.parameters);
            let actual = selection.signature(self.names);
            for (j, (a, b)) in wanted.inputs.iter().zip(&actual.inputs).enumerate() {
                self.equal(a, b, Site::OperationInput(i, j))?;
            }
            if let (Some(a), Some(b)) = (&wanted.result, &actual.result) {
                self.equal(a, b, Site::OperationResult(i))?;
            }
            callee.operations.push(selection);
        }
        Ok(())
    }

    fn selection(&self, symbol: Symbol, arguments: &Arguments) -> Selection {
        Selection {
            symbol,
            parameters: arguments
                .types
                .iter()
                .map(|&ty| Ty::read(Item::Function(self.caller), self.apps, ty))
                .collect(),
            operations: Vec::new(),
        }
    }

    fn finish(&self, selection: &mut Selection) -> Result<()> {
        for t in &mut selection.parameters {
            if matches!(t, Ty::Hole(_)) {
                *t = self.freeze(t, 0, &mut 65535)?;
            }
        }
        for op in &mut selection.operations {
            self.finish(op)?;
        }
        Ok(())
    }
}

impl Declarations {
    pub fn resolve(
        &self,
        caller: usize,
        apps: &[Application],
        call: &Call<'_>,
        inputs: &[Option<Ty>],
    ) -> Result<Option<Selection>> {
        let name = call.name.as_str();
        let arguments = &call.arguments;
        let context = call.context;
        let fresh = context == Context::Fresh;
        let infer = matches!(context, Context::Body | Context::Fresh);
        if name == crate::parse::callable::INVOKE {
            if context != Context::Body || !arguments.is_empty() {
                return Err("a function value needs an ordinary call".into());
            }
            let Some(Ty::Record(id, parameters)) =
                inputs.first().and_then(Option::as_ref).map(Ty::value)
            else {
                return Err("expected a function value".into());
            };
            let Some(symbol) = self.lookup(caller, &format!("{name}{id}"))? else {
                return Err("expected a function value".into());
            };
            if inputs.len() != self.signature(symbol).inputs.len() {
                return Err("wrong number of inputs to function value".into());
            }
            return Ok(Some(Selection {
                symbol,
                parameters: parameters.to_vec(),
                operations: Vec::new(),
            }));
        }
        let Some(symbol) = self.lookup(caller, name)? else {
            return Ok(None);
        };
        if context != Context::Cleanup && inputs.len() != self.signature(symbol).inputs.len() {
            return Err(format!("wrong number of inputs to '{name}'"));
        }
        let Symbol::Function(id) = symbol else {
            if !arguments.is_empty() || fresh {
                return Err(format!("operation '{name}' is already specialized"));
            }
            return Ok(Some(Selection {
                symbol,
                parameters: Vec::new(),
                operations: Vec::new(),
            }));
        };
        let header = &self.functions[id];
        if header.generative != fresh {
            return Err("a brand and a generative function require each other".into());
        }
        let mut eq = Equations {
            names: self,
            caller,
            apps,
            infer,
            variables: Vec::new(),
        };
        let mut callee = eq.selection(symbol, arguments);
        let mut literals = Vec::new();
        let given = callee.parameters.len();
        if given != header.arity {
            if !infer || given != usize::from(fresh) || given > header.arity {
                return Err(format!(
                    "'{name}' expects {} type arguments, got {given}",
                    header.arity
                ));
            }
            callee
                .parameters
                .extend((given..header.arity).map(|i| eq.fresh(id, i)));
            let signature = callee.signature(self);
            let mut direct = Vec::new();
            for (i, (formal, actual)) in signature.inputs.iter().zip(inputs).enumerate() {
                if let Some(ty) = actual {
                    if let (Ty::Hole(_), Kind::Number(_, unit, NumberSource::Literal)) =
                        (formal, &call.operands[i].kind)
                    {
                        literals.push((formal.clone(), Site::Input(i), *unit));
                    } else if matches!(formal, Ty::Hole(_)) {
                        direct.push((formal, ty, Site::Input(i)));
                    } else {
                        eq.input(formal, ty, Site::Input(i))?;
                    }
                }
            }
            direct.retain(|(formal, actual, _)| {
                !matches!(
                    (eq.root(formal).0, actual.value()),
                    (Ty::Number(_), Ty::Number(_))
                )
            });
            for (formal, ty, site) in direct {
                eq.input(formal, ty, site)?;
            }
            if eq.variables.iter().all(|slot| slot.binding.is_some()) {
                eq.finish(&mut callee)?;
            }
        }
        eq.operations(&mut callee, arguments)?;
        literals.sort_by_key(|(_, _, unit)| !unit.signed());
        for (formal, site, unit) in literals {
            if !matches!(eq.root(&formal).0, Ty::Number(_) | Ty::Param(_)) {
                eq.equal(&formal, &Ty::Number(unit), site)?;
            }
        }
        eq.finish(&mut callee)?;
        Ok(Some(callee))
    }
}
