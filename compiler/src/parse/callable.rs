use super::*;

pub(crate) const INVOKE: &str = "invoke..";
const LIFT: &str = "lift..";
const SCOPE: usize = usize::MAX;

pub(crate) fn is_function(record: &Record) -> bool {
    matches!(
        record.representation,
        Representation::Sealed { scope: SCOPE, .. }
    )
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Output {
    Void,
    Value,
    Pair,
    Status,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Shape {
    inputs: usize,
    output: Output,
    effects: Effects,
}

struct ValueSite {
    line: usize,
    seal: Option<usize>,
    arity: usize,
}

#[derive(Default)]
pub(super) struct Values {
    shapes: BTreeMap<Shape, usize>,
    targets: BTreeMap<String, Vec<ValueSite>>,
}

impl Values {
    pub(super) fn needs_selection(&self) -> bool {
        !self.targets.is_empty() || !self.shapes.is_empty()
    }
}

fn helper(line: usize, name: String, result: ResultType) -> Function {
    Function {
        line,
        name,
        seal: Some(SCOPE),
        private: false,
        public: false,
        specification: Specification::Inline,
        generative: false,
        stack: None,
        arity: 0,
        operations: vec![],
        cleanup: None,
        inputs: vec![],
        result,
        effects: Effects::Pure,
        requires: vec![],
        ensures: vec![],
        body: vec![],
    }
}

impl Shape {
    fn arity(&self) -> usize {
        (self.inputs + usize::from(matches!(self.output, Output::Pair | Output::Value))).max(1)
    }

    fn dispatcher(&self, record: usize, uses: &mut Vec<Application>) -> Function {
        let parameter = |i| Type::Number(Unit::param(i));
        let output = parameter(self.inputs);
        let result = match self.output {
            Output::Void => ResultType::Void,
            Output::Status => ResultType::Status,
            Output::Pair => ResultType::Fallible(output),
            Output::Value => ResultType::Value(output),
        };
        let mut f = helper(1, format!("{INVOKE}{record}"), result);
        f.arity = self.arity();
        f.effects = self.effects;
        let receiver = Type::Record(uses.len(), Mode::Shared);
        uses.push(Application {
            record,
            arguments: (0..f.arity).map(parameter).collect(),
        });
        f.inputs.push(("callee".into(), receiver));
        for i in 0..self.inputs {
            f.inputs.push((format!("arg{i}"), parameter(i)));
        }
        f
    }
}

impl Parser<'_> {
    pub(super) fn function_type(&mut self) -> Checked<Type> {
        if self.receiver {
            return Err(self.error("function values are internal to Pel applications"));
        }
        let (inputs, result, effects) = self.operation_type()?;
        Ok(self.callable(inputs, result, effects))
    }

    pub(super) fn operation_type(&mut self) -> Checked<(Vec<Type>, ResultType, Effects)> {
        self.depth += 1;
        if self.depth > 96 {
            return Err(self.error("function type too deep"));
        }
        self.expect("(")?;
        let mut inputs = Vec::new();
        while !self.at(")") {
            inputs.push(self.ty()?);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")")?;
        let (result, effects) = self.result()?;
        self.depth -= 1;
        Ok((inputs, result, effects))
    }

    fn callable(&mut self, mut arguments: Vec<Type>, result: ResultType, effects: Effects) -> Type {
        let inputs = arguments.len();
        let output = match result {
            ResultType::Value(ty) => {
                arguments.push(ty);
                Output::Value
            }
            ResultType::Fallible(ty) => {
                arguments.push(ty);
                Output::Pair
            }
            ResultType::Void => Output::Void,
            ResultType::Status => Output::Status,
        };
        let shape = Shape {
            inputs,
            output,
            effects,
        };
        let record = if let Some(&id) = self.values.shapes.get(&shape) {
            id
        } else {
            let id = self.records.len() + self.identities.len();
            self.identities.push(Record {
                spelling: None,
                name: format!("Function..{id}"),
                affine: false,
                cases: vec![],
                arity: shape.arity(),
                representation: Representation::Sealed {
                    scope: SCOPE,
                    zero: false,
                },
                fields: vec![("selector".into(), Type::Number(Unit::WORD))],
            });
            self.values.shapes.insert(shape, id);
            id
        };
        if arguments.is_empty() {
            arguments.push(Type::Number(Unit::WORD));
        }
        let index = self.uses.len();
        self.uses.push(Application { record, arguments });
        Type::Record(index, Mode::Owned)
    }

    pub(super) fn function_value(&mut self) -> Checked<Kind> {
        if self.receiver {
            return Err(self.error("function values are internal to Pel applications"));
        }
        let token = self.here();
        let name = self.name()?;
        if self.operations.contains(&name) {
            return Err(self.error("a function value needs a concrete named function"));
        }
        self.reference(token);
        let arguments = if self.at("[") {
            self.supplied()?
        } else {
            Arguments::default()
        };
        if !arguments.operations.is_empty() {
            return Err(self.error("a function value accepts only type arguments"));
        }
        self.values
            .targets
            .entry(name.clone())
            .or_default()
            .push(ValueSite {
                line: token.line,
                seal: self.seal,
                arity: arguments.types.len(),
            });
        Ok(Kind::Call(
            format!("{LIFT}{name}"),
            arguments,
            vec![],
            false,
        ))
    }

    pub(super) fn complete_values(&mut self, program: &mut Program) -> Checked<()> {
        if self.references.is_some() || !self.values.needs_selection() {
            return Ok(());
        }
        let functions: BTreeMap<_, _> = program
            .functions
            .iter()
            .enumerate()
            .map(|(id, f)| (f.name.as_str(), id))
            .collect();
        let mut generated = vec![];
        for (name, sites) in std::mem::take(&mut self.values.targets) {
            let line = sites[0].line;
            let &id = functions
                .get(name.as_str())
                .ok_or_else(|| format!("line {line}: unknown function '{name}'"))?;
            let target = &program.functions[id];
            if let Some(site) = sites
                .iter()
                .find(|site| target.private && site.seal != target.seal)
            {
                return Err(format!(
                    "line {}: '{name}' is private to its seal",
                    site.line
                ));
            }
            let excluded = if name == "main" {
                Some("the program entry")
            } else if target.generative {
                Some("a generative function")
            } else if target.cleanup.is_some() {
                Some("a function with a finalizer")
            } else if !matches!(target.specification, Specification::Inline) {
                Some("an external function")
            } else if !target.operations.is_empty() {
                Some("a function with operation parameters")
            } else {
                None
            };
            if let Some(kind) = excluded {
                return Err(format!(
                    "line {line}: cannot use '{name}' as a function value because it is {kind}"
                ));
            }
            if let Some(site) = sites.iter().find(|site| site.arity != target.arity) {
                let plural = if target.arity == 1 { "" } else { "s" };
                return Err(format!(
                    "line {}: function value '{name}' expects {} explicit type argument{plural}, got {}",
                    site.line, target.arity, site.arity
                ));
            }
            let inputs = target.inputs.iter().map(|(_, ty)| *ty).collect();
            let ty = self.callable(inputs, target.result, target.effects);
            let mut f = helper(line, format!("{LIFT}{name}"), ResultType::Value(ty));
            f.arity = target.arity;
            program
                .lift_targets
                .insert(program.functions.len() + generated.len(), id);
            generated.push(f);
        }
        program.functions.extend(generated);
        for (shape, &record) in &self.values.shapes {
            program.callback_inputs.insert(record, shape.inputs);
            program
                .functions
                .push(shape.dispatcher(record, &mut self.uses));
        }
        Ok(())
    }
}

fn number(line: usize, n: usize) -> Expr {
    Expr {
        line,
        kind: Kind::Number(n as u64, Unit::WORD, NumberSource::Literal),
    }
}

fn variable(line: usize, name: &str) -> Expr {
    Expr {
        line,
        kind: Kind::Name(name.into()),
    }
}

fn route(f: &Function, names: &[String], first: usize) -> Stmt {
    let line = f.line;
    let kind = if let [name] = names {
        let arguments = f.inputs[1..]
            .iter()
            .map(|(n, ty)| {
                let x = variable(line, n);
                if matches!(ty, Type::Record(_, Mode::Owned) | Type::Buffer(_)) {
                    Expr {
                        line,
                        kind: Kind::Call("move".into(), Arguments::default(), vec![x], false),
                    }
                } else {
                    x
                }
            })
            .collect();
        Action::Return(vec![Expr {
            line,
            kind: Kind::Call(name.clone(), Arguments::default(), arguments, false),
        }])
    } else {
        let mid = names.len() / 2;
        let field = Kind::Field(Box::new(variable(line, "callee")), "selector".into());
        let test = Kind::Binary(
            Binary::Lt,
            Box::new(Expr { line, kind: field }),
            Box::new(number(line, first + mid)),
        );
        Action::Branch(
            Expr { line, kind: test },
            vec![route(f, &names[..mid], first)],
            vec![route(f, &names[mid..], first + mid)],
        )
    };
    Stmt { line, kind }
}

pub(crate) fn dispatch(functions: &mut [Function], lifts: &[(usize, usize)]) -> Checked<()> {
    let mut targets: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for &(lift, target) in lifts {
        let name = functions[target].name.clone();
        let f = &mut functions[lift];
        let ResultType::Value(ty @ Type::Record(record, _)) = f.result else {
            return Err("missing function value type".into());
        };
        let names = targets.entry(record).or_default();
        let selector = number(f.line, names.len());
        names.push(name);
        let kind = Kind::Record(ty, vec![("selector".into(), selector)]);
        f.body.push(Stmt {
            line: f.line,
            kind: Action::Return(vec![Expr { line: f.line, kind }]),
        });
    }
    for f in functions
        .iter_mut()
        .filter(|f| f.seal == Some(SCOPE) && f.name.starts_with(INVOKE))
    {
        let Type::Record(record, _) = f.inputs[0].1 else {
            return Err("missing function value receiver".into());
        };
        let names = targets
            .get(&record)
            .ok_or("no function value has the requested signature")?;
        f.body.push(route(f, names, 0));
    }
    Ok(())
}
