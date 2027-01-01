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
enum Input {
    Value,
    Reference(Mode),
    Edit,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Output {
    Value,
    Pair,
    Status,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Shape {
    inputs: Vec<Input>,
    output: Output,
    effects: Effects,
}

#[derive(Default)]
pub(super) struct Values {
    shapes: BTreeMap<Shape, usize>,
    targets: BTreeMap<String, usize>,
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
        (self.inputs.len() + usize::from(self.output != Output::Status)).max(1)
    }

    fn dispatcher(&self, record: usize, uses: &mut Vec<Application>) -> Function {
        let parameter = |i| Type::Number(Unit::param(i));
        let output = parameter(self.inputs.len());
        let result = match self.output {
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
        for (i, input) in self.inputs.iter().enumerate() {
            let ty = match input {
                Input::Value => parameter(i),
                Input::Reference(mode) => Type::Borrow(i, *mode),
                Input::Edit => Type::Edit(Unit::param(i)),
            };
            f.inputs.push((format!("arg{i}"), ty));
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

    fn callable(&mut self, inputs: Vec<Type>, result: ResultType, effects: Effects) -> Type {
        let mut arguments = Vec::new();
        let mut modes = Vec::new();
        for ty in inputs {
            let (mode, value) = match ty {
                Type::Record(id, mode @ (Mode::Shared | Mode::Unique)) => {
                    (Input::Reference(mode), Type::Record(id, Mode::Owned))
                }
                Type::Borrow(i, mode) => (Input::Reference(mode), Type::Number(Unit::param(i))),
                Type::Edit(u) => (Input::Edit, Type::Number(u)),
                _ => (Input::Value, ty),
            };
            modes.push(mode);
            arguments.push(value);
        }
        let output = match result {
            ResultType::Value(ty) => {
                arguments.push(ty);
                Output::Value
            }
            ResultType::Fallible(ty) => {
                arguments.push(ty);
                Output::Pair
            }
            ResultType::Status => Output::Status,
        };
        let shape = Shape {
            inputs: modes,
            output,
            effects,
        };
        let record = if let Some(&id) = self.values.shapes.get(&shape) {
            id
        } else {
            let id = self.records.len() + self.identities.len();
            self.identities.push(Record {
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
        if self.operations.contains(&name) || self.at("[") {
            return Err(self.error("a function value needs a concrete named function"));
        }
        self.reference(token);
        self.values
            .targets
            .entry(name.clone())
            .or_insert(token.line);
        Ok(Kind::Call(
            format!("{LIFT}{name}"),
            Arguments::default(),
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
            .map(|f| (f.name.as_str(), f))
            .collect();
        let mut generated = vec![];
        for (name, line) in std::mem::take(&mut self.values.targets) {
            let target = functions
                .get(name.as_str())
                .ok_or_else(|| format!("line {line}: unknown function '{name}'"))?;
            if name == "main"
                || target.private
                || target.generative
                || target.cleanup.is_some()
                || target.generic()
                || !matches!(target.specification, Specification::Inline)
            {
                return Err(format!(
                    "line {line}: '{name}' is not an ordinary concrete Pel function"
                ));
            }
            let inputs = target.inputs.iter().map(|(_, ty)| *ty).collect();
            let ty = self.callable(inputs, target.result, target.effects);
            let f = helper(line, format!("{LIFT}{name}"), ResultType::Value(ty));
            generated.push(f);
        }
        program.functions.extend(generated);
        for (shape, &record) in &self.values.shapes {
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
        let pair = matches!(f.result, ResultType::Fallible(ty) if !ty.scalar());
        let call = Expr {
            line,
            kind: Kind::Call(name.clone(), Arguments::default(), arguments, pair),
        };
        Action::Return(if pair {
            vec![call, number(line, 0)]
        } else {
            vec![call]
        })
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

pub(crate) fn dispatch(functions: &mut [Function]) -> Checked<()> {
    let mut targets: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for f in functions.iter_mut().filter(|f| f.seal == Some(SCOPE)) {
        let Some(name) = f.name.strip_prefix(LIFT) else {
            continue;
        };
        let ResultType::Value(ty @ Type::Record(record, _)) = f.result else {
            return Err("missing function value type".into());
        };
        let names = targets.entry(record).or_default();
        let selector = number(f.line, names.len());
        names.push(name.into());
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
