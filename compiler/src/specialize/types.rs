use super::*;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Shell {
    Borrow(Mode),
    View(bool),
    Buffer,
    Edit,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Ty {
    Number(Unit),
    Bool,
    Param(Parameter),
    Hole(usize),
    Record(usize, Arc<[Ty]>),
    Layer(Shell, Arc<Ty>),
}

pub(super) const WORD: Ty = Ty::Number(Unit::WORD);

impl Ty {
    pub fn scalar_name(&self) -> Option<&'static str> {
        match self {
            Self::Number(unit) => unit.scalar_name(),
            Self::Bool => Some("bool"),
            _ => None,
        }
    }

    pub fn wrap(self, shell: Shell) -> Self {
        if let (Self::Layer(Shell::Buffer, element), Shell::Borrow(mode)) = (&self, shell) {
            let access = if mode == Mode::Unique {
                Shell::Edit
            } else {
                Shell::View(false)
            };
            return Self::Layer(access, Arc::clone(element));
        }
        Self::Layer(shell, Arc::new(self))
    }

    pub fn read(owner: Item, apps: &[Application], ty: Type) -> Self {
        let unit = |u: Unit| {
            let mut ty = match u.atom {
                Atom::Param(index) => Self::Param((owner, index)),
                Atom::Row(i) => {
                    let a = &apps[i];
                    let args = a
                        .arguments
                        .iter()
                        .map(|&t| Self::read(owner, apps, t))
                        .collect();
                    Self::Record(a.record, args)
                }
                Atom::Bool => Self::Bool,
                n => Self::Number(Unit::leaf(n)),
            };
            for _ in 0..u.layers {
                ty = ty.wrap(Shell::Buffer);
            }
            ty
        };
        match ty {
            Type::Number(u) => unit(u),
            Type::Bool => Self::Bool,
            Type::Record(i, Mode::Owned) => unit(Unit::row(i)),
            Type::Record(i, m) => unit(Unit::row(i)).wrap(Shell::Borrow(m)),
            Type::Borrow(i, m) => unit(Unit::param(i)).wrap(Shell::Borrow(m)),
            Type::ScalarRef(u, m) => unit(u).wrap(Shell::Borrow(m)),
            Type::Buffer(u) => unit(u).wrap(Shell::Buffer),
            Type::View(u, m) => unit(u).wrap(Shell::View(m)),
            Type::Edit(u) => unit(u).wrap(Shell::Edit),
            Type::Cell(..) => unreachable!(),
        }
    }

    pub fn instance(&self, owner: Item, args: &[Self]) -> Self {
        match self {
            Self::Param((id, i)) if *id == owner => args[*i].clone(),
            Self::Layer(op, t) => t.instance(owner, args).wrap(*op),
            Self::Record(id, parts) if !parts.is_empty() => {
                Self::Record(*id, parts.iter().map(|t| t.instance(owner, args)).collect())
            }
            _ => self.clone(),
        }
    }

    pub fn value(&self) -> &Self {
        if let Self::Layer(Shell::Borrow(_), x) = self {
            x
        } else {
            self
        }
    }

    pub fn element(&self) -> Option<&Self> {
        match self {
            Self::Layer(Shell::View(_) | Shell::Edit | Shell::Buffer, x) => Some(x),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Signature {
    pub inputs: Vec<Ty>,
    pub result: Option<Ty>,
    pub fallible: bool,
    pub scoped: bool,
    pub effects: Effects,
}

impl Signature {
    pub fn instance(&self, owner: Item, args: &[Ty]) -> Self {
        let apply = |x: &Ty| x.instance(owner, args);
        Self {
            inputs: self.inputs.iter().map(apply).collect(),
            result: self.result.as_ref().map(apply),
            fallible: self.fallible,
            scoped: self.scoped,
            effects: self.effects,
        }
    }
}

#[derive(PartialEq, Eq)]
pub(super) struct Header {
    pub name: String,
    pub arity: usize,
    pub seal: Option<usize>,
    pub private: bool,
    pub generative: bool,
    pub signature: Signature,
    pub operations: Vec<(String, Signature)>,
}

impl Header {
    pub fn read(id: usize, f: &Function, apps: &[Application]) -> Self {
        let read = |ty| Ty::read(Item::Function(id), apps, ty);
        let signature = Signature {
            inputs: f.inputs.iter().map(|(_, t)| read(*t)).collect(),
            result: f.result.value().map(read),
            fallible: f.result.fails(),
            scoped: f.cleanup.is_some(),
            effects: f.effects,
        };
        let operations = f
            .operations
            .iter()
            .map(|op| {
                let signature = Signature {
                    inputs: op.inputs.iter().copied().map(read).collect(),
                    result: op.result.value().map(read),
                    fallible: op.result.fails(),
                    scoped: op.scoped,
                    effects: op.effects,
                };
                (op.name.clone(), signature)
            })
            .collect();
        Self {
            name: f.name.clone(),
            arity: f.arity,
            seal: f.seal,
            private: f.private,
            generative: f.generative,
            signature,
            operations,
        }
    }

    fn seals_parameter(&self, id: usize, records: &[Product]) -> bool {
        let Some(Ty::Record(owner, args)) = &self.signature.result else {
            return false;
        };
        match records[*owner].access {
            Representation::Sealed { scope, .. }
            | Representation::Sum {
                scope: Some(scope), ..
            } => Some(scope) == self.seal && args.contains(&Ty::Param((Item::Function(id), 0))),
            _ => false,
        }
    }
}

pub(super) struct Product {
    pub name: String,
    pub arity: usize,
    pub fields: Vec<(String, Ty)>,
    pub cases: Vec<(String, Option<usize>)>,
    pub access: Representation,
}

pub(super) struct Declarations {
    pub functions: Vec<Header>,
    pub records: Vec<Product>,
    pub names: BTreeMap<String, usize>,
}

impl Declarations {
    pub fn collect(source: &Program) -> Result<Self> {
        let records: Vec<_> = source
            .records
            .iter()
            .enumerate()
            .map(|(id, row)| {
                let fields = row
                    .fields
                    .iter()
                    .map(|(name, t)| (name.clone(), Ty::read(Item::Record(id), &source.uses, *t)))
                    .collect();
                Product {
                    name: row.name.clone(),
                    arity: row.arity,
                    fields,
                    cases: row.cases.clone(),
                    access: row.representation,
                }
            })
            .collect();
        let mut names = BTreeMap::new();
        let mut functions = Vec::with_capacity(source.functions.len());
        for (id, f) in source.functions.iter().enumerate() {
            if names.insert(f.name.clone(), id).is_some()
                || reserved(&f.name)
                || source.constants.contains_key(&f.name)
            {
                return Err(format!(
                    "line {}: reserved or repeated function '{}'",
                    f.line, f.name
                ));
            }
            if f.name == "main"
                && (f.generic()
                    || !f.inputs.is_empty()
                    || !matches!(f.result, ResultType::Void | ResultType::Status)
                    || !matches!(f.specification, Specification::Inline))
            {
                return Err(format!(
                    "line {}: program entry must be 'fn main()' or 'fn main() -> error' with optional effects",
                    f.line
                ));
            }
            if f.generic() && f.public {
                return Err(format!(
                    "line {}: specialize generic exports at the boundary",
                    f.line
                ));
            }
            let header = Header::read(id, f, &source.uses);
            if f.generative && !header.seals_parameter(id, &records) {
                return Err(format!(
                    "line {}: a generative result must seal its first type parameter",
                    f.line
                ));
            }
            functions.push(header);
        }
        Ok(Self {
            functions,
            records,
            names,
        })
    }

    pub fn signature(&self, symbol: Symbol) -> &Signature {
        match symbol {
            Symbol::Function(id) => &self.functions[id].signature,
            Symbol::Slot { owner, index } => &self.functions[owner].operations[index].1,
        }
    }

    pub fn lookup(&self, caller: usize, name: &str) -> Result<Option<Symbol>> {
        let scope = &self.functions[caller];
        if let Some(i) = scope.operations.iter().position(|(n, _)| n == name) {
            return Ok(Some(Symbol::Slot {
                owner: caller,
                index: i,
            }));
        }
        let Some(&id) = self.names.get(name) else {
            return Ok(None);
        };
        let target = &self.functions[id];
        if target.private && target.seal != scope.seal {
            return Err(format!("'{name}' is private to its seal"));
        }
        Ok(Some(Symbol::Function(id)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Symbol {
    Function(usize),
    Slot { owner: usize, index: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Selection {
    pub symbol: Symbol,
    pub parameters: Vec<Ty>,
}

impl Selection {
    pub fn signature(&self, declarations: &Declarations) -> Signature {
        let signature = declarations.signature(self.symbol);
        match self.symbol {
            Symbol::Slot { .. } => signature.clone(),
            Symbol::Function(id) => signature.instance(Item::Function(id), &self.parameters),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Invocation {
    pub callee: Selection,
    pub operations: Vec<Selection>,
}

impl Invocation {
    pub fn targets(&self) -> impl Iterator<Item = usize> + '_ {
        std::iter::once(&self.callee)
            .chain(&self.operations)
            .filter_map(|s| match s.symbol {
                Symbol::Function(id) => Some(id),
                Symbol::Slot { .. } => None,
            })
    }
}
