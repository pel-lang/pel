#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Atom {
    Byte,
    Half,
    Int,
    Word,
    Row(usize),
    Param(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Unit {
    pub(crate) atom: Atom,
    pub(crate) layers: u8,
}

impl Unit {
    pub const BYTE: Self = Self::leaf(Atom::Byte);
    pub const HALF: Self = Self::leaf(Atom::Half);
    pub const INT: Self = Self::leaf(Atom::Int);
    pub const WORD: Self = Self::leaf(Atom::Word);

    pub(crate) const fn leaf(atom: Atom) -> Self {
        Self { atom, layers: 0 }
    }

    pub(crate) fn row(id: usize) -> Self {
        Self::leaf(Atom::Row(id))
    }

    pub(crate) fn param(id: usize) -> Self {
        Self::leaf(Atom::Param(id))
    }

    pub(crate) fn base_record(self) -> Option<usize> {
        if let Atom::Row(id) = self.atom {
            Some(id)
        } else {
            None
        }
    }

    pub(crate) fn buffer(self) -> Result<Self, String> {
        if self.layers >= 96 {
            return Err("buffer type is too deep".into());
        }
        Ok(Self {
            layers: self.layers + 1,
            ..self
        })
    }

    pub(crate) fn inner(self) -> Option<Self> {
        self.layers
            .checked_sub(1)
            .map(|layers| Self { layers, ..self })
    }

    pub(crate) fn integer(self) -> bool {
        matches!(self, Self::BYTE | Self::HALF | Self::INT | Self::WORD)
    }
}

impl std::fmt::Debug for Unit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(inner) = self.inner() {
            f.debug_tuple("Buffer").field(&inner).finish()
        } else {
            self.atom.fmt(f)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Mode {
    Owned,
    Shared,
    Unique,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Number(Unit),
    Bool,
    View(Unit, bool),
    Cell(Unit, bool),
    Buffer(Unit),
    Edit(Unit),
    Record(usize, Mode),
    Borrow(usize, Mode),
}

impl Type {
    pub(crate) fn element(self) -> Result<Unit, String> {
        match self {
            Self::Number(u) => Ok(u),
            Self::Record(id, Mode::Owned) => Ok(Unit::row(id)),
            Self::Buffer(inner) => inner.buffer(),
            _ => Err(format!("element must be a storable value, got {self:?}")),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResultType {
    Value(Type),
    Fallible(Type),
    Status,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    Band,
    Bor,
    Xor,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub line: usize,
    pub kind: Kind,
}

impl Expr {
    pub fn path(&self) -> Option<String> {
        match &self.kind {
            Kind::Name(n) => Some(n.clone()),
            Kind::Field(root, n) => Some(format!("{}.{n}", root.path()?)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Selection {
    pub name: String,
    pub types: Vec<Type>,
}

#[derive(Clone, Debug, Default)]
pub struct Arguments {
    pub types: Vec<Type>,
    pub operations: Vec<Selection>,
}

impl Arguments {
    pub fn is_empty(&self) -> bool {
        self.types.is_empty() && self.operations.is_empty()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Endian {
    Big,
    Little,
}

#[derive(Clone, Copy, Debug)]
pub struct ByteField {
    pub order: Endian,
    pub unit: Unit,
}

#[derive(Clone)]
pub struct Bytes {
    data: std::sync::Arc<[u8]>,
    range: std::ops::Range<usize>,
}

impl Bytes {
    pub(crate) fn new(data: Vec<u8>) -> Self {
        Self {
            range: 0..data.len(),
            data: data.into(),
        }
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.data[self.range.clone()]
    }

    pub(crate) fn part(&self, lo: usize, hi: usize) -> Option<Self> {
        self.as_slice().get(lo..hi)?;
        Some(Self {
            range: self.range.start + lo..self.range.start + hi,
            data: self.data.clone(),
        })
    }
}

impl std::fmt::Debug for Bytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum NumberSource {
    Literal,
    Constant,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Bytes(Bytes),
    Number(u64, Unit, NumberSource),
    Truth(bool),
    Name(String),
    Field(Box<Expr>, String),
    Record(Type, Vec<(String, Expr)>),
    Variant(Type, String, Option<Box<Expr>>),
    Length(Box<Expr>),
    Index(Box<Expr>, Box<Expr>, Option<ByteField>),
    Range(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    Not(Box<Expr>),
    Forall(String, Box<Expr>, Box<Expr>, Box<Expr>),
    Binary(Binary, Box<Expr>, Box<Expr>),
    Call(String, Arguments, Vec<Expr>, bool),
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub line: usize,
    pub kind: Action,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Subject {
    Value,
    Borrow,
    Attempt,
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub line: usize,
    pub name: String,
    pub binding: Option<(String, bool)>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub enum Action {
    Match(Subject, Expr, Vec<Arm>),
    Let {
        name: String,
        mutable: bool,
        annotation: Option<Type>,
        init: Expr,
        introduces: bool,
    },
    Using(String, Expr),
    Put(Expr, Expr),
    Do(Expr),
    Return(Vec<Expr>),
    Fail(Expr),
    Branch(Expr, Vec<Stmt>, Vec<Stmt>),
    While(Expr, Vec<Stmt>),
    For(String, Expr, Expr, Vec<Stmt>),
    Break,
    Continue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Effects {
    Pure,
    Alloc,
    Io,
}

#[derive(Clone, Debug)]
pub struct Application {
    pub record: usize,
    pub arguments: Vec<Type>,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub(crate) constants: std::sync::Arc<crate::values::Scope>,
    pub uses: Vec<Application>,
    pub records: Vec<Record>,
    pub functions: Vec<Function>,
}

#[derive(Clone, Copy, Debug)]
pub enum Representation {
    Open,
    Sealed { scope: usize, zero: bool },
    Brand { owner: Option<usize> },
    Sum { scope: Option<usize>, zero: bool },
}

impl Representation {
    pub fn visible(self, current: Option<usize>) -> bool {
        match self {
            Self::Open => true,
            Self::Sealed { scope, .. } => current == Some(scope),
            Self::Brand { .. } | Self::Sum { .. } => false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Record {
    pub name: String,
    pub affine: bool,
    pub cases: Vec<(String, Option<usize>)>,
    pub arity: usize,
    pub representation: Representation,
    pub fields: Vec<(String, Type)>,
}

#[derive(Clone, Debug)]
pub struct Operation {
    pub scoped: bool,
    pub name: String,
    pub inputs: Vec<Type>,
    pub result: ResultType,
    pub effects: Effects,
}

#[derive(Clone, Debug)]
pub enum Specification {
    Inline,
    Host,
    Imported(String),
    Selected {
        text: String,
        frame: Option<Box<Expr>>,
    },
}

#[derive(Clone, Debug)]
pub struct Function {
    pub line: usize,
    pub name: String,
    pub seal: Option<usize>,
    pub generative: bool,
    pub private: bool,
    pub public: bool,
    pub specification: Specification,
    pub stack: Option<u64>,
    pub arity: usize,
    pub operations: Vec<Operation>,
    pub cleanup: Option<Selection>,
    pub inputs: Vec<(String, Type)>,
    pub result: ResultType,
    pub effects: Effects,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: Vec<Stmt>,
}

impl Function {
    pub fn generic(&self) -> bool {
        self.arity != 0 || !self.operations.is_empty()
    }
}
