#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Atom {
    Bool,
    Byte,
    Half,
    Int,
    Word,
    I8,
    I16,
    I32,
    I64,
    Row(usize),
    Param(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Unit {
    pub(crate) atom: Atom,
    pub(crate) layers: u8,
}

impl Unit {
    pub const BOOL: Self = Self::leaf(Atom::Bool);
    pub const BYTE: Self = Self::leaf(Atom::Byte);
    pub const HALF: Self = Self::leaf(Atom::Half);
    pub const INT: Self = Self::leaf(Atom::Int);
    pub const WORD: Self = Self::leaf(Atom::Word);
    pub const I8: Self = Self::leaf(Atom::I8);
    pub const I16: Self = Self::leaf(Atom::I16);
    pub const I32: Self = Self::leaf(Atom::I32);
    pub const I64: Self = Self::leaf(Atom::I64);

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

    pub(crate) fn signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    pub(crate) fn integer(self) -> bool {
        self.unsigned() || self.signed()
    }

    pub(crate) fn unsigned(self) -> bool {
        matches!(self, Self::BYTE | Self::HALF | Self::INT | Self::WORD)
    }

    pub(crate) fn scalar_name(self) -> Option<&'static str> {
        match self {
            Self::BOOL => Some("bool"),
            Self::BYTE => Some("u8"),
            Self::HALF => Some("u16"),
            Self::INT => Some("u32"),
            Self::WORD => Some("usize"),
            Self::I8 => Some("i8"),
            Self::I16 => Some("i16"),
            Self::I32 => Some("i32"),
            Self::I64 => Some("i64"),
            _ => None,
        }
    }

    pub(crate) fn scalar_symbol(self) -> String {
        match self {
            Self::BOOL => "bool".into(),
            _ if self.signed() => format!("i{}", self.width() * 8),
            _ => (self.width() * 8).to_string(),
        }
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
    ScalarRef(Unit, Mode),
    Borrow(usize, Mode),
}

impl Type {
    pub(crate) fn part(self) -> Option<Unit> {
        match self {
            Type::Number(u)
            | Type::ScalarRef(u, _)
            | Type::Buffer(u)
            | Type::View(u, _)
            | Type::Edit(u) => Some(u),
            Type::Bool => Some(Unit::BOOL),
            Type::Record(id, _) => Some(Unit::row(id)),
            _ => None,
        }
    }

    pub(crate) fn borrow(self, mode: Mode) -> Result<Self, String> {
        Ok(match self {
            Self::Record(row, Mode::Owned) => Self::Record(row, mode),
            Self::Number(Unit {
                atom: Atom::Param(id),
                layers: 0,
            }) => Self::Borrow(id, mode),
            Self::Number(u) => Self::ScalarRef(u, mode),
            Self::Bool => Self::ScalarRef(Unit::BOOL, mode),
            Self::Buffer(u) if mode == Mode::Unique => Self::Edit(u),
            Self::Buffer(u) if mode == Mode::Shared => Self::View(u, false),
            _ => {
                return Err(
                    "a borrowed type parameter must select a record, a buffer or a scalar".into(),
                )
            }
        })
    }

    pub(crate) fn spelling(self, records: &[Record]) -> String {
        let element = |u: Unit| {
            let mut text = match u.base_record() {
                Some(id) => records[id].label().to_owned(),
                None => Unit::leaf(u.atom).scalar_name().unwrap_or("_").to_owned(),
            };
            for _ in 0..u.layers {
                text = format!("Buffer[{text}]");
            }
            text
        };
        match self {
            Self::Record(id, mode) => {
                let prefix = match mode {
                    Mode::Owned => "",
                    Mode::Shared => "&",
                    Mode::Unique => "&mut ",
                };
                format!("{prefix}{}", records[id].label())
            }
            Self::ScalarRef(u, Mode::Unique) => format!("&mut {}", element(u)),
            Self::ScalarRef(u, _) => format!("&{}", element(u)),
            Self::Bool => "bool".into(),
            Self::Number(u) => element(u),
            Self::Buffer(u) => format!("Buffer[{}]", element(u)),
            Self::Edit(u) => format!("&mut Buffer[{}]", element(u)),
            Self::View(u, false) => format!("&[{}]", element(u)),
            Self::View(u, true) => format!("&mut [{}]", element(u)),
            _ => format!("{self:?}"),
        }
    }

    pub(crate) fn field_storage(self) -> Result<Type, String> {
        match self {
            Type::ScalarRef(u, m) => Ok(Type::View(u, m == Mode::Unique)),
            Type::Record(i, m) if m != Mode::Owned => {
                Ok(Type::View(Unit::row(i), m == Mode::Unique))
            }
            Type::Edit(u) => Ok(Type::View(u.buffer()?, true)),
            _ => Ok(self),
        }
    }

    pub(crate) fn requires_place(self) -> bool {
        matches!(
            self,
            Self::Edit(_)
                | Self::ScalarRef(..)
                | Self::Borrow(..)
                | Self::Record(_, Mode::Shared | Mode::Unique)
        )
    }

    pub(crate) fn signed(self) -> bool {
        matches!(self, Self::Number(u) if u.signed())
    }

    pub(crate) fn scalar_unit(self) -> Option<Unit> {
        match self {
            Self::Bool => Some(Unit::BOOL),
            Self::Number(unit) => Some(unit),
            _ => None,
        }
    }

    pub(crate) fn element(self) -> Result<Unit, String> {
        match self {
            Self::Bool => Ok(Unit::BOOL),
            Self::Number(u) => Ok(u),
            Self::Record(id, Mode::Owned) => Ok(Unit::row(id)),
            Self::Buffer(inner) => inner.buffer(),
            _ => Err(format!("element must be a storable value, got {self:?}")),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResultType {
    Void,
    Value(Type),
    Fallible(Type),
    Status,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Word(WordOp),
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroCount {
    Leading,
    Trailing,
}

impl ZeroCount {
    pub fn name(self) -> &'static str {
        match self {
            Self::Leading => "leading_zeros",
            Self::Trailing => "trailing_zeros",
        }
    }

    pub(crate) fn named(text: &str) -> Option<Self> {
        [Self::Leading, Self::Trailing]
            .into_iter()
            .find(|op| op.name() == text)
    }

    pub(crate) fn evaluate(self, word: u64) -> u64 {
        u64::from(match self {
            Self::Leading => word.leading_zeros(),
            Self::Trailing => word.trailing_zeros(),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordOp {
    WrapAdd,
    WrapSub,
    WrapMul,
    Carry,
    High,
}

impl WordOp {
    pub fn name(self) -> &'static str {
        match self {
            Self::WrapAdd => "wrapping_add",
            Self::WrapSub => "wrapping_sub",
            Self::WrapMul => "wrapping_mul",
            Self::Carry => "add_high",
            Self::High => "mul_high",
        }
    }

    pub(crate) fn named(text: &str) -> Option<Self> {
        [
            Self::WrapAdd,
            Self::WrapSub,
            Self::WrapMul,
            Self::Carry,
            Self::High,
        ]
        .into_iter()
        .find(|op| op.name() == text)
    }

    pub(crate) fn evaluate(self, x: u64, y: u64) -> u64 {
        match self {
            Self::WrapAdd => x.wrapping_add(y),
            Self::WrapSub => x.wrapping_sub(y),
            Self::WrapMul => x.wrapping_mul(y),
            Self::Carry => u64::from(x.overflowing_add(y).1),
            Self::High => ((u128::from(x) * u128::from(y)) >> 64) as u64,
        }
    }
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
    pub arguments: Arguments,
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

    pub(crate) fn offset(&self) -> usize {
        self.range.start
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
    Zeros(ZeroCount, Box<Expr>),
    Index(Box<Expr>, Box<Expr>, Option<ByteField>),
    Range(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Cast(Unit, Box<Expr>),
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
    pub partial: Option<(String, bool)>,
    pub binding: Option<(String, bool)>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub struct LetElse {
    pub case: String,
    pub name: String,
    pub mutable: bool,
    pub borrow: bool,
    pub init: Expr,
    pub fallback: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub enum Action {
    Match(Subject, Expr, Vec<Arm>),
    LetElse(LetElse),
    Let {
        name: String,
        mutable: bool,
        annotation: Option<Type>,
        init: Expr,
        introduces: bool,
    },
    Using(String, Expr, bool),
    Put(Expr, Expr),
    Do(Expr),
    Return(Vec<Expr>),
    Fail(Expr),
    Block(Vec<Stmt>),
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
    pub(crate) lift_targets: std::collections::BTreeMap<usize, usize>,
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
    pub(crate) spelling: Option<String>,
    pub affine: bool,
    pub cases: Vec<(String, Option<usize>)>,
    pub arity: usize,
    pub representation: Representation,
    pub fields: Vec<(String, Type)>,
}

impl Record {
    pub(crate) fn label(&self) -> &str {
        self.spelling.as_deref().unwrap_or(&self.name)
    }
}

#[derive(Clone, Debug)]
pub struct Operation {
    pub scoped: bool,
    pub propagates: bool,
    pub name: String,
    pub inputs: Vec<Type>,
    pub result: ResultType,
    pub effects: Effects,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForeignAbi {
    Adapter,
    C,
    Posix,
}

impl ForeignAbi {
    pub fn native(self) -> Option<&'static str> {
        match self {
            Self::Adapter => None,
            Self::C => Some("C"),
            Self::Posix => Some("posix"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ForeignArgs {
    pub pointers: u8,
    pub variadic: Option<u8>,
}

impl ForeignArgs {
    pub fn words(self, index: usize, ty: Type) -> usize {
        if matches!(ty, Type::View(..)) && !self.pointer(index) {
            2
        } else {
            1
        }
    }

    pub fn pointer(self, index: usize) -> bool {
        index < 8 && self.pointers & (1 << index) != 0
    }
}

#[derive(Clone, Debug)]
pub enum Specification {
    Inline,
    Host {
        abi: ForeignAbi,
        args: ForeignArgs,
        symbol: String,
    },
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
