use crate::logic::{Arg, Formula, Pred, SpecFn, Term};

pub const OLD: u32 = 1 << 20;
pub const MAX_LEN: i128 = i64::MAX as i128;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I64,
    Tag(u8),
    Int,
}

impl Ty {
    pub fn range(self) -> Option<(i128, i128)> {
        Some(match self {
            Ty::U8 => (0, u8::MAX as i128),
            Ty::U16 => (0, u16::MAX as i128),
            Ty::U32 => (0, u32::MAX as i128),
            Ty::U64 | Ty::Usize => (0, u64::MAX as i128),
            Ty::I64 => (i64::MIN as i128, i64::MAX as i128),
            Ty::Tag(n) => (0, n as i128 - 1),
            Ty::Int => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Int(Ty),
    Slice(Ty),
    MutSlice(Ty),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    Eq,
    Ne,
    Lt,
    Le,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Lit(i128),
    Var(u32),
    Len(u32),
    Get(u32, Box<Expr>),
    Cast(Ty, Box<Expr>),
    Bin(Ty, Op, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Cond {
    Const(bool),
    Cmp(Ty, Rel, Expr, Expr),
    Not(Box<Cond>),
    And(Box<Cond>, Box<Cond>),
    Or(Box<Cond>, Box<Cond>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum CallArg {
    Val(Expr),
    Arr(u32),
}

#[derive(Clone, Debug, PartialEq)]
pub enum View {
    Of(u32),
    Part(u32, Expr, Expr),
    Empty,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub line: u32,
    pub kind: StmtKind,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Set(u32, Expr),
    SetView(u32, View),
    Store(u32, Expr, Expr),
    If(Cond, Vec<Stmt>, Vec<Stmt>),
    While(Cond, Vec<Formula>, Term, Vec<Stmt>),
    Call(Vec<u32>, u32, Vec<CallArg>),
    Return(Vec<CallArg>),
    Assert(Formula),
    Lemma(u32, Vec<Arg>),
    GhostIf(Formula, Vec<Stmt>, Vec<Stmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Code(Vec<Stmt>),
    Trusted,
    Import(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Hash(pub String);

#[derive(Clone, Debug, PartialEq)]
pub struct Enum {
    pub name: String,
    pub variants: Vec<(String, Vec<Slot>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Func {
    pub name: String,
    pub line: u32,
    pub public: bool,
    pub ghost: bool,
    pub slots: Vec<(String, Slot)>,
    pub params: u32,
    pub results: u32,
    pub regions: Vec<u32>,
    pub returns: Option<u32>,
    pub requires: Vec<Formula>,
    pub ensures: Vec<Formula>,
    pub measure: Option<Term>,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq, Default)]
pub struct Module {
    pub name: String,
    pub imports: Vec<(String, Hash)>,
    pub enums: Vec<Enum>,
    pub preds: Vec<Pred>,
    pub specs: Vec<SpecFn>,
    pub funcs: Vec<Func>,
}
