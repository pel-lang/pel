use crate::Res;

pub const OLD: u32 = 1 << 20;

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
}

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
    pub enums: Vec<Enum>,
    pub preds: Vec<Pred>,
    pub specs: Vec<SpecFn>,
    pub funcs: Vec<Func>,
}


#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Term {
    Lit(i128),
    Var(u32),
    Bound(u32),
    Len(u32),
    SeqLen(Box<Sequence>),
    SeqAt(Box<Sequence>, Box<Term>),
    Add(Box<Term>, Box<Term>),
    Mul(Box<Term>, Box<Term>),
    Div(Box<Term>, i128),
    Mod(Box<Term>, i128),
    Sel(u32, Box<Term>),
    App(u32, Vec<Arg>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Arg {
    Int(Term),
    Arr(u32),
    Sequence(Ty, Box<Sequence>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sequence {
    Read(u32),
    Apply(u32, Vec<Arg>),
    Empty,
    Push(Box<Sequence>, Term),
    Set(Box<Sequence>, Term, Term),
    Range(Box<Sequence>, Term, Term),
    Concat(Box<Sequence>, Box<Sequence>),
    If(Formula, Box<Sequence>, Box<Sequence>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Formula {
    True,
    False,
    Le(Term, Term),
    Eq(Term, Term),
    Not(Box<Formula>),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Imp(Box<Formula>, Box<Formula>),
    All(Box<Formula>),
    Ex(Box<Formula>),
    Pred(u32, Vec<Arg>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Int,
    Arr(Ty),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Tree {
    Leaf(Term),
    Sequence(Ty),
    If(Formula, Box<Tree>, Box<Tree>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SpecFn {
    pub name: String,
    pub params: Vec<Kind>,
    pub measure: Option<Term>,
    pub body: Tree,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pred {
    pub name: String,
    pub params: Vec<Kind>,
    pub body: Formula,
}

pub fn lit(n: i128) -> Term {
    Term::Lit(n)
}

pub fn add(a: Term, b: Term) -> Term {
    Term::Add(Box::new(a), Box::new(b))
}

pub fn mul(a: Term, b: Term) -> Term {
    Term::Mul(Box::new(a), Box::new(b))
}

pub fn sub(a: Term, b: Term) -> Term {
    add(a, mul(lit(-1), b))
}

pub fn le(a: Term, b: Term) -> Formula {
    Formula::Le(a, b)
}

pub fn lt(a: Term, b: Term) -> Formula {
    Formula::Le(add(a, lit(1)), b)
}

pub fn eq(a: Term, b: Term) -> Formula {
    Formula::Eq(a, b)
}

pub fn not(a: Formula) -> Formula {
    Formula::Not(Box::new(a))
}

pub fn and(a: Formula, b: Formula) -> Formula {
    Formula::And(Box::new(a), Box::new(b))
}

pub fn or(a: Formula, b: Formula) -> Formula {
    Formula::Or(Box::new(a), Box::new(b))
}

pub fn imp(a: Formula, b: Formula) -> Formula {
    Formula::Imp(Box::new(a), Box::new(b))
}

pub trait Subst {
    fn var(&self, v: u32) -> Res<Term>;
    fn arr(&self, a: u32) -> Res<u32>;
    fn spec(&self, f: u32) -> u32 {
        f
    }
    fn pred(&self, p: u32) -> u32 {
        p
    }
    fn var_at(&self, v: u32, _depth: u32) -> Res<Term> {
        self.var(v)
    }
    fn bound(&self, index: u32, _depth: u32) -> Res<Term> {
        Ok(Term::Bound(index))
    }
}

fn subst_args(args: &[Arg], s: &dyn Subst, depth: u32) -> Res<Vec<Arg>> {
    let go = |a: &Arg| {
        Ok(match a {
            Arg::Int(t) => Arg::Int(t.subst(s, depth)?),
            Arg::Arr(a) => Arg::Arr(s.arr(*a)?),
            Arg::Sequence(ty, seq) => Arg::Sequence(*ty, seq.subst(s, depth)?),
        })
    };
    args.iter().map(go).collect()
}

impl Sequence {
    fn subst(&self, s: &dyn Subst, depth: u32) -> Res<Box<Self>> {
        let seq = |x: &Self| x.subst(s, depth);
        let term = |t: &Term| t.subst(s, depth);
        Ok(Box::new(match self {
            Self::Read(a) => Self::Read(s.arr(*a)?),
            Self::Apply(f, args) => Self::Apply(s.spec(*f), subst_args(args, s, depth)?),
            Self::Empty => Self::Empty,
            Self::Push(x, a) => Self::Push(seq(x)?, term(a)?),
            Self::Set(x, i, a) => Self::Set(seq(x)?, term(i)?, term(a)?),
            Self::Range(x, lo, hi) => Self::Range(seq(x)?, term(lo)?, term(hi)?),
            Self::Concat(x, y) => Self::Concat(seq(x)?, seq(y)?),
            Self::If(c, x, y) => Self::If(c.subst(s, depth)?, seq(x)?, seq(y)?),
        }))
    }
}

impl Term {
    pub fn subst(&self, s: &dyn Subst, depth: u32) -> Res<Term> {
        let go = |t: &Term| t.subst(s, depth).map(Box::new);
        Ok(match self {
            Term::Lit(n) => Term::Lit(*n),
            Term::Var(v) => s.var_at(*v, depth)?,
            Term::Bound(i) => s.bound(*i, depth)?,
            Term::Len(a) => Term::Len(s.arr(*a)?),
            Term::SeqLen(seq) => Term::SeqLen(seq.subst(s, depth)?),
            Term::SeqAt(seq, i) => Term::SeqAt(seq.subst(s, depth)?, go(i)?),
            Term::Add(a, b) => Term::Add(go(a)?, go(b)?),
            Term::Mul(a, b) => Term::Mul(go(a)?, go(b)?),
            Term::Div(a, k) => Term::Div(go(a)?, *k),
            Term::Mod(a, k) => Term::Mod(go(a)?, *k),
            Term::Sel(a, i) => Term::Sel(s.arr(*a)?, go(i)?),
            Term::App(f, args) => {
                Term::App(s.spec(*f), subst_args(args, s, depth)?)
            }
        })
    }
}

impl Formula {
    pub fn subst(&self, s: &dyn Subst, depth: u32) -> Res<Formula> {
        let go = |f: &Formula| f.subst(s, depth).map(Box::new);
        Ok(match self {
            Formula::True => Formula::True,
            Formula::False => Formula::False,
            Formula::Le(a, b) => Formula::Le(a.subst(s, depth)?, b.subst(s, depth)?),
            Formula::Eq(a, b) => Formula::Eq(a.subst(s, depth)?, b.subst(s, depth)?),
            Formula::Not(a) => Formula::Not(go(a)?),
            Formula::And(a, b) => Formula::And(go(a)?, go(b)?),
            Formula::Or(a, b) => Formula::Or(go(a)?, go(b)?),
            Formula::Imp(a, b) => Formula::Imp(go(a)?, go(b)?),
            Formula::All(a) => Formula::All(Box::new(a.subst(s, depth + 1)?)),
            Formula::Ex(a) => Formula::Ex(Box::new(a.subst(s, depth + 1)?)),
            Formula::Pred(p, args) => Formula::Pred(s.pred(*p), subst_args(args, s, depth)?),
        })
    }
}

#[test]
fn substitution_descends_into_sequence_arguments_under_binders() -> Res<()> {
    struct Rename;
    impl Subst for Rename {
        fn var(&self, v: u32) -> Res<Term> {
            Ok(Term::Var(v + 1))
        }
        fn var_at(&self, v: u32, depth: u32) -> Res<Term> {
            self.var(v + depth)
        }
        fn arr(&self, a: u32) -> Res<u32> {
            a.checked_add(2).ok_or_else(|| "no such array".into())
        }
        fn spec(&self, f: u32) -> u32 {
            f + 3
        }
    }
    let make = |slot, id, v| {
        let seq = Sequence::Range(Box::new(Sequence::Read(slot)), Term::Bound(0), Term::Var(v));
        let call = Sequence::Apply(id, vec![Arg::Sequence(Ty::U64, Box::new(seq))]);
        Formula::All(Box::new(Formula::Pred(5, vec![Arg::Sequence(Ty::U8, Box::new(call))])))
    };
    assert_eq!(make(1, 2, 3).subst(&Rename, 0)?, make(3, 5, 5));
    assert!(make(u32::MAX, 2, 3).subst(&Rename, 0).is_err());
    Ok(())
}
