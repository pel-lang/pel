mod apart;
mod array;
mod borrow;
mod byte_field;
mod changes;
mod cleanup;
pub(crate) mod constant;
mod definition;
mod definitions;
mod ease;
pub(crate) mod equal;
mod example;
mod failure;
mod ghost;
mod group;
pub(crate) mod head;
mod history;
pub(crate) use history::observed;
mod layout;
pub(crate) mod literal;
pub mod module;
mod nest;
mod ownership;
pub mod place;
mod record;
mod resume;
mod rules;
mod scope;
mod search;
mod signed;
mod spec;
mod strip;
mod system;
mod table;
mod together;
mod told;
pub(crate) mod turn;
mod vector;
use crate::model::{Access, Cmp, Part, Signature, Size, Unit, Width};
pub use definition::{define, definition_example, equations, suggest_requires, Definition, Suggested};
use definitions::Definitions;
use head::Count;
pub use nest::conditional;
use record::{Form, Record, Shape};
pub use resume::Launch;
pub use spec::{Body, Kind, Lemma, Spec, Step};
use std::sync::Arc;
pub use system::{Kernel, Pages, System, Word};
pub(crate) use table::used_slices;
pub use table::Table;
pub use together::{Team, COUNT, ROOM, TARGET};
pub use vector::Lane;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Num(u64),
    Predicate(Box<Condition>),
    Variant(Width, u64),
    Name(String),
    Length(String),
    Find(Box<Expr>, Box<Expr>),
    At(String, Box<Expr>, Part),
    Record(usize, Vec<Expr>),
    Matches(String, Box<Expr>, Vec<u8>),
    Slice(String, Box<Expr>, Box<Expr>),
    Old(Box<Expr>),
    Spec(usize, Vec<Expr>),
    Plus(Box<Expr>, Box<Expr>),
    Times(Box<Expr>, Box<Expr>),
    Minus(Box<Expr>, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    Lane(Lane, Vec<Expr>),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Add,
    Mul,
    High,
    Spin,
    Leading,
    Trailing,
    Minus,
    Swap,
    Not,
    Carry,
    Signed,
    Natural,
    Exact,
    Flip,
    Extend,
    Into,
    Onto,
    Fits,
    Join,
    Take,
    Grow,
    Share,
    Rest,
    Slide,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Condition(pub Expr, pub Cmp, pub Expr);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub range: Option<(String, Expr, Expr)>,
    pub guards: Vec<Condition>,
    pub goal: Condition,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Guard {
    Test(usize, Condition),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
    Do(Vec<Line>, Box<Self>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Pace {
    Test(Condition),
    Rank(Condition),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let(String, Expr, bool, Option<Width>),
    Set(String, Expr),
    Snapshot(String, String),
    Write(String, Expr, Expr, Part),
    Assert(Condition),
    State(Vec<Claim>),
    Invariant(Vec<(usize, Claim)>),
    Per(String),
    Level(bool),
    Apply(usize, Vec<Expr>, Option<(String, Expr, Expr)>),
    For(String, Expr, Expr, Vec<Line>),
    While(Pace, Vec<Line>),
    Loop(Vec<Line>),
    Continue,
    Break,
    If(Guard, Vec<Line>, Vec<Line>),
    Return(Expr),
    Give(Vec<Expr>),
    Call(String, Vec<Expr>),
    BindCall(String, String, Vec<Expr>, bool),
    Unpack(Vec<(String, bool)>, String, Vec<Expr>),
    Inline(Box<crate::flow::Inline>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line(pub usize, pub Stmt);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Enumeration {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Function {
    pub line: usize,
    pub enums: Vec<Arc<Enumeration>>,
    pub specs: Vec<Arc<Spec>>,
    pub lemmas: Vec<Arc<Lemma>>,
    pub result: Width,
    pub others: Vec<Width>,
    pub name: String,
    pub signature: Signature,
    pub effects: bool,
    pub inline: bool,
    pub system: Option<System>,
    pub team: Option<Team>,
    pub pages: Vec<Pages>,
    pub decreases: Option<(usize, Expr)>,
    pub locals: Vec<(String, Unit, u64)>,
    pub requires: Vec<(usize, Claim)>,
    pub example: Vec<(usize, Claim)>,
    pub ensures: Vec<(usize, Claim)>,
    pub releases: Vec<(usize, Claim)>,
    pub body: Vec<Line>,
    pub helpers: Vec<Self>,
    pub tables: Vec<Table>,
    pub fields: Arc<[String]>,
    pub cells: Arc<[Vec<(u64, String)>]>,
    pub(crate) interface: String,
    pub(crate) reduction: Option<Reduction>,
}

impl Function {
    pub(crate) fn plain_contract(&self) -> bool {
        self.requires.iter().all(|(_, c)| c.plain().is_some())
            && self.ensures.iter().all(|(_, c)| !c.specified())
            && self.helpers.iter().all(|f| f.system.is_none())
            && self.others.is_empty()
    }

    pub fn hollow(&self) -> bool {
        let zero = |x: &Expr| matches!(x, Expr::Num(0) | Expr::Variant(_, 0));
        let named = |line: &Line| matches!(line.1, Stmt::Let(..));
        match self.body.split_last() {
            Some((_, rest)) if !rest.iter().all(named) => false,
            Some((Line(_, Stmt::Return(x)), _)) => zero(x),
            Some((Line(_, Stmt::Give(all)), _)) => all.iter().all(zero),
            _ => false,
        }
    }

    pub(crate) fn results(&self) -> Vec<Width> {
        std::iter::once(self.result)
            .chain(self.others.iter().copied())
            .collect()
    }
}

fn join(a: &[Vec<Condition>], b: &[Vec<Condition>]) -> Result<Vec<Vec<Condition>>, String> {
    let mut out = Vec::new();
    for x in a {
        for y in b {
            out.push(x.iter().chain(y).cloned().collect::<Vec<_>>());
        }
    }
    if out.len() > 64 || out.iter().any(|c| c.len() > 64) {
        return Err("condition too large".into());
    }
    Ok(out)
}

impl Condition {
    fn invert(self) -> Self {
        Self(self.0, self.1.invert(), self.2)
    }
}

impl Guard {
    fn clauses(&self, holds: bool) -> Result<Vec<Vec<Condition>>, String> {
        match self {
            Self::Test(_, c) if holds => Ok(vec![vec![c.clone()]]),
            Self::Test(_, c) => Ok(vec![vec![c.clone().invert()]]),
            Self::Not(a) => a.clauses(!holds),
            Self::Do(..) => Err("a specification cannot call a function".into()),
            Self::And(a, b) | Self::Or(a, b) => {
                let (a, b) = (a.clauses(holds)?, b.clauses(holds)?);
                if matches!(self, Self::And(..)) == holds {
                    Ok(a.into_iter().chain(b).collect())
                } else {
                    join(&a, &b)
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Imported<'a>(&'a crate::model::Declaration);

impl PartialEq for Imported<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

#[derive(Clone, PartialEq)]
struct Parser<'a> {
    tokens: resume::Tokens<'a>,
    pos: usize,
    enums: Vec<Arc<Enumeration>>,
    folds: Vec<(Fold, std::ops::Range<usize>)>,
    specs: Definitions<Arc<Spec>>,
    lemmas: Definitions<Arc<Lemma>>,
    constants: Definitions<(String, Expr)>,
    counters: array::Counters,
    records: Vec<Record>,
    groups: Vec<group::Group>,
    layouts: Vec<layout::Layout>,
    views: Vec<layout::View>,
    fields: Vec<String>,
    types: Vec<(String, Shape)>,
    functions: Definitions<Form>,
    import: Option<Imported<'a>>,
    protocols: ownership::Protocols,
    resources: Vec<(String, usize, ownership::Mode)>,
    ghosts: Definitions<Form>,
    shades: Vec<String>,
    answers: Vec<Shape>,
    tables: Vec<Table>,
    texts: Option<(String, Vec<u8>)>,
    ghost: bool,
    field_budget: u64,
    addressed: bool,
    acting: bool,
    outside: bool,
    failing: bool,
    crew: Option<String>,
    facts: Vec<(usize, Claim)>,
    teams: Vec<Function>,
    history: history::History,
    pending: Vec<Line>,
    cleanups: Vec<cleanup::Cleanup>,
    turn: usize,
    writes: usize,
    fresh: usize,
    searches: search::Searches,
    finish: usize,
    equality: equal::Equality,
    heads: Vec<head::Head>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Reduction {
    pub rule: crate::fold::Rule,
    pub bytes: Expr,
    pub name: Option<String>,
}
type Clauses = (Vec<(usize, Claim)>, Option<Reduction>);

type Token<'a> = (usize, &'a str, usize);

const SOURCE: usize = 16 << 20;

fn scan(src: &str) -> Result<Vec<Token<'_>>, String> {
    if src.len() > SOURCE {
        return Err("the source is larger than 16 MiB".into());
    }
    let mut tokens = Vec::new();
    let mut from = 0;
    for (i, line) in src.split_inclusive('\n').enumerate() {
        let mut s = line.trim_start();
        while !s.is_empty() && !s.starts_with("//") {
            if s.starts_with("/*") {
                return Err(format!("line {}: a comment begins with '//'", i + 1));
            }
            let first = s.as_bytes()[0];
            let n = if s.starts_with("b'") || s.starts_with("b\"") {
                literal::length(s.trim_end()).map_err(|e| format!("line {}: {e}", i + 1))?
            } else if first.is_ascii_alphanumeric() || first == b'_' {
                s.bytes()
                    .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                    .count()
            } else if s.starts_with("==>") {
                3
            } else if [
                "::", "..", "->", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>",
            ]
            .iter()
            .any(|p| s.starts_with(p))
            {
                2
            } else if b"()[]{}:;,.&=<>+!-*/%|^?".contains(&first) {
                1
            } else {
                return Err(format!("line {}: unexpected character", i + 1));
            };
            if n > 256 {
                return Err(format!("line {}: token is too large", i + 1));
            }
            tokens.push((i + 1, &s[..n], from + line.len() - s.len()));
            s = s[n..].trim_start();
        }
        from += line.len();
    }
    tokens.push((src.lines().count() + 1, "", src.len()));
    Ok(tokens)
}

fn identifier(t: &str) -> bool {
    t.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
        && !matches!(
            t,
            "fn" | "pub"
                | "use"
                | "enum"
                | "spec"
                | "invariant"
                | "lemma"
                | "const"
                | "struct"
                | "as"
                | "usize"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "bool"
                | "true"
                | "false"
                | "let"
                | "assert"
                | "old"
                | "return"
                | "defer"
                | "if"
                | "else"
                | "mut"
                | "requires"
                | "ensures"
                | "for"
                | "while"
                | "in"
                | "forall"
                | "continue"
                | "break"
        )
}

fn snapshot_binding<'a>(at: usize, word: impl Fn(usize) -> &'a str) -> bool {
    word(at) == "snapshot"
        && word(at + 2) == "="
        && word(at + 1).starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
}

fn builtin(t: &str) -> Option<Width> {
    match t {
        "usize" | "u64" => Some(Width::Word),
        "u32" => Some(Width::Long),
        "u16" => Some(Width::Half),
        "u8" => Some(Width::Byte),
        "bool" => Some(Width::Bool),
        "i64" => Some(Width::Signed(Size::Double)),
        "i32" => Some(Width::Signed(Size::Word)),
        "i16" => Some(Width::Signed(Size::Half)),
        "i8" => Some(Width::Signed(Size::Byte)),
        name => vector::vector(name).map(Width::Vector),
    }
}

fn tokenize(src: &str) -> Result<Parser<'_>, String> {
    let tokens = scan(src)?;
    if let Some((line, ..)) = tokens.iter().find(|t| matches!(t.1, "pub" | "use")) {
        let names = module::exports(src)?.join(", ");
        return Err(format!("line {line}: choose a function: {names}"));
    }
    if let Some((line, ..)) = tokens.get(SOURCE) {
        return Err(format!("line {line}: function is too large"));
    }
    Ok(Parser {
        tokens: tokens.into_iter().map(|t| (t.0, t.1)).collect(),
        pos: 0,
        enums: Vec::new(),
        folds: Vec::new(),
        specs: Definitions::new(|s| &s.name),
        lemmas: Definitions::new(|l| &l.name),
        constants: Definitions::new(|c| &c.0),
        counters: array::Counters::default(),
        records: Vec::new(),
        groups: Vec::new(),
        layouts: Vec::new(),
        views: Vec::new(),
        fields: Vec::new(),
        types: Vec::new(),
        functions: Definitions::new(|f| &f.name),
        import: None,
        protocols: ownership::Protocols::new(),
        resources: Vec::new(),
        ghosts: Definitions::new(|f| &f.name),
        shades: Vec::new(),
        answers: Vec::new(),
        tables: Vec::new(),
        texts: None,
        ghost: false,
        field_budget: 131072,
        addressed: false,
        acting: false,
        outside: false,
        failing: false,
        crew: None,
        facts: Vec::new(),
        teams: Vec::new(),
        history: history::History::default(),
        pending: Vec::new(),
        cleanups: Vec::new(),
        turn: 0,
        writes: 0,
        fresh: 0,
        searches: search::Searches::default(),
        finish: 0,
        equality: equal::Equality::default(),
        heads: Vec::new(),
    })
}

#[derive(Clone, Copy)]
enum Parse<'a> {
    Program,
    Definition,
    Traversal(Option<&'a crate::model::Declaration>),
    Declaration,
    Interface,
    Readability,
}

fn parsed(src: &str, mode: Parse) -> Result<Function, String> {
    let renamed = scope::renamed(src)?;
    equal::headed(renamed.as_deref().unwrap_or(src), mode).map(|x| x.0)
}

pub fn parse(src: &str) -> Result<Function, String> {
    parsed(src, Parse::Program)
}

pub(crate) fn traversal(src: &str) -> Result<Function, String> {
    parsed(src, Parse::Traversal(None))
}

pub(crate) fn caller(src: &str, import: &crate::model::Declaration) -> Result<Function, String> {
    parsed(src, Parse::Traversal(Some(import)))
}

fn validate(src: &str) -> Result<(), String> {
    parsed(src, Parse::Readability).map(drop)
}

pub fn plain(src: &str) -> Result<Function, String> {
    let renamed = scope::renamed(src)?;
    let mut p = tokenize(renamed.as_deref().unwrap_or(src))?;
    p.function(Parse::Program)
        .map_err(|e| format!("line {}: {e}", p.line()))
}

pub fn declaration(src: &str) -> Result<Function, String> {
    declared(src, Parse::Declaration)
}

pub(crate) fn interface(src: &str) -> Result<Function, String> {
    declared(src, Parse::Interface)
}

fn declared(src: &str, mode: Parse) -> Result<Function, String> {
    let (found, _) = equal::headed(src, mode)?;
    if found.decreases.is_some() {
        return Err("a declaration cannot be recursive".into());
    }
    Ok(found)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Fold {
    pub name: String,
    pub fields: [String; 3],
    pub initial: u64,
    pub empty: u64,
    pub invalid: u64,
    pub guard: Guard,
}

pub(crate) fn fold(src: &str) -> Result<Fold, String> {
    let mut p = tokenize(src)?;
    let rule = p.fold().map_err(|e| format!("line {}: {e}", p.line()))?;
    if !p.token().is_empty() {
        return Err("unexpected input after fold".into());
    }
    Ok(rule)
}

pub(crate) struct Relation {
    pub slice: String,
    pub begin: String,
    pub end: String,
    pub guard: Guard,
}

pub(crate) fn relation(src: &str) -> Result<Relation, String> {
    let mut p = tokenize(src)?;
    p.relation().map_err(|e| format!("line {}: {e}", p.line()))
}

fn conjuncts(guard: Guard, out: &mut Vec<Guard>) {
    match guard {
        Guard::And(a, b) => {
            conjuncts(*a, out);
            conjuncts(*b, out);
        }
        guard => out.push(guard),
    }
}

fn plain_operand(e: &Expr) -> bool {
    matches!(
        e,
        Expr::Num(_) | Expr::Variant(..) | Expr::Name(_) | Expr::Length(_)
    )
}

fn bound(guard: &Guard) -> Option<&Condition> {
    let Guard::Test(_, c) = guard else {
        return None;
    };
    (!matches!(c.1, Cmp::Eq | Cmp::Ne) && plain_operand(&c.0) && plain_operand(&c.2)).then_some(c)
}

fn total(guard: &Guard) -> bool {
    match guard {
        Guard::Test(_, Condition(a, _, b)) => plain_operand(a) && plain_operand(b),
        Guard::Not(a) => total(a),
        Guard::And(a, b) | Guard::Or(a, b) => total(a) && total(b),
        Guard::Do(..) => false,
    }
}

fn first(guard: &Guard) -> &Guard {
    match guard {
        Guard::And(a, _) => first(a),
        guard => guard,
    }
}

fn paced(guard: Guard) -> Result<(Pace, Option<Guard>), String> {
    let tested = |guard| leading(guard).map(|(c, rest)| (Pace::Test(c), rest));
    if matches!(first(&guard), Guard::Test(_, Condition(_, op, _)) if *op != Cmp::Eq) {
        return tested(guard);
    }
    let mut all = Vec::new();
    conjuncts(guard.clone(), &mut all);
    let pace = all
        .iter()
        .enumerate()
        .find_map(|(i, g)| Some((i, bound(g)?)));
    let Some((at, c)) = pace else {
        return tested(guard);
    };
    if !all[..at].iter().all(total) {
        return Ok((Pace::Rank(c.clone()), Some(guard)));
    }
    let first = all.remove(at);
    let join = |a, b| Guard::And(Box::new(a), Box::new(b));
    tested(all.into_iter().fold(first, join))
}

fn leading(guard: Guard) -> Result<(Condition, Option<Guard>), String> {
    match guard {
        Guard::Test(_, c) => Ok((c, None)),
        Guard::And(a, b) => {
            let (first, rest) = leading(*a)?;
            let rest = match rest {
                Some(rest) => Guard::And(Box::new(rest), b),
                None => *b,
            };
            Ok((first, Some(rest)))
        }
        _ => Err("a loop condition needs a part such as 'i < n' that shows its progress".into()),
    }
}

fn exits(lines: &[Line]) -> bool {
    match lines.last().map(|line| &line.1) {
        Some(Stmt::Return(_) | Stmt::Give(_) | Stmt::Continue | Stmt::Break | Stmt::Call(..)) => {
            true
        }
        Some(Stmt::If(_, a, b)) => exits(a) && exits(b),
        Some(Stmt::Loop(body)) => !breaks(body),
        _ => false,
    }
}

fn breaks(lines: &[Line]) -> bool {
    lines.iter().any(|Line(_, stmt)| match stmt {
        Stmt::Break => true,
        Stmt::If(_, a, b) => breaks(a) || breaks(b),
        _ => false,
    })
}

type Linear = (Option<(String, u64)>, u64);

fn linear(e: &Expr) -> Result<Linear, String> {
    let large = || "a length must fit in 64 bits".to_string();
    let other = || "no formula with one parameter".to_string();
    Ok(match e {
        Expr::Name(name) => (Some((name.clone(), 1)), 0),
        Expr::Plus(a, b) => {
            let ((a, k), (b, n)) = (linear(a)?, linear(b)?);
            let own = match (a, b) {
                (Some(_), Some(_)) => return Err(other()),
                (a, b) => a.or(b),
            };
            (own, k.checked_add(n).ok_or_else(large)?)
        }
        Expr::Times(a, b) => {
            let (own, k, n) = match (linear(a)?, linear(b)?) {
                ((None, n), (own, k)) | ((own, k), (None, n)) => (own, k, n),
                _ => return Err(other()),
            };
            let times = |(name, k): (String, u64)| Some((name, k.checked_mul(n)?));
            let own = own.map(|own| times(own).ok_or_else(large)).transpose()?;
            (own, k.checked_mul(n).ok_or_else(large)?)
        }
        e => (None, constant::value(e)?),
    })
}

impl<'a> Parser<'a> {
    fn token(&self) -> &'a str {
        self.tokens[self.pos].1
    }
    fn line(&self) -> usize {
        self.tokens[self.pos].0
    }
    fn follows(&self, t: &str) -> bool {
        self.tokens.get(self.pos + 1).is_some_and(|x| x.1 == t)
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.token() == t {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, t: &str) -> Result<(), String> {
        if self.eat(t) {
            Ok(())
        } else if self.token() == "?" {
            Err("'?' ends a call that is a whole statement or the right side of a 'let'".into())
        } else {
            Err(format!("expected '{t}', found '{}'", self.token()))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        let call = self.follows("(");
        let name = self.plain_name()?;
        match self.counters.names.get(&name).filter(|_| !call) {
            Some(own) => Ok(own.clone()),
            None => Ok(name),
        }
    }
    fn plain_name(&mut self) -> Result<String, String> {
        let t = self.token();
        if !identifier(t) {
            let hint = match t {
                "forall" => ", write `forall j in 0..n: ..` first or after `==>`",
                _ => "",
            };
            return Err(format!("expected a name, found '{t}'{hint}"));
        }
        self.pos += 1;
        Ok(t.to_string())
    }
    fn number(&mut self) -> Result<u64, String> {
        let value = literal::number(self.token())
            .ok_or_else(|| format!("expected an unsigned word, found '{}'", self.token()))?;
        self.pos += 1;
        Ok(value)
    }
    fn atom(&mut self, depth: usize) -> Result<Expr, String> {
        let mut x = self.plain(depth)?;
        for _ in 0..64 {
            if let Some(op) = self.laned() {
                x = self.lane(op, x, depth)?;
                continue;
            }
            let Some(op) = self.wrapping() else {
                return Ok(x);
            };
            self.pos += 2;
            self.expect("(")?;
            let mark = self.mark();
            let alone = matches!(op, Op::Leading | Op::Trailing | Op::Swap);
            let y = match alone {
                true => Expr::Num(0),
                false => self.expr(depth + 1)?,
            };
            let y = Box::new(y);
            self.expect(")")?;
            x = self.held(mark, x)?;
            x = self.method(op, x, *y)?;
        }
        Err("too many operands".into())
    }
    fn wrapping(&self) -> Option<Op> {
        let name = self.tokens.get(self.pos + 1)?.1;
        match (self.token(), name) {
            (".", "wrapping_add") => Some(Op::Add),
            (".", "wrapping_mul") => Some(Op::Mul),
            (".", "mul_high") => Some(Op::High),
            (".", "rotate_left_u32") => Some(Op::Spin),
            (".", "wrapping_sub") => Some(Op::Minus),
            (".", "add_high") => Some(Op::Carry),
            (".", "swap_bytes") => Some(Op::Swap),
            (".", "leading_zeros") => Some(Op::Leading),
            (".", "trailing_zeros") => Some(Op::Trailing),
            _ => None,
        }
    }
    fn plain(&mut self, depth: usize) -> Result<Expr, String> {
        if depth > 64 {
            return Err("expression too deep".into());
        }
        if self.eat("(") {
            let x = self.expr(depth + 1)?;
            let value = if let Some(op) = self.comparison() {
                let mark = self.mark();
                let y = self.expr(depth + 1)?;
                let x = self.held(mark, x)?;
                match self.contrast(x, op, y)? {
                    Condition(x @ Expr::Spec(..), Cmp::Eq, Expr::Variant(Width::Bool, 1)) => x,
                    c => Expr::Predicate(Box::new(c)),
                }
            } else {
                x
            };
            if matches!(self.token(), "&&" | "||") {
                let found = self.token();
                return Err(format!(
                    "expected ')', found '{found}': a value in parentheses is one comparison; put the condition into a `spec fn ... -> bool` and compare its call"
                ));
            }
            self.expect(")")?;
            Ok(value)
        } else if self.eat("old") {
            self.expect("(")?;
            let x = self.expr(depth + 1)?;
            self.expect(")")?;
            let old = |x| match x {
                Expr::Binary(Op::Exact, a, b) => {
                    let [a, b] = [a, b].map(|x| Box::new(Expr::Old(x)));
                    Expr::Binary(Op::Exact, a, b)
                }
                x => Expr::Old(Box::new(x)),
            };
            match x {
                Expr::Record(k, all) => {
                    let all = all.into_iter().map(old).collect();
                    self.project(Expr::Record(k, all))
                }
                x => Ok(old(x)),
            }
        } else if self.eat("[") {
            let value = self.elements(depth)?;
            self.project(value)
        } else if self.eat("true") {
            Ok(Expr::Variant(Width::Bool, 1))
        } else if self.eat("false") {
            Ok(Expr::Variant(Width::Bool, 0))
        } else if self.token().starts_with("b'") {
            let bytes = literal::decode(self.token())?;
            let [b] = bytes.as_slice() else {
                return Err("a byte literal must contain exactly one byte".into());
            };
            self.pos += 1;
            Ok(Expr::Num(u64::from(*b)))
        } else if self.token().starts_with("b\"") {
            let bytes = literal::decode(self.token())?;
            if bytes.is_empty() || bytes.len() > 8 {
                return Err("a byte string is a number of one to eight bytes here".into());
            }
            self.pos += 1;
            Ok(Expr::Num(literal::word(&bytes)))
        } else if self.token().starts_with(|c: char| c.is_ascii_digit()) {
            Ok(Expr::Num(self.number()?))
        } else {
            let name = self.place_name()?;
            let name = self.recalled(name)?;
            self.lit(&name)?;
            if let Some(value) = self.seen(&name, depth)? {
                Ok(value)
            } else if let Some((_, x)) = self.constants.named(&name) {
                Ok(x.clone())
            } else if name == "address"
                && self.ghost
                && self.token() == "("
                && self.known(&name).is_none()
            {
                self.expect("(")?;
                let own = self.place_name()?;
                self.expect(")")?;
                if !matches!(self.typed(&own), Some(record::Shape::Slice(_))) {
                    return Err(format!("'address(..)' names a slice, and '{own}' is none"));
                }
                self.addressed = true;
                Ok(Expr::Name(crate::model::address(&own)))
            } else if self.known_table(&name).is_some() {
                self.lookup(name, depth)
            } else if let Some(index) = (self.token() == "(").then(|| self.known(&name)).flatten() {
                self.apply(index, depth)
            } else if self.token() == "(" {
                self.nested(name, depth)
            } else if name == "result" && !self.answers.is_empty() {
                let value = self.answer()?;
                self.project(value)
            } else if let Some(k) = (self.token() == "{").then(|| self.record(&name)).flatten() {
                let value = self.literal(k, depth)?;
                self.project(value)
            } else if let Some(value) = self.variable(&name) {
                self.project(value)
            } else if let Some(size) =
                vector::vector(&name).filter(|_| self.follows("splat") || self.follows("join"))
            {
                self.expect("::")?;
                self.spread_of(size, depth)
            } else if self.eat("::") {
                let label = self.ident()?;
                let ty = self.enumeration(&name)?;
                let tag = self.enums[ty]
                    .variants
                    .iter()
                    .position(|x| x == &label)
                    .ok_or_else(|| format!("unknown variant '{name}::{label}'"))?;
                Ok(Expr::Variant(Width::Enum(ty), tag as u64))
            } else {
                self.suffix(name, depth)
            }
        }
    }

    fn suffix(&mut self, name: String, depth: usize) -> Result<Expr, String> {
        if self.eat("[") {
            let lo = if self.token() == ".." {
                Expr::Num(0)
            } else {
                self.expr(depth + 1)?
            };
            if self.eat(":") {
                return self.byte_field(name, lo);
            }
            if !self.eat("..") {
                self.expect("]")?;
                let value = self.element_of(name, lo);
                return self.project(value);
            }
            let mark = self.mark();
            let hi = if self.token() == "]" {
                Expr::Length(name.clone())
            } else {
                self.expr(depth + 1)?
            };
            let lo = self.held(mark, lo)?;
            self.expect("]")?;
            let slice = Expr::Slice(name, Box::new(lo), Box::new(hi));
            if self.eat(".") {
                self.expect("find")?;
                return self.find(slice, depth);
            }
            Ok(slice)
        } else if self.wrapping().is_none() && self.laned().is_none() && self.eat(".") {
            if self.eat("len") {
                self.expect("(")?;
                self.expect(")")?;
                return Ok(Expr::Length(name));
            }
            if self.eat("find") {
                return self.find(Expr::Name(name), depth);
            }
            if matches!(self.token(), "starts_with" | "matches_at") {
                let at = self.token() == "matches_at";
                self.pos += 1;
                self.expect("(")?;
                let offset = if at {
                    let offset = self.expr(depth + 1)?;
                    self.expect(",")?;
                    offset
                } else {
                    Expr::Num(0)
                };
                if !self.token().starts_with("b\"") {
                    return Err("expected a byte string".into());
                }
                let pattern = literal::decode(self.token())?;
                self.pos += 1;
                self.expect(")")?;
                return Ok(Expr::Matches(name, Box::new(offset), pattern));
            }
            let method = self.token();
            let found = Self::wide(method).filter(|_| method.starts_with("read"));
            let lanes = vector::access(method).filter(|_| method.starts_with("read"));
            if found.is_none() && lanes.is_none() {
                return Err(format!("unknown slice method '{method}'"));
            };
            self.pos += 1;
            self.expect("(")?;
            let index = self.expr(depth + 1)?;
            self.expect(")")?;
            Ok(match (found, lanes) {
                (Some((size, signed)), _) => Self::signed_part(name, index, size, signed),
                (_, Some(part)) => Expr::At(name, Box::new(index), part),
                _ => return Err("unknown slice method".into()),
            })
        } else {
            Ok(Expr::Name(name))
        }
    }

    fn find(&mut self, source: Expr, depth: usize) -> Result<Expr, String> {
        self.expect("(")?;
        let value = self.expr(depth + 1)?;
        self.expect(")")?;
        Ok(Expr::Find(Box::new(source), Box::new(value)))
    }
    fn unary(&mut self, depth: usize) -> Result<Expr, String> {
        if depth > 64 {
            return Err("expression too deep".into());
        }
        if self.eat("-") {
            let x = self.unary(depth + 1)?;
            return self.negative(x);
        }
        if !self.eat("!") {
            return self.atom(depth);
        }
        let x = self.unary(depth + 1)?;
        if matches!(
            x,
            Expr::Record(..) | Expr::Predicate(..) | Expr::Variant(..)
        ) {
            return Err("'!' needs a number here".into());
        }
        self.flipped(x)
    }
    fn converted(&mut self, depth: usize) -> Result<Expr, String> {
        let mut x = self.unary(depth)?;
        while self.eat("as") {
            if let Some(size) = vector::vector(self.token()) {
                self.pos += 1;
                x = Expr::Lane(Lane::View(size), vec![x]);
                continue;
            }
            let width = self.scalar()?;
            let Some(size) = width.size() else {
                return Err("a conversion needs a number type".into());
            };
            if let Expr::Record(..) = x {
                return Err("a struct cannot be converted".into());
            }
            if let Width::Signed(_) = width {
                x = self.cast(x, width)?;
                continue;
            }
            x = self.cast(x, Width::Word)?;
            let limit = u64::try_from(size.limit()).ok();
            x = match (x, limit) {
                (Expr::Num(n), limit) => Expr::Num(limit.map_or(n, |limit| n % limit)),
                (x, Some(_)) if self.widest(&x) <= size => x,
                (x, Some(limit)) => Expr::Binary(Op::Rem, Box::new(x), Box::new(Expr::Num(limit))),
                (x, None) if self.ghost => {
                    Expr::Binary(Op::Natural, Box::new(x), Box::new(Expr::Num(0)))
                }
                (x, None) => x,
            };
        }
        Ok(x)
    }
    fn product(&mut self, depth: usize, count: &mut usize) -> Result<Expr, String> {
        let mut x = self.converted(depth)?;
        while let Some(op) =
            self.operator(&[("*", None), ("/", Some(Op::Div)), ("%", Some(Op::Rem))])
        {
            *count += 1;
            if *count > 64 {
                return Err("too many operands".into());
            }
            let mark = self.mark();
            let y = self.converted(depth)?;
            x = self.held(mark, x)?;
            let sign = match op {
                None => "*",
                Some(Op::Div) => "/",
                _ => "%",
            };
            x = match (self.signed_sum(sign, x, y)?, op) {
                (Ok(found), _) => found,
                (Err((x, y)), None) => Expr::Times(Box::new(x), Box::new(y)),
                (Err((x, y)), Some(op)) => Expr::Binary(op, Box::new(x), Box::new(y)),
            };
        }
        Ok(x)
    }
    fn operator(&mut self, choices: &[(&str, Option<Op>)]) -> Option<Option<Op>> {
        let found = choices.iter().find(|(text, _)| *text == self.token())?.1;
        self.pos += 1;
        Some(found)
    }
    fn expr(&mut self, depth: usize) -> Result<Expr, String> {
        self.bits(depth, 0)
    }
    fn bits(&mut self, depth: usize, level: usize) -> Result<Expr, String> {
        const LEVELS: [&[(&str, Option<Op>)]; 4] = [
            &[("|", Some(Op::Or))],
            &[("^", Some(Op::Xor))],
            &[("&", Some(Op::And))],
            &[("<<", Some(Op::Shl)), (">>", Some(Op::Shr))],
        ];
        let Some(choices) = LEVELS.get(level) else {
            return self.sum(depth);
        };
        let mut x = self.bits(depth, level + 1)?;
        let mut count = 0;
        while let Some(Some(op)) = self.operator(choices) {
            count += 1;
            if count > 64 {
                return Err("too many operands".into());
            }
            let mark = self.mark();
            let y = self.bits(depth, level + 1)?;
            x = self.held(mark, x)?;
            x = self.signed_bits(op, x, y)?;
        }
        Ok(x)
    }
    fn sum(&mut self, depth: usize) -> Result<Expr, String> {
        let mut count = 0;
        let mut x = self.product(depth, &mut count)?;
        while matches!(self.token(), "+" | "-") {
            let plus = self.eat("+");
            if !plus {
                self.expect("-")?;
            }
            count += 1;
            if count > 64 {
                return Err("too many operands".into());
            }
            let mark = self.mark();
            let y = self.product(depth, &mut count)?;
            x = self.held(mark, x)?;
            x = match self.signed_sum(if plus { "+" } else { "-" }, x, y)? {
                Ok(found) => found,
                Err((x, y)) if plus => Expr::Plus(Box::new(x), Box::new(y)),
                Err((x, y)) => Expr::Minus(Box::new(x), Box::new(y)),
            };
        }
        Ok(x)
    }
    fn comparison(&mut self) -> Option<Cmp> {
        let op = match self.token() {
            "<" => Cmp::Lt,
            ">" => Cmp::Gt,
            "<=" => Cmp::Le,
            ">=" => Cmp::Ge,
            "==" => Cmp::Eq,
            "!=" => Cmp::Ne,
            _ => return None,
        };
        self.pos += 1;
        Some(op)
    }

    fn test(&mut self) -> Result<Guard, String> {
        if let Some(range) = self.returned_range()? {
            return Ok(range);
        }
        let line = self.line();
        let x = self.expr(0)?;
        let c = if let Some(op) = self.comparison() {
            let x = self.compared(line, x)?;
            let mark = self.mark();
            let y = self.expr(0)?;
            let y = self.compared(line, y)?;
            let x = self.held(mark, x)?;
            if matches!(x, Expr::Record(..)) || matches!(y, Expr::Record(..)) {
                return self.matching(line, x, op, y);
            }
            self.contrast(x, op, y)?
        } else if let Expr::Predicate(c) = x {
            *c
        } else {
            Condition(x, Cmp::Eq, Expr::Variant(Width::Bool, 1))
        };
        Ok(Guard::Test(line, c))
    }
    fn chosen(&mut self, line: usize, out: &mut Vec<Line>) -> Result<Option<Expr>, String> {
        let open = self.tokens.get(self.pos + 1).is_some_and(|t| t.1 == "(");
        let own = record::form(&self.functions, "choose").is_some();
        if self.token() != "choose" || !open || own {
            return Ok(None);
        }
        let at = self.pos;
        self.pos += 2;
        let test = self.test()?;
        if !matches!(test, Guard::Test(..)) {
            return Err("choose takes one comparison of numbers".into());
        }
        self.expect(",")?;
        let first = self.expr(0)?;
        self.expect(",")?;
        let second = self.expr(0)?;
        self.expect(")")?;
        self.flush(out);
        let signed = self
            .contrast(first.clone(), Cmp::Eq, second.clone())
            .map(|_| {
                [&first, &second]
                    .iter()
                    .any(|x| self.shown(x) != Width::Word)
            })?;
        let [a, b, x] = ["first", "second", "chosen"].map(|n| format!("${n}{at}"));
        for (name, value) in [(&a, first), (&b, second)] {
            self.searches
                .expand(line, Stmt::Let(name.clone(), value, false, None), out)?;
        }
        let begin = Stmt::Let(x.clone(), Expr::Name(b), true, None);
        let take = vec![Line(line, Stmt::Set(x.clone(), Expr::Name(a)))];
        let pick = Stmt::If(test, take, Vec::new());
        out.extend([begin, Stmt::Level(true), pick].map(|stmt| Line(line, stmt)));
        Ok(Some(Self::known_sign(Expr::Name(x), signed)))
    }
    fn grouped_condition(&self) -> bool {
        if self.token() != "(" {
            return false;
        }
        let mut level = 0;
        for pos in self.pos..self.tokens.len() {
            match self.tokens[pos].1 {
                "(" => level += 1,
                ")" => {
                    level -= 1;
                    if level == 0 {
                        return !matches!(
                            self.tokens[pos + 1].1,
                            "as" | "."
                                | "+"
                                | "-"
                                | "*"
                                | "/"
                                | "%"
                                | "&"
                                | "|"
                                | "^"
                                | "<<"
                                | ">>"
                                | "=="
                                | "!="
                                | "<"
                                | "<="
                                | ">"
                                | ">="
                        );
                    }
                }
                _ => {}
            }
        }
        false
    }
    fn mixes(&self, from: usize) -> bool {
        let mut level = 0;
        self.tokens[from..self.pos].iter().any(|(_, t)| {
            match *t {
                "(" | "[" => level += 1,
                ")" | "]" => level -= 1,
                _ => {}
            }
            level == 0 && matches!(*t, "<" | ">" | "<=" | ">=" | "==" | "!=")
        })
    }
    fn guard(&mut self, minimum: u8, depth: usize) -> Result<Guard, String> {
        if depth > 64 {
            return Err("condition too deep".into());
        }
        let mut node = if self.eat("!") {
            let (from, whole) = (self.pos, self.grouped_condition());
            let inner = self.guard(3, depth + 1)?;
            if !whole && self.mixes(from) {
                return Err("write '!(a == b)' or '(!a) == b'".into());
            }
            Guard::Not(Box::new(inner))
        } else if self.grouped_condition() {
            self.expect("(")?;
            let inner = self.implied(depth + 1)?;
            self.expect(")")?;
            inner
        } else if self.ghost && self.eat("if") {
            self.either(depth + 1)?
        } else {
            self.test()?
        };
        let mut count = 0;
        loop {
            let power = match self.token() {
                "&&" => 2,
                "||" => 1,
                _ => 0,
            };
            if power == 0 || power < minimum {
                return Ok(node);
            }
            count += 1;
            if count > 64 {
                return Err("too many boolean terms".into());
            }
            self.pos += 1;
            let (line, mark) = (self.line(), self.mark());
            let rhs = self.guard(power + 1, depth + 1)?;
            node = self.combined(line, mark, power == 2, node, rhs)?;
        }
    }
    fn range(&mut self) -> Result<(String, Expr, Expr), String> {
        let var = self.ident()?;
        self.expect("in")?;
        let lo = self.expr(0)?;
        self.expect("..")?;
        let mark = self.mark();
        let hi = self.expr(0)?;
        Ok((var, self.held(mark, lo)?, hi))
    }
    fn reduced(&mut self) -> Result<Option<Reduction>, String> {
        let name = if self.eat("let") {
            let name = self.ident()?;
            self.expect("=")?;
            Some(name)
        } else {
            None
        };
        if self.tokens.get(self.pos + 1).is_none_or(|t| t.1 != "(") {
            if name.is_some() {
                return Err(format!("expected a fold, found '{}'", self.token()));
            }
            return Ok(None);
        }
        let Some((fold, _)) = self.folds.iter().find(|(f, _)| f.name == self.token()) else {
            if name.is_none()
                && (matches!(self.token(), "old" | "address" | "(" | "!" | "if")
                    || self.known(self.token()).is_some())
            {
                return Ok(None);
            }
            return Err(format!("unknown fold '{}'", self.ident()?));
        };
        let rule = crate::fold::Rule::from_fold(fold.clone())?;
        self.pos += 1;
        self.expect("(")?;
        let bytes = self.expr(0)?;
        if name.is_none() {
            self.expect(",")?;
            self.expect("result")?;
        }
        self.expect(")")?;
        Ok(Some(Reduction { rule, bytes, name }))
    }
    fn post(&mut self) -> Result<Clauses, String> {
        let mut out = Vec::new();
        let mut reduction = None;
        if self.eat("ensures") {
            loop {
                let (line, from) = (self.line(), self.pos);
                if let Some(clause) = self.reduced()? {
                    self.clause("ensures", from);
                    if reduction.replace(clause).is_some() {
                        return Err("expected at most one fold result".into());
                    }
                    if self.another() {
                        continue;
                    }
                    break;
                }
                out.extend(self.claim()?.into_iter().map(|c| (line, c)));
                self.clause("ensures", from);
                if !self.another() {
                    break;
                }
            }
        }
        Ok((out, reduction))
    }
    fn another(&mut self) -> bool {
        self.eat(",")
            && !matches!(
                self.token(),
                "{" | ";" | "requires" | "example" | "ensures" | "decreases" | "invariant"
            )
            && !self.changes_at(self.pos)
            && !self.releasing()
    }
    fn claim(&mut self) -> Result<Vec<Claim>, String> {
        self.ghostly(Self::stated)
    }
    fn quantified(&mut self, from: usize) -> Result<Option<Vec<array::Counter>>, String> {
        let before = self.tokens[from..self.pos].to_vec();
        if !self.eat("forall") {
            return Ok(None);
        }
        let name = self.token();
        if before.iter().any(|t| t.1 == name) {
            return Err(format!(
                "the condition before 'forall' uses '{name}' too, choose another name"
            ));
        }
        self.counted().map(Some)
    }
    fn formula(
        &mut self,
        depth: usize,
        from: usize,
        ranges: &mut Vec<array::Counter>,
    ) -> Result<Vec<Vec<Condition>>, String> {
        let left = self.guard(0, depth)?;
        self.noted(|head| head.operand(depth, &left));
        if self.eat("==>") {
            if let Some(found) = self.quantified(from)? {
                if !ranges.is_empty() {
                    return Err("a condition has one 'forall'".into());
                }
                *ranges = found;
            }
            let right = self.formula(depth + 1, from, ranges)?;
            join(&left.clauses(false)?, &right)
        } else {
            left.clauses(true)
        }
    }
    fn traversal(&mut self, depth: usize, rest: Option<Guard>) -> Result<Vec<Line>, String> {
        let line = self.line();
        let per = match self.token() == "per" {
            true => {
                self.pos += 1;
                Some(self.ident()?)
            }
            false => None,
        };
        if self.token() == "ensures" {
            return Err("only 'for' and 'together' take 'ensures', use 'invariant'".into());
        }
        let claims = self.claims("invariant")?;
        let finish = std::mem::take(&mut self.finish);
        let turn = std::mem::replace(&mut self.turn, self.cleanups.len());
        let mut body = self.block(depth)?;
        self.turn = turn;
        self.finish = finish;
        if let Some(mut guard) = rest {
            let mut tail = Vec::new();
            self.searches.guard(line, &mut guard, &mut tail)?;
            tail.push(Line(
                line,
                Stmt::If(guard, body, vec![Line(line, Stmt::Break)]),
            ));
            body = tail;
        }
        if let Some(name) = per {
            body.insert(0, Line(line, Stmt::Per(name)));
        }
        if !claims.is_empty() {
            body.insert(0, Line(line, Stmt::Invariant(claims)));
        }
        Ok(body)
    }
    fn call(&mut self) -> Result<Option<(String, Vec<Expr>)>, String> {
        if !matches!(self.token(), "old" | "(" | "!")
            && self.known(self.token()).is_none()
            && self.tokens.get(self.pos + 1).is_some_and(|t| t.1 == "(")
        {
            let name = self.ident()?;
            let args = self.passed(&name)?;
            Ok(Some((name, args)))
        } else {
            Ok(None)
        }
    }
    fn branch(&mut self, line: usize, depth: usize, out: &mut Vec<Line>) -> Result<(), String> {
        if depth > 48 {
            return Err("too many nested blocks".into());
        }
        let mut c = self.guard(0, 0)?;
        self.flush(out);
        self.searches.guard(line, &mut c, out)?;
        let yes = self.block(depth + 1)?;
        let mut no = Vec::new();
        if self.eat("else") {
            let line = self.line();
            if self.eat("if") {
                self.branch(line, depth + 1, &mut no)?;
            } else {
                no = self.block(depth + 1)?;
            }
        }
        out.push(Line(line, Stmt::If(c, yes, no)));
        Ok(())
    }
    fn local(&mut self) -> Result<Option<(String, Unit, u64)>, String> {
        let ahead = |k: usize| self.tokens.get(self.pos + k).map_or("", |t| t.1);
        if [ahead(0), ahead(1), ahead(3), ahead(4)] != ["let", "mut", ":", "["] {
            return Ok(None);
        }
        let mut open = 0usize;
        let end = self.tokens.read_from(self.pos + 4).position(|t| {
            open += usize::from(t.1 == "[");
            open -= usize::from(t.1 == "]");
            open == 0
        });
        if end.is_some_and(|k| {
            self.tokens
                .get(self.pos + 5 + k)
                .is_some_and(|t| t.1 == "=")
        }) {
            return Ok(None);
        }
        self.pos += 2;
        let name = self.ident()?;
        self.pos += 2;
        let unit = self.unit()?;
        self.expect(";")?;
        let count = self.fixed()?;
        self.expect("]")?;
        self.expect(";")?;
        if count == 0 || count.checked_mul(unit.stride).is_none_or(|n| n > 32768) {
            return Err("a local array holds 1 to 32768 bytes".into());
        }
        self.declare(&name, Shape::Slice(unit))?;
        Ok(Some((name, unit, count)))
    }
    fn block(&mut self, depth: usize) -> Result<Vec<Line>, String> {
        if depth > 48 {
            return Err("too many nested blocks".into());
        }
        self.expect("{")?;
        self.rest(depth)
    }
    fn rest(&mut self, depth: usize) -> Result<Vec<Line>, String> {
        if !self.pending.is_empty() {
            return Err("a call cannot stand here".into());
        }
        let scope = self.types.len();
        let tracked = self.resources.len();
        let registered = self.cleanups.len();
        let mut out = Vec::new();
        while !self.eat("}") {
            if exits(&out) {
                return Err("statement after unconditional exit".into());
            }
            self.answered();
            let line = self.line();
            let range = if self.eat("forall") {
                let range = self.ghostly(Self::range)?;
                self.expect(":")?;
                Some(range)
            } else {
                None
            };
            let lemma = self
                .proved(self.token())
                .filter(|_| self.tokens.get(self.pos + 1).is_some_and(|t| t.1 == "("));
            let stmt = if let Some(index) = lemma {
                let name = self.ident()?;
                let args = self.ghostly(|p| p.arguments(&name, 0))?;
                Stmt::Apply(index, args, range)
            } else if range.is_some() {
                return Err("expected a lemma after forall".into());
            } else if self.token() == "inline" && self.follows("for") {
                self.pos += 2;
                let mut turns = self.written_out(depth + 1)?;
                out.append(&mut turns);
                continue;
            } else if self.eat("for") {
                let (var, lo, hi) = self.range()?;
                self.flush(&mut out);
                let claims = self.each_turn()?;
                let mut body = self.traversal(depth + 1, None)?;
                self.kept((&var, &lo), claims, &mut body)?;
                out.push(Line(line, Stmt::For(var, lo, hi, body)));
                continue;
            } else if self.token() == "together" && self.tokens[self.pos + 2].1 == "in" {
                self.together(line, &mut out)?;
                continue;
            } else if self.eat("while") {
                let (cond, rest) = paced(self.guard(0, 0)?)?;
                if !self.pending.is_empty() {
                    return Err("a loop condition starts with a comparison without a call, and its calls cannot write".into());
                }
                let body = self.traversal(depth + 1, rest)?;
                out.push(Line(line, Stmt::While(cond, body)));
                continue;
            } else if self.token() == "loop" && (self.follows("{") || self.follows("invariant")) {
                self.pos += 1;
                let body = self.traversal(depth + 1, None)?;
                out.push(Line(line, Stmt::Loop(body)));
                continue;
            } else if self.eat("defer") {
                self.defer(line, &mut out)?;
                continue;
            } else if self.eat("continue") {
                Stmt::Continue
            } else if self.eat("break") {
                Stmt::Break
            } else if self.eat("if") {
                self.branch(line, depth, &mut out)?;
                continue;
            } else if self.token() == "let" && self.follows("(") {
                self.pos += 2;
                let mut given = Vec::new();
                loop {
                    let mutable = self.eat("mut");
                    given.push((self.ident()?, mutable));
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
                self.expect("=")?;
                if let Some(values) = self.tried(line, &mut out)? {
                    if values.len() != given.len() {
                        return Err(
                            "'?' takes the error away, so name only the other results".into()
                        );
                    }
                    for ((own, mutable), value) in given.into_iter().zip(values) {
                        if own != "_" {
                            self.bind_output(line, &own, None, value, mutable, &mut out)?;
                        }
                    }
                    self.expect(";")?;
                    continue;
                }
                let Some((name, args)) = self.call()? else {
                    return Err("expected a function call".into());
                };
                let shapes = record::form(&self.functions, &name);
                if let Some(form) = shapes.filter(|f| !f.loans.is_empty()) {
                    if form.results.len() == 1 {
                        return Err(format!("'{name}' returns one borrowed slice"));
                    }
                    if form.results.len() != given.len() {
                        return Err(format!("'{name}' returns another number of results"));
                    }
                    let error = if self
                        .protocols
                        .get(&name)
                        .is_some_and(|p| p.conditional_owner())
                    {
                        Some(given.pop().ok_or("missing error for an owned result")?)
                    } else {
                        None
                    };
                    let check = error.is_some();
                    let call = self.unpack_call(line, name.clone(), args, error, &mut out)?;
                    self.expect(";")?;
                    if check {
                        let at = self.line();
                        if !self.eat("if") {
                            return Err(format!(
                                "check the error from '{name}' immediately or use '?'"
                            ));
                        }
                        self.branch(at, depth, &mut out)?;
                    }
                    let values = call.bind(self, line, &mut out)?;
                    for ((own, mutable), value) in given.into_iter().zip(values) {
                        if own != "_" {
                            self.bind_output(line, &own, None, value, mutable, &mut out)?;
                        }
                    }
                    continue;
                }
                let shapes = shapes.map_or(Vec::new(), |f| f.results.clone());
                if !shapes.is_empty() && shapes.len() != given.len() {
                    return Err(format!("'{name}' returns another number of results"));
                }
                let mut names = Vec::new();
                for (at, (own, mutable)) in given.into_iter().enumerate() {
                    let shape = shapes.get(at).copied();
                    let shape = shape.unwrap_or(Shape::Scalar(Width::Word));
                    let parts = self.parts(&own, shape).into_iter();
                    names.extend(parts.map(|(part, _)| match own.as_str() {
                        "_" => ("_".to_string(), false),
                        _ => (part, mutable),
                    }));
                    if own != "_" {
                        self.declare(&own, shape)?;
                        self.track_return(&name, at, &own);
                    }
                }
                let stmt = Stmt::Unpack(names, name, args);
                self.watch(&stmt)?;
                stmt
            } else if self.eat("let") {
                let mutable = self.eat("mut");
                let n = self.ident()?;
                let shape = if self.eat(":") {
                    if let Some(k) = self.group(self.token()) {
                        self.pos += 1;
                        Some(Shape::Group(k))
                    } else {
                        Some(self.shape()?)
                    }
                } else {
                    None
                };
                self.expect("=")?;
                if let Some(mut values) = self.tried(line, &mut out)? {
                    let (Some(value), true) = (values.pop(), values.is_empty()) else {
                        return Err("name each result of this call except the error".into());
                    };
                    self.bind_output(line, &n, shape, value, mutable, &mut out)?;
                    self.expect(";")?;
                    continue;
                }
                let group = match shape {
                    Some(Shape::Group(k)) => Some(k),
                    None => self.group_initializer(),
                    _ => None,
                };
                if let Some(k) = group {
                    if mutable {
                        return Err(
                            "write 'let' for a borrowed struct, with '&mut' on writable fields"
                                .into(),
                        );
                    }
                    self.bind_group(line, &n, k, &mut out)?;
                    self.expect(";")?;
                    continue;
                }
                if let Some(value) = self.chosen(line, &mut out)? {
                    if shape.is_some() {
                        return Err("a choice between numbers has no written type".into());
                    }
                    self.declare(&n, Shape::Scalar(self.shown(&value)))?;
                    out.push(Line(line, Stmt::Let(n, value, mutable, None)));
                    self.expect(";")?;
                    continue;
                }
                let form = record::form(&self.functions, self.token());
                let wide = form.is_some_and(|f| {
                    !f.loans.is_empty() || matches!(f.results[..], [Shape::Record(_)])
                });
                let own = match form.map(|f| &f.results[..]) {
                    Some([own @ Shape::Scalar(Width::Signed(_))]) => *own,
                    _ => Shape::Scalar(Width::Word),
                };
                let direct = shape.is_none() && !wide && self.whole();
                if shape.is_none() && self.views() {
                    if mutable {
                        return Err(format!("a view keeps its place: write 'let {n}'"));
                    }
                    let place = self.placed(&n)?;
                    self.flush(&mut out);
                    Stmt::Let(n, place, false, None)
                } else if let Some((name, args)) = if direct { self.call()? } else { None } {
                    self.declare(&n, own)?;
                    Stmt::BindCall(n, name, args, mutable)
                } else {
                    let value = self.value(0)?;
                    self.flush(&mut out);
                    self.bound(line, &n, shape, value, mutable, &mut out)?;
                    self.expect(";")?;
                    continue;
                }
            } else if snapshot_binding(self.pos, |k| self.at(k)) {
                self.pos += 1;
                let n = self.ident()?;
                self.expect("=")?;
                let from = self.place_name()?;
                if self.token() == "." {
                    return Err(format!("'snapshot' keeps a whole slice, not a part of '{from}'; a number of 'io' from before a call is written with what the call added, such as `io.got - n`"));
                }
                if let Some(shape @ Shape::Slice(_)) = self.typed(&from) {
                    self.declare(&n, shape)?;
                }
                Stmt::Snapshot(n, from)
            } else if self.eat("assert") {
                let next = [self.pos - 1, self.pos, self.pos + 1].map(|k| self.tokens.get(k));
                if let [Some(own), Some((_, mark @ "!")), Some((_, "("))] = next {
                    let end = own.1.as_ptr() as usize + own.1.len();
                    if mark.as_ptr() as usize == end {
                        return Err("'assert' is written without '!' and brackets, such as `assert a == b;`; `assert !(a == b);` with a space says that they differ".into());
                    }
                }
                loop {
                    let line = self.line();
                    let claims = self.claim()?;
                    let stmt = match claims.as_slice() {
                        [claim] if claim.plain().is_some() => Stmt::Assert(claim.goal.clone()),
                        _ => Stmt::State(claims),
                    };
                    self.flush(&mut out);
                    self.searches.expand(line, stmt, &mut out)?;
                    if !self.another() {
                        break;
                    }
                }
                self.expect(";")?;
                continue;
            } else if self.eat("return") {
                if matches!(self.answers[..], [Shape::Slice(_)]) {
                    let value = self.value(0)?;
                    if !matches!(value, Expr::Name(_) | Expr::Slice(..)) {
                        return Err("expected a slice to return".into());
                    }
                    Stmt::Return(value)
                } else if let Some((name, args)) = if self.whole() { self.call()? } else { None } {
                    let form = record::form(&self.functions, &name);
                    let same = |a: &Shape, b: &Shape| match (a, b) {
                        (Shape::Slice(a), Shape::Slice(b)) => a == b,
                        (Shape::Slice(_), _) | (_, Shape::Slice(_)) => false,
                        (Shape::Group(a), Shape::Group(b)) => a == b,
                        (Shape::Group(_), _) | (_, Shape::Group(_)) => false,
                        (Shape::Record(a), Shape::Record(b)) => a == b,
                        (Shape::Record(_), _) | (_, Shape::Record(_)) => false,
                        (Shape::Scalar(a), Shape::Scalar(b)) => {
                            let signed = |w: &Width| matches!(w, Width::Signed(_));
                            a == b || !signed(a) && !signed(b)
                        }
                        _ => true,
                    };
                    if form.is_some_and(|f| {
                        f.results.len() != self.answers.len()
                            || !f.results.iter().zip(&self.answers).all(|(a, b)| same(a, b))
                    }) {
                        return Err(format!("'{name}' returns another type"));
                    }
                    if !self.borrowed().is_empty() {
                        if form.is_none() {
                            return Err(format!("expected a borrowed slice from '{name}'"));
                        }
                        let values = self.called(line, name, args, &mut out)?;
                        Stmt::Give(
                            self.spread(
                                values.into_iter().flat_map(group::Output::fields).collect(),
                            ),
                        )
                    } else {
                        Stmt::Call(name, args)
                    }
                } else if self.answers.len() > 1
                    || matches!(self.answers[..], [Shape::Record(_) | Shape::Group(_)])
                {
                    let mut values = self.return_list()?;
                    match values.len() {
                        1 => Stmt::Return(values.remove(0)),
                        _ => Stmt::Give(values),
                    }
                } else {
                    let (start, mark) = (self.pos, self.mark());
                    let truth = self.token() == "!"
                        && matches!(self.answers[..], [Shape::Scalar(Width::Bool)]);
                    let value = self.expr(0);
                    if !truth
                        && self.token() == ";"
                        && matches!(&value,Ok(e) if !matches!(e,Expr::Predicate(_)))
                    {
                        let value = vec![value?];
                        let mut all = self.fitted(value, &self.widths(&self.answers))?;
                        Stmt::Return(all.remove(0))
                    } else {
                        self.pos = start;
                        self.pending.truncate(mark.0);
                        let test = self.guard(0, 0)?;
                        let mut answer = |v| {
                            let mut branch = Vec::new();
                            let stmt = Stmt::Return(Expr::Variant(Width::Bool, v));
                            self.leave(line, stmt, &mut branch)?;
                            Ok::<_, String>(branch)
                        };
                        Stmt::If(test, answer(1)?, answer(0)?)
                    }
                }
            } else if self.tried(line, &mut out)?.is_some() {
                self.expect(";")?;
                continue;
            } else if let Some((name, args)) = self.call()? {
                self.dropped(&name)?;
                self.called(line, name, args, &mut out)?;
                self.expect(";")?;
                continue;
            } else {
                self.increased()?;
                let start = self.pos;
                let n = self.place_name()?;
                let tail = self.tokens.get(self.pos + 1).map(|t| t.1);
                if self.token() == "." && tail == Some("write") && self.variable(&n).is_none() {
                    self.pos += 2;
                    self.expect("(")?;
                    let at = self.expr(0)?;
                    self.expect(",")?;
                    if !self.token().starts_with("b\"") {
                        return Err("expected a byte string".into());
                    }
                    let bytes = literal::decode(self.token())?;
                    self.pos += 1;
                    self.expect(")")?;
                    self.expect(";")?;
                    self.flush(&mut out);
                    for (offset, word, size) in literal::words(&bytes) {
                        let at = match (&at, offset) {
                            (Expr::Num(n), _) => Expr::Num(n.saturating_add(offset)),
                            (_, 0) => at.clone(),
                            _ => Expr::Plus(Box::new(at.clone()), Box::new(Expr::Num(offset))),
                        };
                        let write = Stmt::Write(n.clone(), at, Expr::Num(word), Part::Wide(size));
                        self.searches.expand(line, write, &mut out)?;
                    }
                    continue;
                }
                let method = match (self.token(), self.tokens.get(self.pos + 1)) {
                    (".", Some(&(_, name))) if name.starts_with("write_") => Self::wide(name)
                        .map(|(size, signed)| (Part::Wide(size), signed))
                        .or_else(|| vector::access(name).map(|part| (part, false))),
                    _ => None,
                };
                if let Some((part, signed)) = method {
                    self.pos += 2;
                    self.expect("(")?;
                    let i = self.expr(0)?;
                    self.expect(",")?;
                    let mark = self.mark();
                    let value = self.expr(0)?;
                    let i = self.held(mark, i)?;
                    self.expect(")")?;
                    let value = match part {
                        Part::Wide(size) if signed => self.packed(value, Width::Signed(size))?,
                        Part::Wide(_) => self.packed(value, Width::Word)?,
                        _ => value,
                    };
                    Stmt::Write(n, i, value, part)
                } else {
                    let plain = self.token() == "=" && self.variable(&n).is_none();
                    let place = if plain {
                        Expr::Name(n)
                    } else {
                        self.pos = start;
                        self.plain(0)?
                    };
                    let (place, turned) = layout::big(place);
                    self.expect("=")?;
                    let mark = self.mark();
                    let value = match self.chosen(line, &mut out)? {
                        Some(value) => value,
                        None => self.value(0)?,
                    };
                    let place = self.rooted(mark, place)?;
                    self.flush(&mut out);
                    let value = match turned {
                        Some(size) => self.reversed(line, value, size, &mut out)?,
                        None => value,
                    };
                    self.assign(line, place, value, &mut out)?;
                    self.expect(";")?;
                    continue;
                }
            };
            self.expect(";")?;
            self.flush(&mut out);
            self.leave(line, stmt, &mut out)?;
        }
        if self.cleanups.len() > registered && !exits(&out) {
            self.unwind(registered, None, &mut out)?;
        }
        self.cleanups.truncate(registered);
        self.resources.truncate(tracked);
        self.types.truncate(scope);
        Ok(out)
    }
    fn enumeration(&self, name: &str) -> Result<usize, String> {
        self.enums
            .iter()
            .position(|e| e.name == name)
            .ok_or_else(|| format!("unknown type '{name}'"))
    }
    fn element(&mut self) -> Result<Unit, String> {
        self.expect("[")?;
        let unit = self.unit()?;
        self.expect("]")?;
        Ok(unit)
    }
    fn sized(&mut self) -> Result<(Unit, Option<Count>), String> {
        self.expect("[")?;
        let unit = self.unit()?;
        let mut count = None;
        if self.eat(";") {
            if let Some((name, times, plus)) = self.counting()? {
                self.expect("]")?;
                return Ok((unit, Some(Count::Named(name, times, plus))));
            }
            let n = self.fixed()?;
            if n == 0 {
                return Err("a slice with its length in the type has at least one element".into());
            }
            if n.checked_mul(unit.stride)
                .is_none_or(|n| n >= crate::model::LONGEST)
            {
                return Err("a slice has less than 2^63 bytes".into());
            }
            count = Some(Count::Fixed(n));
        }
        self.expect("]")?;
        Ok((unit, count))
    }
    fn counting(&mut self) -> Result<Option<(String, u64, u64)>, String> {
        let words = self.tokens.read_from(self.pos).map(|t| t.1);
        let words = words.take_while(|&t| t != "]").collect::<Vec<_>>();
        let name = |t: &str| t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
        let constant = |t: &str| self.constants.named(t).is_some();
        if !words.iter().any(|&t| name(t) && t != "as" && !constant(t)) {
            return Ok(None);
        }
        let from = self.pos;
        let found = self.ghostly(|p| p.expr(0)).and_then(|e| linear(&e));
        let found = found.ok().filter(|_| self.token() == "]");
        match found {
            Some((Some((name, times)), plus)) if times > 0 => Ok(Some((name, times, plus))),
            _ => {
                self.pos = from;
                Err(format!(
                    "a length in the type is a constant, a parameter or a formula such as '2 * n + 1' with one parameter, not '{}': pass that number as its own parameter",
                    words.join(" ")
                ))
            }
        }
    }
    fn unit(&mut self) -> Result<Unit, String> {
        if let Some(record) = self.record(self.token()) {
            let unit = self.stored(record)?;
            self.pos += 1;
            return Ok(unit);
        }
        let unit = match self.token() {
            "u8" | "i8" => Size::Byte,
            "u16" | "i16" => Size::Half,
            "u32" | "i32" => Size::Word,
            "u64" | "usize" | "i64" => Size::Double,
            other => return Err(format!("unsupported slice element '{other}'")),
        };
        let signed = self.token().starts_with('i');
        self.pos += 1;
        Ok(Unit {
            signed,
            ..Unit::of(unit)
        })
    }
    fn scalar(&mut self) -> Result<Width, String> {
        let known = builtin(self.token());
        if let Some(width) = known {
            self.pos += 1;
            return Ok(width);
        }
        let name = self.ident()?;
        self.enumeration(&name).map(Width::Enum)
    }
    fn fold(&mut self) -> Result<Fold, String> {
        self.expect("fold")?;
        let name = self.ident()?;
        self.expect("(")?;
        let mut parameter = |kind: &str, end: &str| -> Result<String, String> {
            let name = self.ident()?;
            self.expect(":")?;
            self.expect(kind)?;
            self.expect(end)?;
            Ok(name)
        };
        let fields = [
            parameter("usize", ",")?,
            parameter("u8", ",")?,
            parameter("usize", ")")?,
        ];
        if fields[0] == fields[1] || fields[0] == fields[2] || fields[1] == fields[2] {
            return Err("duplicate fold parameter".into());
        }
        self.expect("initial")?;
        let initial = self.number()?;
        self.expect("empty")?;
        let empty = self.number()?;
        self.expect("invalid")?;
        let invalid = self.number()?;
        self.expect("{")?;
        let guard = self.guard(0, 0)?;
        self.expect("}")?;
        Ok(Fold {
            name,
            fields,
            initial,
            empty,
            invalid,
            guard,
        })
    }

    fn relation(&mut self) -> Result<Relation, String> {
        self.expect("relation")?;
        self.ident()?;
        self.expect("(")?;
        let slice = self.ident()?;
        for token in [":", "&", "[", "u8", "]", ","] {
            self.expect(token)?;
        }
        let begin = self.ident()?;
        for token in [":", "usize", ","] {
            self.expect(token)?;
        }
        let end = self.ident()?;
        if slice == begin || slice == end || begin == end {
            return Err("duplicate relation parameter".into());
        }
        for token in [":", "usize", ")", "{"] {
            self.expect(token)?;
        }
        let guard = self.guard(0, 0)?;
        self.expect("}")?;
        if !self.token().is_empty() {
            return Err("unexpected input after relation".into());
        }
        Ok(Relation {
            slice,
            begin,
            end,
            guard,
        })
    }

    fn function(&mut self, mode: Parse<'a>) -> Result<Function, String> {
        self.continued(mode, None)
    }

    fn continued(
        &mut self,
        mode: Parse<'a>,
        mut pass: Option<resume::Pass<'a, '_>>,
    ) -> Result<Function, String> {
        if let Some(pass) = &mut pass {
            pass.begin(self);
        }
        if let Parse::Traversal(import) = mode {
            self.searches.traversal = true;
            self.import = import.map(Imported);
        }
        let declaration = matches!(mode, Parse::Declaration | Parse::Interface);
        while self.token() == "fold" {
            let start = self.pos;
            let fold = self.fold()?;
            if self.folds.iter().any(|(f, _)| f.name == fold.name) {
                return Err(format!("duplicate fold '{}'", fold.name));
            }
            self.folds.push((fold, start..self.pos));
        }
        let start = self.pos;
        let mut skipped = Vec::new();
        let mut helpers = Vec::<Function>::new();
        let mut checked = 0;
        loop {
            if let Some(prior) = pass
                .as_mut()
                .and_then(|pass| pass.visit(self, start, &skipped, &mut helpers))
            {
                skipped = prior.skipped.clone();
                checked = helpers.len();
            }
            self.items(&mut skipped)?;
            let from = self.pos;
            let outside = !declaration && self.eat("system");
            self.outside = outside;
            if let Some(pass) = &mut pass {
                pass.before(self, helpers.len());
            }
            let (mut found, end) =
                self.single(declaration, outside, matches!(mode, Parse::Definition))?;
            if let Some(pass) = &mut pass {
                pass.after(self, &found, end);
            }
            if self
                .functions
                .position(&found.name)
                .is_some_and(|k| k < helpers.len())
            {
                return Err(format!("duplicate function '{}'", found.name));
            }
            if !matches!(mode, Parse::Readability) {
                found.enums = self.enums.clone();
                found.specs = self.specs.to_vec();
                found.lemmas = self.lemmas.to_vec();
            }
            let last = self.token().is_empty();
            self.recruit(&mut helpers);
            found.furnish(&self.tables, &self.functions);
            if let Some(form) = self.functions.last_mut() {
                form.tables = found.tables.iter().map(|t| t.name.clone()).collect();
            }
            if last && !found.signature.returned.is_empty() {
                return Err(
                    "a borrowed slice is returned by a helper, choose a concrete caller".into(),
                );
            }
            if last && outside {
                return Err("a system call cannot be selected".into());
            }
            if let Some(own) = helpers[checked..].iter().find(|h| h.signature.shaded()) {
                return Err(format!(
                    "'{}' has ghost parameters, so only C can call it yet",
                    own.name
                ));
            }
            checked = helpers.len();
            if last {
                found.interface = self.interface(&found, start..end, &skipped);
                self.label(&mut found, &mut helpers);
                found.helpers = helpers;
                self.remember(&mut found)?;
                if let Some(pass) = &mut pass {
                    pass.finish(self);
                }
                return Ok(found);
            }
            if declaration {
                return Err("unexpected input after function".into());
            }
            skipped.push(from..self.pos);
            helpers.push(found);
        }
    }

    fn interface(
        &self,
        found: &Function,
        text: std::ops::Range<usize>,
        skipped: &[std::ops::Range<usize>],
    ) -> String {
        let rule = found.reduction.as_ref().map(|r| r.rule.name());
        let fold = rule.and_then(|name| self.folds.iter().find(|(f, _)| f.name == name));
        let mut words = Vec::new();
        let mut keep = |range: std::ops::Range<usize>| {
            words.extend(self.tokens[range].iter().map(|(_, s)| *s));
        };
        if let Some((_, tokens)) = fold {
            keep(tokens.clone());
        }
        let mut at = text.start;
        for gap in skipped {
            keep(at..gap.start);
            at = gap.end;
        }
        keep(at..text.end);
        words.join(" ") + ";"
    }

    fn variants(&mut self) -> Result<(), String> {
        let name = self.ident()?;
        self.unused(&name)?;
        self.expect("{")?;
        let mut variants = vec![];
        loop {
            let v = self.ident()?;
            if variants.contains(&v) {
                return Err(format!("duplicate variant '{v}'"));
            }
            variants.push(v);
            if !self.eat(",") || self.token() == "}" {
                break;
            }
        }
        self.expect("}")?;
        self.enums.push(Arc::new(Enumeration { name, variants }));
        Ok(())
    }

    fn items(&mut self, skipped: &mut Vec<std::ops::Range<usize>>) -> Result<(), String> {
        self.acting = false;
        while matches!(
            self.token(),
            "spec" | "lemma" | "const" | "struct" | "enum" | "layout"
        ) || self.token() == "system" && self.follows("io")
        {
            if self.token() == "system" {
                self.chronicle()?;
            } else if self.eat("enum") {
                self.variants()?;
            } else if self.eat("const") {
                let name = self.ident()?;
                if name == "result" {
                    return Err("'result' is what a function returns, choose another name".into());
                }
                self.expect(":")?;
                if self.token() == "[" {
                    self.constant_table(name)?;
                    continue;
                }
                let width = self.scalar()?;
                self.expect("=")?;
                let n = self.constant(width)?;
                self.expect(";")?;
                if self.constants.named(&name).is_some() || self.known_table(&name).is_some() {
                    return Err(format!("duplicate constant '{name}'"));
                }
                self.constants.push((name, n));
            } else if self.eat("layout") {
                self.layout()?;
            } else if self.token() == "struct" {
                self.structure()?;
            } else if self.token() == "spec" {
                let spec = self.spec()?;
                self.specs.push(Arc::new(spec));
            } else {
                let from = self.pos;
                let lemma = self.lemma()?;
                self.lemmas.push(Arc::new(lemma));
                skipped.push(from..self.pos);
            }
        }
        Ok(())
    }

    fn single(
        &mut self,
        declaration: bool,
        outside: bool,
        ordered: bool,
    ) -> Result<(Function, usize), String> {
        let inline = !declaration && !outside && self.eat("inline");
        let opened = self.line();
        self.expect("fn")?;
        let name = self.ident()?;
        self.heading(&name);
        self.expect("(")?;
        let mut signature = Signature::default();
        let mut params = Vec::new();
        let mut groups = Vec::new();
        let mut protocol = ownership::Protocol::default();
        self.types.clear();
        self.resources.clear();
        self.answers.clear();
        self.crew = None;
        self.shades.clear();
        let mut access = Vec::new();
        let mut first = true;
        let mut sized = Vec::new();
        while self.token() != ")" {
            if !first {
                self.expect(",")?;
            }
            let from = self.pos;
            if self.token() == "ghost" && !self.follows(":") {
                self.pos += 1;
                self.shade(&mut signature)?;
                let part = from..self.pos;
                self.noted(|head| {
                    head.parameters.push(part);
                    head.passed.push(Vec::new());
                });
                first = false;
                continue;
            }
            let n = self.ident()?;
            self.expect(":")?;
            if self.eat("&") {
                let mode = if self.eat("mut") {
                    Access::Write
                } else {
                    Access::Read
                };
                let crew = match mode {
                    Access::Write => self.crew(),
                    Access::Read => None,
                };
                if crew.is_some() && self.crew.replace(n.clone()).is_some() {
                    return Err("a function has one parameter '&mut Threads'".into());
                }
                let (unit, count) = match crew {
                    Some(unit) => (unit, None),
                    None => self.sized()?,
                };
                let kind = match (crew.is_some(), &count) {
                    (true, _) => "threads",
                    (_, Some(_)) => "pointer",
                    _ => "slice",
                };
                let own = vec![(n.clone(), kind)];
                self.noted(|head| head.passed.push(own));
                access.push(mode == Access::Write);
                params.push(Shape::Slice(unit));
                self.declare(&n, Shape::Slice(unit))?;
                match count {
                    Some(count) => {
                        let own = (n.clone(), count.clone());
                        self.noted(|head| head.counts.extend([own]));
                        match count {
                            Count::Fixed(count) => {
                                signature.add_known(n.clone(), mode, unit, count);
                            }
                            Count::Named(name, times, plus) => {
                                signature.add_sized(n.clone(), mode, unit, None);
                                sized.push((n.clone(), name, times, plus));
                            }
                        }
                    }
                    None => signature.add_buffer(n.clone(), mode, unit),
                }
                if crew.is_some() {
                    signature.enlist(&n);
                }
            } else if let Some(k) = self.group(self.token()) {
                self.pos += 1;
                groups.push((params.len(), k));
                self.group_parameter(&n, k, &mut signature, &mut params, &mut access)?;
            } else {
                let mode = self.qualifier();
                let shape = self.shape()?;
                if let Some(mode) = mode {
                    self.track_value(&mut protocol, mode, Some(&n), &params, shape)?;
                }
                access.push(false);
                params.push(shape);
                let own = head::kinds(self.parts(&n, shape));
                self.noted(|head| head.passed.push(own));
                for (part, width) in self.parts(&n, shape) {
                    signature.add_scalar(part, width);
                }
                self.declare(&n, shape)?;
            }
            let part = from..self.pos;
            self.noted(|head| head.parameters.push(part));
            first = false;
        }
        for (name, count, times, plus) in &sized {
            signature.resize(name, (count, *times, *plus))?;
        }
        self.expect(")")?;
        self.expect("->")?;
        let mut results = Vec::new();
        let mut fails = false;
        let several = self.eat("(");
        let mut loans = Vec::new();
        loop {
            if fails {
                return Err("'error' is only the type of the last result".into());
            }
            let from = self.pos;
            let borrowing = self.token() == "&" || self.group(self.token()).is_some();
            let (shape, error) = if borrowing {
                if inline || outside || declaration {
                    return Err(
                        "only a private helper can return a borrowed slice or struct".into(),
                    );
                }
                (
                    self.loan_result(&mut signature, &results, &mut loans)?,
                    false,
                )
            } else {
                let mode = self.qualifier();
                let (shape, error) = self.outcome()?;
                if let Some(mode) = mode {
                    self.track_value(&mut protocol, mode, None, &results, shape)?;
                }
                (shape, error)
            };
            let part = from..self.pos;
            let own = head::kinds(self.result_parts(shape));
            self.noted(|head| {
                head.results.push(part);
                head.given.push(own);
            });
            results.push(shape);
            fails = error;
            if !several || !self.eat(",") {
                break;
            }
        }
        if several {
            self.expect(")")?;
            if results.len() < 2 {
                return Err("a function returns one to eight values".into());
            }
        }
        self.failing = fails;
        let mut others = results.iter().flat_map(|&s| self.result_parts(s));
        let result = others.next().ok_or("missing result")?.1;
        let others = others.map(|p| p.1).collect::<Vec<_>>();
        if others.len() > 7 {
            return Err("a function returns one to eight values".into());
        }
        self.answers.clone_from(&results);
        self.remember_protocol(&name, protocol, fails);
        self.functions.push(Form {
            loans,
            groups,
            name: name.clone(),
            params,
            results,
            tables: Vec::new(),
            writes: signature.has_writes(),
            effects: false,
            outside,
            fails: fails || outside,
            crew: self.crew.as_ref().and_then(|own| {
                let b = signature.buffer(own)?;
                Some(signature.argument_index(b.region))
            }),
            access,
        });
        if declaration && others.len() > 1 {
            return Err("a contract file has at most two results".into());
        }
        let effects = self.effects()?;
        self.acting = effects;
        if let Some(form) = self.functions.last_mut() {
            form.effects = effects;
        }
        if outside && (!effects || (result, &others[..]) != (Width::Word, &[Width::Word])) {
            return Err(
                "a system call has the results (usize, error) with io: a value and an error".into(),
            );
        }
        let position = self.pos;
        self.noted(|head| head.allowance = position - head.own.start);
        if self.eat("stack") {
            let from = self.pos;
            let n = self.fixed()?;
            let part = from..self.pos;
            self.noted(|head| head.stack = Some(part));
            if n == 0 && !declaration {
                return Err(
                    "a function without 'stack' uses no stack: 'stack 0' is for contract files"
                        .into(),
                );
            }
            signature.stack = Some(n);
            signature.cleared = self.eat("cleared");
            if signature.cleared && declaration {
                return Err("a function that is proved apart cannot be cleared".into());
            }
        }
        signature.extended = self.extended(&signature)?;
        signature.twins = self.twins(&signature)?;
        signature.beside = self.beside()?;
        let mut decreases = None;
        let mut requires = Vec::new();
        for _ in 0..2 {
            let line = self.line();
            if decreases.is_none() && self.eat("decreases") {
                let from = self.pos;
                decreases = Some((line, self.expr(0)?));
                self.clause("decreases", from);
            } else if requires.is_empty() {
                self.noted(|head| head.collecting = ordered);
                requires = self.claims("requires")?;
                self.noted(|head| head.collecting = false);
            }
        }
        let example = self.claims("example")?;
        if std::mem::take(&mut self.addressed) {
            return Err("'address(..)' is for 'ensures': what a call needs is said about the slices themselves".into());
        }
        let mut changes = self.changes(&signature)?;
        let (mut ensures, reduction) = self.post()?;
        if changes.is_empty() {
            changes = self.changes(&signature)?;
        }
        let frames = ensures.len()..ensures.len() + changes.len();
        ensures.extend(changes);
        for loan in self.borrowed() {
            ensures.extend(loan.bounds().map(|c| (opened, c)));
        }
        spec::settled(&signature, &ensures)?;
        signature.addressed = std::mem::take(&mut self.addressed);
        spec::placed(&signature, &ensures)?;
        let releases = self.releases(&signature)?;
        if signature.cleared && !releases.is_empty() {
            return Err(
                "a cleared function leaves nothing behind, so it cannot have 'releases'".into(),
            );
        }
        let line = self.line();
        let plain = |goal| Claim {
            range: None,
            guards: Vec::new(),
            goal,
        };
        self.facts.clone_from(&requires);
        for v in &signature.scalars {
            let known = self.ranged(&v.name, v.width).into_iter();
            requires.extend(known.map(|c| (line, plain(c))));
        }
        let widths = std::iter::once(result).chain(others.iter().copied());
        for (k, width) in widths.enumerate() {
            let name = match others.len() {
                0 => "result".to_string(),
                _ => format!("result.{k}"),
            };
            let known = self.ranged(&name, width).into_iter();
            ensures.extend(known.map(|c| (line, plain(c))));
        }
        if !self.shades.is_empty() {
            if declaration || inline || outside || effects || self.crew.is_some() {
                return Err(ghost::PLAIN.into());
            }
            self.promised(&ensures)?;
        }
        let end = self.pos;
        self.headed(end);
        let mut locals = Vec::new();
        let mut pages = Vec::new();
        let system = match outside {
            true => Some(self.system(&signature)?),
            false => None,
        };
        let body = if outside {
            Vec::new()
        } else if declaration {
            self.expect(";")?;
            Vec::new()
        } else {
            let from = self.pos;
            self.expect("{")?;
            while let Some(local) = self.local()? {
                locals.push(local);
            }
            let mut inputs = None;
            while let Some(page) = self.pages(inputs.as_ref().unwrap_or(&signature))? {
                let full = inputs.get_or_insert_with(|| signature.clone());
                page.bind(full);
                pages.push(page);
                let limit = crate::model::MAPPINGS;
                if pages.len() > limit {
                    return Err(format!(
                        "a helper can have at most {limit} pages allocations"
                    ));
                }
            }
            if !pages.is_empty()
                && (!effects
                    || !fails
                    || inline
                    || decreases.is_some()
                    || self
                        .protocols
                        .get(&name)
                        .is_some_and(|p| !p.borrowed_only())
                    || result != Width::Word
                    || !matches!(&others[..], [] | [Width::Word])
                    || self.answers.iter().any(|a| !matches!(a, Shape::Scalar(_))))
            {
                return Err(
                    "pages needs a nonrecursive function with io returning error or (usize, error)"
                        .into(),
                );
            }
            self.finish = self.finished();
            let mut body = self.rest(0)?;
            self.finish = 0;
            self.guarded(from..self.pos)?;
            self.check_ownership(&name, &mut body)?;
            body
        };
        let found = Function {
            line: opened,
            helpers: Vec::new(),
            tables: Vec::new(),
            fields: Arc::default(),
            cells: Arc::default(),
            interface: String::new(),
            reduction,
            enums: Vec::new(),
            specs: Vec::new(),
            lemmas: Vec::new(),
            result,
            others,
            name,
            signature,
            effects,
            inline,
            system,
            team: None,
            pages,
            decreases,
            locals,
            requires,
            example,
            ensures,
            releases,
            body,
        };
        if !frames.is_empty() {
            let expanded = found.ensures[frames]
                .iter()
                .map(|(_, claim)| found.told(claim));
            let expanded = expanded
                .collect::<Option<Vec<_>>>()
                .ok_or("cannot print 'changes'")?;
            if let Some(head) = self.heads.last_mut() {
                head.frames = expanded;
            }
        }
        Ok((found, end))
    }
}
