mod literal;
pub mod module;
mod search;
mod spec;
use crate::model::{Access, Cmp, Signature, Size, Width};
pub use spec::{Body, Kind, Lemma, Spec, Step};

#[derive(Clone, Debug)]
pub enum Expr {
    Num(u64),
    Predicate(Box<Condition>),
    Variant(Width, u64),
    Name(String),
    Length(String),
    Find(Box<Expr>, Box<Expr>),
    At(String, Box<Expr>, Size),
    Matches(String, Box<Expr>, Vec<u8>),
    Slice(String, Box<Expr>, Box<Expr>),
    Old(Box<Expr>),
    Spec(usize, Vec<Expr>),
    Plus(Box<Expr>, Box<Expr>),
    Times(Box<Expr>, Box<Expr>),
    Minus(Box<Expr>, Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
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
}

#[derive(Clone, Debug)]
pub struct Condition(pub Expr, pub Cmp, pub Expr);

#[derive(Clone, Debug)]
pub struct Claim {
    pub range: Option<(String, Expr, Expr)>,
    pub guards: Vec<Condition>,
    pub goal: Condition,
}

#[derive(Clone, Debug)]
pub enum Guard {
    Test(usize, Condition),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}

#[derive(Debug)]
pub enum Stmt {
    Let(String, Expr, bool),
    Set(String, Expr),
    Snapshot(String, String),
    Write(String, Expr, Expr, Size),
    Assert(Condition),
    State(Vec<Claim>),
    Invariant(Vec<(usize, Claim)>),
    Apply(usize, Vec<Expr>, Option<(String, Expr, Expr)>),
    For(String, Expr, Expr, Vec<Line>),
    While(Condition, Vec<Line>),
    Continue,
    Break,
    If(Guard, Vec<Line>, Vec<Line>),
    Return(Expr),
    Give(Vec<Expr>),
    Call(String, Vec<Expr>),
    BindCall(String, String, Vec<Expr>, bool),
    Unpack(Vec<(String, bool)>, String, Vec<Expr>),
}

#[derive(Debug)]
pub struct Line(pub usize, pub Stmt);

#[derive(Debug, Clone)]
pub struct Enumeration {
    pub name: String,
    pub variants: Vec<String>,
}

pub struct Function {
    pub enums: Vec<Enumeration>,
    pub specs: Vec<Spec>,
    pub lemmas: Vec<Lemma>,
    pub result: Width,
    pub others: Vec<Width>,
    pub name: String,
    pub signature: Signature,
    pub requires: Vec<(usize, Claim)>,
    pub ensures: Vec<(usize, Claim)>,
    pub body: Vec<Line>,
    pub helpers: Vec<Self>,
    pub(crate) interface: String,
    pub(crate) reduction: Option<Reduction>,
}

impl Function {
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

struct Parser<'a> {
    tokens: Vec<(usize, &'a str)>,
    pos: usize,
    enums: Vec<Enumeration>,
    folds: Vec<(Fold, std::ops::Range<usize>)>,
    specs: Vec<Spec>,
    lemmas: Vec<Lemma>,
    constants: Vec<(String, u64)>,
    results: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct Reduction {
    pub rule: crate::fold::Rule,
    pub bytes: Expr,
    pub name: Option<String>,
}
type Clauses = (Vec<(usize, Claim)>, Option<Reduction>);

type Token<'a> = (usize, &'a str, usize);

fn scan(src: &str) -> Result<Vec<Token<'_>>, String> {
    if src.len() > 262_144 {
        return Err("function source exceeds 256 KiB".into());
    }
    let mut tokens = Vec::new();
    let mut from = 0;
    for (i, line) in src.split_inclusive('\n').enumerate() {
        let mut s = line.trim_start();
        while !s.is_empty() && !s.starts_with("//") {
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
            } else if b"()[]{}:;,.&=<>+!-*/%|^".contains(&first) {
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

fn tokenize(src: &str) -> Result<Parser<'_>, String> {
    let tokens = scan(src)?;
    if let Some((line, ..)) = tokens.iter().find(|t| matches!(t.1, "pub" | "use")) {
        let names = module::exports(src)?.join(", ");
        return Err(format!("line {line}: choose a function: {names}"));
    }
    if let Some((line, ..)) = tokens.get(262_144) {
        return Err(format!("line {line}: function is too large"));
    }
    Ok(Parser {
        tokens: tokens.into_iter().map(|t| (t.0, t.1)).collect(),
        pos: 0,
        enums: Vec::new(),
        folds: Vec::new(),
        specs: Vec::new(),
        lemmas: Vec::new(),
        constants: Vec::new(),
        results: 1,
    })
}

pub fn parse(src: &str) -> Result<Function, String> {
    let mut p = tokenize(src)?;
    p.function(false)
        .map_err(|e| format!("line {}: {e}", p.line()))
}

pub(crate) fn declaration(src: &str) -> Result<Function, String> {
    let mut p = tokenize(src)?;
    p.function(true)
        .map_err(|e| format!("line {}: {e}", p.line()))
}

#[derive(Clone, Debug)]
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
        _ => Err("a loop condition must start with a comparison".into()),
    }
}

fn exits(lines: &[Line]) -> bool {
    match lines.last().map(|line| &line.1) {
        Some(Stmt::Return(_) | Stmt::Give(_) | Stmt::Continue | Stmt::Break | Stmt::Call(..)) => {
            true
        }
        Some(Stmt::If(_, a, b)) => exits(a) && exits(b),
        _ => false,
    }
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
        } else {
            Err(format!("expected '{t}', found '{}'", self.token()))
        }
    }
    fn ident(&mut self) -> Result<String, String> {
        let t = self.token();
        if !t.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
            || matches!(
                t,
                "fn" | "pub"
                    | "use"
                    | "enum"
                    | "spec"
                    | "invariant"
                    | "lemma"
                    | "const"
                    | "usize"
                    | "u8"
                    | "bool"
                    | "true"
                    | "false"
                    | "let"
                    | "assert"
                    | "snapshot"
                    | "old"
                    | "return"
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
        {
            return Err(format!("expected a name, found '{t}'"));
        }
        self.pos += 1;
        Ok(t.to_string())
    }
    fn number(&mut self) -> Result<u64, String> {
        let value = self
            .token()
            .parse()
            .map_err(|_| format!("expected an unsigned word, found '{}'", self.token()))?;
        self.pos += 1;
        Ok(value)
    }
    fn atom(&mut self, depth: usize) -> Result<Expr, String> {
        let mut x = self.plain(depth)?;
        for _ in 0..64 {
            let Some(op) = self.wrapping() else {
                return Ok(x);
            };
            self.pos += 2;
            self.expect("(")?;
            let y = Box::new(self.expr(depth + 1)?);
            self.expect(")")?;
            x = Expr::Binary(op, Box::new(x), y);
        }
        Err("too many operands".into())
    }
    fn wrapping(&self) -> Option<Op> {
        let name = self.tokens.get(self.pos + 1)?.1;
        match (self.token(), name) {
            (".", "wrapping_add") => Some(Op::Add),
            (".", "wrapping_mul") => Some(Op::Mul),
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
                Expr::Predicate(Box::new(Condition(x, op, self.expr(depth + 1)?)))
            } else {
                x
            };
            self.expect(")")?;
            Ok(value)
        } else if self.eat("old") {
            self.expect("(")?;
            let x = self.expr(depth + 1)?;
            self.expect(")")?;
            Ok(Expr::Old(Box::new(x)))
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
        } else if self.token().starts_with(|c: char| c.is_ascii_digit()) {
            Ok(Expr::Num(self.number()?))
        } else {
            let name = self.ident()?;
            if let Some((_, n)) = self.constants.iter().find(|(c, _)| *c == name) {
                Ok(Expr::Num(*n))
            } else if let Some(index) = self.known(&name).filter(|_| self.token() == "(") {
                self.apply(index, depth)
            } else if name == "result" && self.token() == "." {
                self.pos += 1;
                Ok(Expr::Name(format!("result.{}", self.number()?)))
            } else if self.eat("::") {
                let label = self.ident()?;
                let ty = self.enumeration(&name)?;
                let tag = self.enums[ty]
                    .variants
                    .iter()
                    .position(|x| x == &label)
                    .ok_or_else(|| format!("unknown variant '{name}::{label}'"))?;
                Ok(Expr::Variant(Width::Enum(ty), tag as u64))
            } else if self.eat("[") {
                let lo = Box::new(self.expr(depth + 1)?);
                if !self.eat("..") {
                    self.expect("]")?;
                    return Ok(Expr::At(name, lo, Size::Byte));
                }
                let hi = if self.token() == "]" {
                    Expr::Length(name.clone())
                } else {
                    self.expr(depth + 1)?
                };
                self.expect("]")?;
                let slice = Expr::Slice(name, lo, Box::new(hi));
                if self.eat(".") {
                    self.expect("find")?;
                    return self.find(slice, depth);
                }
                Ok(slice)
            } else if self.wrapping().is_none() && self.eat(".") {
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
                let size = match self.token() {
                    "read_u16_le" => Size::Half,
                    "read_u32_le" => Size::Word,
                    "read_u64_le" => Size::Double,
                    method => return Err(format!("unknown slice method '{method}'")),
                };
                self.pos += 1;
                self.expect("(")?;
                let index = Box::new(self.expr(depth + 1)?);
                self.expect(")")?;
                Ok(Expr::At(name, index, size))
            } else {
                Ok(Expr::Name(name))
            }
        }
    }
    fn find(&mut self, source: Expr, depth: usize) -> Result<Expr, String> {
        self.expect("(")?;
        let value = self.expr(depth + 1)?;
        self.expect(")")?;
        Ok(Expr::Find(Box::new(source), Box::new(value)))
    }
    fn product(&mut self, depth: usize, count: &mut usize) -> Result<Expr, String> {
        let mut x = self.atom(depth)?;
        while let Some(op) =
            self.operator(&[("*", None), ("/", Some(Op::Div)), ("%", Some(Op::Rem))])
        {
            *count += 1;
            if *count > 64 {
                return Err("too many operands".into());
            }
            let y = Box::new(self.atom(depth)?);
            x = match op {
                None => Expr::Times(Box::new(x), y),
                Some(op) => Expr::Binary(op, Box::new(x), y),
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
            let y = self.bits(depth, level + 1)?;
            x = Expr::Binary(op, Box::new(x), Box::new(y));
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
            let y = self.product(depth, &mut count)?;
            x = if plus {
                Expr::Plus(Box::new(x), Box::new(y))
            } else {
                Expr::Minus(Box::new(x), Box::new(y))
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

    fn condition(&mut self) -> Result<Condition, String> {
        let x = self.expr(0)?;
        if let Some(op) = self.comparison() {
            Ok(Condition(x, op, self.expr(0)?))
        } else if let Expr::Predicate(c) = x {
            Ok(*c)
        } else {
            Ok(Condition(x, Cmp::Eq, Expr::Variant(Width::Bool, 1)))
        }
    }
    fn grouped_condition(&self) -> bool {
        if self.token() != "(" {
            return false;
        }
        let mut level = 0;
        for (pos, (_, t)) in self.tokens.iter().enumerate().skip(self.pos) {
            match *t {
                "(" => level += 1,
                ")" => {
                    level -= 1;
                    if level == 0 {
                        return !matches!(
                            self.tokens[pos + 1].1,
                            "+" | "-"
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
    fn guard(&mut self, minimum: u8, depth: usize) -> Result<Guard, String> {
        if depth > 64 {
            return Err("condition too deep".into());
        }
        let mut node = if self.eat("!") {
            Guard::Not(Box::new(self.guard(3, depth + 1)?))
        } else if self.grouped_condition() {
            self.expect("(")?;
            let inner = self.guard(0, depth + 1)?;
            self.expect(")")?;
            inner
        } else {
            Guard::Test(self.line(), self.condition()?)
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
            let rhs = self.guard(power + 1, depth + 1)?;
            node = if power == 2 {
                Guard::And(Box::new(node), Box::new(rhs))
            } else {
                Guard::Or(Box::new(node), Box::new(rhs))
            };
        }
    }
    fn range(&mut self) -> Result<(String, Expr, Expr), String> {
        let var = self.ident()?;
        self.expect("in")?;
        let lo = self.expr(0)?;
        self.expect("..")?;
        Ok((var, lo, self.expr(0)?))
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
                && (matches!(self.token(), "old" | "(") || self.known(self.token()).is_some())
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
                let line = self.line();
                if let Some(clause) = self.reduced()? {
                    if reduction.replace(clause).is_some() {
                        return Err("expected at most one fold result".into());
                    }
                    if self.eat(",") {
                        continue;
                    }
                    break;
                }
                out.extend(self.claim()?.into_iter().map(|c| (line, c)));
                if !self.eat(",") {
                    break;
                }
            }
        }
        Ok((out, reduction))
    }
    fn claim(&mut self) -> Result<Vec<Claim>, String> {
        let range = if self.eat("forall") {
            let range = self.range()?;
            self.expect(":")?;
            Some(range)
        } else {
            None
        };
        let clauses = self.formula(0)?;
        let mut out = Vec::new();
        for mut literals in clauses {
            let goal = literals.pop().ok_or("expected a condition")?;
            out.push(Claim {
                range: range.clone(),
                guards: literals.into_iter().map(Condition::invert).collect(),
                goal,
            });
        }
        Ok(out)
    }
    fn formula(&mut self, depth: usize) -> Result<Vec<Vec<Condition>>, String> {
        let left = self.guard(0, depth)?;
        if self.eat("==>") {
            let right = self.formula(depth + 1)?;
            join(&left.clauses(false)?, &right)
        } else {
            left.clauses(true)
        }
    }
    fn traversal(&mut self, depth: usize, rest: Option<Guard>) -> Result<Vec<Line>, String> {
        let line = self.line();
        let claims = self.claims("invariant")?;
        let mut body = self.block(depth)?;
        if let Some(mut guard) = rest {
            let mut tail = Vec::new();
            search::guard(line, &mut guard, &mut tail)?;
            tail.push(Line(
                line,
                Stmt::If(guard, body, vec![Line(line, Stmt::Break)]),
            ));
            body = tail;
        }
        if !claims.is_empty() {
            body.insert(0, Line(line, Stmt::Invariant(claims)));
        }
        Ok(body)
    }
    fn call(&mut self) -> Result<Option<(String, Vec<Expr>)>, String> {
        if self.token() != "old"
            && self.token() != "("
            && self.known(self.token()).is_none()
            && self.tokens.get(self.pos + 1).is_some_and(|t| t.1 == "(")
        {
            let name = self.ident()?;
            self.expect("(")?;
            let mut args = vec![];
            if !self.eat(")") {
                loop {
                    args.push(self.expr(0)?);
                    if self.eat(")") {
                        break;
                    }
                    self.expect(",")?;
                }
            }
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
        search::guard(line, &mut c, out)?;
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
    fn block(&mut self, depth: usize) -> Result<Vec<Line>, String> {
        if depth > 48 {
            return Err("too many nested blocks".into());
        }
        self.expect("{")?;
        let mut out = Vec::new();
        while !self.eat("}") {
            if exits(&out) {
                return Err("statement after unconditional exit".into());
            }
            let line = self.line();
            let range = if self.eat("forall") {
                let range = self.range()?;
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
                let count = self.lemmas[index].params.len();
                Stmt::Apply(index, self.arguments(&name, count, 0)?, range)
            } else if range.is_some() {
                return Err("expected a lemma after forall".into());
            } else if self.eat("for") {
                let (var, lo, hi) = self.range()?;
                let body = self.traversal(depth + 1, None)?;
                out.push(Line(line, Stmt::For(var, lo, hi, body)));
                continue;
            } else if self.eat("while") {
                let (cond, rest) = leading(self.guard(0, 0)?)?;
                let body = self.traversal(depth + 1, rest)?;
                out.push(Line(line, Stmt::While(cond, body)));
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
                let mut names = Vec::new();
                loop {
                    let mutable = self.eat("mut");
                    names.push((self.ident()?, mutable));
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
                self.expect("=")?;
                let Some((name, args)) = self.call()? else {
                    return Err("expected a function call".into());
                };
                Stmt::Unpack(names, name, args)
            } else if self.eat("let") {
                let mutable = self.eat("mut");
                let n = self.ident()?;
                self.expect("=")?;
                if let Some((name, args)) = self.call()? {
                    Stmt::BindCall(n, name, args, mutable)
                } else {
                    Stmt::Let(n, self.expr(0)?, mutable)
                }
            } else if self.eat("snapshot") {
                let n = self.ident()?;
                self.expect("=")?;
                Stmt::Snapshot(n, self.ident()?)
            } else if self.eat("assert") {
                let claims = self.claim()?;
                match claims.as_slice() {
                    [claim] if claim.plain().is_some() => Stmt::Assert(claim.goal.clone()),
                    _ => Stmt::State(claims),
                }
            } else if self.eat("return") {
                if let Some((name, args)) = self.call()? {
                    Stmt::Call(name, args)
                } else if self.results > 1 {
                    self.expect("(")?;
                    let mut values = vec![self.expr(0)?];
                    while self.eat(",") {
                        values.push(self.expr(0)?);
                    }
                    self.expect(")")?;
                    Stmt::Give(values)
                } else {
                    let start = self.pos;
                    let value = self.expr(0);
                    if self.token() == ";"
                        && matches!(&value,Ok(e) if !matches!(e,Expr::Predicate(_)))
                    {
                        Stmt::Return(value?)
                    } else {
                        self.pos = start;
                        let test = self.guard(0, 0)?;
                        let answer =
                            |v| vec![Line(line, Stmt::Return(Expr::Variant(Width::Bool, v)))];
                        Stmt::If(test, answer(1), answer(0))
                    }
                }
            } else if let Some((name, args)) = self.call()? {
                Stmt::BindCall(format!("#{}", self.pos), name, args, false)
            } else {
                let n = self.ident()?;
                if self.eat("=") {
                    if let Some((name, args)) = self.call()? {
                        let hidden = format!("#{}", self.pos);
                        let call = Stmt::BindCall(hidden.clone(), name, args, false);
                        out.push(Line(line, call));
                        Stmt::Set(n, Expr::Name(hidden))
                    } else {
                        Stmt::Set(n, self.expr(0)?)
                    }
                } else if self.eat(".") {
                    let size = match self.token() {
                        "write_u16_le" => Size::Half,
                        "write_u32_le" => Size::Word,
                        "write_u64_le" => Size::Double,
                        method => return Err(format!("unknown slice write '{method}'")),
                    };
                    self.pos += 1;
                    self.expect("(")?;
                    let i = self.expr(0)?;
                    self.expect(",")?;
                    let value = self.expr(0)?;
                    self.expect(")")?;
                    Stmt::Write(n, i, value, size)
                } else {
                    self.expect("[")?;
                    let i = self.expr(0)?;
                    self.expect("]")?;
                    self.expect("=")?;
                    Stmt::Write(n, i, self.expr(0)?, Size::Byte)
                }
            };
            self.expect(";")?;
            search::expand(line, stmt, &mut out)?;
        }
        Ok(out)
    }
    fn enumeration(&self, name: &str) -> Result<usize, String> {
        self.enums
            .iter()
            .position(|e| e.name == name)
            .ok_or_else(|| format!("unknown type '{name}'"))
    }
    fn element(&mut self) -> Result<Size, String> {
        self.expect("[")?;
        let unit = match self.token() {
            "u8" => Size::Byte,
            "u16" => Size::Half,
            "u32" => Size::Word,
            "u64" | "usize" => Size::Double,
            other => return Err(format!("unsupported slice element '{other}'")),
        };
        self.pos += 1;
        self.expect("]")?;
        Ok(unit)
    }
    fn scalar(&mut self) -> Result<Width, String> {
        if self.eat("usize") {
            return Ok(Width::Word);
        }
        if self.eat("u8") {
            return Ok(Width::Byte);
        }
        if self.eat("bool") {
            return Ok(Width::Bool);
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

    fn function(&mut self, declaration: bool) -> Result<Function, String> {
        while self.token() == "fold" {
            let start = self.pos;
            let fold = self.fold()?;
            if self.folds.iter().any(|(f, _)| f.name == fold.name) {
                return Err(format!("duplicate fold '{}'", fold.name));
            }
            self.folds.push((fold, start..self.pos));
        }
        let start = self.pos;
        while self.eat("enum") {
            let name = self.ident()?;
            if self.enumeration(&name).is_ok() {
                return Err(format!("duplicate type '{name}'"));
            }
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
            self.enums.push(Enumeration { name, variants });
        }
        let mut skipped = Vec::new();
        let mut helpers = Vec::<Function>::new();
        loop {
            self.items(&mut skipped)?;
            let from = self.pos;
            let mut found = self.single(declaration, start, &skipped)?;
            if helpers.iter().any(|h| h.name == found.name) {
                return Err(format!("duplicate function '{}'", found.name));
            }
            if self.token().is_empty() {
                found.helpers = helpers;
                return Ok(found);
            }
            if declaration {
                return Err("unexpected input after function".into());
            }
            skipped.push(from..self.pos);
            helpers.push(found);
        }
    }

    fn items(&mut self, skipped: &mut Vec<std::ops::Range<usize>>) -> Result<(), String> {
        while matches!(self.token(), "spec" | "lemma" | "const") {
            if self.eat("const") {
                let name = self.ident()?;
                for token in [":", "usize", "="] {
                    self.expect(token)?;
                }
                let Expr::Num(n) = self.atom(0)? else {
                    return Err("a constant needs a number".into());
                };
                self.expect(";")?;
                if self.constants.iter().any(|(c, _)| *c == name) {
                    return Err(format!("duplicate constant '{name}'"));
                }
                self.constants.push((name, n));
            } else if self.token() == "spec" {
                let spec = self.spec()?;
                self.specs.push(spec);
            } else {
                let from = self.pos;
                let lemma = self.lemma()?;
                self.lemmas.push(lemma);
                skipped.push(from..self.pos);
            }
        }
        Ok(())
    }

    fn single(
        &mut self,
        declaration: bool,
        start: usize,
        skipped: &[std::ops::Range<usize>],
    ) -> Result<Function, String> {
        self.expect("fn")?;
        let name = self.ident()?;
        self.expect("(")?;
        let mut signature = Signature::default();
        let mut first = true;
        while self.token() != ")" {
            if !first {
                self.expect(",")?;
            }
            let n = self.ident()?;
            self.expect(":")?;
            if self.eat("&") {
                let access = if self.eat("mut") {
                    Access::Write
                } else {
                    Access::Read
                };
                let unit = self.element()?;
                signature.add_buffer(n, access, unit);
            } else {
                let ty = self.scalar()?;
                signature.add_scalar(n, ty);
            }
            first = false;
        }
        self.expect(")")?;
        self.expect("->")?;
        let mut others = Vec::new();
        let result = if self.eat("(") {
            let first = self.scalar()?;
            while self.eat(",") {
                others.push(self.scalar()?);
            }
            self.expect(")")?;
            if others.is_empty() || others.len() > 7 {
                return Err("a function returns one to eight values".into());
            }
            first
        } else {
            self.scalar()?
        };
        self.results = 1 + others.len();
        let requires = self.claims("requires")?;
        let (ensures, reduction) = self.post()?;
        let used = reduction
            .as_ref()
            .and_then(|r| self.folds.iter().find(|(f, _)| f.name == r.rule.name()))
            .map_or(0..0, |(_, tokens)| tokens.clone());
        let interface = self.tokens[used]
            .iter()
            .chain(
                self.tokens[start..self.pos]
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !skipped.iter().any(|r| r.contains(&(start + i))))
                    .map(|(_, token)| token),
            )
            .map(|(_, s)| *s)
            .collect::<Vec<_>>()
            .join(" ")
            + ";";
        let body = if declaration {
            self.expect(";")?;
            Vec::new()
        } else {
            self.block(0)?
        };
        Ok(Function {
            helpers: Vec::new(),
            interface,
            reduction,
            enums: self.enums.clone(),
            specs: self.specs.clone(),
            lemmas: self.lemmas.clone(),
            result,
            others,
            name,
            signature,
            requires,
            ensures,
            body,
        })
    }
}
