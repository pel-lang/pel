use crate::Res;

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Id(String),
    Num(i128),
    Sym(&'static str),
    Life(String),
    Str(String),
    End,
}

const SYMBOLS: [&str; 37] = [
    "<==>", "==>", "<<", ">>", "^", "&&", "||", "==", "!=", "<=", ">=", "->", "=>", "::", "..", "(", ")", "{", "}",
    "[", "]", "<", ">", "+", "-", "*", "/", "%", "!", "=", ",", ";", ":", "&", ".", "|", "_",
];

const KEYWORDS: [&str; 28] = [
    "import", "pub", "fn", "spec", "proof", "trust", "enum", "let", "mut", "if", "else", "while", "invariant",
    "decreases", "requires", "ensures", "return", "assert", "match", "forall", "exists", "in",
    "as", "true", "false", "old", "bool", "break",
];

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    Name(String, Option<String>),
    Slice(bool, String, Option<String>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub line: u32,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Num(i128),
    Bool(bool),
    Var(String),
    Old(String),
    Len(Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Bin(&'static str, Box<Expr>, Box<Expr>),
    Cast(Box<Expr>, String),
    Part(String, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    Make(String, String, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    Quant(bool, String, Box<Expr>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Pattern {
    pub variant: String,
    pub binds: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub line: u32,
    pub kind: StmtKind,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let(bool, String, Option<String>, Expr),
    Assign(String, Expr),
    Store(String, Expr, Expr),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    While(Expr, Vec<Expr>, Expr, Vec<Stmt>),
    Match(Expr, Vec<(Pattern, Vec<Stmt>)>),
    Return(Expr),
    ReturnUnit,
    Assert(Expr),
    Call(String, Vec<Expr>),
    Break,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub line: u32,
    pub name: String,
    pub life: Option<String>,
    pub variants: Vec<(String, Vec<Type>)>,
}

#[derive(Clone, Debug)]
pub struct SpecDef {
    pub line: u32,
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub result: String,
    pub measure: Option<Expr>,
    pub body: Expr,
    pub opaque: bool,
}

#[derive(Clone, Debug)]
pub struct FnDef {
    pub line: u32,
    pub name: String,
    pub public: bool,
    pub ghost: bool,
    pub params: Vec<(String, Type)>,
    pub result: Option<(String, Type)>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub measure: Option<Expr>,
    pub body: Option<Vec<Stmt>>,
}

#[derive(Clone, Debug)]
pub enum Item {
    Import(u32, String, String),
    Enum(EnumDef),
    Spec(SpecDef),
    Fn(FnDef),
}

fn lex(src: &str) -> Res<Vec<(Tok, u32)>> {
    let mut out = vec![];
    for (n, text) in src.lines().enumerate() {
        let line = n as u32 + 1;
        let mut rest = text;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("//") {
                break;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            if end > 0 && rest[..end] != *"_" {
                let text = &rest[..end];
                out.push(if text.starts_with(|c: char| c.is_ascii_digit()) {
                    let clean = text.replace('_', "");
                    let value = match clean.strip_prefix("0x") {
                        Some(hex) => i128::from_str_radix(hex, 16),
                        None => clean.parse(),
                    };
                    (Tok::Num(value.map_err(|_| format!("line {line}: bad number {text}"))?), line)
                } else {
                    (Tok::Id(text.into()), line)
                });
                rest = &rest[end..];
            } else if let Some(tail) = rest.strip_prefix('"') {
                let Some(end) = tail.find('"') else {
                    return Err(format!("line {line}: unterminated string"));
                };
                out.push((Tok::Str(tail[..end].into()), line));
                rest = &tail[end + 1..];
            } else if let Some(tail) = rest.strip_prefix('\'') {
                let end = tail.find(|c| !word(c)).unwrap_or(tail.len());
                out.push((Tok::Life(tail[..end].into()), line));
                rest = &tail[end..];
            } else if let Some(s) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                out.push((Tok::Sym(s), line));
                rest = &rest[s.len()..];
            } else {
                return Err(format!("line {line}: unexpected input: {rest}"));
            }
        }
    }
    let last = out.last().map_or(1, |t| t.1);
    out.push((Tok::End, last));
    Ok(out)
}

struct Parser {
    toks: Vec<(Tok, u32)>,
    pos: usize,
    imports: Vec<String>,
}

pub struct Hint {
    pub line: u32,
    pub index: usize,
    pub invariants: Vec<Expr>,
    pub measure: Option<Expr>,
}

pub fn missing(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Num(-1))
}

pub fn hints(src: &str) -> Res<Vec<Hint>> {
    let mut p = Parser { toks: lex(src)?, pos: 0, imports: vec![] };
    let mut out = vec![];
    while *p.peek() != Tok::End {
        let line = p.line();
        p.need("loop")?;
        let Tok::Num(index) = p.next() else { return Err(format!("line {line}: expected a loop number")) };
        let mut hint = Hint { line, index: index as usize, invariants: vec![], measure: None };
        loop {
            if p.eat("invariant") {
                hint.invariants.extend(p.clauses()?);
            } else if p.eat("decreases") {
                hint.measure = Some(p.expr()?);
                p.eat(",");
            } else {
                break;
            }
        }
        out.push(hint);
    }
    Ok(out)
}

fn fill(body: &mut [Stmt], hints: &[Hint], count: &mut usize, used: &mut Vec<usize>) -> Res<()> {
    for s in body {
        match &mut s.kind {
            StmtKind::While(_, invariants, measure, inner) => {
                *count += 1;
                for h in hints.iter().filter(|h| h.index == *count) {
                    used.push(h.index);
                    invariants.extend(h.invariants.iter().cloned());
                    if let Some(m) = &h.measure {
                        if !missing(measure) {
                            return Err(format!("line {}: loop {} already has decreases", h.line, h.index));
                        }
                        *measure = m.clone();
                    }
                }
                if missing(measure) {
                    return Err(format!("line {}: loop {} needs decreases, in the code or in the hints", s.line, count));
                }
                fill(inner, hints, count, used)?;
            }
            StmtKind::If(_, a, b) => {
                fill(a, hints, count, used)?;
                fill(b, hints, count, used)?;
            }
            _ => {}
        }
    }
    Ok(())
}

pub fn with_hints(items: &mut [Item], hints: &[Hint]) -> Res<()> {
    let mut count = 0;
    let mut used = vec![];
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            if let Some(body) = &mut f.body {
                fill(body, hints, &mut count, &mut used)?;
            }
        }
    }
    match hints.iter().find(|h| !used.contains(&h.index)) {
        Some(h) => Err(format!("line {}: there is no loop {}", h.line, h.index)),
        None => Ok(()),
    }
}

pub fn parse(src: &str) -> Res<Vec<Item>> {
    let mut p = Parser { toks: lex(src)?, pos: 0, imports: vec![] };
    let mut items = vec![];
    while *p.peek() != Tok::End {
        items.push(p.item()?);
    }
    Ok(items)
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].0
    }

    fn line(&self) -> u32 {
        self.toks[self.pos].1
    }

    fn next(&mut self) -> Tok {
        let t = self.peek().clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn fail<T>(&self, want: &str) -> Res<T> {
        let found = match self.peek() {
            Tok::Id(s) => s.clone(),
            Tok::Num(n) => n.to_string(),
            Tok::Sym(s) => s.to_string(),
            Tok::Str(s) => format!("\"{s}\""),
            Tok::Life(s) => format!("'{s}"),
            Tok::End => "end of file".into(),
        };
        Err(format!("line {}: expected {want}, found {found}", self.line()))
    }

    fn eat(&mut self, text: &str) -> bool {
        let hit = match self.peek() {
            Tok::Id(s) => s == text,
            Tok::Sym(s) => *s == text,
            _ => false,
        };
        if hit {
            self.next();
        }
        hit
    }

    fn at(&self, text: &str) -> bool {
        match self.peek() {
            Tok::Id(s) => s == text,
            Tok::Sym(s) => *s == text,
            _ => false,
        }
    }

    fn need(&mut self, text: &str) -> Res<()> {
        if self.eat(text) {
            Ok(())
        } else {
            self.fail(text)
        }
    }

    fn name(&mut self) -> Res<String> {
        match self.peek() {
            Tok::Id(s) if !KEYWORDS.contains(&s.as_str()) => {
                let s = s.clone();
                self.next();
                Ok(s)
            }
            _ => self.fail("a name"),
        }
    }

    fn path(&mut self) -> Res<String> {
        let name = self.name()?;
        if self.imports.contains(&name) && self.eat("::") {
            return Ok(format!("{name}.{}", self.name()?));
        }
        Ok(name)
    }

    fn scalar(&mut self) -> Res<String> {
        if self.eat("bool") {
            return Ok("bool".into());
        }
        let line = self.line();
        match self.path()?.as_str() {
            "nat" => Ok("int".into()),
            "int" => Err(format!("line {line}: spec numbers are natural numbers (0, 1, 2, ...); write nat, not int")),
            name => Ok(name.into()),
        }
    }

    fn list<T>(&mut self, close: &str, item: impl Fn(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut out = vec![];
        while !self.eat(close) {
            out.push(item(self)?);
            if !self.eat(",") {
                self.need(close)?;
                break;
            }
        }
        Ok(out)
    }

    fn life(&mut self) -> Option<String> {
        let Tok::Life(s) = self.peek() else { return None };
        let s = s.clone();
        self.next();
        Some(s)
    }

    fn life_arg(&mut self) -> Res<Option<String>> {
        if !self.eat("<") {
            return Ok(None);
        }
        let Some(life) = self.life() else { return self.fail("a lifetime") };
        self.need(">")?;
        Ok(Some(life))
    }

    fn param(&mut self) -> Res<(String, Type)> {
        let name = self.name()?;
        self.need(":")?;
        Ok((name, self.full_type()?))
    }

    fn full_type(&mut self) -> Res<Type> {
        if !self.eat("&") {
            return Ok(Type::Name(self.scalar()?, self.life_arg()?));
        }
        let life = self.life();
        let unique = self.eat("mut");
        self.need("[")?;
        let elem = self.scalar()?;
        self.need("]")?;
        Ok(Type::Slice(unique, elem, life))
    }

    fn clauses(&mut self) -> Res<Vec<Expr>> {
        let mut out = vec![];
        loop {
            out.push(self.expr()?);
            let more = self.eat(",");
            let done = ["{", ";", "requires", "ensures", "invariant", "decreases", "loop"];
            if !more || done.iter().any(|d| self.at(d)) {
                return Ok(out);
            }
        }
    }

    fn item(&mut self) -> Res<Item> {
        let line = self.line();
        if self.eat("import") {
            let name = self.name()?;
            let Tok::Str(hash) = self.next() else {
                return Err(format!("line {line}: import needs an interface hash in quotes"));
            };
            self.need(";")?;
            self.imports.push(name.clone());
            return Ok(Item::Import(line, name, hash));
        }
        if self.eat("enum") {
            let name = self.name()?;
            let life = self.life_arg()?;
            self.need("{")?;
            let variants = self.list("}", |p| {
                let name = p.name()?;
                let fields = if p.eat("(") { p.list(")", Self::full_type)? } else { vec![] };
                Ok((name, fields))
            })?;
            return Ok(Item::Enum(EnumDef { line, name, life, variants }));
        }
        let opaque = self.eat("opaque");
        if opaque && !self.at("spec") {
            return self.fail("spec after opaque");
        }
        if self.eat("spec") {
            self.need("fn")?;
            let name = self.name()?;
            self.need("(")?;
            let params = self.list(")", Self::param)?;
            self.need("->")?;
            let result = self.scalar()?;
            let measure = if self.eat("decreases") { Some(self.expr()?) } else { None };
            self.eat(",");
            self.need("{")?;
            let body = self.expr()?;
            self.need("}")?;
            return Ok(Item::Spec(SpecDef { line, name, params, result, measure, body, opaque }));
        }
        let public = self.eat("pub");
        let trusted = self.eat("trust");
        let ghost = self.eat("proof");
        self.need("fn")?;
        let name = self.name()?;
        if self.eat("<") {
            self.list(">", |p| p.life().map_or_else(|| p.fail("a lifetime"), Ok))?;
        }
        self.need("(")?;
        let params = self.list(")", Self::param)?;
        let mut result = None;
        if self.eat("->") {
            self.need("(")?;
            let name = self.name()?;
            self.need(":")?;
            result = Some((name, self.full_type()?));
            self.need(")")?;
        }
        let (mut requires, mut ensures, mut measure) = (vec![], vec![], None);
        loop {
            if self.eat("requires") {
                requires.extend(self.clauses()?);
            } else if self.eat("ensures") {
                ensures.extend(self.clauses()?);
            } else if self.eat("decreases") {
                measure = Some(self.expr()?);
                self.eat(",");
            } else {
                break;
            }
        }
        let body = if trusted {
            self.need(";")?;
            None
        } else {
            Some(self.block()?)
        };
        Ok(Item::Fn(FnDef {
            line,
            name,
            public,
            ghost,
            params,
            result,
            requires,
            ensures,
            measure,
            body,
        }))
    }

    fn block(&mut self) -> Res<Vec<Stmt>> {
        self.need("{")?;
        let mut out = vec![];
        while !self.eat("}") {
            out.push(self.stmt()?);
        }
        Ok(out)
    }

    fn pattern(&mut self) -> Res<Pattern> {
        let mut variant = self.path()?;
        if self.eat("::") {
            variant = self.name()?;
        }
        let binds = if self.eat("(") {
            self.list(")", |p| if p.eat("_") { Ok("_".into()) } else { p.name() })?
        } else {
            vec![]
        };
        self.need("=>")?;
        Ok(Pattern { variant, binds })
    }

    fn stmt(&mut self) -> Res<Stmt> {
        let line = self.line();
        let kind = self.stmt_kind()?;
        Ok(Stmt { line, kind })
    }

    fn stmt_kind(&mut self) -> Res<StmtKind> {
        if self.eat("let") {
            let mutable = self.eat("mut");
            let name = self.name()?;
            let ty = if self.eat(":") { Some(self.scalar()?) } else { None };
            self.need("=")?;
            let e = self.expr()?;
            self.need(";")?;
            return Ok(StmtKind::Let(mutable, name, ty, e));
        }
        if self.eat("if") {
            let c = self.expr()?;
            let yes = self.block()?;
            let no = match self.eat("else") {
                false => vec![],
                true if self.at("if") => vec![self.stmt()?],
                true => self.block()?,
            };
            return Ok(StmtKind::If(c, yes, no));
        }
        if self.eat("while") {
            let c = self.expr()?;
            let mut invs = vec![];
            while self.eat("invariant") {
                invs.extend(self.clauses()?);
            }
            let line = self.line();
            let m = match self.eat("decreases") {
                true => {
                    let m = self.expr()?;
                    self.eat(",");
                    m
                }
                false => Expr { line, kind: ExprKind::Num(-1) },
            };
            return Ok(StmtKind::While(c, invs, m, self.block()?));
        }
        if self.eat("match") {
            let e = self.expr()?;
            self.need("{")?;
            let mut arms = vec![];
            while !self.eat("}") {
                arms.push((self.pattern()?, self.block()?));
                self.eat(",");
            }
            return Ok(StmtKind::Match(e, arms));
        }
        if self.eat("return") {
            if self.eat(";") {
                return Ok(StmtKind::ReturnUnit);
            }
            let e = self.expr()?;
            self.need(";")?;
            return Ok(StmtKind::Return(e));
        }
        if self.eat("break") {
            self.need(";")?;
            return Ok(StmtKind::Break);
        }
        if self.eat("assert") {
            let e = self.expr()?;
            self.need(";")?;
            return Ok(StmtKind::Assert(e));
        }
        let e = self.expr()?;
        if self.eat("=") {
            let value = self.expr()?;
            self.need(";")?;
            return match e.kind {
                ExprKind::Var(x) => Ok(StmtKind::Assign(x, value)),
                ExprKind::Index(a, i) => match a.kind {
                    ExprKind::Var(a) => Ok(StmtKind::Store(a, *i, value)),
                    _ => Err(format!("line {}: bad assignment target", e.line)),
                },
                _ => Err(format!("line {}: bad assignment target", e.line)),
            };
        }
        if self.at("}") {
            self.fail("; (write return explicitly)")?;
        }
        self.need(";")?;
        match e.kind {
            ExprKind::Call(f, args) => Ok(StmtKind::Call(f, args)),
            _ => Err(format!("line {}: expression has no effect", e.line)),
        }
    }

    pub fn expr(&mut self) -> Res<Expr> {
        let line = self.line();
        let universal = self.at("forall");
        if universal || self.at("exists") {
            self.next();
            let x = self.name()?;
            self.need("in")?;
            let lo = self.binary(3)?;
            self.need("..")?;
            let hi = self.binary(3)?;
            self.need(":")?;
            let body = self.expr()?;
            let kind = ExprKind::Quant(universal, x, Box::new(lo), Box::new(hi), Box::new(body));
            return Ok(Expr { line, kind });
        }
        let left = self.binary(0)?;
        for op in ["<==>", "==>"] {
            if self.at(op) {
                self.next();
                let right = self.expr()?;
                return Ok(Expr { line, kind: ExprKind::Bin(op, Box::new(left), Box::new(right)) });
            }
        }
        Ok(left)
    }

    fn binary(&mut self, level: usize) -> Res<Expr> {
        const LEVELS: [&[&str]; 9] = [
            &["||"],
            &["&&"],
            &["==", "!=", "<=", ">=", "<", ">"],
            &["|"],
            &["^"],
            &["&"],
            &["<<", ">>"],
            &["+", "-"],
            &["*", "/", "%"],
        ];
        if level == LEVELS.len() {
            return self.cast();
        }
        let line = self.line();
        let mut left = self.binary(level + 1)?;
        loop {
            let Some(op) = LEVELS[level].iter().find(|op| self.at(op)) else { return Ok(left) };
            self.next();
            let quantified = level < 2 && (self.at("forall") || self.at("exists"));
            let right = if quantified { self.expr()? } else { self.binary(level + 1)? };
            left = Expr { line, kind: ExprKind::Bin(op, Box::new(left), Box::new(right)) };
            if level == 2 {
                if LEVELS[2].iter().any(|op| self.at(op)) {
                    return Err(format!("line {line}: comparisons cannot be chained"));
                }
                return Ok(left);
            }
        }
    }

    fn cast(&mut self) -> Res<Expr> {
        let line = self.line();
        let mut e = self.unary()?;
        while self.eat("as") {
            e = Expr { line, kind: ExprKind::Cast(Box::new(e), self.scalar()?) };
        }
        Ok(e)
    }

    fn unary(&mut self) -> Res<Expr> {
        let line = self.line();
        if self.eat("!") {
            return Ok(Expr { line, kind: ExprKind::Not(Box::new(self.unary()?)) });
        }
        if self.eat("-") {
            return Ok(Expr { line, kind: ExprKind::Neg(Box::new(self.unary()?)) });
        }
        let mut e = self.primary()?;
        loop {
            if self.eat("[") {
                let i = self.expr()?;
                self.need("]")?;
                e = Expr { line, kind: ExprKind::Index(Box::new(e), Box::new(i)) };
            } else if self.eat(".") {
                self.need("len")?;
                self.need("(")?;
                self.need(")")?;
                e = Expr { line, kind: ExprKind::Len(Box::new(e)) };
            } else {
                return Ok(e);
            }
        }
    }

    fn primary(&mut self) -> Res<Expr> {
        let line = self.line();
        let kind = if let Tok::Num(n) = self.peek() {
            let n = *n;
            self.next();
            ExprKind::Num(n)
        } else if self.eat("true") {
            ExprKind::Bool(true)
        } else if self.eat("false") {
            ExprKind::Bool(false)
        } else if self.eat("(") {
            let e = self.expr()?;
            self.need(")")?;
            return Ok(e);
        } else if self.eat("&") {
            let x = self.name()?;
            self.need("[")?;
            let lo = self.binary(3)?;
            self.need("..")?;
            let hi = self.binary(3)?;
            self.need("]")?;
            ExprKind::Part(x, Box::new(lo), Box::new(hi))
        } else if self.eat("old") {
            self.need("(")?;
            let x = self.name()?;
            self.need(")")?;
            ExprKind::Old(x)
        } else if self.eat("if") {
            let c = self.expr()?;
            self.need("{")?;
            let a = self.expr()?;
            self.need("}")?;
            self.need("else")?;
            let b = if self.at("if") {
                self.primary()?
            } else {
                self.need("{")?;
                let b = self.expr()?;
                self.need("}")?;
                b
            };
            ExprKind::If(Box::new(c), Box::new(a), Box::new(b))
        } else if self.eat("match") {
            let e = self.expr()?;
            self.need("{")?;
            let arms = self.list("}", |p| Ok((p.pattern()?, p.expr()?)))?;
            ExprKind::Match(Box::new(e), arms)
        } else {
            let name = self.path()?;
            if self.eat("::") {
                let variant = self.name()?;
                let args = if self.eat("(") { self.list(")", Self::expr)? } else { vec![] };
                ExprKind::Make(name, variant, args)
            } else if self.eat("(") {
                ExprKind::Call(name, self.list(")", Self::expr)?)
            } else {
                ExprKind::Var(name)
            }
        };
        Ok(Expr { line, kind })
    }
}
