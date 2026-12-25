use crate::Res;
use pel_hol::term::{const_type, type_arity, Kind, Term, Type};
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Id(String),
    Sym(String),
    Str(String),
}

const SYMBOLS: [&str; 33] = [
    "<=>", "==>", "/\\", "\\/", "->", "<=", ">>", "!", "?", "\\", "@", "(", ")", "[", "]", "{", "}",
    ".", ",", ":", ";", "=", "<", "+", "*", "#", "~", "|", "-", "&", "^", "%", "$",
];

pub(crate) trait Input {
    fn peek(&self) -> Option<&Tok>;
    fn line(&self) -> usize;
    fn take(&mut self) -> Option<Tok>;

    fn at(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Id(t) | Tok::Sym(t)) if t == s)
    }

    fn eat(&mut self, s: &str) -> bool {
        if !self.at(s) {
            return false;
        }
        self.take();
        true
    }

    fn need(&mut self, s: &str) -> Res<()> {
        match self.eat(s) {
            true => Ok(()),
            false => Err(format!("line {}: expected {s}, found {:?}", self.line(), self.peek())),
        }
    }

    fn id(&mut self) -> Res<String> {
        match self.peek() {
            Some(Tok::Id(_)) => match self.take() {
                Some(Tok::Id(s)) => Ok(s),
                _ => unreachable!(),
            },
            other => Err(format!("line {}: expected a name, found {other:?}", self.line())),
        }
    }
}

pub(crate) struct Tokens<'a> {
    lines: std::iter::Enumerate<std::str::Lines<'a>>,
    rest: &'a str,
    line: usize,
    next: Option<Tok>,
    error: Option<String>,
}

impl<'a> Tokens<'a> {
    pub fn new(text: &'a str) -> Self {
        let mut input = Self {
            lines: text.lines().enumerate(), rest: "", line: 0, next: None, error: None,
        };
        input.advance();
        input
    }

    fn advance(&mut self) {
        loop {
            let rest = self.rest.trim_start();
            if rest.is_empty() || rest.starts_with("--") {
                let Some((n, line)) = self.lines.next() else { return };
                self.line = n + 1;
                self.rest = line;
                continue;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            if end > 0 {
                self.next = Some(Tok::Id(rest[..end].into()));
                self.rest = &rest[end..];
            } else if let Some(tail) = rest.strip_prefix('"') {
                let Some(end) = tail.find('"') else {
                    self.error = Some(format!("line {}: open string", self.line));
                    return;
                };
                self.next = Some(Tok::Str(tail[..end].into()));
                self.rest = &tail[end + 1..];
            } else if let Some(s) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                self.next = Some(Tok::Sym(s.to_string()));
                self.rest = &rest[s.len()..];
            } else {
                self.error = Some(format!("line {}: unexpected input: {rest}", self.line));
            }
            return;
        }
    }

    pub fn finish(mut self) -> Res<()> {
        while self.take().is_some() {}
        self.error.map_or(Ok(()), Err)
    }
}

impl Input for Tokens<'_> {
    fn peek(&self) -> Option<&Tok> {
        self.next.as_ref()
    }

    fn line(&self) -> usize {
        self.line
    }

    fn take(&mut self) -> Option<Tok> {
        let tok = self.next.take()?;
        self.advance();
        Some(tok)
    }
}

pub fn lex(text: &str) -> Res<Vec<(Tok, usize)>> {
    let mut tokens = Tokens::new(text);
    let mut out = vec![];
    while tokens.peek().is_some() {
        let line = tokens.line();
        out.push((tokens.take().unwrap(), line));
    }
    tokens.finish()?;
    Ok(out)
}

fn infix(op: &str) -> Option<(u32, bool, &'static str)> {
    Some(match op {
        "<=>" => (2, true, "="),
        "==>" => (4, true, "==>"),
        "\\/" => (6, true, "\\/"),
        "/\\" => (8, true, "/\\"),
        "=" => (12, true, "="),
        "<" => (12, true, "<"),
        "<=" => (12, true, "<="),
        "," => (14, true, ","),
        "+" => (16, false, "+"),
        "*" => (20, false, "*"),
        _ => return None,
    })
}

#[derive(Clone)]
enum Pre {
    Name(String),
    App(Box<Pre>, Box<Pre>),
    Abs(String, Option<Type>, Box<Pre>),
    Typed(Box<Pre>, Type),
    Iff(Box<Pre>, Box<Pre>),
}

fn numeral(n: u128) -> Pre {
    match n {
        0 => Pre::Name("0".into()),
        n => {
            let bit = if n % 2 == 1 { "BIT1" } else { "BIT0" };
            Pre::App(Box::new(Pre::Name(bit.into())), Box::new(numeral(n / 2)))
        }
    }
}

pub struct Parser<'a> {
    pub toks: &'a [(Tok, usize)],
    pub pos: usize,
}

impl Input for Parser<'_> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|t| &t.0)
    }

    fn line(&self) -> usize {
        self.toks.get(self.pos).or(self.toks.last()).map_or(0, |t| t.1)
    }

    fn take(&mut self) -> Option<Tok> {
        let token = self.peek()?.clone();
        self.pos += 1;
        Some(token)
    }

    fn eat(&mut self, s: &str) -> bool {
        let hit = self.at(s);
        self.pos += hit as usize;
        hit
    }
}

impl Parser<'_> {
    pub fn peek(&self) -> Option<&Tok> {
        Input::peek(self)
    }

    pub fn line(&self) -> usize {
        Input::line(self)
    }

    pub fn at(&self, s: &str) -> bool {
        Input::at(self, s)
    }

    pub fn eat(&mut self, s: &str) -> bool {
        Input::eat(self, s)
    }

    pub fn need(&mut self, s: &str) -> Res<()> {
        Input::need(self, s)
    }

    pub fn id(&mut self) -> Res<String> {
        Input::id(self)
    }

    pub fn word(&mut self) -> Res<String> {
        match self.peek() {
            Some(Tok::Sym(s)) => {
                let s = s.clone();
                self.pos += 1;
                Ok(s)
            }
            _ => self.id(),
        }
    }

    pub fn ty(&mut self) -> Res<Type> {
        let left = self.ty_product()?;
        match self.eat("->") {
            true => Ok(Type::fun(left, self.ty()?)),
            false => Ok(left),
        }
    }

    fn ty_product(&mut self) -> Res<Type> {
        let left = self.ty_atom()?;
        match self.eat("#") {
            true => Ok(Type::App("prod".into(), [left, self.ty_product()?].into())),
            false => Ok(left),
        }
    }

    pub fn ty_atom(&mut self) -> Res<Type> {
        let mut t = if self.eat("(") {
            let t = self.ty()?;
            if self.at(",") {
                let mut args = vec![t];
                while self.eat(",") {
                    args.push(self.ty()?);
                }
                self.need(")")?;
                let n = self.id()?;
                if type_arity(&n) != Some(args.len()) {
                    return Err(format!("line {}: {n} does not take {} types", self.line(), args.len()));
                }
                Type::App(n.as_str().into(), args.into())
            } else {
                self.need(")")?;
                t
            }
        } else {
            let n = self.id()?;
            if n.starts_with('\'') {
                Type::Var(n.as_str().into())
            } else if type_arity(&n) == Some(0) {
                Type::App(n.as_str().into(), [].into())
            } else {
                return Err(format!("line {}: unknown type {n}", self.line()));
            }
        };
        while let Some(Tok::Id(n)) = self.peek() {
            if type_arity(n) != Some(1) {
                break;
            }
            t = Type::App(n.as_str().into(), [t].into());
            self.pos += 1;
        }
        Ok(t)
    }

    fn term(&mut self, min: u32) -> Res<Pre> {
        let mut left = self.prefix()?;
        loop {
            let Some(Tok::Sym(op)) = self.peek() else { return Ok(left) };
            let Some((prec, right, name)) = infix(op) else { return Ok(left) };
            if prec < min {
                return Ok(left);
            }
            let iff = op == "<=>";
            self.pos += 1;
            let rhs = self.term(if right { prec } else { prec + 1 })?;
            left = match iff {
                true => Pre::Iff(Box::new(left), Box::new(rhs)),
                false => {
                    let f = Pre::App(Box::new(Pre::Name(name.into())), Box::new(left));
                    Pre::App(Box::new(f), Box::new(rhs))
                }
            };
        }
    }

    fn prefix(&mut self) -> Res<Pre> {
        for b in ["!", "?", "\\", "@"] {
            if self.eat(b) {
                let mut vars = vec![];
                while !self.eat(".") {
                    if self.eat("(") {
                        let n = self.id()?;
                        self.need(":")?;
                        vars.push((n, Some(self.ty()?)));
                        self.need(")")?;
                    } else {
                        let n = self.id()?;
                        let ty = if self.eat(":") { Some(self.ty()?) } else { None };
                        vars.push((n, ty));
                    }
                }
                let mut body = self.term(0)?;
                for (n, t) in vars.into_iter().rev() {
                    body = Pre::Abs(n, t, Box::new(body));
                    if b != "\\" {
                        body = Pre::App(Box::new(Pre::Name(b.into())), Box::new(body));
                    }
                }
                return Ok(body);
            }
        }
        if self.eat("~") {
            return Ok(Pre::App(Box::new(Pre::Name("~".into())), Box::new(self.term(10)?)));
        }
        if self.eat("if") {
            let c = self.term(0)?;
            self.need("then")?;
            let a = self.term(0)?;
            self.need("else")?;
            let b = self.term(0)?;
            let f = Pre::App(Box::new(Pre::Name("COND".into())), Box::new(c));
            return Ok(Pre::App(Box::new(Pre::App(Box::new(f), Box::new(a))), Box::new(b)));
        }
        let mut f = self.atom()?;
        while self.starts_atom() {
            f = Pre::App(Box::new(f), Box::new(self.atom()?));
        }
        Ok(f)
    }

    fn starts_atom(&self) -> bool {
        match self.peek() {
            Some(Tok::Id(s)) => !["then", "else", "proof", "qed", "by"].contains(&s.as_str()),
            Some(Tok::Sym(s)) => s == "(",
            _ => false,
        }
    }

    fn atom(&mut self) -> Res<Pre> {
        if !self.eat("(") {
            let name = self.id()?;
            return Ok(match name.parse::<u128>() {
                Ok(n) if crate::arith::binary_ready() => numeral(n),
                Ok(n) => (0..n).fold(Pre::Name("0".into()), |t, _| {
                    Pre::App(Box::new(Pre::Name("SUC".into())), Box::new(t))
                }),
                Err(_) => Pre::Name(name),
            });
        }
        if let Some(Tok::Sym(op)) = self.peek() {
            let known = infix(op).map(|i| i.2.to_string());
            if let (Some(name), Some((Tok::Sym(s), _))) = (known, self.toks.get(self.pos + 1)) {
                if s == ")" {
                    self.pos += 2;
                    return Ok(Pre::Name(name));
                }
            }
        }
        let t = self.term(0)?;
        let t = match self.eat(":") {
            true => Pre::Typed(Box::new(t), self.ty()?),
            false => t,
        };
        self.need(")")?;
        Ok(t)
    }

    pub fn parse_term(&mut self, context: &[Term], want: Option<&Type>) -> Res<Term> {
        self.with_bindings(context, want, None)
    }

    pub(crate) fn statement(&mut self) -> Res<Term> {
        pel_hol::thm::logic("T")?;
        let rest = &self.toks[self.pos..];
        let size = rest.iter().position(|(t, _)| matches!(t, Tok::Id(w) if w == "proof"));
        if let Some(size) = size {
            let mut text = String::with_capacity(size * 4);
            for (tok, _) in &rest[..size] {
                match tok {
                    Tok::Id(s) | Tok::Sym(s) => text.push_str(s),
                    Tok::Str(_) => text.push('"'),
                }
                text.push(' ');
            }
            if let Some(t) = crate::swift::read(&text, &[], Some(&Type::bool()), None) {
                self.pos += size;
                return Ok(t);
            }
        }
        self.parse_term(&[], Some(&Type::bool()))
    }

    fn with_bindings(&mut self, context: &[Term], want: Option<&Type>, bindings: Option<&mut Bindings>) -> Res<Term> {
        pel_hol::thm::logic("T")?;
        let line = self.line();
        let pre = self.term(0)?;
        if let Some(out) = bindings {
            out.collect(&pre, context);
        }
        let mut inf = Infer { context, ..Infer::default() };
        let go = |inf: &mut Infer| -> Res<Term> {
            let typed = inf.infer(&pre, &mut vec![])?;
            if let Some(want) = want {
                inf.unify(typed.ty(), want)?;
            }
            inf.finish(&typed)
        };
        go(&mut inf).map_err(|e| format!("line {line}: {e}"))
    }
}

enum Typed {
    Var(String, Type),
    Const(String, Type),
    App(Box<Typed>, Box<Typed>, Type),
    Abs(String, Type, Box<Typed>, Type),
}

impl Typed {
    fn ty(&self) -> &Type {
        match self {
            Typed::Var(_, t) | Typed::Const(_, t) | Typed::App(_, _, t) | Typed::Abs(_, _, _, t) => t,
        }
    }
}

#[derive(Default)]
struct Infer<'a> {
    context: &'a [Term],
    free: HashMap<String, Type>,
    subst: HashMap<String, Type>,
    count: usize,
}

impl Infer<'_> {
    fn fresh(&mut self) -> Type {
        self.count += 1;
        Type::Var(format!("?{}", self.count).as_str().into())
    }

    fn resolve(&self, t: &Type) -> Type {
        self.resolved(t).unwrap_or_else(|| t.clone())
    }

    fn resolved(&self, t: &Type) -> Option<Type> {
        match t {
            Type::Var(n) => self.subst.get(&**n).map(|t| self.resolve(t)),
            Type::App(n, args) => {
                let mut changed = None;
                for (i, arg) in args.iter().enumerate() {
                    if let Some(value) = self.resolved(arg) {
                        changed.get_or_insert_with(|| args.to_vec())[i] = value;
                    }
                }
                changed.map(|args| Type::App(n.clone(), args.into()))
            }
        }
    }

    fn unify(&mut self, a: &Type, b: &Type) -> Res<()> {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            _ if a == b => Ok(()),
            (Type::Var(n), t) | (t, Type::Var(n)) if n.starts_with('?') => {
                let mut vars = BTreeSet::new();
                t.vars(&mut vars);
                if vars.contains(n) {
                    return Err("infinite type".into());
                }
                self.subst.insert(n.to_string(), t.clone());
                Ok(())
            }
            (Type::App(n, xs), Type::App(m, ys)) if n == m && xs.len() == ys.len() => {
                xs.iter().zip(ys.iter()).try_for_each(|(x, y)| self.unify(x, y))
            }
            _ => Err(format!("cannot match types {} and {}", show_type(&a), show_type(&b))),
        }
    }

    fn name(&mut self, n: &str, bound: &[(String, Type)]) -> Typed {
        if let Some((_, t)) = bound.iter().rev().find(|(m, _)| m == n) {
            return Typed::Var(n.into(), t.clone());
        }
        if let Some(t) = self.free.get(n) {
            return Typed::Var(n.into(), t.clone());
        }
        if let Some(ty) = binding(self.context, n) {
            return Typed::Var(n.into(), ty.clone());
        }
        if let Some(general) = const_type(n) {
            let mut vars = BTreeSet::new();
            general.vars(&mut vars);
            let map: Vec<_> = vars.into_iter().map(|v| (v, self.fresh())).collect();
            return Typed::Const(n.into(), general.subst(&map));
        }
        let t = self.fresh();
        self.free.insert(n.into(), t.clone());
        Typed::Var(n.into(), t)
    }

    fn infer(&mut self, p: &Pre, bound: &mut Vec<(String, Type)>) -> Res<Typed> {
        Ok(match p {
            Pre::Name(n) => self.name(n, bound),
            Pre::Typed(p, t) => {
                let p = self.infer(p, bound)?;
                self.unify(p.ty(), t)?;
                p
            }
            Pre::App(f, x) => {
                let (f, x) = (self.infer(f, bound)?, self.infer(x, bound)?);
                let r = self.fresh();
                self.unify(f.ty(), &Type::fun(x.ty().clone(), r.clone()))?;
                Typed::App(Box::new(f), Box::new(x), r)
            }
            Pre::Iff(a, b) => {
                let (a, b) = (self.infer(a, bound)?, self.infer(b, bound)?);
                self.unify(a.ty(), &Type::bool())?;
                self.unify(b.ty(), &Type::bool())?;
                let half = Type::fun(Type::bool(), Type::bool());
                let op = Typed::Const("=".into(), Type::fun(Type::bool(), half.clone()));
                let left = Typed::App(Box::new(op), Box::new(a), half);
                Typed::App(Box::new(left), Box::new(b), Type::bool())
            }
            Pre::Abs(n, t, body) => {
                let t = t.clone().unwrap_or_else(|| self.fresh());
                bound.push((n.clone(), t.clone()));
                let body = self.infer(body, bound);
                bound.pop();
                let body = body?;
                let ty = Type::fun(t.clone(), body.ty().clone());
                Typed::Abs(n.clone(), t, Box::new(body), ty)
            }
        })
    }

    fn finish(&mut self, t: &Typed) -> Res<Term> {
        let mut used = BTreeSet::new();
        self.collect(t, &mut used);
        let mut letters = (b'a'..=b'z').map(|c| format!("'{}", c as char));
        for v in used.iter().filter(|v| v.starts_with('?')) {
            let fresh = letters.find(|l| !used.contains(l.as_str())).ok_or("too many type variables")?;
            self.subst.insert(v.to_string(), Type::Var(fresh.as_str().into()));
        }
        self.build(t)
    }

    fn collect(&self, t: &Typed, out: &mut BTreeSet<pel_hol::term::Name>) {
        self.resolve(t.ty()).vars(out);
        match t {
            Typed::Var(..) | Typed::Const(..) => {}
            Typed::App(f, x, _) => {
                self.collect(f, out);
                self.collect(x, out);
            }
            Typed::Abs(_, t, b, _) => {
                self.resolve(t).vars(out);
                self.collect(b, out);
            }
        }
    }

    fn build(&self, t: &Typed) -> Res<Term> {
        match t {
            Typed::Var(n, t) => Term::var(n, self.resolve(t)),
            Typed::Const(n, t) => Term::constant(n, self.resolve(t)),
            Typed::App(f, x, _) => Term::app(&self.build(f)?, &self.build(x)?),
            Typed::Abs(n, t, b, _) => {
                Term::abs(&Term::var(n, self.resolve(t))?, &self.build(b)?)
            }
        }
    }
}

pub fn term(text: &str) -> Res<Term> {
    term_in(text, &[], None)
}

pub fn term_in(text: &str, context: &[Term], want: Option<&Type>) -> Res<Term> {
    read_term(text, context, want, None)
}

fn binding<'a>(context: &'a [Term], n: &str) -> Option<&'a Type> {
    context.iter().rev().find(|v| matches!(v.kind(), Kind::Var(m) if &**m == n)).map(Term::ty)
}

#[derive(Default)]
pub(crate) struct Bindings(Vec<(String, Option<Type>)>);

impl Bindings {
    fn collect(&mut self, p: &Pre, context: &[Term]) {
        match p {
            Pre::Name(n) => {
                if !self.0.iter().any(|(m, _)| m == n) {
                    self.0.push((n.clone(), binding(context, n).cloned()));
                }
            }
            Pre::App(f, x) | Pre::Iff(f, x) => {
                self.collect(f, context);
                self.collect(x, context);
            }
            Pre::Abs(_, _, body) | Pre::Typed(body, _) => self.collect(body, context),
        }
    }
}

#[derive(Default)]
pub(crate) struct ProofTerms(pel_hol::term::FxMap<String, (Option<Type>, Bindings, Term)>);

impl ProofTerms {
    pub(crate) fn parse(&mut self, text: &str, context: &[Term], want: Option<&Type>) -> Res<Term> {
        if text.len() > 512 {
            return term_in(&format!("({text})"), context, want);
        }
        if let Some((ty, names, t)) = self.0.get(text) {
            if ty.as_ref() == want && names.0.iter().all(|(n, v)| binding(context, n) == v.as_ref()) {
                return Ok(t.clone());
            }
        }
        let mut names = Bindings::default();
        let t = read_term(&format!("({text})"), context, want, Some(&mut names))?;
        if self.0.len() < 1024 {
            self.0.insert(text.to_owned(), (want.cloned(), names, t.clone()));
        }
        Ok(t)
    }
}

fn read_term(text: &str, context: &[Term], want: Option<&Type>, bindings: Option<&mut Bindings>) -> Res<Term> {
    pel_hol::thm::logic("T")?;
    let mut names = bindings.is_some().then(Vec::new);
    if let Some(t) = crate::swift::read(text, context, want, names.as_mut()) {
        if let Some(out) = bindings {
            out.0.extend(names.unwrap_or_default().into_iter().map(|n| {
                let ty = binding(context, &n).cloned();
                (n, ty)
            }));
        }
        return Ok(t);
    }
    slow_term(text, context, want, bindings)
}

pub(crate) fn slow_term(text: &str, context: &[Term], want: Option<&Type>, bindings: Option<&mut Bindings>) -> Res<Term> {
    let toks = lex(text)?;
    let mut p = Parser { toks: &toks, pos: 0 };
    let t = p.with_bindings(context, want, bindings).map_err(|e| format!("{e} in \"{text}\""))?;
    match p.peek() {
        None => Ok(t),
        Some(t) => Err(format!("unexpected {t:?} in \"{text}\"")),
    }
}

pub fn show_type(t: &Type) -> String {
    match t {
        Type::Var(n) => n.to_string(),
        Type::App(n, args) => match (&**n, &args[..]) {
            ("fun", [a, b]) => format!("({} -> {})", show_type(a), show_type(b)),
            ("prod", [a, b]) => format!("({} # {})", show_type(a), show_type(b)),
            (n, []) => n.to_string(),
            (n, args) => {
                let list: Vec<String> = args.iter().map(show_type).collect();
                match list.len() {
                    1 => format!("{} {n}", list[0]),
                    _ => format!("({}) {n}", list.join(", ")),
                }
            }
        },
    }
}

pub fn strip_app(t: &Term) -> (Term, Vec<Term>) {
    let mut args = vec![];
    let mut head = t.clone();
    while let Kind::App(f, x) = head.kind() {
        args.push(x.clone());
        let f = f.clone();
        head = f;
    }
    args.reverse();
    (head, args)
}

pub fn is_const(t: &Term, name: &str) -> bool {
    matches!(t.kind(), Kind::Const(n) if &**n == name)
}

pub fn show(t: &Term) -> String {
    show_short(t, usize::MAX)
}

pub fn show_short(t: &Term, nodes: usize) -> String {
    let mut p = Printer { left: nodes, names: vec![], out: String::new() };
    p.term(t, 0);
    p.out
}

struct Printer {
    left: usize,
    names: Vec<String>,
    out: String,
}

impl Printer {
    fn wrap(&mut self, need: bool, write: impl FnOnce(&mut Self)) {
        if need {
            self.out.push('(');
        }
        write(self);
        if need {
            self.out.push(')');
        }
    }

    fn binder(&mut self, op: &str, hint: &str, t: &Term, body: &Term, min: u32) {
        let x = pick(hint, t, &self.names);
        self.wrap(min > 0, |p| {
            p.out.push_str(op);
            p.out.push_str(&x);
            p.out.push_str(". ");
            p.names.push(x);
            p.term(body, 0);
            p.names.pop();
        });
    }

    fn term(&mut self, t: &Term, min: u32) {
        use std::fmt::Write;
        if self.left == 0 {
            self.out.push_str("..");
            return;
        }
        self.left -= 1;
        match t.kind() {
            Kind::Var(n) => self.out.push_str(n),
            Kind::Const(n) => self.wrap(infix(n).is_some(), |p| p.out.push_str(n)),
            Kind::Bound(i) => match self.names.len().checked_sub(*i as usize + 1) {
                Some(k) => self.out.push_str(&self.names[k]),
                None => write!(self.out, "#{i}").unwrap(),
            },
            Kind::Abs(hint, body) => self.binder("\\", hint, t, body, min),
            Kind::App(..) => match crate::arith::dest_numeral(t) {
                Some(n) => write!(self.out, "{n}").unwrap(),
                None => self.app(t, min),
            },
        }
    }

    fn app(&mut self, t: &Term, min: u32) {
        let mut args = [t; 4];
        let mut i = args.len();
        let mut head = t;
        while let Kind::App(f, x) = head.kind() {
            if i == 0 {
                let (f, xs) = strip_app(t);
                return self.wrap(min >= 100, |p| p.application(&f, xs.iter()));
            }
            i -= 1;
            args[i] = x;
            head = f;
        }
        let args = &args[i..];
        if let Kind::Const(n) = head.kind() {
            if let [a, b] = args {
                if let Some((prec, right, _)) = infix(n) {
                    let (prec, op) = match &**n {
                        "=" if *a.ty() == Type::bool() => (2, "<=>"),
                        _ => (prec, &**n),
                    };
                    return self.wrap(prec < min, |p| {
                        p.term(a, if right { prec + 1 } else { prec });
                        p.out.push(' ');
                        p.out.push_str(op);
                        p.out.push(' ');
                        p.term(b, if right { prec } else { prec + 1 });
                    });
                }
            }
            match (&**n, args) {
                ("~", [a]) => return self.wrap(min > 10, |p| {
                    p.out.push('~');
                    p.term(a, 11);
                }),
                ("COND", [c, a, b]) => return self.wrap(min > 0, |p| {
                    p.out.push_str("if ");
                    p.term(c, 0);
                    p.out.push_str(" then ");
                    p.term(a, 0);
                    p.out.push_str(" else ");
                    p.term(b, 0);
                }),
                ("!" | "?" | "@", [f]) => {
                    if let Kind::Abs(hint, body) = f.kind() {
                        return self.binder(n, hint, t, body, min);
                    }
                }
                _ => {}
            }
        }
        self.wrap(min >= 100, |p| p.application(head, args.iter().copied()));
    }

    fn application<'a>(&mut self, head: &Term, args: impl Iterator<Item = &'a Term>) {
        self.term(head, 100);
        for x in args {
            self.out.push(' ');
            self.term(x, 100);
        }
    }
}

fn pick(hint: &str, t: &Term, names: &[String]) -> String {
    let mut free = vec![];
    t.free_vars(&mut free);
    let taken = |x: &str| {
        names.iter().any(|n| n == x)
            || const_type(x).is_some()
            || free.iter().any(|v| matches!(v.kind(), Kind::Var(n) if &**n == x))
    };
    let mut x = hint.split('%').next().unwrap_or("x").to_string();
    while taken(&x) {
        x.push('\'');
    }
    x
}

#[cfg(test)]
mod display_tests {
    use super::*;

    #[test]
    fn precedences_binders_and_truncation_share_one_traversal() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        script.load("define COND c (a:'a) b = @x. ((c <=> T) ==> x = a) /\\ ((c <=> F) ==> x = b);")?;
        for (s, expected) in [
            ("!x. !y. x /\\ y ==> x \\/ y", "!x. !y. x /\\ y ==> x \\/ y"),
            ("(p /\\ q) /\\ r", "(p /\\ q) /\\ r"),
            ("p /\\ (q /\\ r)", "p /\\ q /\\ r"),
            ("~(p \\/ q)", "~(p \\/ q)"),
            ("(p <=> q) ==> r", "(p <=> q) ==> r"),
            ("(\\p. p) (x /\\ y)", "(\\p. p) (x /\\ y)"),
            ("f a b c d e (g x y)", "f a b c d e (g x y)"),
            ("f (if p then a else b)", "f (if p then a else b)"),
            ("?p. !p. p", "?p. !p'. p'"),
        ] {
            let t = term(s)?;
            assert_eq!(show(&t), expected);
            assert_eq!(show_short(&t, 100), expected);
            assert_eq!(show_short(&t, 0), "..");
            assert_eq!(show(&t), expected);
        }
        let t = term("!p. p /\\ ~p")?;
        for (n, expected) in ["..", "!p. ..", "!p. .. /\\ ..", "!p. p /\\ ..", "!p. p /\\ ~..", "!p. p /\\ ~p"].into_iter().enumerate() {
            assert_eq!(show_short(&t, n), expected);
        }
        Ok(())
    }

    #[test]
    fn local_term_reads_use_the_current_context() -> Res<()> {
        let _script = crate::script::Script::new()?;
        let b = Type::bool();
        let f = Type::fun(b.clone(), b.clone());
        let var = Term::var("T", b.clone())?;
        let op = Term::var("T", f.clone())?;
        let mut cache = ProofTerms::default();
        let constant = cache.parse("T", &[], None)?;
        assert!(is_const(&constant, "T"));
        for _ in 0..3 {
            assert_eq!(cache.parse("T", &[op.clone(), var.clone()], None)?, var);
            assert_eq!(cache.parse("T", &[var.clone(), op.clone()], None)?, op);
            assert!(cache.parse("T", std::slice::from_ref(&op), Some(&b)).is_err());
            assert_eq!(cache.parse("T", &[], None)?, constant);
            assert_eq!(cache.parse("x", &[], Some(&b))?.ty(), &b);
            assert_eq!(cache.parse("x", &[], Some(&f))?.ty(), &f);
            assert_eq!(cache.parse("T x", std::slice::from_ref(&op), None)?.ty(), &b);
            assert!(cache.parse("T x", &[], None).is_err());
        }
        Ok(())
    }

    #[test]
    fn numeric_literals_take_one_node_each() -> Res<()> {
        let mut script = crate::script::Script::new()?;
        for text in [include_str!("../theories/bool.thy"), include_str!("../theories/num.thy")] {
            script.load(text)?;
        }
        script.load("define BIT0 n = n + n;\ndefine BIT1 n = SUC (n + n);")?;
        let big = crate::arith::mk_numeral(u128::MAX)?;
        let zero = crate::arith::mk_numeral(0)?;
        let eq = Term::eq(&zero, &big)?;
        assert_eq!(show_short(&eq, 2), "0 = ..");
        assert_eq!(show_short(&eq, 3), format!("0 = {}", u128::MAX));
        Ok(())
    }
}
