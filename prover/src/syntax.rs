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

pub fn lex(text: &str) -> Res<Vec<(Tok, usize)>> {
    let mut out = vec![];
    for (n, line) in text.lines().enumerate() {
        let mut rest = line;
        loop {
            rest = rest.trim_start();
            if rest.is_empty() || rest.starts_with("--") {
                break;
            }
            let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
            let end = rest.find(|c| !word(c)).unwrap_or(rest.len());
            if end > 0 {
                out.push((Tok::Id(rest[..end].into()), n + 1));
                rest = &rest[end..];
            } else if let Some(tail) = rest.strip_prefix('"') {
                let end = tail.find('"').ok_or_else(|| format!("line {}: open string", n + 1))?;
                out.push((Tok::Str(tail[..end].into()), n + 1));
                rest = &tail[end + 1..];
            } else if let Some(s) = SYMBOLS.iter().find(|s| rest.starts_with(**s)) {
                out.push((Tok::Sym(s.to_string()), n + 1));
                rest = &rest[s.len()..];
            } else {
                return Err(format!("line {}: unexpected input: {rest}", n + 1));
            }
        }
    }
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

impl Parser<'_> {
    pub fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|t| &t.0)
    }

    pub fn line(&self) -> usize {
        self.toks.get(self.pos).or(self.toks.last()).map_or(0, |t| t.1)
    }

    pub fn at(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Id(t) | Tok::Sym(t)) if t == s)
    }

    pub fn eat(&mut self, s: &str) -> bool {
        let hit = self.at(s);
        self.pos += hit as usize;
        hit
    }

    pub fn need(&mut self, s: &str) -> Res<()> {
        match self.eat(s) {
            true => Ok(()),
            false => Err(format!("line {}: expected {s}, found {:?}", self.line(), self.peek())),
        }
    }

    pub fn id(&mut self) -> Res<String> {
        match self.peek() {
            Some(Tok::Id(s)) => {
                let s = s.clone();
                self.pos += 1;
                Ok(s)
            }
            other => Err(format!("line {}: expected a name, found {other:?}", self.line())),
        }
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
        pel_hol::thm::logic("T")?;
        let line = self.line();
        let pre = self.term(0)?;
        let mut inf = Infer::default();
        for v in context {
            if let Kind::Var(n) = v.kind() {
                inf.free.insert(n.to_string(), v.ty().clone());
            }
        }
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
struct Infer {
    free: HashMap<String, Type>,
    subst: HashMap<String, Type>,
    count: usize,
}

impl Infer {
    fn fresh(&mut self) -> Type {
        self.count += 1;
        Type::Var(format!("?{}", self.count).as_str().into())
    }

    fn resolve(&self, t: &Type) -> Type {
        match t {
            Type::Var(n) => match self.subst.get(&**n) {
                Some(t) => self.resolve(t),
                None => t.clone(),
            },
            Type::App(n, args) => {
                Type::App(n.clone(), args.iter().map(|a| self.resolve(a)).collect())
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
    let toks = lex(text)?;
    let mut p = Parser { toks: &toks, pos: 0 };
    let t = p.parse_term(context, want).map_err(|e| format!("{e} in \"{text}\""))?;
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
    go(t, 0, &mut vec![])
}

thread_local! {
    static LEFT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

pub fn show_short(t: &Term, nodes: usize) -> String {
    let before = LEFT.with(|l| l.replace(Some(nodes)));
    let out = go(t, 0, &mut vec![]);
    LEFT.with(|l| l.set(before));
    out
}

fn go(t: &Term, min: u32, names: &mut Vec<String>) -> String {
    let spent = LEFT.with(|l| match l.get() {
        Some(0) => true,
        Some(n) => {
            l.set(Some(n - 1));
            false
        }
        None => false,
    });
    if spent {
        return "..".into();
    }
    let wrap = |need: bool, s: String| if need { format!("({s})") } else { s };
    if let Some(n) = crate::arith::dest_numeral(t) {
        return n.to_string();
    }
    let (head, args) = strip_app(t);
    if let Kind::Const(n) = head.kind() {
        if let (Some((prec, right, _)), [a, b]) = (infix(n), &args[..]) {
            let (prec, op) = match &**n {
                "=" if *a.ty() == Type::bool() => (2, "<=>"),
                _ => (prec, &**n),
            };
            let left = go(a, if right { prec + 1 } else { prec }, names);
            let rhs = go(b, if right { prec } else { prec + 1 }, names);
            return wrap(prec < min, format!("{left} {op} {rhs}"));
        }
        match (&**n, &args[..]) {
            ("~", [a]) => return wrap(min > 10, format!("~{}", go(a, 11, names))),
            ("COND", [c, a, b]) => {
                let parts = [go(c, 0, names), go(a, 0, names), go(b, 0, names)];
                return wrap(min > 0, format!("if {} then {} else {}", parts[0], parts[1], parts[2]));
            }
            ("!" | "?" | "@", [f]) => {
                if let Kind::Abs(hint, body) = f.kind() {
                    let x = pick(hint, t, names);
                    names.push(x.clone());
                    let text = format!("{n}{x}. {}", go(body, 0, names));
                    names.pop();
                    return wrap(min > 0, text);
                }
            }
            _ => {}
        }
    }
    match t.kind() {
        Kind::Var(n) => n.to_string(),
        Kind::Const(n) => wrap(infix(n).is_some(), n.to_string()),
        Kind::Bound(i) => {
            let at = names.len().checked_sub(*i as usize + 1);
            at.map_or(format!("#{i}"), |k| names[k].clone())
        }
        Kind::Abs(hint, body) => {
            let x = pick(hint, t, names);
            names.push(x.clone());
            let text = format!("\\{x}. {}", go(body, 0, names));
            names.pop();
            wrap(min > 0, text)
        }
        Kind::App(..) => {
            let mut text = go(&head, 100, names);
            for a in &args {
                text.push(' ');
                text.push_str(&go(a, 100, names));
            }
            wrap(min >= 100, text)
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
