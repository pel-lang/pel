use crate::syntax::{Expr, ExprKind, FnDef, SpecDef, Stmt, StmtKind, Type, TypeDef};
use crate::Res;
use std::collections::HashMap;

pub const METHODS: [&str; 11] = ["contains", "insert", "remove", "union", "inter", "diff", "subset", "get", "set", "dom", "to_seq"];

const LIBRARY: [&str; 4] = ["Set", "Map", "Seq", "Option"];

#[derive(Clone, Debug, PartialEq)]
pub enum Sty {
    Nat,
    Bool,
    Slice,
    Param(String),
    Meta(usize),
    App(String, Vec<Sty>),
    Fun(Box<Sty>, Box<Sty>),
    Any,
}

pub(crate) type Signatures = HashMap<String, (Vec<Sty>, Sty)>;

pub(crate) fn signatures() -> Signatures {
    SPECS.with_borrow(Clone::clone)
}

pub(crate) fn restore(signatures: &Signatures) {
    SPECS.with_borrow_mut(|s| s.clone_from(signatures));
}

thread_local! {
    static LENIENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SPECS: std::cell::RefCell<Signatures> = Default::default();
}

fn split(s: &str) -> Vec<&str> {
    let (mut out, mut depth, mut start) = (vec![], 0i32, 0);
    for (i, c) in s.char_indices() {
        match c {
            '<' | '(' => depth += 1,
            '>' | ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if !s.is_empty() {
        out.push(&s[start..]);
    }
    out
}

pub fn parse(text: &str) -> Sty {
    match text {
        "int" | "nat" | "u8" | "u16" | "u32" | "u64" | "usize" => return Sty::Nat,
        "bool" => return Sty::Bool,
        "[u8]" | "[u64]" => return Sty::Slice,
        _ => {}
    }
    if let Some(p) = text.strip_prefix('\'') {
        return Sty::Param(p.into());
    }
    if let Some(rest) = text.strip_prefix("fn(") {
        let mut depth = 1;
        let Some(end) = rest.char_indices().find_map(|(i, c)| {
            match c {
                '(' | '<' => depth += 1,
                ')' | '>' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(i)
        }) else {
            return Sty::Any;
        };
        let Some(result) = rest[end + 1..].strip_prefix("->") else { return Sty::Any };
        return split(&rest[..end]).iter().rev().fold(parse(result), |r, a| Sty::Fun(Box::new(parse(a)), Box::new(r)));
    }
    if let (Some(i), true) = (text.find('<'), text.ends_with('>')) {
        return Sty::App(text[..i].into(), split(&text[i + 1..text.len() - 1]).into_iter().map(parse).collect());
    }
    match crate::spectype::find(text) {
        Some(d) if d.params.is_empty() => Sty::App(text.into(), vec![]),
        _ => Sty::Any,
    }
}

pub fn of_type(t: &Type) -> Sty {
    match t {
        Type::Slice(_, e, _) if e == "u8" || e == "u64" => Sty::Slice,
        Type::Slice(..) => Sty::Any,
        Type::Name(n, _) => parse(n),
    }
}

pub fn say(t: &Sty) -> String {
    match t {
        Sty::Nat => "nat".into(),
        Sty::Bool => "bool".into(),
        Sty::Slice => "[u8]".into(),
        Sty::Param(n) => n.clone(),
        Sty::Meta(_) => "_".into(),
        Sty::App(n, args) if args.is_empty() => n.clone(),
        Sty::App(n, args) => format!("{n}<{}>", args.iter().map(say).collect::<Vec<_>>().join(", ")),
        Sty::Fun(a, b) => format!("fn({}) -> {}", say(a), say(b)),
        Sty::Any => "a value of code".into(),
    }
}

pub fn hol_with(t: &Sty, rename: &dyn Fn(&str) -> String) -> String {
    let go = |t: &Sty| hol_with(t, rename);
    match t {
        Sty::Nat | Sty::Any | Sty::Meta(_) => "num".into(),
        Sty::Bool => "bool".into(),
        Sty::Slice => "seq".into(),
        Sty::Param(n) => rename(n),
        Sty::Fun(a, b) => format!("({} -> {})", go(a), go(b)),
        Sty::App(n, args) => match (n.as_str(), args.as_slice()) {
            ("Set", [a]) => format!("({} -> bool)", go(a)),
            ("Map", [k, v]) => format!("({} -> {} spec_Option)", go(k), go(v)),
            ("Seq", [a]) => format!("({} gseq)", go(a)),
            (_, []) => format!("spec_{n}"),
            (_, [a]) => format!("({} spec_{n})", go(a)),
            _ => format!("(({}) spec_{n})", args.iter().map(go).collect::<Vec<_>>().join(", ")),
        },
    }
}

pub fn hol(text: &str) -> String {
    hol_with(&parse(text), &|n| format!("'{n}"))
}

pub fn generic(text: &str) -> bool {
    fresh(&parse(text))
}

fn fresh(t: &Sty) -> bool {
    match t {
        Sty::Param(_) | Sty::Fun(..) => true,
        Sty::App(n, args) => !args.is_empty() || LIBRARY.contains(&n.as_str()),
        _ => false,
    }
}

fn mentions(t: &Sty, name: &str) -> bool {
    match t {
        Sty::App(n, args) => n == name || args.iter().any(|a| mentions(a, name)),
        Sty::Fun(a, b) => mentions(a, name) || mentions(b, name),
        _ => false,
    }
}

fn params(t: &Sty, out: &mut Vec<String>) {
    match t {
        Sty::Param(n) if !out.contains(n) => out.push(n.clone()),
        Sty::App(_, args) => args.iter().for_each(|a| params(a, out)),
        Sty::Fun(a, b) => {
            params(a, out);
            params(b, out);
        }
        _ => {}
    }
}

pub fn library_terms(text: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for w in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        let known = ["set_", "map_", "gs_"].iter().any(|p| w.starts_with(p)) || w.starts_with("spec_Option") || w == "sq_gseq" || w == "GNil";
        if known && !out.iter().any(|o| o == w) {
            out.push(w.to_string());
        }
    }
    out
}

pub fn lenient<T>(f: impl FnOnce() -> T) -> T {
    LENIENT.with(|l| l.set(true));
    let out = f();
    LENIENT.with(|l| l.set(false));
    out
}

fn unknown(t: &Sty) -> bool {
    if LENIENT.with(|l| l.get()) {
        return false;
    }
    match t {
        Sty::Any => true,
        Sty::App(n, args) => (!LIBRARY.contains(&n.as_str()) && crate::spectype::find(n).is_none_or(|d| d.params.len() != args.len())) || args.iter().any(unknown),
        Sty::Fun(a, b) => unknown(a) || unknown(b),
        _ => false,
    }
}

fn arity(n: &str) -> Option<usize> {
    match n {
        "Set" | "Seq" | "Option" => Some(1),
        "Map" => Some(2),
        _ => crate::spectype::find(n).map(|d| d.params.len()),
    }
}

fn wrong(t: &Sty) -> bool {
    if LENIENT.with(|l| l.get()) {
        return false;
    }
    match t {
        Sty::App(n, args) => arity(n) != Some(args.len()) || args.iter().any(wrong),
        Sty::Fun(a, b) => wrong(a) || wrong(b),
        _ => false,
    }
}

fn shown(text: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars().chain([' ']) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        out += if word == "int" { "nat" } else { &word };
        word.clear();
        match c {
            '\'' | ' ' => {}
            ',' => out += ", ",
            '-' => out += " -",
            '>' if out.ends_with(" -") => out += "> ",
            c => out.push(c),
        }
    }
    out
}

pub fn type_item(d: &TypeDef) -> Res<()> {
    let line = d.line;
    if ["Set", "Map", "Seq"].contains(&d.name.as_str()) {
        return Err(format!("line {line}: {} is a type of the library; choose another name", d.name));
    }
    if d.name == "Option" && Some(d) != crate::spectype::prelude().iter().find(|t| t.name == "Option") {
        let same = crate::spectype::prelude().iter().any(|t| t.name == "Option" && t.params.len() == d.params.len() && t.variants == d.variants);
        if !same {
            return Err(format!("line {line}: Option is a type of the library, `spec type Option<A> {{ None, Some(A) }}`; choose another name"));
        }
    }
    let mut used = vec![];
    for (v, fields) in &d.variants {
        for f in fields {
            if *f == d.name {
                continue;
            }
            let t = parse(f);
            let inside = f.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).any(|w| w == d.name);
            if inside || mentions(&t, &d.name) {
                return Err(format!(
                    "line {line}: {}::{v} holds {}, which has {} inside; a spec type may hold itself only directly, as {}{}, so this is refused (a type that holds functions of itself has no values in the logic)",
                    d.name,
                    shown(f),
                    d.name,
                    d.name,
                    if d.params.is_empty() { String::new() } else { format!("<{}>", d.params.iter().map(|p| p.trim_start_matches('\'')).collect::<Vec<_>>().join(", ")) }
                ));
            }
            if f.contains('<') || f.starts_with("fn(") || f.starts_with('\'') {
                if unknown(&t) || wrong(&t) {
                    return Err(format!("line {line}: the type {} in {}::{v} is not known here, or has the wrong number of type arguments", say(&t), d.name));
                }
            }
            params(&t, &mut used);
        }
    }
    for p in &d.params {
        let p = p.trim_start_matches('\'');
        if !used.iter().any(|u| u == p) {
            return Err(format!("line {line}: the type parameter {p} of {} is used by no variant; every type parameter must appear in a value", d.name));
        }
    }
    Ok(())
}

pub fn spec_item(d: SpecDef) -> Res<SpecDef> {
    match (spec_checked(d.clone()), LENIENT.with(|l| l.get())) {
        (Err(_), true) => Ok(d),
        (out, _) => out,
    }
}

pub fn fn_item(f: FnDef) -> Res<FnDef> {
    match (fn_checked(f.clone()), LENIENT.with(|l| l.get())) {
        (Err(_), true) => Ok(f),
        (out, _) => out,
    }
}

fn spec_checked(d: SpecDef) -> Res<SpecDef> {
    let line = d.line;
    let sig: Vec<Sty> = d.params.iter().map(|p| of_type(&p.1)).collect();
    let result = parse(&d.result);
    for t in sig.iter().chain([&result]) {
        if fresh(t) && (unknown(t) || wrong(t)) {
            return Err(format!("line {line}: the type {} in the spec fn {} is not known here, or has the wrong number of type arguments", say(t), d.name));
        }
        let mut list = vec![];
        params(t, &mut list);
        if let Some(p) = list.iter().find(|p| !d.tparams.contains(p)) {
            return Err(format!("line {line}: the type parameter {p} is not declared by {}", d.name));
        }
    }
    let new = sig.iter().chain([&result]).any(fresh) || !d.tparams.is_empty();
    SPECS.with(|s| s.borrow_mut().insert(d.name.clone(), (sig.clone(), result.clone())));
    let mut inf = Inf { new, ..Inf::default() };
    for ((x, _), t) in d.params.iter().zip(&sig) {
        inf.vars.push((x.clone(), t.clone()));
    }
    let (got, body) = inf.expr(&d.body)?;
    inf.need(&got, &result, d.body.line, &format!("the body of {}", d.name))?;
    let measure = d.measure.as_ref().map(|m| inf.expr(m).map(|x| x.1)).transpose()?;
    Ok(SpecDef { body, measure, ..d })
}

fn fn_checked(f: FnDef) -> Res<FnDef> {
    let mut inf = Inf::default();
    for (x, t) in &f.params {
        let t = of_type(t);
        inf.new |= fresh(&t);
        inf.vars.push((x.clone(), t));
    }
    let requires = inf.clauses(&f.requires)?;
    let body = f.body.as_ref().map(|b| inf.block(b)).transpose()?;
    if let Some((x, t)) = &f.result {
        inf.vars.push((x.clone(), of_type(t)));
    }
    let ensures = inf.clauses(&f.ensures)?;
    Ok(FnDef { requires, ensures, body, ..f })
}

#[derive(Default)]
struct Inf {
    metas: Vec<Option<Sty>>,
    vars: Vec<(String, Sty)>,
    new: bool,
}

fn call(line: u32, f: &str, args: Vec<Expr>) -> Expr {
    Expr { line, kind: ExprKind::Call(f.into(), args) }
}

impl Inf {
    fn meta(&mut self) -> Sty {
        self.metas.push(None);
        Sty::Meta(self.metas.len() - 1)
    }

    fn resolve(&self, t: &Sty) -> Sty {
        match t {
            Sty::Meta(i) => match &self.metas[*i] {
                Some(t) => self.resolve(t),
                None => t.clone(),
            },
            Sty::App(n, args) => Sty::App(n.clone(), args.iter().map(|a| self.resolve(a)).collect()),
            Sty::Fun(a, b) => Sty::Fun(Box::new(self.resolve(a)), Box::new(self.resolve(b))),
            other => other.clone(),
        }
    }

    fn occurs(&self, i: usize, t: &Sty) -> bool {
        match self.resolve(t) {
            Sty::Meta(j) => i == j,
            Sty::App(_, args) => args.iter().any(|a| self.occurs(i, a)),
            Sty::Fun(a, b) => self.occurs(i, &a) || self.occurs(i, &b),
            _ => false,
        }
    }

    fn unify(&mut self, a: &Sty, b: &Sty) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        match (&a, &b) {
            (Sty::Any, _) | (_, Sty::Any) => true,
            _ if a == b => true,
            (Sty::Meta(i), t) | (t, Sty::Meta(i)) => {
                if self.occurs(*i, t) {
                    return false;
                }
                self.metas[*i] = Some(t.clone());
                true
            }
            (Sty::App(n, xs), Sty::App(m, ys)) => n == m && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y)),
            (Sty::Fun(a1, b1), Sty::Fun(a2, b2)) => self.unify(a1, a2) && self.unify(b1, b2),
            _ => false,
        }
    }

    fn need(&mut self, got: &Sty, want: &Sty, line: u32, what: &str) -> Res<()> {
        if self.unify(got, want) {
            return Ok(());
        }
        let (g, w) = (self.resolve(got), self.resolve(want));
        match self.new || fresh(&g) || fresh(&w) {
            true => Err(format!("line {line}: {what} is a {}, where a {} is wanted", say(&g), say(&w))),
            false => Ok(()),
        }
    }

    fn inst(&mut self, t: &Sty, map: &mut HashMap<String, Sty>) -> Sty {
        match t {
            Sty::Param(n) => match map.get(n) {
                Some(m) => m.clone(),
                None => {
                    let m = self.meta();
                    map.insert(n.clone(), m.clone());
                    m
                }
            },
            Sty::App(n, args) => Sty::App(n.clone(), args.iter().map(|a| self.inst(a, map)).collect()),
            Sty::Fun(a, b) => Sty::Fun(Box::new(self.inst(a, map)), Box::new(self.inst(b, map))),
            other => other.clone(),
        }
    }

    fn lookup(&self, x: &str) -> Option<Sty> {
        self.vars.iter().rev().find(|v| v.0 == x).map(|v| v.1.clone())
    }

    fn want(&mut self, e: &Expr, t: &Sty, what: &str) -> Res<Expr> {
        let (got, x) = self.expr(e)?;
        self.need(&got, t, e.line, what)?;
        Ok(x)
    }

    fn clauses(&mut self, list: &[Expr]) -> Res<Vec<Expr>> {
        list.iter().map(|e| self.want(e, &Sty::Bool, "a condition")).collect()
    }

    fn field(&mut self, d: &TypeDef, f: &str, metas: &[Sty]) -> Sty {
        let whole = Sty::App(d.name.clone(), metas.to_vec());
        if f == d.name {
            return whole;
        }
        let mut map: HashMap<String, Sty> = d.params.iter().zip(metas).map(|(p, m)| (p.trim_start_matches('\'').to_string(), m.clone())).collect();
        self.inst(&parse(f), &mut map)
    }

    fn data(&mut self, d: &TypeDef) -> (Vec<Sty>, Sty) {
        let metas: Vec<Sty> = d.params.iter().map(|_| self.meta()).collect();
        let whole = Sty::App(d.name.clone(), metas.clone());
        (metas, whole)
    }

    fn block(&mut self, body: &[Stmt]) -> Res<Vec<Stmt>> {
        let mark = self.vars.len();
        let mut out = vec![];
        for s in body {
            let kind = match &s.kind {
                StmtKind::Let(m, x, ty, e) => {
                    let (_, e) = self.expr(e)?;
                    self.vars.push((x.clone(), ty.as_deref().map_or(Sty::Any, parse)));
                    StmtKind::Let(*m, x.clone(), ty.clone(), e)
                }
                StmtKind::Assign(x, e) => StmtKind::Assign(x.clone(), self.expr(e)?.1),
                StmtKind::Store(x, i, e) => StmtKind::Store(x.clone(), self.expr(i)?.1, self.expr(e)?.1),
                StmtKind::Return(e) => StmtKind::Return(self.expr(e)?.1),
                StmtKind::Assert(e) => StmtKind::Assert(self.want(e, &Sty::Bool, "an assertion")?),
                StmtKind::If(c, a, b) => StmtKind::If(self.expr(c)?.1, self.block(a)?, self.block(b)?),
                StmtKind::While(c, invs, m, b) => {
                    let c = self.expr(c)?.1;
                    let invs = self.clauses(invs)?;
                    let m = self.expr(m)?.1;
                    StmtKind::While(c, invs, m, self.block(b)?)
                }
                StmtKind::Call(g, args) => StmtKind::Call(g.clone(), args.iter().map(|a| self.expr(a).map(|x| x.1)).collect::<Res<_>>()?),
                StmtKind::Match(e, arms) => {
                    let (t, e) = self.expr(e)?;
                    let d = arms.iter().find_map(|a| crate::spectype::find(&a.0.of));
                    let mut list = vec![];
                    for (p, b) in arms {
                        let at = self.vars.len();
                        match &d {
                            Some(d) => {
                                let (metas, whole) = self.data(d);
                                self.unify(&t, &whole);
                                let fields = d.variants.iter().find(|v| v.0 == p.variant).map(|v| v.1.clone()).unwrap_or_default();
                                for (x, f) in p.binds.iter().zip(&fields) {
                                    let ft = self.field(d, f, &metas);
                                    self.vars.push((x.clone(), ft));
                                }
                            }
                            None => p.binds.iter().for_each(|x| self.vars.push((x.clone(), Sty::Any))),
                        }
                        let b = self.block(b)?;
                        self.vars.truncate(at);
                        list.push((p.clone(), b));
                    }
                    StmtKind::Match(e, list)
                }
                other => other.clone(),
            };
            out.push(Stmt { line: s.line, kind });
        }
        self.vars.truncate(mark);
        Ok(out)
    }

    fn expr(&mut self, e: &Expr) -> Res<(Sty, Expr)> {
        let line = e.line;
        let mk = |kind| Expr { line, kind };
        Ok(match &e.kind {
            ExprKind::Num(_) => (Sty::Nat, e.clone()),
            ExprKind::Bool(_) => (Sty::Bool, e.clone()),
            ExprKind::Var(x) | ExprKind::Old(x) => (self.lookup(x).unwrap_or(Sty::Any), e.clone()),
            ExprKind::Len(a) => {
                let (t, a) = self.expr(a)?;
                match self.resolve(&t) {
                    Sty::App(n, _) if n == "Seq" => (Sty::Nat, call(line, "#gs_len", vec![a])),
                    t if fresh(&t) => return Err(format!("line {line}: .len() is taken of a {}, where a slice or a Seq is wanted", say(&t))),
                    _ => (Sty::Nat, mk(ExprKind::Len(Box::new(a)))),
                }
            }
            ExprKind::Index(a, i) => {
                let (t, a) = self.expr(a)?;
                let i = self.want(i, &Sty::Nat, "an index")?;
                match self.resolve(&t) {
                    Sty::App(n, args) if n == "Seq" => (args[0].clone(), call(line, "#gs_at", vec![a, i])),
                    t if fresh(&t) => return Err(format!("line {line}: what is indexed is a {}, where a slice or a Seq is wanted", say(&t))),
                    t => (if t == Sty::Slice { Sty::Nat } else { Sty::Any }, mk(ExprKind::Index(Box::new(a), Box::new(i)))),
                }
            }
            ExprKind::Not(a) => (Sty::Bool, mk(ExprKind::Not(Box::new(self.want(a, &Sty::Bool, "what ! is applied to")?)))),
            ExprKind::Neg(a) => (Sty::Nat, mk(ExprKind::Neg(Box::new(self.want(a, &Sty::Nat, "what - is applied to")?)))),
            ExprKind::Cast(a, t) => (Sty::Nat, mk(ExprKind::Cast(Box::new(self.want(a, &Sty::Nat, "what is cast")?), t.clone()))),
            ExprKind::Part(x, a, b, write) => {
                let a = self.want(a, &Sty::Nat, "a bound")?;
                let b = self.want(b, &Sty::Nat, "a bound")?;
                (Sty::Slice, mk(ExprKind::Part(x.clone(), Box::new(a), Box::new(b), *write)))
            }
            ExprKind::Bin(op, a, b) if *op == "==" || *op == "!=" => {
                let (ta, xa) = self.expr(a)?;
                let (tb, xb) = self.expr(b)?;
                if !self.unify(&ta, &tb) {
                    let (ta, tb) = (self.resolve(&ta), self.resolve(&tb));
                    if self.new || fresh(&ta) || fresh(&tb) {
                        return Err(format!("line {line}: {op} between a {} and a {}", say(&ta), say(&tb)));
                    }
                }
                let eq = match self.resolve(&ta) {
                    Sty::App(n, _) if n == "Set" => Some("#set_eq"),
                    Sty::App(n, _) if n == "Map" => Some("#map_eq"),
                    Sty::App(n, _) if n == "Seq" => Some("#gs_eq"),
                    _ => None,
                };
                match (eq, *op) {
                    (Some(f), "==") => (Sty::Bool, call(line, f, vec![xa, xb])),
                    (Some(f), _) => (Sty::Bool, mk(ExprKind::Not(Box::new(call(line, f, vec![xa, xb]))))),
                    _ => (Sty::Bool, mk(ExprKind::Bin(op, Box::new(xa), Box::new(xb)))),
                }
            }
            ExprKind::Bin(op, a, b) => {
                let (side, out) = match *op {
                    "&&" | "||" | "==>" | "<==>" => (Sty::Bool, Sty::Bool),
                    "<" | "<=" | ">" | ">=" => (Sty::Nat, Sty::Bool),
                    _ => (Sty::Nat, Sty::Nat),
                };
                let what = format!("a side of {op}");
                let a = self.want(a, &side, &what)?;
                let b = self.want(b, &side, &what)?;
                (out, mk(ExprKind::Bin(op, Box::new(a), Box::new(b))))
            }
            ExprKind::If(c, a, b) => {
                let c = self.want(c, &Sty::Bool, "the condition of if")?;
                let (ta, xa) = self.expr(a)?;
                let (tb, xb) = self.expr(b)?;
                if !self.unify(&ta, &tb) {
                    let (ta, tb) = (self.resolve(&ta), self.resolve(&tb));
                    if self.new || fresh(&ta) || fresh(&tb) {
                        return Err(format!("line {line}: one case gives a {} and another gives a {}", say(&ta), say(&tb)));
                    }
                }
                (ta, mk(ExprKind::If(Box::new(c), Box::new(xa), Box::new(xb))))
            }
            ExprKind::Quant(all, x, lo, hi, body) => {
                let typed = match &lo.kind {
                    ExprKind::Call(f, _) => f.strip_prefix("#ty:").map(String::from),
                    _ => None,
                };
                let typed_one = typed.is_some();
                let (lo, hi, t) = match typed {
                    Some(ty) => {
                        let t = parse(&ty);
                        if unknown(&t) || wrong(&t) {
                            return Err(format!("line {line}: the type of {x} is not a type of the spec language known here"));
                        }
                        self.new = true;
                        ((**lo).clone(), (**hi).clone(), t)
                    }
                    None => (self.want(lo, &Sty::Nat, "a bound")?, self.want(hi, &Sty::Nat, "a bound")?, Sty::Nat),
                };
                let picked = matches!((&hi.kind, typed_one), (ExprKind::Num(1), true));
                let out = if picked { t.clone() } else { Sty::Bool };
                self.vars.push((x.clone(), t));
                let body = self.want(body, &Sty::Bool, "the body of a quantifier");
                self.vars.pop();
                (out, mk(ExprKind::Quant(*all, x.clone(), Box::new(lo), Box::new(hi), Box::new(body?))))
            }
            ExprKind::Call(f, args) if f == "#lam" => {
                let Some((body, names)) = args.split_last() else { return Err(format!("line {line}: a lambda without a body")) };
                let mark = self.vars.len();
                let mut types = vec![];
                for n in names {
                    let ExprKind::Var(n) = &n.kind else { return Err(format!("line {line}: a lambda takes names")) };
                    if self.lookup(n).is_some() {
                        return Err(format!("line {line}: the name {n} of the lambda is already in use here"));
                    }
                    let m = self.meta();
                    types.push(m.clone());
                    self.vars.push((n.clone(), m));
                }
                let got = self.expr(body);
                self.vars.truncate(mark);
                let (tb, body) = got?;
                let t = types.into_iter().rev().fold(tb, |r, a| Sty::Fun(Box::new(a), Box::new(r)));
                let mut list: Vec<Expr> = names.to_vec();
                list.push(body);
                self.new = true;
                (t, call(line, "#lam", list))
            }
            ExprKind::Call(f, args) if f == "#push" || f == "#cat" || f == "#sub" || f == "#put" => {
                let (ts, s) = self.expr(&args[0])?;
                match self.resolve(&ts) {
                    Sty::App(n, el) if n == "Seq" => {
                        let rest: Vec<Sty> = match f.as_str() {
                            "#push" => vec![el[0].clone()],
                            "#cat" => vec![ts.clone()],
                            _ => vec![Sty::Nat, Sty::Nat],
                        };
                        let mut list = vec![s];
                        for (a, t) in args[1..].iter().zip(&rest) {
                            list.push(self.want(a, t, &format!("an argument of {}", &f[1..]))?);
                        }
                        (ts, call(line, &format!("#gs_{}", &f[1..]), list))
                    }
                    t if fresh(&t) => return Err(format!("line {line}: {} is applied to a {}, where a slice or a Seq is wanted", &f[1..], say(&t))),
                    _ => {
                        let mut list = vec![s];
                        for a in &args[1..] {
                            list.push(self.expr(a)?.1);
                        }
                        (Sty::Slice, call(line, f, list))
                    }
                }
            }
            ExprKind::Call(f, args) if f.starts_with("#m.") => self.method(line, &f[3..], args)?,
            ExprKind::Call(f, args) if f.starts_with('#') => {
                let list = args.iter().map(|a| self.expr(a).map(|x| x.1)).collect::<Res<Vec<_>>>()?;
                (if f == "#nil" { Sty::Slice } else { Sty::Any }, call(line, f, list))
            }
            ExprKind::Call(f, args) if self.lookup(f).is_some_and(|t| t != Sty::Any) => {
                let tf = self.lookup(f).unwrap_or(Sty::Any);
                let mut list = vec![Expr { line, kind: ExprKind::Var(f.clone()) }];
                let r = self.meta();
                let mut want = r.clone();
                let mut types = vec![];
                for a in args {
                    let (t, x) = self.expr(a)?;
                    types.push(t);
                    list.push(x);
                }
                for t in types.into_iter().rev() {
                    want = Sty::Fun(Box::new(t), Box::new(want));
                }
                if !self.unify(&tf, &want) {
                    return Err(format!("line {line}: {f} is a {}, and it is given {} argument(s) that do not fit", say(&self.resolve(&tf)), args.len()));
                }
                self.new = true;
                (r, call(line, "#app", list))
            }
            ExprKind::Call(f, args) => {
                let sig = SPECS.with(|s| s.borrow().get(f).cloned());
                let Some((ps, r)) = sig else {
                    let list = args.iter().map(|a| self.expr(a).map(|x| x.1)).collect::<Res<Vec<_>>>()?;
                    return Ok((Sty::Any, call(line, f, list)));
                };
                let generic = ps.iter().chain([&r]).any(fresh);
                if generic && ps.len() != args.len() {
                    return Err(format!("line {line}: {f} takes {} arguments, not {}", ps.len(), args.len()));
                }
                let mut map = HashMap::new();
                let ps: Vec<Sty> = ps.iter().map(|p| self.inst(p, &mut map)).collect();
                let r = self.inst(&r, &mut map);
                let mut list = vec![];
                for (i, a) in args.iter().enumerate() {
                    let x = match ps.get(i) {
                        Some(p) => self.want(a, p, &format!("argument {} of {f}", i + 1))?,
                        None => self.expr(a)?.1,
                    };
                    list.push(x);
                }
                (r, call(line, f, list))
            }
            ExprKind::Make(t, v, args) if ["Set", "Map", "Seq"].contains(&t.as_str()) => {
                self.new = true;
                match (t.as_str(), v.as_str(), args.as_slice()) {
                    ("Set", "empty", []) => (Sty::App("Set".into(), vec![self.meta()]), call(line, "#set_empty", vec![])),
                    ("Set", "of", [p]) => {
                        let m = self.meta();
                        let p = self.want(p, &Sty::Fun(Box::new(m.clone()), Box::new(Sty::Bool)), "what Set::of is given")?;
                        (Sty::App("Set".into(), vec![m]), call(line, "#set_of", vec![p]))
                    }
                    ("Map", "empty", []) => (Sty::App("Map".into(), vec![self.meta(), self.meta()]), call(line, "#map_empty", vec![])),
                    ("Seq", "empty", []) => (Sty::App("Seq".into(), vec![self.meta()]), call(line, "#gs_nil", vec![])),
                    _ => return Err(format!("line {line}: {t}::{v} is not known; there are Set::empty(), Set::of(|x| ...), Map::empty() and Seq::empty()")),
                }
            }
            ExprKind::Make(t, v, args) => {
                let Some(d) = crate::spectype::find(t) else {
                    let list = args.iter().map(|a| self.expr(a).map(|x| x.1)).collect::<Res<Vec<_>>>()?;
                    return Ok((Sty::Any, mk(ExprKind::Make(t.clone(), v.clone(), list))));
                };
                let (metas, whole) = self.data(&d);
                self.new |= !metas.is_empty();
                let fields = d.variants.iter().find(|w| w.0 == *v).map(|w| w.1.clone()).unwrap_or_default();
                let mut list = vec![];
                for (i, a) in args.iter().enumerate() {
                    let x = match fields.get(i) {
                        Some(f) => {
                            let ft = self.field(&d, f, &metas);
                            self.want(a, &ft, &format!("value {} of {t}::{v}", i + 1))?
                        }
                        None => self.expr(a)?.1,
                    };
                    list.push(x);
                }
                (whole, mk(ExprKind::Make(t.clone(), v.clone(), list)))
            }
            ExprKind::Match(s, arms) => {
                let (ts, s) = self.expr(s)?;
                let d = arms.iter().find_map(|a| crate::spectype::find(&a.0.of));
                let r = self.meta();
                let mut list = vec![];
                let parts = d.as_ref().map(|d| self.data(d));
                if let Some((metas, whole)) = &parts {
                    self.new |= !metas.is_empty();
                    self.need(&ts, whole, line, "what is matched")?;
                }
                for (p, body) in arms {
                    let mark = self.vars.len();
                    match (&d, &parts) {
                        (Some(d), Some((metas, _))) => {
                            let fields = d.variants.iter().find(|w| w.0 == p.variant).map(|w| w.1.clone()).unwrap_or_default();
                            for (x, f) in p.binds.iter().zip(&fields) {
                                let ft = self.field(d, f, metas);
                                self.vars.push((x.clone(), ft));
                            }
                        }
                        _ => p.binds.iter().for_each(|x| self.vars.push((x.clone(), Sty::Any))),
                    }
                    let got = self.expr(body);
                    self.vars.truncate(mark);
                    let (tb, body) = got?;
                    if !self.unify(&r, &tb) {
                        let (ra, rb) = (self.resolve(&r), self.resolve(&tb));
                        if self.new || fresh(&ra) || fresh(&rb) {
                            return Err(format!("line {}: one arm gives a {} and another gives a {}", body.line, say(&ra), say(&rb)));
                        }
                    }
                    list.push((p.clone(), body));
                }
                (r, mk(ExprKind::Match(Box::new(s), list)))
            }
        })
    }

    fn method(&mut self, line: u32, m: &str, args: &[Expr]) -> Res<(Sty, Expr)> {
        let (tr, recv) = self.expr(&args[0])?;
        let rest = &args[1..];
        let t = self.resolve(&tr);
        let count = |n: usize| match rest.len() == n {
            true => Ok(()),
            false => Err(format!("line {line}: .{m}() takes {n} argument(s)")),
        };
        self.new = true;
        Ok(match (&t, m) {
            (Sty::App(n, el), _) if n == "Set" => {
                let el = el[0].clone();
                match m {
                    "contains" => {
                        count(1)?;
                        let x = self.want(&rest[0], &el, "what .contains() looks for")?;
                        (Sty::Bool, call(line, "#set_in", vec![x, recv]))
                    }
                    "insert" | "remove" => {
                        count(1)?;
                        let x = self.want(&rest[0], &el, &format!("what .{m}() is given"))?;
                        (t.clone(), call(line, &format!("#set_{m}"), vec![recv, x]))
                    }
                    "union" | "inter" | "diff" | "subset" => {
                        count(1)?;
                        let x = self.want(&rest[0], &t, &format!("what .{m}() is given"))?;
                        (if m == "subset" { Sty::Bool } else { t.clone() }, call(line, &format!("#set_{m}"), vec![recv, x]))
                    }
                    _ => return Err(format!("line {line}: a set has .contains, .insert, .remove, .union, .inter, .diff and .subset, not .{m}")),
                }
            }
            (Sty::App(n, kv), _) if n == "Map" => {
                let (k, v) = (kv[0].clone(), kv[1].clone());
                match m {
                    "get" => {
                        count(1)?;
                        let x = self.want(&rest[0], &k, "the key of .get()")?;
                        (Sty::App("Option".into(), vec![v]), call(line, "#map_get", vec![recv, x]))
                    }
                    "set" => {
                        count(2)?;
                        let x = self.want(&rest[0], &k, "the key of .set()")?;
                        let y = self.want(&rest[1], &v, "the value of .set()")?;
                        (t.clone(), call(line, "#map_set", vec![recv, x, y]))
                    }
                    "remove" => {
                        count(1)?;
                        let x = self.want(&rest[0], &k, "the key of .remove()")?;
                        (t.clone(), call(line, "#map_remove", vec![recv, x]))
                    }
                    "dom" => {
                        count(0)?;
                        (Sty::App("Set".into(), vec![k]), call(line, "#map_dom", vec![recv]))
                    }
                    _ => return Err(format!("line {line}: a map has .get, .set, .remove and .dom, not .{m}")),
                }
            }
            (Sty::Slice, "to_seq") => {
                count(0)?;
                (Sty::App("Seq".into(), vec![Sty::Nat]), call(line, "#sq_gseq", vec![recv]))
            }
            (Sty::Meta(_) | Sty::Any, _) => return Err(format!("line {line}: the type of what .{m}() is applied to is not known here; give it a type (a parameter, or `forall x: T: ...`)")),
            _ => return Err(format!("line {line}: .{m}() is applied to a {}, which has no such method", say(&t))),
        })
    }
}
