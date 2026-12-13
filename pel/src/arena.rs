use super::{Expr, ExprKind, Parser, Res, Stmt, StmtKind, Tok, Type};
use std::collections::{BTreeMap, BTreeSet};

#[path = "placement.rs"]
mod placement;

pub(super) enum Source {
    Code(u32, StmtKind<Self>),
    Reserve(Box<Allocation>),
    Move(u32, String, String),
    Free(u32, String, String),
    Reader(u32, String),
    Close(u32, String),
}

pub(super) struct Allocation {
    line: u32,
    pool: String,
    name: String,
    request: Expr,
    count: String,
    end: String,
    scratch: String,
    success: Vec<Source>,
    failure: Vec<Source>,
}

impl Parser {
    pub(super) fn allocation_local(&self, prefix: &str, family: bool) -> String {
        let mut name = format!("pel__{prefix}{}", self.pos);
        while self.toks.iter().any(
            |(t, _)| matches!(t, Tok::Id(id) if id == &name || (family && id.starts_with(&name))),
        ) {
            name.push('_');
        }
        name
    }

    pub(super) fn resource(&mut self) -> Res<Option<Source>> {
        let line = self.line();
        match &self.toks[self.pos..] {
            [(Tok::Id(l), _), (Tok::Id(_), _), (Tok::Sym("="), _), (Tok::Id(s), _), (Tok::Sym("("), _), (Tok::Sym(")"), _), (Tok::Sym(";"), _), ..]
                if l == "let" && s == "stdin" =>
            {
                self.need("let")?;
                let name = self.fresh()?;
                self.need("=")?;
                self.need("stdin")?;
                self.need("(")?;
                self.need(")")?;
                self.need(";")?;
                Ok(Some(Source::Reader(line, name)))
            }
            [(Tok::Id(_), _), (Tok::Sym("."), _), (Tok::Id(f), _), (Tok::Sym("("), _), ..]
                if f == "close" =>
            {
                let name = self.name()?;
                self.need(".")?;
                self.need("close")?;
                self.need("(")?;
                self.need(")")?;
                self.need(";")?;
                Ok(Some(Source::Close(line, name)))
            }
            [(Tok::Id(w), _), (Tok::Id(_), _), ..] if w == "with" => {
                self.need("with")?;
                let name = self.fresh()?;
                self.need("=")?;
                let pool = self.name()?;
                self.need(".")?;
                self.need("alloc")?;
                self.need("(")?;
                let request = self.expr()?;
                self.need(")")?;
                let count = self.allocation_local("size", false);
                let end = self.allocation_local("end", false);
                let scratch = self.allocation_local("place", true);
                let success = self.block()?;
                if !self.eat("else") {
                    return self.fail("else with the allocation failure block");
                }
                let failure = self.block()?;
                Ok(Some(Source::Reserve(Box::new(Allocation {
                    line,
                    pool,
                    name,
                    request,
                    count,
                    end,
                    scratch,
                    success,
                    failure,
                }))))
            }
            [(Tok::Id(l), _), (Tok::Id(_), _), (Tok::Sym("="), _), (Tok::Id(m), _), (Tok::Id(_), _), ..]
                if l == "let" && m == "move" =>
            {
                self.need("let")?;
                let binding = self.fresh()?;
                self.need("=")?;
                self.need("move")?;
                let owner = self.name()?;
                self.need(";")?;
                Ok(Some(Source::Move(line, binding, owner)))
            }
            [(Tok::Id(_), _), (Tok::Sym("."), _), (Tok::Id(f), _), (Tok::Sym("("), _), ..]
                if f == "free" =>
            {
                let pool = self.name()?;
                self.need(".")?;
                self.need("free")?;
                self.need("(")?;
                let owner = self.name()?;
                self.need(")")?;
                self.need(";")?;
                Ok(Some(Source::Free(line, pool, owner)))
            }
            _ => Ok(None),
        }
    }
}

fn var(line: u32, name: &str) -> Expr {
    Expr {
        line,
        kind: ExprKind::Var(name.to_owned()),
    }
}

fn bin(line: u32, op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr {
        line,
        kind: ExprKind::Bin(op, Box::new(a), Box::new(b)),
    }
}

fn scalar(line: u32, name: String, value: Expr) -> Stmt {
    Stmt {
        line,
        kind: StmtKind::Let(false, name, Some("usize".into()), value),
    }
}

#[derive(Clone)]
struct Owner {
    pool: String,
    name: String,
    start: Expr,
    end: String,
}

impl Owner {
    fn binding(&self, line: u32) -> Stmt {
        let part = Expr {
            line,
            kind: ExprKind::Part(
                self.pool.clone(),
                Box::new(self.start.clone()),
                Box::new(var(line, &self.end)),
                true,
            ),
        };
        Stmt {
            line,
            kind: StmtKind::Let(false, self.name.clone(), None, part),
        }
    }
}

#[derive(Default, Clone)]
struct State {
    bound: BTreeSet<String>,
    parents: BTreeMap<String, Vec<String>>,
    owners: Vec<Owner>,
    readers: BTreeSet<String>,
    spent: BTreeMap<String, &'static str>,
    loop_entry: Vec<String>,
}

impl State {
    fn path(&self, x: &str) -> Vec<String> {
        let mut names = self.parents.get(x).cloned().unwrap_or_default();
        names.push(x.to_owned());
        names
    }

    fn access(&self, line: u32, x: &str) -> Res<()> {
        if self.readers.contains(x) {
            return Err(format!("line {line}: reader {x} can only be read, moved or closed"));
        }
        if !self.spent.is_empty() {
            for n in self.path(x) {
                if let Some(why) = self.spent.get(&n) {
                    return Err(format!(
                        "line {line}: cannot use {x} after owner {n} was {why}"
                    ));
                }
            }
        }
        Ok(())
    }

    fn check(&self, e: &Expr) -> Res<()> {
        if !self.spent.is_empty() || !self.readers.is_empty() {
            let mut names = vec![];
            crate::alias::names(e, &mut names);
            for x in names {
                self.access(e.line, &x)?;
            }
        }
        Ok(())
    }

    fn scalar_value(&self, line: u32, e: &Expr) -> Res<()> {
        self.check(e)?;
        if let ExprKind::Var(name) = &e.kind {
            if self.owners.iter().any(|o| &o.name == name) {
                return Err(format!(
                    "line {line}: cannot copy owner {name}, use move or borrow a part"
                ));
            }
        }
        Ok(())
    }

    fn bind(&mut self, line: u32, x: &str, from: Option<&str>) -> Res<()> {
        if self.readers.contains(x) {
            return Err(format!("line {line}: cannot rebind open reader {x}"));
        }
        if self.spent.contains_key(x)
            || self
                .owners
                .iter()
                .any(|o| self.path(&o.name).iter().any(|n| n == x))
        {
            return Err(format!(
                "line {line}: cannot rebind {x} in the scope of an allocation"
            ));
        }
        self.bound.insert(x.into());
        if let Some(parent) = from {
            self.parents.insert(x.into(), self.path(parent));
        } else {
            self.parents.remove(x);
        }
        Ok(())
    }

    fn open_reader(&mut self, line: u32, name: String) -> Res<()> {
        if self.bound.contains(&name) {
            return Err(format!("line {line}: reader {name} needs a new name"));
        }
        if !self.readers.is_empty() {
            return Err(format!("line {line}: a stdin reader is already open"));
        }
        self.bind(line, &name, None)?;
        self.readers.insert(name);
        Ok(())
    }

    fn require_reader(&self, line: u32, x: &str) -> Res<()> {
        if !self.readers.contains(x) {
            self.access(line, x)?;
            return Err(format!("line {line}: {x} is not an open reader"));
        }
        Ok(())
    }

    fn input(&self, e: &mut Expr) -> Res<()> {
        if let ExprKind::Call(f, args) = &mut e.kind {
            if f == "#read" {
                let [Expr { kind: ExprKind::Var(x), .. }, _] = args.as_slice() else {
                    return Err(format!("line {}: expected reader.read(buffer)", e.line));
                };
                self.require_reader(e.line, x)?;
                args.remove(0);
                *f = "stdin_read".into();
            }
        }
        Ok(())
    }

    fn acquire(&mut self, line: u32, owner: Owner) -> Res<()> {
        let x = &owner.name;
        if x == &owner.pool || self.bound.contains(x) {
            return Err(format!(
                "line {line}: allocation owner {x} needs a new name"
            ));
        }
        self.bind(line, x, Some(&owner.pool))?;
        self.owners.push(owner);
        Ok(())
    }

    fn consume(
        &mut self,
        line: u32,
        x: &str,
        pool: Option<&str>,
        out: &mut Vec<Stmt>,
    ) -> Res<(usize, Owner)> {
        self.access(line, x)?;
        let Some(index) = self.owners.iter().position(|o| o.name == x) else {
            return Err(format!("line {line}: {x} is not an allocation owner"));
        };
        if let Some(pool) = pool {
            let actual = &self.owners[index].pool;
            if pool != actual {
                return Err(format!(
                    "line {line}: owner {x} belongs to {actual} and cannot be freed by {pool}"
                ));
            }
        }
        for o in &self.owners {
            if self.path(&o.pool).iter().any(|n| n == x) {
                return Err(format!(
                    "line {line}: cannot consume {x} while it holds allocation {}",
                    o.name
                ));
            }
        }
        self.spent
            .insert(x.into(), if pool.is_some() { "freed" } else { "moved" });
        out.push(Stmt {
            line,
            kind: StmtKind::Call("#retire".into(), vec![var(line, x)]),
        });
        Ok((index, self.owners.remove(index)))
    }

    fn join(&mut self, line: u32, paths: Vec<(Self, bool)>) -> Res<bool> {
        let mut falls = paths.iter().filter(|(_, live)| *live).map(|(s, _)| s);
        let Some(first) = falls.next() else {
            return Ok(false);
        };
        for x in self.owners.iter().map(|o| &o.name).chain(&self.readers) {
            let mut cause = first.spent.get(x).copied();
            for other in falls.clone() {
                let why = other.spent.get(x).copied();
                if cause.is_some() != why.is_some() {
                    return Err(format!(
                        "line {line}: inconsistent ownership of {x} across branches"
                    ));
                }
                if cause != why {
                    cause = Some("consumed");
                }
            }
            if let Some(why) = cause {
                self.spent.insert(x.clone(), why);
            }
        }
        self.owners.retain(|o| !self.spent.contains_key(&o.name));
        self.readers.retain(|x| !self.spent.contains_key(x));
        Ok(true)
    }

    fn backedge(&self, line: u32) -> Res<()> {
        for x in &self.loop_entry {
            if self.spent.contains_key(x) {
                return Err(format!("line {line}: loop must preserve ownership of {x}"));
            }
        }
        Ok(())
    }

    fn block(&mut self, body: Vec<Source>, out: &mut Vec<Stmt>) -> Res<bool> {
        let mut falls = true;
        for source in body {
            falls &= match source {
                Source::Reserve(a) => {
                    let line = a.line;
                    self.check(&a.request)?;
                    self.access(line, &a.pool)?;
                    let (owner, cond, mut yes) = placement::plan(&a, &self.owners, out);
                    let (mut success, mut failure) = (self.clone(), self.clone());
                    success.acquire(line, owner)?;
                    let mut no = vec![];
                    let left = success.block(a.success, &mut yes)?;
                    let right = failure.block(a.failure, &mut no)?;
                    out.push(Stmt {
                        line,
                        kind: StmtKind::If(cond, yes, no),
                    });
                    self.join(line, vec![(success, left), (failure, right)])?
                }
                Source::Reader(line, name) => {
                    self.open_reader(line, name)?;
                    true
                }
                Source::Close(line, name) => {
                    self.require_reader(line, &name)?;
                    self.readers.remove(&name);
                    self.spent.insert(name, "closed");
                    true
                }
                Source::Move(line, name, from) if self.readers.contains(&from) => {
                    self.readers.remove(&from);
                    self.spent.insert(from, "moved");
                    self.open_reader(line, name)?;
                    true
                }
                Source::Move(line, name, from) => {
                    let (index, mut owner) = self.consume(line, &from, None, out)?;
                    owner.name = name;
                    out.push(owner.binding(line));
                    self.acquire(line, owner)?;
                    self.owners[index..].rotate_right(1);
                    true
                }
                Source::Free(line, pool, name) => {
                    self.access(line, &pool)?;
                    self.consume(line, &name, Some(&pool), out)?;
                    true
                }
                Source::Code(line, kind) => {
                    let (kind, live) = self.code(line, kind)?;
                    out.push(Stmt { line, kind });
                    live
                }
            };
        }
        Ok(falls)
    }

    fn code(&mut self, line: u32, kind: StmtKind<Source>) -> Res<(StmtKind, bool)> {
        use StmtKind::*;
        let mut falls = true;
        let kind = match kind {
            Let(m, x, ty, mut e) => {
                self.input(&mut e)?;
                self.scalar_value(line, &e)?;
                let parent = match &e.kind {
                    ExprKind::Part(name, ..) => Some(name.as_str()),
                    _ => None,
                };
                self.bind(line, &x, parent)?;
                Let(m, x, ty, e)
            }
            Assign(x, mut e) => {
                self.input(&mut e)?;
                self.access(line, &x)?;
                self.scalar_value(line, &e)?;
                Assign(x, e)
            }
            Store(x, i, e) => {
                self.access(line, &x)?;
                self.check(&i)?;
                self.scalar_value(line, &e)?;
                Store(x, i, e)
            }
            If(e, a, b) => {
                self.check(&e)?;
                let (mut left, mut right) = (self.clone(), self.clone());
                if let ExprKind::Call(f, args) = &e.kind {
                    if f == "#for" {
                        if let ExprKind::Var(i) = &args[0].kind {
                            left.bind(line, i, None)?;
                        }
                    }
                }
                let (mut yes, mut no) = (vec![], vec![]);
                let l = left.block(a, &mut yes)?;
                let r = right.block(b, &mut no)?;
                falls = self.join(line, vec![(left, l), (right, r)])?;
                If(e, yes, no)
            }
            While(c, invs, m, b) => {
                self.check(&c)?;
                self.check(&m)?;
                for e in &invs {
                    self.check(e)?;
                }
                let mut inner = self.clone();
                inner.loop_entry = self.owners.iter().map(|o| &o.name).chain(&self.readers).cloned().collect();
                let mut body = vec![];
                if inner.block(b, &mut body)? {
                    inner.backedge(line)?;
                }
                While(c, invs, m, body)
            }
            Match(e, arms) => {
                self.check(&e)?;
                let (mut paths, mut branches) = (vec![], vec![]);
                for (p, b) in arms {
                    let mut inner = self.clone();
                    for x in &p.binds {
                        inner.bind(line, x, None)?;
                    }
                    let mut body = vec![];
                    let live = inner.block(b, &mut body)?;
                    paths.push((inner, live));
                    branches.push((p, body));
                }
                falls = self.join(line, paths)?;
                Match(e, branches)
            }
            Return(mut e) => {
                self.input(&mut e)?;
                self.scalar_value(line, &e)?;
                falls = false;
                Return(e)
            }
            ReturnUnit => {
                falls = false;
                ReturnUnit
            }
            Assert(e) => {
                self.check(&e)?;
                Assert(e)
            }
            Call(f, args) => {
                if f == "#continue" {
                    self.backedge(line)?;
                    falls = false;
                }
                for e in &args {
                    self.check(e)?;
                }
                Call(f, args)
            }
            Break => {
                self.backedge(line)?;
                falls = false;
                Break
            }
            Array(x, size, wide) => {
                self.bind(line, &x, None)?;
                Array(x, size, wide)
            }
        };
        Ok((kind, falls))
    }
}

pub(super) fn lower(body: Vec<Source>, params: &[(String, Type)]) -> Res<Vec<Stmt>> {
    let mut state = State::default();
    state
        .bound
        .extend(params.iter().map(|(name, _)| name.clone()));
    let mut out = Vec::with_capacity(body.len());
    state.block(body, &mut out)?;
    Ok(out)
}

#[cfg(test)]
#[path = "arena_tests.rs"]
mod tests;
