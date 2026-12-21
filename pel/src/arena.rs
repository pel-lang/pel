use super::{Expr, ExprKind, Parser, Res, Stmt, StmtKind, Tok, Type};
use super::own::Pass;
use std::collections::{BTreeMap, BTreeSet};

#[path = "cleanup.rs"]
mod cleanup;
#[path = "outcome.rs"]
mod outcome;
#[path = "placement.rs"]
mod placement;
#[path = "descriptor_body.rs"]
mod descriptor_body;
#[path = "bump.rs"]
mod bump;

pub(super) enum Request {
    Allocate,
    Resize(String),
    Buffer(Box<Expr>),
    Arena(Box<Expr>),
    Window(Box<(Expr, Expr)>),
    Receive(usize),
    Local(usize),
    Push,
    Truncate,
}

pub(super) enum Source {
    Code(u32, StmtKind<Self>),
    Reserve(Box<Allocation>, Request, bool),
    Update(Box<Update>),
    Move(u32, String, String, String),
    Propagate(u32, String, Expr),
    Adopt(u32, String, String, Expr, bool, String),
    Free(u32, String, String),
    Defer(u32, String, String),
    Cleanup(Box<cleanup::Pending>),
    Mark(u32, String, String),
    Reset(u32, String, String),
    Reader(u32, String),
    Close(u32, String),
}

enum Change {
    Push,
    Truncate,
    Reserve(Option<String>),
    Extend(Extension),
}

enum Extension {
    Slice(Option<Box<(Expr, Expr)>>),
    Within(Box<Expr>),
}

fn contains(body: &[Source], test: &impl Fn(&Source) -> bool) -> bool {
    body.iter().any(|s| test(s) || match s {
        Source::Update(u) => contains(&u.success, test) || contains(&u.failure, test),
        Source::Reserve(a, ..) => contains(&a.success, test) || contains(&a.failure, test),
        Source::Code(_, StmtKind::If(_, a, b)) => contains(a, test) || contains(b, test),
        Source::Code(_, StmtKind::While(_, _, _, b)) => contains(b, test),
        Source::Code(_, StmtKind::Match(_, arms)) => arms.iter().any(|(_, b)| contains(b, test)),
        _ => false,
    })
}

fn changes_storage(body: &[Source]) -> bool {
    contains(body, &|s| matches!(s, Source::Update(u) if matches!(u.change, Change::Reserve(_))))
}

pub(super) struct Update {
    line: u32,
    name: String,
    change: Change,
    value: Expr,
    scratch: String,
    success: Vec<Source>,
    failure: Vec<Source>,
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
        if self.at("defer") && self.ahead(2, &[".", "free", "("]) {
            self.need("defer")?;
            let pool = self.name()?;
            self.need(".")?;
            self.need("free")?;
            self.need("(")?;
            let owner = self.name()?;
            self.need(")")?;
            self.need(";")?;
            return Ok(Some(Source::Defer(line, pool, owner)));
        }
        if self.at("defer") && (self.ahead(2, &["("]) || self.ahead(2, &["::", "<"])) {
            return self.deferred_call().map(Some);
        }
        if self.at("if") && self.ahead(2, &[".", "try_reserve", "(", "&", "mut", "own"]) {
            self.need("if")?;
            let pool = self.name()?;
            for token in [".", "try_reserve", "(", "&", "mut", "own"] {
                self.need(token)?;
            }
            let name = self.name()?;
            self.need(",")?;
            let value = self.expr()?;
            self.need(")")?;
            let scratch = self.allocation_local("grow", true);
            let (success, failure) = self.branches()?;
            let change = Change::Reserve(Some(pool));
            return Ok(Some(Source::Update(Box::new(Update { line, name, change, value, scratch, success, failure }))));
        }
        if self.at("let") && self.ahead(2, &["="]) && self.ahead(4, &[".", "mark", "(", ")"]) {
            self.need("let")?;
            let name = self.fresh()?;
            self.need("=")?;
            let arena = self.name()?;
            for token in [".", "mark", "(", ")", ";"] {
                self.need(token)?;
            }
            return Ok(Some(Source::Mark(line, arena, name)));
        }
        if matches!(self.peek(), Tok::Id(_)) && self.ahead(1, &[".", "reset", "("]) {
            let arena = self.name()?;
            self.need(".")?;
            self.need("reset")?;
            self.need("(")?;
            let name = self.name()?;
            self.need(")")?;
            self.need(";")?;
            return Ok(Some(Source::Reset(line, arena, name)));
        }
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
            [(Tok::Id(word), _), (Tok::Id(_), _), (Tok::Sym("."), _), (Tok::Id(method), _), (Tok::Sym("("), _), ..]
                if word == "if" && matches!(method.as_str(), "try_push" | "try_truncate" | "try_reserve" | "try_extend" | "try_extend_from" | "try_extend_within") =>
            {
                self.need("if")?;
                let name = self.name()?;
                self.need(".")?;
                let method = self.name()?;
                self.need("(")?;
                let value = self.expr()?;
                let change = match method.as_str() {
                    "try_push" => Change::Push,
                    "try_truncate" => Change::Truncate,
                    "try_reserve" => Change::Reserve(None),
                    "try_extend" => Change::Extend(Extension::Slice(None)),
                    "try_extend_from" => {
                        self.need(",")?;
                        let start = self.expr()?;
                        self.need(",")?;
                        Change::Extend(Extension::Slice(Some(Box::new((start, self.expr()?)))))
                    }
                    "try_extend_within" => {
                        self.need(",")?;
                        Change::Extend(Extension::Within(Box::new(self.expr()?)))
                    }
                    _ => unreachable!(),
                };
                self.need(")")?;
                let scratch = self.allocation_local("update", true);
                let (success, failure) = self.branches()?;
                Ok(Some(Source::Update(Box::new(Update { line, name, change, value, scratch, success, failure }))))
            }
            [(Tok::Id(w), _), (Tok::Id(_), _), ..] if w == "with" => {
                self.need("with")?;
                let mutable = self.eat("mut");
                let name = self.fresh()?;
                self.need("=")?;
                let (pool, from, request) = if self.ahead(1, &["."]) {
                    let pool = self.name()?;
                    self.need(".")?;
                    let from = if self.eat("resize") {
                        self.need("(")?;
                        let owner = self.name()?;
                        self.need(",")?;
                        Request::Resize(owner)
                    } else if self.eat("buffer") {
                        self.need("(")?;
                        let used = self.expr()?;
                        self.need(",")?;
                        Request::Buffer(Box::new(used))
                    } else if self.eat("arena") {
                        self.need("(")?;
                        Request::Local(self.pos)
                    } else if self.eat("push") {
                        self.need("(")?;
                        Request::Push
                    } else if self.eat("truncate") {
                        self.need("(")?;
                        Request::Truncate
                    } else {
                        self.need("alloc")?;
                        self.need("(")?;
                        Request::Allocate
                    };
                    let request = self.expr()?;
                    let (from, request) = match from {
                        Request::Allocate if self.eat(",") => (Request::Arena(Box::new(request)), self.expr()?),
                        Request::Buffer(base) if self.eat(",") => (Request::Window(Box::new((*base, request))), self.expr()?),
                        _ => (from, request),
                    };
                    self.need(")")?;
                    (pool, from, request)
                } else {
                    let call = self.expr()?;
                    if !matches!(call.kind, ExprKind::Call(..)) {
                        return Err(format!("line {line}: expected an allocation call"));
                    }
                    (String::new(), Request::Receive(self.pos), call)
                };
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
                }), from, mutable)))
            }
            [(Tok::Id(l), _), (Tok::Id(_), _), (Tok::Sym("="), _), (Tok::Id(m), _), (Tok::Id(_), _), ..]
                if l == "let" && m == "move" =>
            {
                self.need("let")?;
                let binding = self.fresh()?;
                self.need("=")?;
                self.need("move")?;
                let owner = self.dotted()?;
                self.need(";")?;
                Ok(Some(Source::Move(line, binding, owner, self.allocation_local("move", true))))
            }
            [(Tok::Id(l), _), (Tok::Id(_), _), (Tok::Sym("="), _), (Tok::Id(_), _), (Tok::Sym("."), _), (Tok::Id(a), _), (Tok::Sym("("), _), ..]
            | [(Tok::Id(l), _), (Tok::Id(_), _), (Tok::Id(_), _), (Tok::Sym("="), _), (Tok::Id(_), _), (Tok::Sym("."), _), (Tok::Id(a), _), (Tok::Sym("("), _), ..]
                if l == "let" && a == "adopt" =>
            {
                self.need("let")?;
                let mutable = self.eat("mut");
                let name = self.fresh()?;
                self.need("=")?;
                let pool = self.name()?;
                self.need(".")?;
                self.need("adopt")?;
                self.need("(")?;
                let used = self.expr()?;
                self.need(")")?;
                self.need(";")?;
                Ok(Some(Source::Adopt(line, name, pool, used, mutable, self.allocation_local("adopt", true))))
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
    length: Option<String>,
    mutable: bool,
    relocatable: bool,
    window: bool,
}

impl Owner {
    fn relocate(&mut self, line: u32, scratch: &str, fixed_start: bool, out: &mut Vec<Stmt>) {
        let mut slot = |name: &str, expr| {
            out.push(Stmt { line, kind: StmtKind::Let(true, name.into(), Some("usize".into()), expr) });
        };
        if !fixed_start {
            let begin = format!("{scratch}_start");
            slot(&begin, self.start.clone());
            self.start = var(line, &begin);
        }
        let limit = format!("{scratch}_limit");
        slot(&limit, var(line, &self.end));
        self.end = limit;
        self.relocatable = true;
    }

    fn fixed(&self, line: u32, scratch: &str, out: &mut Vec<Stmt>) -> Self {
        let mut old = self.clone();
        if self.relocatable {
            if !matches!(self.start.kind, ExprKind::Num(0)) {
                let from = format!("{scratch}_from");
                out.push(scalar(line, from.clone(), self.start.clone()));
                old.start = var(line, &from);
            }
            let to = format!("{scratch}_to");
            out.push(scalar(line, to.clone(), var(line, &self.end)));
            old.end = to;
            old.relocatable = false;
        }
        old
    }

    fn prefix(&self, line: u32, out: &mut Vec<Stmt>) {
        if let Some(n) = &self.length {
            let mut args = vec![var(line, &self.name), var(line, n)];
            if self.relocatable {
                args.extend([self.start.clone(), var(line, &self.end)]);
            }
            out.push(Stmt { line, kind: StmtKind::Call("#prefix".into(), args) });
        }
    }

    fn capacity(&self, line: u32) -> Expr {
        if matches!(self.start.kind, ExprKind::Num(0)) {
            var(line, &self.end)
        } else {
            bin(line, "-", var(line, &self.end), self.start.clone())
        }
    }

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
    outcomes: crate::tags::OutcomeNames,
    scalar_outcomes: BTreeMap<String, (u32, String)>,
    origins: super::origins::Parents,
    records: super::descriptor::Records,
    views: descriptor_body::Views,
    marks: BTreeMap<String, bump::Mark>,
    tops: BTreeMap<String, String>,
    bound: BTreeSet<String>,
    parents: BTreeMap<String, Vec<String>>,
    elements: BTreeMap<String, String>,
    owners: Vec<Owner>,
    prefixes: BTreeSet<String>,
    readers: BTreeSet<String>,
    spent: BTreeMap<String, &'static str>,
    loop_entry: Vec<String>,
    deferred: Vec<cleanup::Release>,
    loop_keep: usize,
    result_type: Option<String>,
    param: Option<String>,
    give: Option<(String, String)>,
    whole: BTreeSet<String>,
}

impl State {
    fn at_position(&self, owner: &Owner, line: u32) -> Owner {
        let mut site = owner.clone();
        if site.relocatable && self.prefixes.contains(&site.end) {
            site.start = Expr { line, kind: ExprKind::Num(0) };
        }
        site
    }

    fn alone(&self, owner: &Owner) -> bool {
        self.owners.iter().all(|other| other.pool != owner.pool || other.name == owner.name)
    }

    fn path(&self, x: &str) -> Vec<String> {
        let mut names = self.parents.get(x).cloned().unwrap_or_default();
        names.push(x.to_owned());
        names
    }

    fn access(&self, line: u32, x: &str) -> Res<()> {
        if self.marks.contains_key(x) {
            return Err(format!("line {line}: {x} is an arena mark, use it with reset"));
        }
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

    fn owner_invariant(&self, e: &Expr) -> Res<Expr> {
        super::own::map(e, &mut |part| {
            let ExprKind::Call(op, args) = &part.kind else { return Ok(None) };
            if op != "#keeps_spare" {
                return Ok(None);
            }
            let [Expr { kind: ExprKind::Var(b), .. }] = args.as_slice() else {
                return Err(format!("line {}: keeps_spare() needs a buffer name", part.line));
            };
            let owner = self.owners.iter().find(|o| &o.name == b
                && super::own::param_owner(&o.pool).is_some() && matches!(o.start.kind, ExprKind::Num(0))
                && !o.relocatable && o.length.is_some() && (self.whole.contains(&o.end) || self.param.as_ref() == Some(b)))
                .ok_or_else(|| format!("line {}: {b} must own the entire incoming buffer", part.line))?;
            let length = var(part.line, owner.length.as_deref().unwrap());
            Ok(Some(super::own::keeps_spare(part.line, &owner.pool, length)))
        })
    }

    fn check(&self, e: &Expr) -> Res<()> {
        if let Some((how, x)) = marked(e) {
            return Err(match how {
                Pass::Lend => format!("line {}: &mut own {x} can only be an argument of a call statement", e.line),
                Pass::Move => format!("line {}: move {x} can only be an argument of a call in let c = f(..)", e.line),
                Pass::Receive => format!("line {}: receive an allocation in a with block", e.line),
                Pass::Make => format!("line {}: own {x}[..] can only be an argument of a call in let b = f(..)", e.line),
            });
        }
        if !crate::value::walk(e, &mut |part| match &part.kind {
            ExprKind::Call(f, args) if f == "#capacity" => matches!(args.as_slice(),
                [Expr { kind: ExprKind::Var(x), .. }] if self.owners.iter().any(|o| &o.name == x && o.length.is_some())),
            _ => true,
        }) {
            return Err(format!("line {}: capacity needs a live buffer owner", e.line));
        }
        if !self.owners.is_empty() && !self.records.values.is_empty() {
            self.check_arena_calls(e)?;
        }
        if !self.spent.is_empty() || !self.readers.is_empty() || !self.marks.is_empty() {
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
        self.unreserved(line, x)?;
        if self.marks.contains_key(x) || self.records.record(x).is_some() {
            return Err(format!("line {line}: cannot rebind {x}"));
        }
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
        self.elements.remove(x);
        self.scalar_outcomes.remove(x);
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

    fn no_children(&self, line: u32, x: &str) -> Res<()> {
        for o in &self.owners {
            if self.path(&o.pool).iter().any(|n| n == x) {
                return Err(format!(
                    "line {line}: cannot consume {x} while it holds allocation {}",
                    o.name
                ));
            }
        }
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
        self.transferable(line, x)?;
        if self.param.as_deref() == Some(x) {
            return Err(format!("line {line}: cannot give away the borrowed owner {x}; it goes back to the caller"));
        }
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
        self.no_children(line, x)?;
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
        if falls.clone().any(|s| s.records.empty != first.records.empty) {
            return Err(format!("line {line}: inconsistent owner fields across branches"));
        }
        self.records.empty.clone_from(&first.records.empty);
        self.tops.retain(|storage, name| first.tops.get(storage) == Some(name) &&
            falls.clone().all(|s| s.tops.get(storage) == Some(name)));
        for x in self.marks.keys() {
            let active = first.marks.contains_key(x);
            if falls.clone().any(|s| s.marks.contains_key(x) != active) {
                return Err(format!("line {line}: inconsistent use of arena mark {x} across branches"));
            }
            if !active {
                self.spent.insert(x.clone(), "reset");
            }
        }
        self.marks.retain(|x, _| first.marks.contains_key(x));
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
        self.prefixes.retain(|end| first.prefixes.contains(end) && falls.clone().all(|s| s.prefixes.contains(end)));
        self.owners.retain(|o| !self.spent.contains_key(&o.name));
        self.readers.retain(|x| !self.spent.contains_key(x));
        Ok(true)
    }

    fn backedge(&self, line: u32) -> Res<()> {
        self.check_fields(line)?;
        for x in &self.loop_entry {
            if self.spent.contains_key(x) {
                return Err(format!("line {line}: loop must preserve ownership of {x}"));
            }
        }
        Ok(())
    }

    fn element(&self, pool: &str) -> Option<&str> {
        self.path(pool).into_iter().find_map(|p| self.elements.get(&p).map(String::as_str))
    }

    fn extend(
        &self,
        owner: &Owner,
        value: &Expr,
        extension: &Extension,
        scratch: &str,
        out: &mut Vec<Stmt>,
    ) -> Res<(Expr, Vec<Stmt>)> {
        let line = value.line;
        let elem = self.element(&owner.pool).ok_or_else(|| format!("line {line}: unknown buffer element"))?;
        let used = owner.length.as_ref().ok_or_else(|| format!("line {line}: expected a buffer"))?;
        let zero = || Expr { line, kind: ExprKind::Num(0) };
        let (source, length, range) = match extension {
            Extension::Slice(range) => {
                let ExprKind::Var(src) = &value.kind else {
                    return Err(format!("line {line}: expected a named slice to extend the buffer"));
                };
                self.access(line, src)?;
                if src == &owner.name {
                    return Err(format!("line {line}: cannot extend {src} from itself"));
                }
                let length = Expr { line, kind: ExprKind::Len(Box::new(value.clone())) };
                (Some(value), length, range.as_deref().map(|(start, count)| (start, count)))
            }
            Extension::Within(count) => (None, var(line, used), Some((value, count.as_ref()))),
        };
        let before = format!("{scratch}_before");
        let mut bind = |label: &str, value: Expr| {
            if matches!(value.kind, ExprKind::Var(_) | ExprKind::Num(_)) {
                return value;
            }
            let key = format!("{scratch}_{label}");
            out.push(scalar(line, key.clone(), value));
            var(line, &key)
        };
        let (start, n, valid) = match range {
            Some((lo, n)) => {
                self.scalar_value(line, lo)?;
                self.scalar_value(line, n)?;
                let start = bind("at", lo.clone());
                let count = bind("count", n.clone());
                let allowed = bin(line, "<=", start.clone(), length.clone());
                let room = bin(line, "-", length, start.clone());
                let enough = bin(line, "<=", count.clone(), room);
                (start, count, Some(bin(line, "&&", allowed, enough)))
            }
            None => (zero(), bind("count", length), None),
        };
        let len = var(line, used);
        let cap = owner.capacity(line);
        let room = bin(line, "-", cap.clone(), len.clone());
        let fits = bin(line, "<=", n.clone(), room);
        let condition = match valid {
            Some(bounds) => bin(line, "&&", bounds, fits),
            None => fits,
        };
        let part = |name: &str, lo, hi, write| Expr {
            line,
            kind: ExprKind::Part(name.to_string(), Box::new(lo), Box::new(hi), write),
        };
        let write = part(&owner.name, zero(), len.clone(), true);
        let dst = var(line, &before);
        let (template, args) = match source {
            Some(read) => ("copy_from", vec![read.clone(), start, write, dst, n.clone()]),
            None => ("copy_within", vec![write, start, dst, n.clone()]),
        };
        let copy = Expr { line, kind: ExprKind::Call(super::instance::specialize(template, elem), args) };
        let update = StmtKind::Call("#update".into(), vec![var(line, &owner.name)]);
        let next = bin(line, "+", len.clone(), n);
        Ok((condition, vec![
            Stmt { line, kind: update },
            scalar(line, before, len.clone()),
            Stmt { line, kind: StmtKind::Assign(used.clone(), next) },
            Stmt { line, kind: StmtKind::Assert(bin(line, "<=", len, cap)) },
            scalar(line, format!("{scratch}_copied"), copy),
        ]))
    }

    fn update(&mut self, change: Update, out: &mut Vec<Stmt>) -> Res<bool> {
        let Update { line, name, change, value, scratch, success, failure } = change;
        self.access(line, &name)?;
        if !matches!(change, Change::Extend(_)) {
            self.scalar_value(line, &value)?;
        }
        let owner = self.owners.iter().find(|o| o.name == name && o.mutable)
            .ok_or_else(|| format!("line {line}: {name} needs a mutable buffer owner"))?;
        if matches!(change, Change::Reserve(_)) && self.param.as_deref() == Some(name.as_str()) {
            return Err(format!("line {line}: cannot change the storage of parameter owner {name} (needs an arena, M106)"));
        }
        let used = owner.length.as_ref().ok_or_else(|| format!("line {line}: {name} is not a buffer"))?;
        self.no_children(line, &name)?;
        let current = var(line, used);
        let capacity = owner.capacity(line);
        let moving = matches!(change, Change::Reserve(_)) && !self.alone(owner);
        let (cond, mut yes) = if let Change::Extend(ref extension) = change {
            self.extend(owner, &value, extension, &scratch, out)?
        } else if matches!(change, Change::Reserve(_)) {
            let kind = self.element(&owner.pool).ok_or_else(|| format!("line {line}: unknown buffer element"))?;
            let request = Allocation {
                line,
                pool: owner.pool.clone(),
                name: name.clone(),
                request: value,
                count: format!("{scratch}_count"),
                end: format!("{scratch}_end"),
                scratch,
                success: vec![],
                failure: vec![],
            };
            if let Change::Reserve(Some(arena)) = &change {
                self.grow_arena(arena, &request, owner, kind, out)?
            } else {
                if let Some(f) = self.records.values.iter().flat_map(|r| &r.fields)
                    .find(|f| f.arena() && f.storage.as_ref() == Some(&owner.pool)) {
                    return Err(format!("line {line}: use {}.try_reserve(&mut own {name}, capacity)", f.path));
                }
                let sites: Vec<_> = self.owners.iter().map(|o| self.at_position(o, line)).collect();
                placement::reserve(&request, &sites, owner, kind, out)?
            }
        } else {
            let mut yes = vec![];
            let push = matches!(change, Change::Push);
            let (cond, next) = if push {
                let kind = self.element(&owner.pool).ok_or_else(|| format!("line {line}: unknown buffer element"))?;
                yes.push(Stmt {
                    line,
                    kind: StmtKind::Let(false, scratch.clone(), Some(kind.into()), value),
                });
                let one = Expr { line, kind: ExprKind::Num(1) };
                (bin(line, "<", current.clone(), capacity.clone()), bin(line, "+", current.clone(), one))
            } else {
                out.push(scalar(line, scratch.clone(), value));
                (bin(line, "<=", var(line, &scratch), current.clone()), var(line, &scratch))
            };
            yes.push(Stmt { line, kind: StmtKind::Call("#update".into(), vec![var(line, &name)]) });
            yes.push(Stmt { line, kind: StmtKind::Assign(used.clone(), next) });
            yes.push(Stmt { line, kind: StmtKind::Assert(bin(line, "<=", current.clone(), capacity)) });
            if push {
                let one = Expr { line, kind: ExprKind::Num(1) };
                let index = bin(line, "-", current, one);
                yes.push(Stmt { line, kind: StmtKind::Store(name, index, var(line, &scratch)) });
            }
            (cond, yes)
        };
        let mut no = vec![];
        let (mut left, mut right) = (self.clone(), self.clone());
        if matches!(change, Change::Reserve(Some(_))) && self.tops.get(&owner.pool) != Some(&owner.name) {
            left.tops.remove(&owner.pool);
        }
        if moving {
            left.prefixes.remove(&owner.end);
        }
        let l = left.block(success, &mut yes)?;
        let r = right.block(failure, &mut no)?;
        out.push(Stmt { line, kind: StmtKind::If(cond, yes, no) });
        self.join(line, vec![(left, l), (right, r)])
    }

    fn change_length(
        &mut self,
        a: &Allocation,
        push: bool,
        out: &mut Vec<Stmt>,
        yes: &mut Vec<Stmt>,
    ) -> Res<(Owner, Expr)> {
        let line = a.line;
        let mut retired = vec![];
        let (_, owner) = self.consume(line, &a.pool, None, &mut retired)?;
        let mut owner = owner.fixed(line, &a.scratch, out);
        let used = owner.length.as_ref().ok_or_else(|| format!("line {line}: {} is not a buffer", a.pool))?;
        let current = var(line, used);
        let capacity = owner.capacity(line);
        let cond = if push {
            let at = bin(line, "+", owner.start.clone(), current.clone());
            let kind = self.element(&owner.pool).ok_or_else(|| format!("line {line}: unknown buffer element"))?;
            yes.push(Stmt {
                line,
                kind: StmtKind::Let(false, a.scratch.clone(), Some(kind.into()), a.request.clone()),
            });
            yes.extend(retired);
            yes.push(Stmt {
                line,
                kind: StmtKind::Store(owner.pool.clone(), at, var(line, &a.scratch)),
            });
            let one = Expr { line, kind: ExprKind::Num(1) };
            yes.push(scalar(line, a.count.clone(), bin(line, "+", current.clone(), one)));
            bin(line, "<", current, capacity)
        } else {
            out.push(scalar(line, a.count.clone(), a.request.clone()));
            yes.extend(retired);
            bin(line, "<=", var(line, &a.count), current)
        };
        self.spent.insert(a.pool.clone(), "consumed");
        owner.length = Some(a.count.clone());
        owner.name = a.name.clone();
        yes.push(owner.binding(line));
        Ok((owner, cond))
    }

    fn allocate(
        &mut self,
        a: &Allocation,
        request: Request,
        earlier: &[Owner],
        out: &mut Vec<Stmt>,
        yes: &mut Vec<Stmt>,
    ) -> Res<(Owner, Expr)> {
        let line = a.line;
        let mut length = None;
        let previous = match request {
            Request::Buffer(used) => {
                self.scalar_value(line, &used)?;
                if !matches!(self.element(&a.pool), Some("u8" | "u64")) {
                    return Err(format!("line {line}: buffer needs a u8 or u64 pool"));
                }
                let n = format!("{}_length", a.scratch);
                out.push(scalar(line, n.clone(), *used));
                length = Some(n);
                None
            }
            Request::Resize(x) => {
                let (_, old) = self.consume(line, &x, Some(&a.pool), yes)?;
                self.spent.insert(x, "resized");
                length = old.length.clone();
                match self.element(&a.pool) {
                    Some(t @ ("u8" | "u64")) => Some((old, t)),
                    _ => return Err(format!("line {line}: resize needs a u8 or u64 pool")),
                }
            }
            Request::Arena(used) => return self.bump(a, *used, out, yes),
            Request::Window(args) => return self.window(a, *args, out, yes),
            Request::Receive(at) => return self.receive(a, at, out, yes),
            Request::Local(_) => return Err(format!("line {line}: expected an allocation")),
            Request::Allocate => None,
            Request::Push | Request::Truncate => {
                return self.change_length(a, matches!(request, Request::Push), out, yes);
            }
        };
        let mut sites = vec![];
        for (i, owner) in earlier.iter().enumerate().filter(|(_, o)| o.pool == a.pool) {
            let mut site = self.at_position(owner, line);
            if site.relocatable && matches!(site.start.kind, ExprKind::Num(0)) {
                let end = format!("{}_end{i}_snapshot", a.scratch);
                out.push(scalar(line, end.clone(), var(line, &site.end)));
                site.end = end;
            }
            sites.push(site);
        }
        let resize = previous.as_ref().map(|(o, t)| (o, self.owners.as_slice(), *t));
        let (mut owner, mut cond, setup) = placement::plan(a, &sites, resize, out);
        if let Some(n) = length {
            let fits = bin(line, "<=", var(line, &n), var(line, &a.count));
            cond = bin(line, "&&", fits, cond);
            owner.length = Some(n);
        }
        yes.extend(setup);
        Ok((owner, cond))
    }

    fn block(&mut self, body: Vec<Source>, out: &mut Vec<Stmt>) -> Res<bool> {
        self.sequence(body, out, None)
    }

    fn sequence(&mut self, body: Vec<Source>, out: &mut Vec<Stmt>, end: Option<u32>) -> Res<bool> {
        let mut falls = true;
        let keep = self.deferred.len();
        let mut rest = body.into_iter();
        while let Some(mut source) = rest.next() {
            if self.fields(&mut source, out)? {
                continue;
            }
            let leaving_loop = match &source {
                Source::Code(_, StmtKind::Break) => true,
                Source::Code(_, StmtKind::Call(f, _)) => f == "#continue",
                _ => false,
            };
            if leaving_loop {
                self.cleanup(self.loop_keep, out)?;
            }
            let live = match source {
                Source::Update(change) => self.update(*change, out)?,
                Source::Reserve(a, Request::Local(at), mutable) => self.local_arena(*a, at, mutable, out)?,
                Source::Reserve(a, from, mutable) => {
                    let line = a.line;
                    if !matches!(from, Request::Receive(_)) {
                        self.scalar_value(line, &a.request)?;
                    }
                    self.access(line, &a.pool)?;
                    if self.records.arena(&a.pool).is_some() && !matches!(from, Request::Arena(_) | Request::Window(_) | Request::Receive(_)) {
                        return Err(format!("line {line}: allocate from {} with alloc(length, capacity)", a.pool));
                    }
                    let (mut success, mut failure) = (self.clone(), self.clone());
                    let mut yes = vec![];
                    let keep = match from {
                        Request::Push | Request::Truncate => self.owners.iter().position(|o| o.name == a.pool),
                        _ => None,
                    };
                    let (mut owner, cond) = success.allocate(&a, from, &self.owners, out, &mut yes)?;
                    owner.mutable = mutable;
                    if mutable {
                        let old = owner.length.as_ref().ok_or_else(|| format!("line {line}: with mut requires a buffer"))?;
                        let used = format!("{}_used", a.scratch);
                        yes.push(Stmt {
                            line,
                            kind: StmtKind::Let(true, used.clone(), Some("usize".into()), var(line, old)),
                        });
                        owner.length = Some(used);
                        if changes_storage(&a.success) {
                            let prefix = matches!(owner.start.kind, ExprKind::Num(0));
                            let fixed = prefix && success.alone(&owner)
                                && !contains(&a.success, &|s| matches!(s, Source::Reserve(child, ..) if child.pool == owner.pool));
                            owner.relocate(line, &a.scratch, fixed, &mut yes);
                            if prefix && !fixed {
                                success.prefixes.insert(owner.end.clone());
                            }
                        }
                    }
                    owner.prefix(line, &mut yes);
                    if owner.window {
                        success.tops.remove(&owner.pool);
                    } else if self.records.arena(&a.pool).is_some() {
                        success.tops.insert(owner.pool.clone(), owner.name.clone());
                    }
                    success.acquire(line, owner)?;
                    if let Some(index) = keep {
                        success.owners[index..].rotate_right(1);
                    }
                    let mut no = vec![];
                    let left = success.block(a.success, &mut yes)?;
                    let right = failure.block(a.failure, &mut no)?;
                    out.push(Stmt {
                        line,
                        kind: StmtKind::If(cond, yes, no),
                    });
                    self.join(line, vec![(success, left), (failure, right)])?
                }
                Source::Mark(line, pool, name) => {
                    self.mark_arena(line, pool, name, out)?;
                    true
                }
                Source::Reset(line, pool, name) => {
                    self.reset_arena(line, pool, name, out)?;
                    true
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
                Source::Move(line, name, from, _) if self.readers.contains(&from) => {
                    self.readers.remove(&from);
                    self.spent.insert(from, "moved");
                    self.open_reader(line, name)?;
                    true
                }
                Source::Move(line, name, from, scratch) => {
                    let (index, mut owner) = self.consume(line, &from, None, out)?;
                    if self.tops.get(&owner.pool) == Some(&from) {
                        self.tops.insert(owner.pool.clone(), name.clone());
                    }
                    owner.name = name;
                    let fixed = owner.fixed(line, &scratch, out);
                    out.push(fixed.binding(line));
                    owner.prefix(line, out);
                    self.acquire(line, owner)?;
                    self.owners[index..].rotate_right(1);
                    true
                }
                Source::Free(line, pool, name) => {
                    self.free(line, &pool, &name, out)?;
                    true
                }
                Source::Cleanup(pending) => {
                    self.schedule(*pending, out)?;
                    true
                }
                Source::Defer(line, pool, name) => {
                    self.defer(line, pool, name)?;
                    true
                }
                Source::Code(line, StmtKind::Call(f, args)) if args.iter().any(|a| lent(a).is_some()) => {
                    let tail = match rest.as_slice() {
                        [Source::Code(at, StmtKind::ReturnUnit), ..] => Some(*at),
                        [] => end,
                        _ => None,
                    };
                    let live = self.lend(line, f, args, out, tail)?;
                    if !live {
                        rest.next();
                    }
                    live
                }
                Source::Code(line, StmtKind::Let(_, c, None, Expr { kind: ExprKind::Call(f, args), .. }))
                    if args.iter().any(|a| matches!(&a.kind, ExprKind::Call(g, _) if matches!(Pass::of_marker(g), Some(Pass::Move | Pass::Make)))) =>
                {
                    self.pass(line, c, f, args, out)?;
                    true
                }
                Source::Propagate(line, name, Expr { kind: ExprKind::Call(f, args), .. }) if self.origins.checked(&f) => {
                    self.propagate_view(line, name, &f, args, out)?;
                    true
                }
                Source::Code(line, StmtKind::Match(Expr { kind: ExprKind::Call(f, args), .. }, arms)) if self.origins.checked(&f) => {
                    self.match_view(line, &f, args, arms, out)?
                }
                Source::Propagate(line, name, call) if self.bound.contains(super::own::VALUE_STATUS) => {
                    self.propagate_value(line, name, call, out)?;
                    true
                }
                Source::Propagate(line, name, call) => {
                    self.propagate(line, name, call, out)?;
                    true
                }
                Source::Code(line, StmtKind::Match(Expr { kind: ExprKind::Call(f, args), .. }, arms))
                    if args.iter().any(|a| matches!(marked(a), Some((Pass::Move, _)))) =>
                {
                    self.match_result(line, f, args, arms, out)?
                }
                Source::Code(line, StmtKind::Match(Expr { kind: ExprKind::Call(f, args), .. }, arms))
                    if outcome::value_patterns(&arms, &self.outcomes) =>
                {
                    self.match_value(line, f, args, arms, out)?
                }
                Source::Code(line, StmtKind::Return(e)) if self.bound.contains(super::own::VALUE_STATUS) => {
                    self.return_value(line, &e, out)?;
                    false
                }
                Source::Code(line, StmtKind::ReturnUnit) if self.bound.contains(super::own::VALUE_STATUS) => {
                    return Err(format!("line {line}: return Ok(value) or Err(code)"));
                }
                Source::Code(line, StmtKind::Return(e)) if self.give.is_some() && self.bound.contains(super::own::STATUS) => {
                    self.return_result(line, &e, out)?;
                    false
                }
                Source::Code(line, StmtKind::Return(e)) if self.give.is_some() => {
                    self.give_back(line, &e, out)?;
                    false
                }
                Source::Code(line, StmtKind::ReturnUnit) if self.producer().is_some() => {
                    out.push(Stmt { line, kind: StmtKind::Return(super::descriptor::num(line, 0)) });
                    false
                }
                Source::Code(line, StmtKind::ReturnUnit) if self.give.is_some() => {
                    return Err(self.must_return(line));
                }
                Source::Adopt(line, name, pool, used, mutable, scratch) => {
                    self.adopt(line, name, pool, used, mutable, &scratch, out)?;
                    true
                }
                Source::Code(line, kind) => {
                    let (kind, live) = self.code(line, kind)?;
                    out.push(Stmt { line, kind });
                    live
                }
            };
            if !live {
                self.cleanup_return(out)?;
            }
            falls &= live;
        }
        if falls {
            self.cleanup(keep, out)?;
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
                let (parent, lenders) = match &e.kind {
                    ExprKind::Part(name, ..) => (Some(name.as_str()), Vec::new()),
                    ExprKind::Call(name, args) => self.origins.parents(name, args),
                    _ => (None, Vec::new()),
                };
                self.bind(line, &x, parent)?;
                for lender in lenders {
                    let path = self.path(lender);
                    let parents = self.parents.entry(x.clone()).or_default();
                    for base in path {
                        if !parents.contains(&base) {
                            parents.push(base);
                        }
                    }
                }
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
            While(c, mut invs, m, b) => {
                self.check(&c)?;
                self.check(&m)?;
                for e in &mut invs {
                    self.check(e)?;
                    if self.give.is_some() || self.param.is_some() {
                        *e = self.owner_invariant(e)?;
                    }
                }
                self.records.loop_invariants(line, &mut invs);
                let changed = changes_storage(&b);
                for owner in self.owners.iter().filter(|o| o.relocatable) {
                    if self.prefixes.contains(&owner.end) {
                        if changed && (!self.alone(owner) || contains(&b, &|s| matches!(s, Source::Reserve(a, ..) if a.pool == owner.pool))) {
                            self.prefixes.remove(&owner.end);
                        } else {
                            let zero = Expr { line, kind: ExprKind::Num(0) };
                            invs.push(bin(line, "==", owner.start.clone(), zero));
                        }
                    }
                    let top = Expr { line, kind: ExprKind::Len(Box::new(var(line, &owner.pool))) };
                    if !matches!(owner.start.kind, ExprKind::Num(0)) {
                        invs.push(bin(line, "<=", owner.start.clone(), var(line, &owner.end)));
                    }
                    invs.push(bin(line, "<=", var(line, &owner.end), top));
                    for other in self.owners.iter().filter(|o| o.pool == owner.pool && o.name != owner.name) {
                        if !other.relocatable || owner.name < other.name {
                            let empty = bin(line, "==", owner.start.clone(), var(line, &owner.end));
                            let meets = placement::clear(line, &owner.start, &owner.end, (&other.start, &other.end));
                            invs.push(bin(line, "||", empty, meets));
                        }
                    }
                }
                for owner in self.owners.iter().filter(|o| o.mutable) {
                    if let Some(used) = &owner.length {
                        invs.push(bin(line, "<=", var(line, used), owner.capacity(line)));
                    }
                }
                let mut inner = self.clone();
                inner.enter_fields();
                inner.loop_keep = inner.deferred.len();
                inner.loop_entry = self.owners.iter().map(|o| &o.name).chain(&self.readers).chain(self.marks.keys()).cloned().collect();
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
            Return(_) if self.param.is_some() => {
                return Err(format!("line {line}: a function with an owner returns only its length until M105; write return;"));
            }
            ReturnUnit if self.param.is_some() => {
                falls = false;
                Return(self.returned(line)?)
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
                self.elements.insert(x.clone(), if wide { "u64" } else { "u8" }.into());
                Array(x, size, wide)
            }
        };
        Ok((kind, falls))
    }
}

fn marked(e: &Expr) -> Option<(Pass, String)> {
    let mut found = None;
    crate::value::walk(e, &mut |part| {
        if let ExprKind::Call(f, args) = &part.kind {
            if let (Some(how), Some(Expr { kind: ExprKind::Var(x), .. })) = (Pass::of_marker(f), args.first()) {
                found.get_or_insert((how, x.clone()));
            }
        }
        true
    });
    found
}

fn lent(e: &Expr) -> Option<String> {
    marked(e).map(|(_, x)| x)
}

impl State {
    fn returned(&self, line: u32) -> Res<Expr> {
        let b = self.param.as_deref().unwrap_or_default();
        let owner = self.owners.iter().find(|o| o.name == b)
            .ok_or_else(|| format!("line {line}: the borrowed owner {b} must go back to the caller"))?;
        let used = owner.length.as_ref().ok_or_else(|| format!("line {line}: {b} is not a buffer"))?;
        Ok(var(line, used))
    }

    fn storage_argument(&self, line: u32, owner: &Owner, out: &mut Vec<Stmt>) -> Res<Expr> {
        let mut args = vec![var(line, &owner.name)];
        if !owner.relocatable && matches!(owner.start.kind, ExprKind::Num(0))
            && self.whole.contains(&owner.end) && self.elements.contains_key(&owner.pool)
            && crate::opt::facts::Facts::read()? == crate::opt::facts::Facts::Auto
        {
            let base = var(line, &owner.pool);
            let length = Expr { line, kind: ExprKind::Len(Box::new(base.clone())) };
            let exact = bin(line, "==", length, var(line, &owner.end));
            out.push(Stmt { line, kind: StmtKind::Assert(exact) });
            args.push(base);
        }
        Ok(Expr { line, kind: ExprKind::Call("#store".into(), args) })
    }

    fn lend(&mut self, line: u32, f: String, args: Vec<Expr>, out: &mut Vec<Stmt>, tail: Option<u32>) -> Res<bool> {
        if let Some((how, x)) = args.iter().filter_map(marked).find(|(how, _)| *how != Pass::Lend) {
            let what = if how == Pass::Move { format!("move {x}") } else { format!("own {x}[..]") };
            return Err(format!("line {line}: {what} gives an owner back; bind it with let c = {}(..)", super::instance::template(&f)));
        }
        let marked: Vec<usize> = (0..args.len()).filter(|&i| matches!(&args[i].kind, ExprKind::Call(g, _) if g == "#lend")).collect();
        if marked.len() > 1 {
            return Err(format!("line {line}: one owner per signature until M105"));
        }
        let Some(&k) = marked.first() else {
            return Err(format!("line {line}: &mut own can only be a whole argument of a call"));
        };
        let ExprKind::Call(_, mark) = &args[k].kind else { unreachable!() };
        let [Expr { kind: ExprKind::Var(b), .. }, Expr { kind: ExprKind::Num(at), .. }] = mark.as_slice() else {
            return Err(format!("line {line}: invalid owner loan"));
        };
        let (b, at) = (b.clone(), *at as usize);
        self.access(line, &b)?;
        let owner = self.owners.iter().find(|o| o.name == b).cloned()
            .ok_or_else(|| format!("line {line}: {b} is not an owner, so it cannot be lent with &mut own"))?;
        let used = match (&owner.length, owner.mutable) {
            (Some(n), true) => n.clone(),
            _ => return Err(format!("line {line}: lending {b} needs a mutable buffer owner, declare it with `with mut`")),
        };
        self.no_children(line, &b)?;
        for (i, a) in args.iter().enumerate().filter(|(i, _)| *i != k) {
            self.check(a)?;
            let mut seen = vec![];
            crate::alias::names(a, &mut seen);
            if let Some(x) = seen.iter().find(|x| self.path(x).contains(&b)) {
                return Err(format!("line {line}: argument {} of {} uses {x} while {b} is lent", i + 1, super::instance::template(&f)));
            }
        }
        let local = super::own::pass_local(Pass::Lend, k, &b, at);
        let mut call = args;
        call[k] = self.storage_argument(line, &owner, out)?;
        call.insert(k + 1, var(line, &used));
        out.push(Stmt { line, kind: StmtKind::Call("#update".into(), vec![var(line, &b)]) });
        out.push(scalar(line, local.clone(), Expr { line, kind: ExprKind::Call(f, call) }));
        if let Some(at) = tail.filter(|_| self.param.as_deref() == Some(b.as_str())) {
            out.push(Stmt { line: at, kind: StmtKind::Return(var(at, &local)) });
            return Ok(false);
        }
        out.push(Stmt { line, kind: StmtKind::Assign(used.clone(), var(line, &local)) });
        out.push(Stmt { line, kind: StmtKind::Assert(bin(line, "<=", var(line, &used), owner.capacity(line))) });
        Ok(true)
    }
}

impl State {
    fn must_return(&self, line: u32) -> String {
        let what = self.give.as_ref().map(|g| g.1.as_str()).unwrap_or_default();
        format!("line {line}: the owner of {what} must be returned on every path")
    }

    fn give_back(&mut self, line: u32, e: &Expr, out: &mut Vec<Stmt>) -> Res<()> {
        if let Some(f) = self.producer() {
            return self.send(line, f, e, out);
        }
        let (pool, what) = self.give.clone().unwrap_or_default();
        let ExprKind::Var(x) = &e.kind else {
            return Err(format!("line {line}: return the owner of {what}; write return c; with that owner"));
        };
        self.access(line, x)?;
        let owner = self.owners.iter().find(|o| &o.name == x)
            .ok_or_else(|| format!("line {line}: {x} is not an owner; return the owner of {what}"))?;
        self.transferable(line, x)?;
        let whole = owner.pool == pool && matches!(owner.start.kind, ExprKind::Num(0)) && self.whole.contains(&owner.end) && !owner.relocatable;
        if !whole {
            return Err(format!("line {line}: {x} holds other storage than {what}; return the owner of {what}"));
        }
        let used = owner.length.clone().ok_or_else(|| format!("line {line}: {x} is not a buffer"))?;
        self.no_children(line, x)?;
        out.push(Stmt { line, kind: StmtKind::Return(var(line, &used)) });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn adopt(&mut self, line: u32, name: String, pool: String, used: Expr, mutable: bool, scratch: &str, out: &mut Vec<Stmt>) -> Res<()> {
        self.access(line, &pool)?;
        self.scalar_value(line, &used)?;
        if !matches!(self.element(&pool), Some("u8" | "u64")) {
            return Err(format!("line {line}: adopt needs a u8 or u64 slice"));
        }
        if let Some(o) = self.owners.iter().find(|o| self.path(&o.name).contains(&pool) || self.path(&o.pool).contains(&pool)) {
            return Err(format!("line {line}: cannot adopt {pool} while owner {} lives on it", o.name));
        }
        let cap = format!("{scratch}_cap");
        let length = format!("{scratch}_used");
        out.push(scalar(line, cap.clone(), Expr { line, kind: ExprKind::Len(Box::new(var(line, &pool))) }));
        out.push(Stmt { line, kind: StmtKind::Let(true, length.clone(), Some("usize".into()), used) });
        out.push(Stmt { line, kind: StmtKind::Assert(bin(line, "<=", var(line, &length), var(line, &cap))) });
        let owner = Owner {
            pool,
            name,
            start: Expr { line, kind: ExprKind::Num(0) },
            end: cap.clone(),
            length: Some(length),
            mutable,
            relocatable: false,
            window: false,
        };
        out.push(owner.binding(line));
        owner.prefix(line, out);
        self.whole.insert(cap);
        self.acquire(line, owner)
    }

    fn pass(&mut self, line: u32, c: String, f: String, args: Vec<Expr>, out: &mut Vec<Stmt>) -> Res<()> {
        let name = super::instance::template(&f).to_string();
        let found: Vec<usize> = (0..args.len()).filter(|&i| matches!(&args[i].kind, ExprKind::Call(g, _) if Pass::of_marker(g).is_some())).collect();
        if found.len() > 1 {
            return Err(format!("line {line}: one owner per signature until M105"));
        }
        let Some(&k) = found.first() else {
            return Err(format!("line {line}: an owner can only be a whole argument of a call"));
        };
        let ExprKind::Call(g, mark) = &args[k].kind else { unreachable!() };
        let how = Pass::of_marker(g).unwrap_or(Pass::Lend);
        let (Some(Expr { kind: ExprKind::Var(x), .. }), Some(Expr { kind: ExprKind::Num(at), .. })) = (mark.first(), mark.get(1)) else {
            return Err(format!("line {line}: invalid owner argument"));
        };
        let (x, at) = (x.clone(), *at as usize);
        self.access(line, &x)?;
        let local = super::own::pass_local(how, k, &x, at);
        for (i, a) in args.iter().enumerate().filter(|(i, _)| *i != k) {
            self.check(a)?;
            let mut seen = vec![];
            crate::alias::names(a, &mut seen);
            if let Some(y) = seen.iter().find(|y| self.path(y).contains(&x)) {
                let verb = if how == Pass::Move { "moved" } else { "given" };
                return Err(format!("line {line}: argument {} of {name} uses {y} while {x} is {verb}", i + 1));
            }
        }
        let mut call = args.clone();
        if how == Pass::Move {
            let owner = self.owners.iter().find(|o| o.name == x).cloned()
                .ok_or_else(|| match self.scalar_outcomes.get(&x) {
                    Some((at, producer)) => format!(
                        "line {line}: {x} is not an owner, so it cannot be moved into {name}. The call to {producer} on line {at} transferred no owner. An owning outcome call needs one moved owner"
                    ),
                    None => format!("line {line}: {x} is not an owner, so it cannot be moved into {name}"),
                })?;
            let used = match (&owner.length, owner.mutable) {
                (Some(n), true) => n.clone(),
                _ => return Err(format!("line {line}: moving {x} needs a mutable buffer owner, declare it with `with mut`")),
            };
            self.no_children(line, &x)?;
            call[k] = self.storage_argument(line, &owner, out)?;
            call.insert(k + 1, var(line, &used));
            out.push(Stmt { line, kind: StmtKind::Call("#update".into(), vec![var(line, &x)]) });
            out.push(scalar(line, local.clone(), Expr { line, kind: ExprKind::Call(f, call) }));
            out.push(Stmt { line, kind: StmtKind::Assign(used.clone(), var(line, &local)) });
            out.push(Stmt { line, kind: StmtKind::Assert(bin(line, "<=", var(line, &used), owner.capacity(line))) });
            let (index, mut moved) = self.consume(line, &x, None, out)?;
            moved.name = c;
            let fixed = moved.fixed(line, &format!("{local}_fix"), out);
            out.push(fixed.binding(line));
            moved.prefix(line, out);
            self.acquire(line, moved)?;
            self.owners[index..].rotate_right(1);
            return Ok(());
        }
        let [_, _, lo, hi] = mark.as_slice() else {
            return Err(format!("line {line}: own {x}[lo..hi] needs a range"));
        };
        self.scalar_value(line, lo)?;
        self.scalar_value(line, hi)?;
        if !matches!(self.element(&x), Some("u8" | "u64")) {
            return Err(format!("line {line}: own {x}[..] needs a u8 or u64 slice"));
        }
        if let Some(o) = self.owners.iter().find(|o| o.name == x || self.path(&o.name).contains(&x) || self.path(&o.pool).contains(&x)) {
            return Err(format!("line {line}: cannot give {x}[..] to {name} while owner {} lives on {x}", o.name));
        }
        let whole = matches!(&hi.kind, ExprKind::Len(s) if matches!(&s.kind, ExprKind::Var(y) if *y == x)) && matches!(lo.kind, ExprKind::Num(0));
        let start = match lo.kind {
            ExprKind::Num(0) => lo.clone(),
            _ => {
                out.push(scalar(line, format!("{local}_start"), lo.clone()));
                var(line, &format!("{local}_start"))
            }
        };
        let end = format!("{local}_end");
        out.push(scalar(line, end.clone(), hi.clone()));
        call[k] = Expr { line, kind: ExprKind::Part(x.clone(), Box::new(start.clone()), Box::new(var(line, &end)), true) };
        out.push(scalar(line, local.clone(), Expr { line, kind: ExprKind::Call(f, call) }));
        let used = format!("{local}_used");
        out.push(Stmt { line, kind: StmtKind::Let(true, used.clone(), Some("usize".into()), var(line, &local)) });
        let owner = Owner { pool: x, name: c, start, end: end.clone(), length: Some(used.clone()), mutable: true, relocatable: false, window: false };
        out.push(Stmt { line, kind: StmtKind::Assert(bin(line, "<=", var(line, &used), owner.capacity(line))) });
        out.push(owner.binding(line));
        owner.prefix(line, out);
        if whole {
            self.whole.insert(end);
        }
        self.acquire(line, owner)
    }
}

pub(super) fn lower(body: Vec<Source>, params: &[(String, Type)], owner: Option<&super::own::Owned>, line: u32, records: super::descriptor::Records, origins: &super::origins::Parents, result: Option<&(String, Type)>, outcomes: crate::tags::OutcomeNames) -> Res<Vec<Stmt>> {
    use super::own::{self, Owned};
    let result_type = match result {
        Some((_, Type::Name(name, _))) => Some(name.clone()),
        _ => None,
    };
    let mut state = State { records, result_type, outcomes, origins: origins.clone(), ..State::default() };
    state
        .bound
        .extend(params.iter().map(|(name, _)| name.clone()));
    for (name, ty) in params {
        if let Type::Slice(_, elem, _) = ty {
            state.elements.insert(name.clone(), elem.clone());
        }
    }
    let mut out = Vec::with_capacity(body.len());
    if let Some(Owned::Borrowed(b) | Owned::Taken(b)) = owner {
        let capacity = own::capacity(b);
        let used = own::used(b);
        let store = var(line, &own::store(b));
        out.push(scalar(line, capacity.clone(), Expr { line, kind: ExprKind::Len(Box::new(store)) }));
        out.push(Stmt { line, kind: StmtKind::Let(true, used.clone(), Some("usize".into()), var(line, &own::length(b))) });
        let seeded = Owner {
            pool: own::store(b),
            name: b.to_owned(),
            start: Expr { line, kind: ExprKind::Num(0) },
            end: capacity.clone(),
            length: Some(used),
            mutable: true,
            relocatable: false,
            window: false,
        };
        out.push(seeded.binding(line));
        seeded.prefix(line, &mut out);
        state.acquire(line, seeded)?;
        match owner {
            Some(Owned::Borrowed(_)) => state.param = Some(b.to_owned()),
            _ => {
                state.whole.insert(capacity);
                state.give = Some((own::store(b), b.to_owned()));
            }
        }
    }
    if let Some(Owned::Allocated(pool)) = owner {
        let f = state.records.arena(pool).unwrap();
        state.give = Some((f.storage.clone().unwrap(), pool.clone()));
        out.push(scalar(line, "pel__entry_cursor".into(), f.word(line, 1, false)));
    }
    if let Some(Owned::Made(space, _)) = owner {
        state.give = Some((space.clone(), space.clone()));
    }
    let falls = state.sequence(body, &mut out, Some(line))?;
    if falls {
        state.records.complete(line)?;
    }
    if falls && params.last().is_some_and(|(name,_)| super::loan::Origin::from_slot(name).is_some()) {
        return Err(format!("line {line}: a returned slice needs a return on every path"));
    }
    if falls && state.bound.contains(own::VALUE_STATUS) {
        return Err(format!("line {line}: a scalar Result needs a return on every path"));
    }
    if falls && state.give.is_some() {
        return Err(state.must_return(line));
    }
    if falls && state.param.is_some() {
        let value = state.returned(line)?;
        out.push(Stmt { line, kind: StmtKind::Return(value) });
    }
    Ok(out)
}

#[cfg(test)]
#[path = "arena_tests.rs"]
mod tests;
