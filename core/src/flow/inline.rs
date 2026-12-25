use super::even;
use crate::model::{Access, Signature, Unit, Width};
use crate::parse::{Claim, Condition, Expr, Function, Guard, Line, Stmt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct Inline {
    pub head: Vec<Line>,
    pub windows: Vec<Window>,
    pub requires: Vec<(usize, Claim)>,
    pub body: Vec<Line>,
    pub results: Vec<(String, bool, Width)>,
    pub ensures: Vec<(usize, Claim)>,
}

#[derive(Clone, Debug)]
pub struct Window {
    pub part: Expr,
    pub name: String,
    pub unit: Unit,
    pub writes: bool,
}

#[derive(Clone)]
struct View {
    name: String,
    part: Option<[String; 3]>,
}

struct Scope {
    prefix: String,
    slices: BTreeMap<String, View>,
    before: BTreeMap<String, String>,
    results: Vec<String>,
    kinds: usize,
}

fn name(text: &str) -> Box<Expr> {
    Box::new(Expr::Name(text.into()))
}

impl Scope {
    fn own(&self, text: &str) -> String {
        let spot = match text.strip_prefix("result") {
            Some("") => Some(0),
            Some(rest) => rest.strip_prefix('.').and_then(|k| k.parse().ok()),
            None => None,
        };
        let result = spot.and_then(|k: usize| self.results.get(k));
        result.map_or_else(|| format!("{}.{text}", self.prefix), Clone::clone)
    }

    fn view(&self, text: &str) -> Option<&View> {
        self.slices.get(text)
    }

    fn earlier(&self, e: &Expr) -> Option<Expr> {
        let mut slices = self.slices.clone();
        for (text, saved) in &self.before {
            slices.get_mut(text)?.name.clone_from(saved);
        }
        let scope = Scope {
            prefix: self.prefix.clone(),
            slices,
            before: BTreeMap::new(),
            results: self.results.clone(),
            kinds: self.kinds,
        };
        scope.expr(e)
    }

    fn saves(&mut self, lines: &[Line]) {
        for Line(_, stmt) in lines {
            if let Stmt::Snapshot(text, from) = stmt {
                if let Some(view) = self.view(from) {
                    let part = view.part.clone();
                    let name = self.own(text);
                    self.slices.insert(text.clone(), View { name, part });
                }
            }
            for inner in nested(stmt) {
                self.saves(inner);
            }
        }
    }

    fn all(&self, list: &[Expr]) -> Option<Vec<Expr>> {
        list.iter().map(|e| self.expr(e)).collect()
    }

    fn pair(&self, a: &Expr, b: &Expr) -> Option<[Box<Expr>; 2]> {
        Some([Box::new(self.expr(a)?), Box::new(self.expr(b)?)])
    }

    fn shifted(&self, view: &View, e: &Expr) -> Option<Box<Expr>> {
        let e = Box::new(self.expr(e)?);
        Some(match (&view.part, e.as_ref()) {
            (None, _) => e,
            (Some([low, ..]), Expr::Num(0)) => name(low),
            (Some([low, ..]), _) => Box::new(Expr::Plus(name(low), e)),
        })
    }

    fn expr(&self, e: &Expr) -> Option<Expr> {
        Some(match e {
            Expr::Num(_) | Expr::Variant(..) => e.clone(),
            Expr::Name(text) => match self.view(text) {
                Some(view) => match &view.part {
                    None => Expr::Name(view.name.clone()),
                    Some([low, high, _]) => Expr::Slice(view.name.clone(), name(low), name(high)),
                },
                None => Expr::Name(self.own(text)),
            },
            Expr::Length(text) => {
                let view = self.view(text)?;
                match &view.part {
                    None => Expr::Length(view.name.clone()),
                    Some([_, _, size]) => *name(size),
                }
            }
            Expr::Find(a, b) => {
                let [a, b] = self.pair(a, b)?;
                Expr::Find(a, b)
            }
            Expr::At(text, at, part) => match self.view(text) {
                Some(view) => Expr::At(view.name.clone(), self.shifted(view, at)?, *part),
                None => Expr::At(self.own(text), Box::new(self.expr(at)?), *part),
            },
            Expr::Matches(text, at, bytes) => {
                let view = self.view(text).filter(|v| v.part.is_none())?;
                Expr::Matches(view.name.clone(), Box::new(self.expr(at)?), bytes.clone())
            }
            Expr::Slice(text, low, high) => {
                let view = self.view(text)?;
                let (low, high) = (self.shifted(view, low)?, self.shifted(view, high)?);
                Expr::Slice(view.name.clone(), low, high)
            }
            Expr::Old(e) => self.earlier(e)?,
            Expr::Record(k, list) => Expr::Record(*k, self.all(list)?),
            Expr::Spec(k, list) => Expr::Spec(*k, self.all(list)?),
            Expr::Lane(op, list) => Expr::Lane(*op, self.all(list)?),
            Expr::Predicate(c) => Expr::Predicate(Box::new(self.condition(c)?)),
            Expr::Plus(a, b) => {
                let [a, b] = self.pair(a, b)?;
                Expr::Plus(a, b)
            }
            Expr::Times(a, b) => {
                let [a, b] = self.pair(a, b)?;
                Expr::Times(a, b)
            }
            Expr::Minus(a, b) => {
                let [a, b] = self.pair(a, b)?;
                Expr::Minus(a, b)
            }
            Expr::Binary(op, a, b) => {
                let [a, b] = self.pair(a, b)?;
                Expr::Binary(*op, a, b)
            }
        })
    }

    fn condition(&self, c: &Condition) -> Option<Condition> {
        Some(Condition(self.expr(&c.0)?, c.1, self.expr(&c.2)?))
    }

    fn range(&self, range: Option<&(String, Expr, Expr)>) -> Option<Option<(String, Expr, Expr)>> {
        match range {
            None => Some(None),
            Some((text, a, b)) => Some(Some((self.own(text), self.expr(a)?, self.expr(b)?))),
        }
    }

    fn claim(&self, claim: &Claim) -> Option<Claim> {
        Some(Claim {
            range: self.range(claim.range.as_ref())?,
            guards: claim
                .guards
                .iter()
                .map(|c| self.condition(c))
                .collect::<Option<_>>()?,
            goal: self.condition(&claim.goal)?,
        })
    }

    fn claims(&self, list: &[(usize, Claim)]) -> Option<Vec<(usize, Claim)>> {
        let list = list.iter();
        list.map(|(line, c)| Some((*line, self.claim(c)?)))
            .collect()
    }

    fn guard(&self, guard: &Guard) -> Option<Guard> {
        let two = |a: &Guard, b: &Guard| Some((Box::new(self.guard(a)?), Box::new(self.guard(b)?)));
        Some(match guard {
            Guard::Test(line, c) => Guard::Test(*line, self.condition(c)?),
            Guard::And(a, b) => {
                let (a, b) = two(a, b)?;
                Guard::And(a, b)
            }
            Guard::Or(a, b) => {
                let (a, b) = two(a, b)?;
                Guard::Or(a, b)
            }
            Guard::Not(a) => Guard::Not(Box::new(self.guard(a)?)),
            Guard::Do(lines, a) => Guard::Do(self.lines(lines)?, Box::new(self.guard(a)?)),
        })
    }

    fn inner(&self, inline: &Inline) -> Option<Inline> {
        let results = inline.results.iter();
        let windows = inline.windows.iter().map(|w| {
            let part = self.expr(&w.part)?;
            Some(Window { part, ..w.clone() })
        });
        Some(Inline {
            head: self.lines(&inline.head)?,
            windows: windows.collect::<Option<_>>()?,
            requires: self.claims(&inline.requires)?,
            body: self.lines(&inline.body)?,
            results: results.map(|(n, m, k)| (self.own(n), *m, *k)).collect(),
            ensures: self.claims(&inline.ensures)?,
        })
    }

    fn lines(&self, lines: &[Line]) -> Option<Vec<Line>> {
        let mut out = Vec::new();
        for Line(line, stmt) in lines {
            let stmt = match stmt {
                Stmt::Let(n, e, m, width) => Stmt::Let(self.own(n), self.expr(e)?, *m, *width),
                Stmt::Set(n, e) => Stmt::Set(self.own(n), self.expr(e)?),
                Stmt::Assert(c) => Stmt::Assert(self.condition(c)?),
                Stmt::State(all) => {
                    let all = all.iter().map(|c| self.claim(c));
                    Stmt::State(all.collect::<Option<_>>()?)
                }
                Stmt::Invariant(all) => Stmt::Invariant(self.claims(all)?),
                Stmt::Per(name) => Stmt::Per(self.own(name)),
                Stmt::Level(strict) => Stmt::Level(*strict),
                Stmt::Apply(k, args, range) => {
                    Stmt::Apply(*k, self.all(args)?, self.range(range.as_ref())?)
                }
                Stmt::For(n, a, b, body) => {
                    Stmt::For(self.own(n), self.expr(a)?, self.expr(b)?, self.lines(body)?)
                }
                Stmt::While(c, body) => Stmt::While(self.condition(c)?, self.lines(body)?),
                Stmt::Loop(body) => Stmt::Loop(self.lines(body)?),
                Stmt::Continue => Stmt::Continue,
                Stmt::Break => Stmt::Break,
                Stmt::If(guard, a, b) => {
                    Stmt::If(self.guard(guard)?, self.lines(a)?, self.lines(b)?)
                }
                Stmt::Return(e) => Stmt::Return(self.expr(e)?),
                Stmt::Give(all) => Stmt::Give(self.all(all)?),
                Stmt::Call(f, args) => {
                    let args = self.all(args)?;
                    let names = (0..self.kinds).map(|k| (self.own(&format!("tail{k}")), false));
                    let names = names.collect::<Vec<_>>();
                    let found = names.iter().map(|n| Expr::Name(n.0.clone())).collect();
                    out.push(Line(*line, bound(names, f.clone(), args)));
                    Stmt::Give(found)
                }
                Stmt::BindCall(n, f, args, m) => {
                    Stmt::BindCall(self.own(n), f.clone(), self.all(args)?, *m)
                }
                Stmt::Unpack(names, f, args) => {
                    let names = names.iter().map(|(n, m)| match n.as_str() {
                        "_" => (n.clone(), *m),
                        _ => (self.own(n), *m),
                    });
                    Stmt::Unpack(names.collect(), f.clone(), self.all(args)?)
                }
                Stmt::Inline(inline) => Stmt::Inline(Box::new(self.inner(inline)?)),
                Stmt::Snapshot(text, from) => {
                    Stmt::Snapshot(self.own(text), self.view(from)?.name.clone())
                }
                Stmt::Write(text, at, value, part) => {
                    let view = self.view(text)?;
                    let at = *self.shifted(view, at)?;
                    Stmt::Write(view.name.clone(), at, self.expr(value)?, *part)
                }
            };
            out.push(Line(*line, stmt));
        }
        Some(out)
    }
}

fn bound(names: Vec<(String, bool)>, f: String, args: Vec<Expr>) -> Stmt {
    match &names[..] {
        [(n, m)] => Stmt::BindCall(n.clone(), f, args, *m),
        _ => Stmt::Unpack(names, f, args),
    }
}

fn nested(stmt: &Stmt) -> Vec<&[Line]> {
    match stmt {
        Stmt::If(_, a, b) => vec![a, b],
        Stmt::For(_, _, _, a) | Stmt::While(_, a) | Stmt::Loop(a) => vec![a],
        Stmt::Inline(inline) => vec![&inline.head, &inline.body],
        _ => Vec::new(),
    }
}

fn guarded(guard: &Guard, out: &mut Vec<String>) {
    match guard {
        Guard::Test(..) => {}
        Guard::And(a, b) | Guard::Or(a, b) => {
            guarded(a, out);
            guarded(b, out);
        }
        Guard::Not(a) => guarded(a, out),
        Guard::Do(lines, a) => {
            called(lines, out);
            guarded(a, out);
        }
    }
}

fn called(lines: &[Line], out: &mut Vec<String>) {
    for Line(_, stmt) in lines {
        match stmt {
            Stmt::Call(f, _) | Stmt::BindCall(_, f, ..) | Stmt::Unpack(_, f, _) => {
                out.push(f.clone())
            }
            Stmt::If(guard, ..) => guarded(guard, out),
            _ => {}
        }
        for inner in nested(stmt) {
            called(inner, out);
        }
    }
}

fn plain(signature: &Signature) -> bool {
    signature.words.is_empty() && signature.buffers.iter().all(|b| !b.stream())
}

fn openable(f: &Function) -> Result<(), String> {
    let why = match f {
        f if f.effects || f.system.is_some() => "act on the system",
        f if f.decreases.is_some() => "call itself",
        f if !f.locals.is_empty() => "have a local array",
        f if !plain(&f.signature) => "change a number of the caller",
        _ => return Ok(()),
    };
    Err(format!("the inline function '{}' cannot {why}", f.name))
}

fn opened(
    callee: &Function,
    line: usize,
    names: &[(String, bool)],
    args: &[Expr],
) -> Option<Inline> {
    let given = &callee.signature;
    let kinds = callee.results();
    if args.len() != given.real().count() + given.scalars.len() || names.len() != kinds.len() {
        return None;
    }
    let prefix = callee.name.clone();
    let hidden = |(k, (n, m)): (usize, &(String, bool))| match n.as_str() {
        "_" => (format!("{prefix}._{k}"), false),
        _ => (n.clone(), *m),
    };
    let names = names.iter().enumerate().map(hidden).collect::<Vec<_>>();
    let mut scope = Scope {
        slices: BTreeMap::new(),
        before: BTreeMap::new(),
        results: names.iter().map(|n| n.0.clone()).collect(),
        kinds: kinds.len(),
        prefix,
    };
    let mut slots = given
        .real()
        .map(|b| (b.region.0, &b.name, Err(b)))
        .chain(given.scalars.iter().map(|v| (v.slot, &v.name, Ok(v.width))))
        .collect::<Vec<_>>();
    slots.sort_by_key(|slot| slot.0);
    let mut head = Vec::new();
    let mut windows = Vec::new();
    for ((_, own, kind), arg) in slots.into_iter().zip(args) {
        let buffer = match kind {
            Ok(width) => {
                let stmt = Stmt::Let(scope.own(own), arg.clone(), false, Some(width));
                head.push(Line(line, stmt));
                continue;
            }
            Err(buffer) => buffer,
        };
        let mut window = Window {
            part: arg.clone(),
            name: own.clone(),
            unit: buffer.unit,
            writes: buffer.access == Access::Write,
        };
        let view = match arg {
            Expr::Name(slice) => View {
                name: slice.clone(),
                part: None,
            },
            Expr::Slice(slice, low, high) => {
                let part = ["low", "high", "size"].map(|end| format!("{}.{end}", scope.own(own)));
                let [first, last, size] = &part;
                let whole = Expr::Minus(name(last), name(first));
                window.part = Expr::Slice(slice.clone(), name(first), name(last));
                for (n, e) in [(first, low.as_ref()), (last, high.as_ref()), (size, &whole)] {
                    head.push(Line(line, Stmt::Let(n.clone(), e.clone(), false, None)));
                }
                View {
                    name: slice.clone(),
                    part: Some(part),
                }
            }
            _ => return None,
        };
        windows.push(window);
        if given.has_writes() {
            let saved = format!("{}.old", scope.own(own));
            head.push(Line(line, Stmt::Snapshot(saved.clone(), view.name.clone())));
            scope.before.insert(own.clone(), saved);
        }
        scope.slices.insert(own.clone(), view);
    }
    for table in given.buffers.iter().filter(|b| b.table()) {
        if given.has_writes() {
            let saved = format!("{}.old", scope.own(&table.name));
            head.push(Line(
                line,
                Stmt::Snapshot(saved.clone(), table.name.clone()),
            ));
            scope.before.insert(table.name.clone(), saved);
        }
        let view = View {
            name: table.name.clone(),
            part: None,
        };
        scope.slices.insert(table.name.clone(), view);
    }
    scope.saves(&callee.body);
    let results = names.into_iter().zip(kinds);
    Some(Inline {
        head,
        windows,
        requires: scope.claims(&callee.requires)?,
        body: scope.lines(&callee.body)?,
        results: results.map(|((n, m), kind)| (n, m, kind)).collect(),
        ensures: scope.claims(&callee.ensures)?,
    })
}

fn replace(
    lines: &mut [Line],
    all: &[Function],
    tiny: &BTreeSet<String>,
    often: bool,
    told: &mut String,
) -> Result<(), String> {
    for Line(line, stmt) in lines {
        match stmt {
            Stmt::If(_, a, b) => {
                replace(a, all, tiny, often, told)?;
                replace(b, all, tiny, often, told)?;
            }
            Stmt::For(_, _, _, a) | Stmt::While(_, a) | Stmt::Loop(a) => {
                let often = !even::repeats(a);
                replace(a, all, tiny, often, told)?
            }
            _ => {}
        }
        let (names, f, args) = match stmt {
            Stmt::BindCall(n, f, args, m) => (vec![(n.clone(), *m)], f, args),
            Stmt::Unpack(names, f, args) => (names.clone(), f, args),
            _ => continue,
        };
        let Some(callee) = all.iter().find(|h| h.inline && h.name == *f) else {
            continue;
        };
        if !often && tiny.contains(f) && super::adopt::given().is_none() {
            continue;
        }
        let inline = opened(callee, *line, &names, args);
        if inline.is_none() && tiny.contains(f) {
            continue;
        }
        let inline = inline.ok_or_else(|| format!("line {line}: cannot open '{f}' here"))?;
        if tiny.contains(f) {
            told.push_str(&format!(
                "{line}\tno call\t'{f}' is so small that its body stands here\n"
            ));
        }
        *stmt = Stmt::Inline(Box::new(inline));
    }
    Ok(())
}

pub(super) fn expand(function: &mut Function) -> Result<String, String> {
    let mut told = String::new();
    if function.inline {
        return Err("the selected function cannot be inline".into());
    }
    let mut tiny = BTreeSet::new();
    let wanted = even::wanted() || super::adopt::given().is_some();
    for h in function.helpers.iter_mut().filter(|_| wanted) {
        if !h.inline && even::tiny(h) && openable(h).is_ok() {
            h.inline = true;
            tiny.insert(h.name.clone());
        }
    }
    if !function.helpers.iter().any(|h| h.inline) {
        return Ok(told);
    }
    let mut helpers = std::mem::take(&mut function.helpers);
    for k in 0..helpers.len() {
        let (before, rest) = helpers.split_at_mut(k);
        let often = tiny.contains(&rest[0].name);
        replace(&mut rest[0].body, before, &tiny, often, &mut told)?;
        if rest[0].inline {
            openable(&rest[0])?;
        }
    }
    replace(&mut function.body, &helpers, &tiny, false, &mut told)?;
    let mut live = BTreeSet::new();
    let mut next = Vec::new();
    called(&function.body, &mut next);
    let whole = |h: &&Function| !h.inline || tiny.contains(&h.name);
    for h in helpers.iter().filter(whole) {
        called(&h.body, &mut next);
    }
    while let Some(f) = next.pop() {
        if let Some(h) = helpers.iter().find(|h| h.name == f) {
            if live.insert(f) {
                called(&h.body, &mut next);
            }
        }
    }
    helpers.retain(|h| !h.inline || live.contains(&h.name) || tiny.contains(&h.name));
    if super::adopt::given().is_some() {
        helpers.retain(|h| live.contains(&h.name));
    }
    for h in helpers.iter_mut().filter(|h| tiny.contains(&h.name)) {
        h.inline = false;
    }
    function.helpers = helpers;
    Ok(told)
}
