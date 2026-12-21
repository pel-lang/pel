use super::{Expr, ExprKind, Item, Parser, Res, Stmt, StmtKind, Type};
use std::collections::BTreeMap;

pub(super) type Views = BTreeMap<String, View>;

#[derive(Clone, Debug, PartialEq)]
pub(super) struct View {
    line: u32,
    params: Vec<(String, Type)>,
    result: String,
    source: String,
    lenders: Vec<String>,
    element: String,
    mutable: bool,
    failure: Option<(Expr, Expr)>,
    lo: Expr,
    hi: Expr,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
}

#[derive(Clone, Default)]
pub(super) struct Parents {
    paths: BTreeMap<String, (usize, Vec<usize>)>,
    checked: BTreeMap<String, std::rc::Rc<View>>,
}

pub(super) struct Choice {
    pub(super) requirements: Vec<Expr>,
    pub(super) failure: Expr,
    pub(super) code: Expr,
    pub(super) borrow: Expr,
}

const SUCCESS: &str = "#view_success:";

impl Parents {
    pub(super) fn shared(views: &Views) -> Self {
        let mut parents = Self::default();
        for (name, view) in views {
            parents.insert(name.clone(), view);
        }
        parents
    }

    fn insert(&mut self, name: String, view: &View) {
        if view.failure.is_some() {
            self.checked.insert(name.clone(), std::rc::Rc::new(view.clone()));
        }
        self.paths.insert(name, view.positions());
    }

    pub(super) fn checked(&self, name: &str) -> bool {
        self.checked.contains_key(name)
    }

    pub(super) fn choice(&self, line: u32, name: &str, args: Vec<Expr>) -> Res<Choice> {
        let view = &self.checked[name];
        let (test, error) = view.failure.as_ref().unwrap();
        if view.params.len() != args.len() {
            return Err(format!("line {line}: {name} expects {} arguments", view.params.len()));
        }
        let mut bindings = BTreeMap::new();
        for ((param, _), arg) in view.params.iter().zip(&args) {
            if !matches!(arg.kind, ExprKind::Var(_) | ExprKind::Num(_)) &&
                !matches!(&arg.kind, ExprKind::Len(x) if matches!(x.kind, ExprKind::Var(_))) {
                return Err(format!("line {line}: bind an expression before passing it to a fallible view"));
            }
            bindings.insert(param.as_str(), arg.clone());
        }
        Ok(Choice {
            requirements: view.requires.iter().map(|e| instantiate(e, &bindings, line)).collect(),
            failure: instantiate(test, &bindings, line),
            code: instantiate(error, &bindings, line),
            borrow: Expr { line, kind: ExprKind::Call(format!("{SUCCESS}{name}"), args) },
        })
    }

    pub(super) fn parents<'a>(&self, name: &str, args: &'a [Expr]) -> (Option<&'a str>, Vec<&'a str>) {
        let binding = |pos: &usize| match &args.get(*pos)?.kind {
            ExprKind::Var(x) => Some(x.as_str()),
            _ => None,
        };
        let Some((at, lenders)) = self.paths.get(name.strip_prefix(SUCCESS).unwrap_or(name)) else {
            return (super::loan::declared(name).and_then(|p| binding(&p.index)), Vec::new());
        };
        (binding(at), lenders.iter().filter_map(binding).collect())
    }
}

impl View {
    fn resolve_bounds(&mut self, binding: Option<(&str, &str)>) -> Res<()> {
        let types = self.params.iter().map(|(x, ty)| (x.as_str(), ty)).collect();
        let layout = |expr: &Expr| {
            let (formal, ty) = binding?;
            let ExprKind::Make(name, member, args) = &expr.kind else { return None };
            if name != formal || !args.is_empty() {
                return None;
            }
            let value = super::layout::integer_member(ty, member)?;
            Some(Expr { line: expr.line, kind: ExprKind::Num(value) })
        };
        let quotient = |expr: &Expr| {
            let ExprKind::Bin("/", a, b) = &expr.kind else { return None };
            let (ExprKind::Num(n), ExprKind::Num(d)) = (&a.kind, &b.kind) else { return None };
            let q = u64::try_from(*n).ok()?.checked_div(u64::try_from(*d).ok()?)?;
            Some(Expr { line: expr.line, kind: ExprKind::Num(q.into()) })
        };
        let checked = self.failure.iter_mut().flat_map(|(test, reason)| [test, reason]);
        for expr in [&mut self.lo, &mut self.hi].into_iter().chain(&mut self.requires).chain(&mut self.ensures).chain(checked) {
            if binding.is_some() {
                *expr = crate::lower::rebuild(expr, &layout);
            }
            *expr = crate::lower::rebuild(expr, &quotient);
        }
        if !arithmetic(&self.lo, &types, None) || !arithmetic(&self.hi, &types, None) {
            return Err(format!("line {}: view bounds use constants, usize parameters, lengths and shared word fields", self.line));
        }
        if let Some((test, code)) = &self.failure {
            if !condition(test, &types) || !arithmetic(code, &types, None) {
                return Err(format!("line {}: a fallible view needs a run-time comparison and a usize error", self.line));
            }
        }
        if !self.requires.iter().all(|e| predicate(e, &types, None))
            || !self.ensures.iter().all(|e| predicate(e, &types, Some(&self.result)))
        {
            return Err(format!("line {}: view contracts compare lengths and usize expressions", self.line));
        }
        Ok(())
    }

    fn positions(&self) -> (usize, Vec<usize>) {
        let position = |name: &String| self.params.iter().position(|p| &p.0 == name).unwrap();
        (position(&self.source), self.lenders.iter().map(position).collect())
    }
}

impl Parser {
    fn view_contract(&mut self, word: &str) -> Res<Vec<Expr>> {
        let mut checks = vec![];
        if self.eat(word) {
            loop {
                checks.push(self.expr()?);
                if !self.eat(",") || self.at("ensures") || self.at("{") {
                    break;
                }
            }
        }
        Ok(checks)
    }

    pub(super) fn view(&mut self, views: &mut Views) -> Res<()> {
        let line = self.line();
        self.need("fn")?;
        let name = self.name()?;
        if super::instance::template(&name) != name {
            return Err(format!("line {line}: a view cannot name a generated instance"));
        }
        let generic = if self.generic_next() {
            let params = self.type_names()?;
            if params.len() != 1 {
                return Err(format!("line {line}: a view takes one element type parameter"));
            }
            params.into_iter().next()
        } else {
            None
        };
        self.need("(")?;
        let params = self.list(")", Self::param)?;
        self.need("->")?;
        self.need("(")?;
        let result = self.fresh()?;
        self.need(":")?;
        let fallible = self.eat("Result");
        if fallible {
            self.need("<")?;
        }
        let ty = self.full_type()?;
        if fallible {
            self.need(",")?;
            self.need("usize")?;
            self.need(">")?;
        }
        self.need(")")?;
        let Type::Slice(mutable, element, lifetime) = ty else {
            return Err(format!("line {line}: view {name} must return a slice"));
        };
        let requires = self.view_contract("requires")?;
        let ensures = self.view_contract("ensures")?;
        self.need("{")?;
        let failure = if fallible {
            self.need("if")?;
            let test = self.expr()?;
            self.need("{")?;
            self.need("return")?;
            self.need("Err")?;
            self.need("(")?;
            let reason = self.expr()?;
            for token in [")", ";", "}"] {
                self.need(token)?;
            }
            Some((test, reason))
        } else {
            None
        };
        self.need("return")?;
        if fallible {
            self.need("Ok")?;
            self.need("(")?;
        }
        let ExprKind::Part(source, lo, hi, write) = self.expr()?.kind else {
            return Err(format!("line {line}: a view must return a range of an input slice"));
        };
        if fallible {
            self.need(")")?;
        }
        self.need(";")?;
        self.need("}")?;
        let mut types = BTreeMap::new();
        let mut slices = 0;
        for (x, ty) in &params {
            match ty {
                Type::Slice(_, t, _) if t == "u8" || t == "u64" || Some(t) == generic.as_ref() => slices += 1,
                Type::Name(t, None) if t == "usize" => (),
                _ => return Err(format!("line {line}: view parameters are byte or word slices and usize values")),
            }
            if types.insert(x.as_str(), ty).is_some() || x == &result {
                return Err(format!("line {line}: duplicate view binding {x}"));
            }
        }
        let Some(Type::Slice(writable, kind, region)) = types.get(source.as_str()) else {
            return Err(format!("line {line}: the returned range must come from an input slice"));
        };
        if kind != &element || write != mutable || mutable && !writable {
            return Err(format!("line {line}: the view changes element type or borrowing permission"));
        }
        if lifetime.as_ref().map_or(slices != 1, |a| region.as_ref() != Some(a)) {
            return Err(format!("line {line}: the return lifetime must identify the source {source}"));
        }
        if generic.as_ref().is_some_and(|t| t != &element) {
            return Err(format!("line {line}: the view must return its element type parameter"));
        }
        let mut lenders = vec![];
        for (param, ty) in &params {
            if let Type::Slice(write, _, Some(a)) = ty {
                if param != &source && Some(a) == lifetime.as_ref() {
                    if *write {
                        return Err(format!("line {line}: additional inputs with the return lifetime must be shared"));
                    }
                    lenders.push(param.clone());
                }
            }
        }
        let mut view = View { line, params, result, source, lenders, element, mutable, failure, lo: *lo, hi: *hi, requires, ensures };
        if views.keys().any(|k| super::instance::template(k) == name) {
            return Err(format!("line {line}: duplicate view {name}"));
        }
        if let Some(formal) = generic {
            if super::layout::width(&formal).is_some() || self.layouts.contains_key(&formal) {
                return Err(format!("line {line}: view type parameter {formal} hides a layout"));
            }
            for ty in ["u8", "u64"] {
                let key = super::instance::specialize(&name, ty);
                let mut shape = view.clone();
                for (_, t) in &mut shape.params {
                    if let Type::Slice(_, kind, _) = t {
                        if *kind == formal {
                            *kind = ty.into();
                        }
                    }
                }
                shape.element = ty.into();
                shape.resolve_bounds(Some((&formal, ty)))?;
                self.origins.insert(key.clone(), &shape);
                views.insert(key, shape);
            }
        } else {
            view.resolve_bounds(None)?;
            self.origins.insert(name.clone(), &view);
            views.insert(name, view);
        }
        Ok(())
    }
}

fn word_field(e: &Expr) -> Option<(&str, u64)> {
    let ExprKind::Cast(cell, ty) = &e.kind else { return None };
    let ExprKind::Index(x, i) = &cell.kind else { return None };
    let (ExprKind::Var(v), ExprKind::Num(k)) = (&x.kind, &i.kind) else { return None };
    if ty != "usize" {
        return None;
    }
    Some((v, u64::try_from(*k).ok()?))
}

fn arithmetic(e: &Expr, types: &BTreeMap<&str, &Type>, result: Option<&str>) -> bool {
    match &e.kind {
        ExprKind::Num(n) => u64::try_from(*n).is_ok(),
        ExprKind::Var(x) => matches!(types.get(x.as_str()), Some(Type::Name(..))),
        ExprKind::Cast(..) => word_field(e).is_some_and(|(v, _)| matches!(types.get(v), Some(Type::Slice(false, t, _)) if t == "u64")),
        ExprKind::Len(x) => matches!(&x.kind, ExprKind::Var(n) if result == Some(n.as_str()) || matches!(types.get(n.as_str()), Some(Type::Slice(..)))),
        ExprKind::Bin("+" | "-" | "*", x, y) => arithmetic(x, types, result) && arithmetic(y, types, result),
        _ => false,
    }
}

fn condition(e: &Expr, types: &BTreeMap<&str, &Type>) -> bool {
    match &e.kind {
        ExprKind::Bin("&&" | "||", a, b) => condition(a, types) && condition(b, types),
        ExprKind::Bin("==" | "!=" | "<" | "<=" | ">" | ">=", ..) => predicate(e, types, None),
        _ => false,
    }
}

fn predicate(e: &Expr, types: &BTreeMap<&str, &Type>, result: Option<&str>) -> bool {
    match &e.kind {
        ExprKind::Bin("==" | "!=" | "<" | "<=" | ">" | ">=", x, y) => arithmetic(x, types, result) && arithmetic(y, types, result),
        ExprKind::Bin("&&" | "||" | "==>", x, y) => predicate(x, types, result) && predicate(y, types, result),
        ExprKind::Call(name, args) if result.is_none() && !name.starts_with('#') => args.iter().all(|arg| {
            arithmetic(arg, types, None) ||
                matches!(&arg.kind, ExprKind::Var(x) if matches!(types.get(x.as_str()), Some(Type::Slice(..))))
        }),
        _ => false,
    }
}

fn var(line: u32, x: &str) -> Expr {
    Expr { line, kind: ExprKind::Var(x.into()) }
}

fn instantiate(e: &Expr, bindings: &BTreeMap<&str, Expr>, line: u32) -> Expr {
    let mut e = crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Var(v) => bindings.get(v.as_str()).cloned(),
        _ => None,
    });
    e.line = line;
    e
}

fn check_bounds(e: &Expr, out: &mut Vec<Stmt>, line: u32) {
    if let ExprKind::Bin(op, a, b) = &e.kind {
        check_bounds(a, out, line);
        check_bounds(b, out, line);
        let kind = match *op {
            "-" => ExprKind::Bin("<=", b.clone(), a.clone()),
            "+" | "*" => ExprKind::Bin("<=", Box::new(e.clone()), Box::new(Expr { line, kind: ExprKind::Num(u64::MAX.into()) })),
            _ => return,
        };
        out.push(Stmt { line, kind: StmtKind::Assert(Expr { line, kind }) });
    }
}

#[derive(Clone, Default)]
struct Scope {
    names: BTreeMap<String, Type>,
}

struct Expand<'a> {
    views: &'a Views,
    serial: usize,
}

impl Expand<'_> {
    fn fresh(&mut self) -> String {
        let name = format!("pel__origin_{}", self.serial);
        self.serial += 1;
        name
    }

    fn snapshot(&mut self, e: &mut Expr, line: u32, known: &mut BTreeMap<(String, u64), String>, out: &mut Vec<Stmt>) {
        if let Some((v, i)) = word_field(e) {
            let name = known.entry((v.to_string(), i)).or_insert_with(|| {
                let temp = self.fresh();
                out.push(Stmt { line, kind: StmtKind::Let(false, temp.clone(), Some("usize".into()), e.clone()) });
                temp
            });
            *e = var(line, name);
        } else if let ExprKind::Bin(_, x, y) = &mut e.kind {
            self.snapshot(x, line, known, out);
            self.snapshot(y, line, known, out);
        }
    }

    fn call(&mut self, scope: &mut Scope, name: &str, args: &[Expr], to: &str, line: u32, out: &mut Vec<Stmt>) -> Res<()> {
        let view = &self.views[name];
        if view.params.len() != args.len() {
            return Err(format!("line {line}: {name} expects {} arguments", view.params.len()));
        }
        let mut bindings = BTreeMap::new();
        for ((param, ty), actual) in view.params.iter().zip(args) {
            let mut used = vec![];
            crate::alias::names(actual, &mut used);
            if used.iter().any(|x| x == to) {
                return Err(format!("line {line}: {to} hides an argument of view {name}"));
            }
            let bound = match ty {
                Type::Slice(write, elem, _) => {
                    let ExprKind::Var(x) = &actual.kind else {
                        return Err(format!("line {line}: {param} needs a named input slice"));
                    };
                    let Some(Type::Slice(mutable, kind, _)) = scope.names.get(x) else {
                        return Err(format!("line {line}: unknown view source {x}"));
                    };
                    if kind != elem || *write && !mutable {
                        return Err(format!("line {line}: incompatible element type or permission for {param} in view {name}"));
                    }
                    actual.clone()
                }
                Type::Name(_, _) => match &actual.kind {
                    ExprKind::Num(n) if u64::try_from(*n).is_ok() => actual.clone(),
                    ExprKind::Var(x) if scope.names.get(x) == Some(ty) => actual.clone(),
                    ExprKind::Len(x) if matches!(&x.kind, ExprKind::Var(n) if matches!(scope.names.get(n), Some(Type::Slice(..)))) => actual.clone(),
                    _ => {
                        let temp = self.fresh();
                        out.push(Stmt { line, kind: StmtKind::Let(false, temp.clone(), Some("usize".into()), actual.clone()) });
                        var(line, &temp)
                    }
                },
            };
            bindings.insert(param.as_str(), bound);
        }
        let source = &bindings[view.source.as_str()];
        let ExprKind::Var(from) = &source.kind else { unreachable!() };
        if view.failure.is_none() {
            for e in &view.requires {
                out.push(Stmt { line, kind: StmtKind::Assert(instantiate(e, &bindings, line)) });
            }
        }
        let mut lo = instantiate(&view.lo, &bindings, line);
        let mut hi = instantiate(&view.hi, &bindings, line);
        let mut fields = BTreeMap::new();
        self.snapshot(&mut lo, line, &mut fields, out);
        self.snapshot(&mut hi, line, &mut fields, out);
        let mut lenders = vec![var(line, to)];
        for param in &view.lenders {
            let bound = &bindings[param.as_str()];
            let ExprKind::Var(x) = &bound.kind else { unreachable!() };
            let end = Expr { line, kind: ExprKind::Len(Box::new(bound.clone())) };
            let begin = Expr { line, kind: ExprKind::Num(0) };
            let kind = ExprKind::Part(x.clone(), Box::new(begin), Box::new(end), false);
            let holder = self.fresh();
            out.push(Stmt { line, kind: StmtKind::Let(false, holder.clone(), None, Expr { line, kind }) });
            lenders.push(var(line, &holder));
        }
        check_bounds(&lo, out, line);
        check_bounds(&hi, out, line);
        let kind = ExprKind::Part(from.clone(), Box::new(lo), Box::new(hi), view.mutable);
        out.push(Stmt { line, kind: StmtKind::Let(false, to.into(), None, Expr { line, kind }) });
        if lenders.len() > 1 {
            out.push(Stmt { line, kind: StmtKind::Call("#view_lenders".into(), lenders) });
        }
        bindings.insert(&view.result, var(line, to));
        for e in &view.ensures {
            let fact = instantiate(e, &bindings, line);
            let fact = crate::lower::rebuild(&fact, &|e| {
                let (x, i) = word_field(e)?;
                fields.get(&(x.to_string(), i)).map(|name| var(line, name))
            });
            out.push(Stmt { line, kind: StmtKind::Call("#view_fact".into(), vec![var(line, to), fact]) });
        }
        scope.names.insert(to.into(), Type::Slice(view.mutable, view.element.clone(), None));
        Ok(())
    }

    fn block(&mut self, body: &mut Vec<Stmt>, mut scope: Scope) -> Res<()> {
        let mut out = Vec::with_capacity(body.len());
        for mut s in std::mem::take(body) {
            match &mut s.kind {
                StmtKind::Let(m, x, t, e) => {
                    if let ExprKind::Call(f, args) = &e.kind {
                        let success = f.strip_prefix(SUCCESS);
                        let f = success.unwrap_or(f);
                        if let Some(view) = self.views.get(f) {
                            if view.failure.is_some() != success.is_some() {
                                return Err(format!("line {}: match the Result of view {f} or propagate it with ?", s.line));
                            }
                            if *m || t.is_some() {
                                return Err(format!("line {}: a view result needs a plain let binding", s.line));
                            }
                            self.call(&mut scope, f, args, x, s.line, &mut out)?;
                            continue;
                        }
                    }
                    let ty = match &e.kind {
                        ExprKind::Part(parent, _, _, write) => match scope.names.get(parent) {
                            Some(Type::Slice(_, elem, _)) => Some(Type::Slice(*write, elem.clone(), None)),
                            _ => None,
                        },
                        _ if !*m => t.as_ref().map(|t| Type::Name(t.clone(), None)),
                        _ => None,
                    };
                    scope.names.remove(x);
                    if let Some(ty) = ty {
                        scope.names.insert(x.clone(), ty);
                    }
                }
                StmtKind::Array(x, _, wide) => {
                    let elem = if *wide { "u64" } else { "u8" };
                    scope.names.insert(x.clone(), Type::Slice(true, elem.into(), None));
                }
                StmtKind::If(_, a, b) => {
                    self.block(a, scope.clone())?;
                    self.block(b, scope.clone())?;
                }
                StmtKind::While(_, _, _, b) => self.block(b, scope.clone())?,
                StmtKind::Match(_, arms) => {
                    for (pat, b) in arms {
                        let mut branch = scope.clone();
                        for x in &pat.binds {
                            branch.names.remove(x);
                        }
                        self.block(b, branch)?;
                    }
                }
                _ => {}
            }
            out.push(s);
        }
        *body = out;
        Ok(())
    }
}

pub(super) fn lower(items: &mut [Item], views: &Views) -> Res<()> {
    if views.is_empty() {
        return Ok(());
    }
    let templates: std::collections::BTreeSet<_> = views.keys().map(|k| super::instance::template(k)).collect();
    for item in items {
        let name = match item {
            Item::Fn(f) => &f.name,
            Item::Spec(s) => &s.name,
            _ => continue,
        };
        if templates.contains(super::instance::template(name)) {
            return Err(format!("view {name} conflicts with a function"));
        }
        if let Item::Fn(f) = item {
            if let Some(body) = &mut f.body {
                for r in &f.call_refs {
                    let Some(view) = views.get(&r.function) else { continue };
                    if let Some((param, ty)) = view.params.get(r.index) {
                        if !matches!(ty, Type::Slice(write, ..) if *write == r.write) {
                            return Err(format!("line {}: incompatible permission for {param} in view {}", r.line, r.function));
                        }
                    }
                }
                f.call_refs.retain(|r| !views.contains_key(&r.function));
                let names = f.params.iter().cloned().collect();
                Expand { views, serial: 0 }.block(body, Scope { names })?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "origin_tests.rs"]
mod tests;
