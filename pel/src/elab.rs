use crate::syntax::{self as ast, ExprKind, FnDef, Item, Pattern, SpecDef, StmtKind, Type};
use crate::Res;
use pel_kernel::core::{self, Body, CallArg, Cond, Expr, Func, Module, Op, Rel, Slot, Ty, View, OLD};
use pel_kernel::interface::{hash, visible};
use pel_kernel::logic::*;
use std::collections::HashMap;

const BINDER: u32 = 1 << 24;
const BOOL: Ty = Ty::Tag(2);

#[derive(Clone, Debug, PartialEq)]
enum VTy {
    Scalar(Ty),
    Slice(Ty),
    Enum(String),
}

#[derive(Clone, Debug)]
enum Bind {
    Val(u32, Ty, bool),
    Arr(u32, Ty),
    Enum(String, u32, bool),
    Term(Term),
}

type Scope = HashMap<String, Bind>;

#[derive(Default)]
struct Elab {
    module: Module,
    enums: HashMap<String, Vec<(String, Vec<Slot>)>>,
    specs: HashMap<String, u32>,
    preds: HashMap<String, u32>,
    funcs: HashMap<String, u32>,
    results: Vec<Option<VTy>>,
    quiet: Vec<bool>,
    slots: Vec<(String, Slot)>,
    binders: u32,
    ghost: bool,
    labels: Vec<String>,
    typing: bool,
}

struct Close;

impl Subst for Close {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn var_at(&self, v: u32, depth: u32) -> Res<Term> {
        Ok(match v.checked_sub(BINDER) {
            Some(level) if level < depth => Term::Bound(depth - 1 - level),
            _ => Term::Var(v),
        })
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
}

fn err<T>(line: u32, msg: impl std::fmt::Display) -> Res<T> {
    Err(format!("line {line}: {msg}"))
}

fn set(slot: u32, part: CallArg) -> core::StmtKind {
    match part {
        CallArg::Val(x) => core::StmtKind::Set(slot, x),
        CallArg::Arr(a) => core::StmtKind::SetView(slot, View::Of(a)),
    }
}

fn field_bind(slot: u32, ty: Slot) -> Bind {
    match ty {
        Slot::Int(t) => Bind::Val(slot, t, false),
        Slot::Slice(t) | Slot::MutSlice(t) => Bind::Arr(slot, t),
    }
}

#[derive(Default)]
struct Rename {
    specs: HashMap<u32, u32>,
    preds: HashMap<u32, u32>,
}

impl Subst for Rename {
    fn var(&self, v: u32) -> Res<Term> {
        Ok(Term::Var(v))
    }
    fn arr(&self, a: u32) -> Res<u32> {
        Ok(a)
    }
    fn spec(&self, f: u32) -> u32 {
        self.specs.get(&f).copied().unwrap_or(u32::MAX)
    }
    fn pred(&self, p: u32) -> u32 {
        self.preds.get(&p).copied().unwrap_or(u32::MAX)
    }
}

pub fn elaborate(name: &str, items: &[Item], deps: &[&Module]) -> Res<Module> {
    run(name, items, deps, false)
}

pub fn check(name: &str, items: &[Item], deps: &[&Module]) -> Res<()> {
    run(name, items, deps, true).map(|_| ())
}

fn run(name: &str, items: &[Item], deps: &[&Module], typing: bool) -> Res<Module> {
    let mut el = Elab { typing, ..Elab::default() };
    el.module.name = name.into();
    for item in items {
        match item {
            Item::Import(line, name, want) => {
                let Some(dep) = deps.iter().find(|d| d.name == *name) else {
                    return err(*line, format!("package {name} is not built yet"));
                };
                let found = hash(dep)?;
                if found != *want {
                    return err(*line, format!("{name} has interface hash {found}"));
                }
                el.import(*line, dep, found)?;
            }
            Item::Enum(d) => {
                let mut variants: Vec<(String, Vec<Slot>)> = vec![];
                for (name, fields) in &d.variants {
                    if variants.iter().any(|v| v.0 == *name) {
                        return err(d.line, format!("duplicate variant {name}"));
                    }
                    let fields = fields.iter().map(|f| el.field(d, f)).collect::<Res<_>>()?;
                    variants.push((name.clone(), fields));
                }
                if variants.is_empty() || variants.len() > 255 {
                    return err(d.line, "an enum needs 1 to 255 variants");
                }
                el.fresh_name(d.line, &d.name)?;
                el.module.enums.push(core::Enum { name: d.name.clone(), variants: variants.clone() });
                el.enums.insert(d.name.clone(), variants);
            }
            Item::Type(_) => {}
            Item::Spec(d) => el.spec(d)?,
            Item::Fn(d) => el.function(d)?,
        }
    }
    Ok(el.module)
}

impl Elab {
    fn fresh_name(&self, line: u32, name: &str) -> Res<()> {
        let taken = self.enums.contains_key(name)
            || self.specs.contains_key(name)
            || self.preds.contains_key(name)
            || self.funcs.contains_key(name)
            || self.scalar(line, name).is_ok();
        if taken {
            return err(line, format!("{name} is already defined"));
        }
        Ok(())
    }

    fn import(&mut self, line: u32, dep: &Module, found: String) -> Res<()> {
        if self.module.imports.iter().any(|i| i.0 == dep.name) {
            return err(line, format!("{} is imported twice", dep.name));
        }
        let index = self.module.imports.len() as u32;
        self.module.imports.push((dep.name.clone(), core::Hash(found)));
        let full = |name: &str| match name.contains('.') {
            true => name.to_string(),
            false => format!("{}.{name}", dep.name),
        };
        let seen = visible(dep)?;
        let mut map = Rename::default();
        let mut next_specs = self.module.specs.len() as u32;
        let mut next_preds = self.module.preds.len() as u32;
        for i in &seen.specs {
            let name = full(&dep.specs[*i as usize].name);
            let place = self.specs.get(&name).copied().unwrap_or(next_specs);
            next_specs += (place == next_specs) as u32;
            map.specs.insert(*i, place);
        }
        for i in &seen.preds {
            let name = full(&dep.preds[*i as usize].name);
            let place = self.preds.get(&name).copied().unwrap_or(next_preds);
            next_preds += (place == next_preds) as u32;
            map.preds.insert(*i, place);
        }
        for i in &seen.specs {
            let s = &dep.specs[*i as usize];
            let spec = SpecFn {
                name: full(&s.name),
                params: s.params.clone(),
                measure: s.measure.as_ref().map(|m| m.subst(&map, 0)).transpose()?,
                body: s.body.subst(&map)?,
            };
            match self.module.specs.get(map.specs[i] as usize) {
                Some(old) if *old == spec => {}
                Some(_) => return err(line, format!("{} has two definitions", spec.name)),
                None => {
                    self.specs.insert(spec.name.clone(), map.specs[i]);
                    self.module.specs.push(spec);
                }
            }
        }
        for i in &seen.preds {
            let p = &dep.preds[*i as usize];
            let body = p.body.subst(&map, 0)?;
            let pred = Pred { name: full(&p.name), params: p.params.clone(), body };
            match self.module.preds.get(map.preds[i] as usize) {
                Some(old) if *old == pred => {}
                Some(_) => return err(line, format!("{} has two definitions", pred.name)),
                None => {
                    self.preds.insert(pred.name.clone(), map.preds[i]);
                    self.module.preds.push(pred);
                }
            }
        }
        for f in seen.funcs.into_iter().filter(|f| f.public) {
            let returns = match f.returns {
                None => None,
                Some(e) => Some(self.import_enum(line, &dep.enums[e as usize], &full)?),
            };
            let slots = f.slots[..(f.params + f.results) as usize].to_vec();
            let result = match (returns, slots.get(f.params as usize)) {
                (Some(e), _) => Some(VTy::Enum(self.module.enums[e as usize].name.clone())),
                (None, Some((_, Slot::Int(t)))) => Some(VTy::Scalar(*t)),
                (None, Some((_, Slot::Slice(t) | Slot::MutSlice(t)))) => Some(VTy::Slice(*t)),
                (None, None) => None,
            };
            let go = |list: &[Formula]| list.iter().map(|g| g.subst(&map, 0)).collect::<Res<_>>();
            let name = full(&f.name);
            self.funcs.insert(name.clone(), self.module.funcs.len() as u32);
            self.results.push(result);
            self.quiet.push(false);
            self.module.funcs.push(Func {
                name,
                line,
                public: false,
                ghost: f.ghost,
                slots,
                params: f.params,
                results: f.results,
                regions: f.regions.clone(),
                returns,
                requires: go(&f.requires)?,
                ensures: go(&f.ensures)?,
                measure: None,
                body: Body::Import(index),
            });
        }
        Ok(())
    }

    fn import_enum(&mut self, line: u32, e: &core::Enum, full: &dyn Fn(&str) -> String) -> Res<u32> {
        let new = core::Enum { name: full(&e.name), variants: e.variants.clone() };
        if let Some(i) = self.module.enums.iter().position(|old| old.name == new.name) {
            if self.module.enums[i] != new {
                return err(line, format!("{} has two definitions", new.name));
            }
            return Ok(i as u32);
        }
        self.enums.insert(new.name.clone(), new.variants.clone());
        self.module.enums.push(new);
        Ok(self.module.enums.len() as u32 - 1)
    }

    fn size(&self) -> Ty {
        match self.typing {
            true => Ty::U64,
            false => Ty::Usize,
        }
    }

    fn scalar(&self, line: u32, name: &str) -> Res<Ty> {
        Ok(match name {
            "u8" => Ty::U8,
            "u16" => Ty::U16,
            "u32" => Ty::U32,
            "u64" => Ty::U64,
            "usize" => self.size(),
            "i64" => Ty::I64,
            "bool" => BOOL,
            "int" => Ty::Int,
            _ => return err(line, format!("unknown scalar type {name}")),
        })
    }

    fn machine(&self, line: u32, name: &str) -> Res<Ty> {
        match self.scalar(line, name)? {
            Ty::Int => err(line, "nat exists only in specifications"),
            ty => Ok(ty),
        }
    }

    fn field(&self, d: &ast::EnumDef, ty: &Type) -> Res<Slot> {
        match ty {
            Type::Name(t, None) => self.machine(d.line, t).map(Slot::Int),
            Type::Slice(false, t, Some(a)) if d.life.as_ref() == Some(a) => {
                self.machine(d.line, t).map(Slot::Slice)
            }
            _ => err(d.line, "a field is a scalar or &'a [T] with the lifetime of its enum"),
        }
    }

    fn borrows(&self, ty: &VTy) -> bool {
        self.layout("", ty).iter().any(|(_, s)| matches!(s, Slot::Slice(_)))
    }

    fn value_type(&self, line: u32, name: &str) -> Res<VTy> {
        if self.enums.contains_key(name) {
            return Ok(VTy::Enum(name.into()));
        }
        self.machine(line, name).map(VTy::Scalar)
    }

    fn layout(&self, name: &str, ty: &VTy) -> Vec<(String, Slot)> {
        match ty {
            VTy::Scalar(t) => vec![(name.into(), Slot::Int(*t))],
            VTy::Slice(t) => vec![(name.into(), Slot::Slice(*t))],
            VTy::Enum(e) => {
                let variants = &self.enums[e];
                let mut out = vec![(format!("{name}.tag"), Slot::Int(Ty::Tag(variants.len() as u8)))];
                for (v, fields) in variants {
                    for (i, t) in fields.iter().enumerate() {
                        out.push((format!("{name}.{v}.{i}"), *t));
                    }
                }
                out
            }
        }
    }

    fn alloc(&mut self, name: &str, ty: &VTy) -> Vec<u32> {
        let base = self.slots.len() as u32;
        let parts = self.layout(name, ty);
        let out = (base..base + parts.len() as u32).collect();
        self.slots.extend(parts);
        out
    }

    fn bind(&self, ty: &VTy, slot: u32, mutable: bool) -> Bind {
        match ty {
            VTy::Scalar(t) => Bind::Val(slot, *t, mutable),
            VTy::Slice(t) => Bind::Arr(slot, *t),
            VTy::Enum(e) => Bind::Enum(e.clone(), slot, mutable),
        }
    }

    fn variant(&self, line: u32, e: &str, variant: &str) -> Res<(i128, u32, Vec<Slot>)> {
        let Some(variants) = self.enums.get(e) else { return err(line, format!("unknown enum {e}")) };
        let mut offset = 1;
        for (tag, (name, fields)) in variants.iter().enumerate() {
            if name == variant {
                return Ok((tag as i128, offset, fields.clone()));
            }
            offset += fields.len() as u32;
        }
        err(line, format!("{e} has no variant {variant}"))
    }

    fn arms(&self, line: u32, e: &str, pats: &[&Pattern]) -> Res<()> {
        for (name, _) in &self.enums[e] {
            let n = pats.iter().filter(|p| p.variant == *name).count();
            if n != 1 {
                return err(line, format!("{e}::{name} must be matched exactly once"));
            }
        }
        if pats.len() != self.enums[e].len() {
            return err(line, format!("match on {e} has unknown variants"));
        }
        for p in pats {
            let (_, _, fields) = self.variant(line, e, &p.variant)?;
            if fields.len() != p.binds.len() {
                return err(line, format!("{} has {} fields", p.variant, fields.len()));
            }
        }
        Ok(())
    }

    fn spec(&mut self, d: &SpecDef) -> Res<()> {
        self.fresh_name(d.line, &d.name)?;
        let mut scope = Scope::new();
        let mut params = vec![];
        for (i, (name, ty)) in d.params.iter().enumerate() {
            let i = i as u32;
            let (kind, bind) = match ty {
                Type::Name(t, None) if t == "int" => (Kind::Int, Bind::Term(Term::Var(i))),
                Type::Slice(false, t, _) => {
                    let t = self.machine(d.line, t)?;
                    (Kind::Arr(t), Bind::Arr(i, t))
                }
                _ => return err(d.line, "spec fn parameters are nat or &[T]"),
            };
            params.push(kind);
            if scope.insert(name.clone(), bind).is_some() {
                return err(d.line, format!("duplicate parameter {name}"));
            }
        }
        match d.result.as_str() {
            "bool" => {
                let body = self.formula(&scope, &d.body)?;
                self.preds.insert(d.name.clone(), self.module.preds.len() as u32);
                self.module.preds.push(Pred { name: d.name.clone(), params, body });
            }
            "int" => {
                let index = self.module.specs.len() as u32;
                self.specs.insert(d.name.clone(), index);
                self.module.specs.push(SpecFn {
                    name: d.name.clone(),
                    params,
                    measure: None,
                    body: Tree::Leaf(lit(0)),
                });
                let measure = d.measure.as_ref().map(|m| self.term(&scope, m)).transpose()?;
                let body = self.tree(&scope, &d.body)?;
                let spec = &mut self.module.specs[index as usize];
                spec.measure = measure;
                spec.body = body;
            }
            _ => return err(d.line, "spec fn returns nat or bool"),
        }
        Ok(())
    }

    fn tree(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Tree> {
        Ok(match &e.kind {
            ExprKind::If(c, a, b) => Tree::If(
                self.formula(scope, c)?,
                Box::new(self.tree(scope, a)?),
                Box::new(self.tree(scope, b)?),
            ),
            _ => Tree::Leaf(self.term(scope, e)?),
        })
    }

    fn array(&self, scope: &Scope, e: &ast::Expr) -> Res<(u32, Ty)> {
        let (name, base) = match &e.kind {
            ExprKind::Var(x) | ExprKind::Part(x, _, _) => (x, 0),
            ExprKind::Old(x) => (x, OLD),
            _ => return err(e.line, "expected a slice name"),
        };
        match scope.get(name) {
            Some(Bind::Arr(slot, ty)) => Ok((base + slot, *ty)),
            _ => err(e.line, format!("{name} is not a slice")),
        }
    }

    fn is_bool(&self, scope: &Scope, e: &ast::Expr) -> bool {
        match &e.kind {
            ExprKind::Bool(_) | ExprKind::Not(_) | ExprKind::Quant(..) => true,
            ExprKind::Bin(op, ..) => !["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>"].contains(op),
            ExprKind::Var(x) => matches!(scope.get(x), Some(Bind::Val(_, BOOL, _))),
            ExprKind::Index(a, _) => matches!(self.array(scope, a), Ok((_, BOOL))),
            ExprKind::Call(f, _) => self.preds.contains_key(f),
            ExprKind::If(_, a, _) => self.is_bool(scope, a),
            ExprKind::Match(..) => true,
            _ => false,
        }
    }

    fn raw(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Term> {
        Ok(match &e.kind {
            ExprKind::Num(n) => lit(*n),
            ExprKind::Var(x) => match scope.get(x) {
                Some(Bind::Val(slot, _, _)) => Term::Var(*slot),
                Some(Bind::Term(t)) => t.clone(),
                _ => return err(e.line, format!("{x} is not a number here")),
            },
            ExprKind::Len(a) => Term::Len(self.array(scope, a)?.0),
            ExprKind::Index(a, i) => {
                let (a, _) = self.array(scope, a)?;
                Term::Sel(a, Box::new(self.term(scope, i)?))
            }
            ExprKind::Neg(a) => mul(lit(-1), self.term(scope, a)?),
            ExprKind::Cast(a, ty) if ty == "int" => self.term(scope, a)?,
            ExprKind::Cast(..) => return err(e.line, "only `as nat` is allowed in specifications"),
            ExprKind::Bin(op, a, b) => {
                let a = self.term(scope, a)?;
                let b = self.term(scope, b)?;
                match (*op, &b) {
                    ("+", _) => add(a, b),
                    ("-", _) => sub(a, b),
                    ("*", _) => mul(a, b),
                    ("/", Term::Lit(k)) if *k > 0 => Term::Div(Box::new(a), *k),
                    ("%", Term::Lit(k)) if *k > 0 => Term::Mod(Box::new(a), *k),
                    ("/" | "%", _) if self.typing => add(a, b),
                    ("/" | "%", _) => return err(e.line, "divisor must be a positive literal"),
                    ("&" | "|" | "^" | "<<" | ">>", _) if self.typing => add(a, b),
                    _ => return err(e.line, "expected a number"),
                }
            }
            ExprKind::Call(f, args) => {
                let Some(&index) = self.specs.get(f) else {
                    return err(e.line, format!("{f} is not a spec fn returning nat"));
                };
                let params = self.module.specs[index as usize].params.clone();
                if params.len() != args.len() {
                    return err(e.line, format!("{f} takes {} arguments", params.len()));
                }
                let mut out = vec![];
                for (k, a) in params.iter().zip(args) {
                    out.push(match k {
                        Kind::Int => Arg::Int(self.term(scope, a)?),
                        Kind::Arr(_) => Arg::Arr(self.array(scope, a)?.0),
                    });
                }
                Term::App(index, out)
            }
            ExprKind::If(..) => return err(e.line, "numeric `if` is allowed only as a spec fn body"),
            _ => return err(e.line, "expected a number in this specification"),
        })
    }

    fn term(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Term> {
        if self.is_bool(scope, e) {
            return err(e.line, "expected a number, found a bool");
        }
        self.raw(scope, e)
    }

    fn formula(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Formula> {
        let f = self.open_formula(scope, e)?;
        if self.binders == 0 {
            return f.subst(&Close, 0);
        }
        Ok(f)
    }

    fn open_formula(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Formula> {
        Ok(match &e.kind {
            ExprKind::Bool(true) => Formula::True,
            ExprKind::Bool(false) => Formula::False,
            ExprKind::Var(_) | ExprKind::Index(..) if self.is_bool(scope, e) => {
                eq(self.raw(scope, e)?, lit(1))
            }
            ExprKind::Not(a) => not(self.open_formula(scope, a)?),
            ExprKind::Bin(op, a, b) => {
                let logical = match *op {
                    "&&" | "||" | "==>" | "<==>" => true,
                    "==" | "!=" => self.is_bool(scope, a),
                    _ => false,
                };
                if logical {
                    let a = self.open_formula(scope, a)?;
                    let b = self.open_formula(scope, b)?;
                    let iff = |a: Formula, b: Formula| and(imp(a.clone(), b.clone()), imp(b, a));
                    return Ok(match *op {
                        "&&" => and(a, b),
                        "||" => or(a, b),
                        "==>" => imp(a, b),
                        "!=" => not(iff(a, b)),
                        _ => iff(a, b),
                    });
                }
                let a = self.term(scope, a)?;
                let b = self.term(scope, b)?;
                match *op {
                    "==" => eq(a, b),
                    "!=" => not(eq(a, b)),
                    "<" => lt(a, b),
                    "<=" => le(a, b),
                    ">" => lt(b, a),
                    ">=" => le(b, a),
                    _ => return err(e.line, "expected a condition, found a number"),
                }
            }
            ExprKind::If(c, a, b) => {
                let c = self.open_formula(scope, c)?;
                let a = self.open_formula(scope, a)?;
                let b = self.open_formula(scope, b)?;
                and(imp(c.clone(), a), imp(not(c), b))
            }
            ExprKind::Quant(universal, x, lo, hi, body) => {
                let lo = self.term(scope, lo)?;
                let hi = self.term(scope, hi)?;
                let v = Term::Var(BINDER + self.binders);
                let mut inner = scope.clone();
                inner.insert(x.clone(), Bind::Term(v.clone()));
                self.binders += 1;
                let body = self.open_formula(&inner, body);
                self.binders -= 1;
                let range = and(le(lo, v.clone()), lt(v, hi));
                match universal {
                    true => Formula::All(Box::new(imp(range, body?))),
                    false => Formula::Ex(Box::new(and(range, body?))),
                }
            }
            ExprKind::Match(s, arms) => {
                let ExprKind::Var(x) = &s.kind else { return err(e.line, "match needs a variable here") };
                let Some(Bind::Enum(name, base, _)) = scope.get(x).cloned() else {
                    return err(e.line, format!("{x} is not an enum"));
                };
                self.arms(e.line, &name, &arms.iter().map(|a| &a.0).collect::<Vec<_>>())?;
                let mut out = Formula::True;
                for (pat, body) in arms {
                    let (tag, offset, fields) = self.variant(e.line, &name, &pat.variant)?;
                    let mut inner = scope.clone();
                    for (i, (b, ty)) in pat.binds.iter().zip(&fields).enumerate() {
                        if b != "_" {
                            inner.insert(b.clone(), field_bind(base + offset + i as u32, *ty));
                        }
                    }
                    let body = self.open_formula(&inner, body)?;
                    let arm = imp(eq(Term::Var(base), lit(tag)), body);
                    out = if out == Formula::True { arm } else { and(out, arm) };
                }
                out
            }
            ExprKind::Call(f, args) => {
                let Some(&index) = self.preds.get(f) else {
                    return err(e.line, format!("{f} is not a spec fn returning bool"));
                };
                let params = self.module.preds[index as usize].params.clone();
                if params.len() != args.len() {
                    return err(e.line, format!("{f} takes {} arguments", params.len()));
                }
                let mut out = vec![];
                for (k, a) in params.iter().zip(args) {
                    out.push(match k {
                        Kind::Int => Arg::Int(self.term(scope, a)?),
                        Kind::Arr(want) => {
                            let (slot, ty) = self.array(scope, a)?;
                            if ty != *want {
                                return err(e.line, "slice element type does not match");
                            }
                            Arg::Arr(slot)
                        }
                    });
                }
                Formula::Pred(index, out)
            }
            _ => return err(e.line, "expected a condition"),
        })
    }

    fn formulas(&mut self, scope: &Scope, es: &[ast::Expr]) -> Res<Vec<Formula>> {
        es.iter().map(|e| self.formula(scope, e)).collect()
    }

    fn function(&mut self, d: &FnDef) -> Res<()> {
        self.fresh_name(d.line, &d.name)?;
        self.slots = vec![];
        self.ghost = d.ghost;
        self.labels = d.names.iter().map(|n| n.0.clone()).collect();
        let mut scope = Scope::new();
        let mut lives: Vec<Option<String>> = vec![];
        let mut regions: Vec<u32> = vec![];
        for (name, ty) in &d.params {
            let slot = self.slots.len() as u32;
            let (kind, bind) = match ty {
                Type::Name(_, Some(_)) => return err(d.line, "unexpected lifetime"),
                Type::Name(t, None) => {
                    regions.push(0);
                    let t = if d.ghost { self.scalar(d.line, t)? } else { self.machine(d.line, t)? };
                    (Slot::Int(t), Bind::Val(slot, t, false))
                }
                Type::Slice(unique, t, life) => {
                    let known = life.is_some().then(|| lives.iter().position(|l| l == life)).flatten();
                    regions.push(known.unwrap_or(lives.len()) as u32);
                    if known.is_none() {
                        lives.push(life.clone());
                    }
                    let t = self.machine(d.line, t)?;
                    let kind = if *unique { Slot::MutSlice(t) } else { Slot::Slice(t) };
                    (kind, Bind::Arr(slot, t))
                }
            };
            self.slots.push((name.clone(), kind));
            if scope.insert(name.clone(), bind).is_some() {
                return err(d.line, format!("duplicate parameter {name}"));
            }
        }
        let params = self.slots.len() as u32;
        let requires = self.formulas(&scope, &d.requires)?;
        let measure = d.measure.as_ref().map(|m| self.term(&scope, m)).transpose()?;
        let mut post = scope.clone();
        let mut result = None;
        if let Some((name, ty)) = &d.result {
            let (ty, life) = match ty {
                Type::Name(t, life) => (self.value_type(d.line, t)?, life),
                Type::Slice(false, t, life) => (VTy::Slice(self.machine(d.line, t)?), life),
                Type::Slice(true, ..) => return err(d.line, "a mutable slice cannot be returned"),
            };
            let region = match (self.borrows(&ty), life) {
                (false, None) => 0,
                (false, Some(_)) => return err(d.line, "unexpected lifetime"),
                (true, None) if lives.len() == 1 => 0,
                (true, None) => return err(d.line, "the returned slice needs a lifetime"),
                (true, Some(_)) => match lives.iter().position(|l| l == life) {
                    Some(r) => r as u32,
                    None => return err(d.line, "no parameter has the lifetime of the result"),
                },
            };
            let slots = self.alloc(name, &ty);
            regions.extend(slots.iter().map(|_| region));
            if post.insert(name.clone(), self.bind(&ty, slots[0], false)).is_some() {
                return err(d.line, format!("result name {name} is already a parameter"));
            }
            result = Some(ty);
        }
        let results = self.slots.len() as u32 - params;
        let ensures = self.formulas(&post, &d.ensures)?;
        let returns = match &result {
            Some(VTy::Enum(e)) => self.module.enums.iter().position(|x| x.name == *e).map(|i| i as u32),
            _ => None,
        };
        let index = self.module.funcs.len() as u32;
        self.funcs.insert(d.name.clone(), index);
        self.results.push(result.clone());
        self.quiet.push(d.result.as_ref().is_some_and(|(x, _)| x == "pel__r"));
        self.module.funcs.push(Func {
            name: d.name.clone(),
            line: d.line,
            public: d.public,
            ghost: d.ghost,
            slots: self.slots.clone(),
            params,
            results,
            regions,
            returns,
            requires,
            ensures,
            measure,
            body: Body::Trusted,
        });
        if let Some(body) = &d.body {
            let body = self.block(&scope, body, &result)?;
            let func = &mut self.module.funcs[index as usize];
            func.body = Body::Code(body);
            func.slots = std::mem::take(&mut self.slots);
        }
        Ok(())
    }

    fn expr(&mut self, scope: &Scope, e: &ast::Expr, want: Option<Ty>) -> Res<(Expr, Ty)> {
        Ok(match &e.kind {
            ExprKind::Num(n) => match want {
                Some(ty) if ty != BOOL => (Expr::Lit(*n), ty),
                _ => return err(e.line, "number needs a type annotation"),
            },
            ExprKind::Bool(b) => (Expr::Lit(*b as i128), BOOL),
            ExprKind::Neg(a) => match &a.kind {
                ExprKind::Num(n) => {
                    let Some(ty) = want else { return err(e.line, "number needs a type annotation") };
                    (Expr::Lit(-n), ty)
                }
                _ => {
                    let (a, ty) = self.expr(scope, a, want)?;
                    (Expr::Bin(ty, Op::Sub, Box::new(Expr::Lit(0)), Box::new(a)), ty)
                }
            },
            ExprKind::Var(x) => match scope.get(x) {
                Some(Bind::Val(slot, ty, _)) => (Expr::Var(*slot), *ty),
                Some(_) => return err(e.line, format!("{x} is not a scalar")),
                None => return err(e.line, format!("unknown variable {x}")),
            },
            ExprKind::Len(a) => (Expr::Len(self.array(scope, a)?.0), self.size()),
            ExprKind::Index(a, i) => {
                let (a, ty) = self.array(scope, a)?;
                let (i, it) = self.expr(scope, i, Some(self.size()))?;
                if it != self.size() {
                    return err(e.line, "index must be usize");
                }
                (Expr::Get(a, Box::new(i)), ty)
            }
            ExprKind::Cast(a, ty) => {
                let ty = self.machine(e.line, ty.trim_end_matches('!'))?;
                let (a, from) = self.expr(scope, a, Some(ty))?;
                if from == BOOL || ty == BOOL {
                    return err(e.line, "bool cannot be cast");
                }
                (Expr::Cast(ty, Box::new(a)), ty)
            }
            ExprKind::Bin(op, a, b) => {
                let op = match *op {
                    "+" => Op::Add,
                    "-" => Op::Sub,
                    "*" => Op::Mul,
                    "/" => Op::Div,
                    "%" => Op::Mod,
                    "&" | "|" | "^" | "<<" | ">>" if self.typing => Op::Add,
                    _ => return err(e.line, "expected a number"),
                };
                let (a, b, ty) = self.pair(scope, e.line, a, b, want)?;
                if ty == BOOL {
                    return err(e.line, "arithmetic on bool");
                }
                (Expr::Bin(ty, op, Box::new(a), Box::new(b)), ty)
            }
            ExprKind::Call(..) => return err(e.line, "bind the call result with `let` first"),
            _ => return err(e.line, "this expression is not allowed in executable code"),
        })
    }

    fn pair(
        &mut self,
        scope: &Scope,
        line: u32,
        a: &ast::Expr,
        b: &ast::Expr,
        want: Option<Ty>,
    ) -> Res<(Expr, Expr, Ty)> {
        fn bare(e: &ast::Expr) -> bool {
            match &e.kind {
                ExprKind::Num(_) => true,
                ExprKind::Neg(a) => bare(a),
                ExprKind::Bin(_, a, b) => bare(a) && bare(b),
                _ => false,
            }
        }
        let (x, y, ta, tb);
        if bare(a) {
            (y, tb) = self.expr(scope, b, want)?;
            (x, ta) = self.expr(scope, a, Some(tb))?;
        } else {
            (x, ta) = self.expr(scope, a, want)?;
            (y, tb) = self.expr(scope, b, Some(ta))?;
        }
        if ta != tb {
            return err(line, format!("operand types differ: {ta:?} and {tb:?}"));
        }
        Ok((x, y, ta))
    }

    fn cond(&mut self, scope: &Scope, e: &ast::Expr) -> Res<Cond> {
        Ok(match &e.kind {
            ExprKind::Bool(b) => Cond::Const(*b),
            ExprKind::Not(a) => Cond::Not(Box::new(self.cond(scope, a)?)),
            ExprKind::Bin("&&", a, b) => {
                Cond::And(Box::new(self.cond(scope, a)?), Box::new(self.cond(scope, b)?))
            }
            ExprKind::Bin("||", a, b) => {
                Cond::Or(Box::new(self.cond(scope, a)?), Box::new(self.cond(scope, b)?))
            }
            ExprKind::Bin(op @ ("==" | "!=" | "<" | "<=" | ">" | ">="), a, b) => {
                let (a, b, ty) = self.pair(scope, e.line, a, b, None)?;
                match *op {
                    "==" => Cond::Cmp(ty, Rel::Eq, a, b),
                    "!=" => Cond::Cmp(ty, Rel::Ne, a, b),
                    "<" => Cond::Cmp(ty, Rel::Lt, a, b),
                    "<=" => Cond::Cmp(ty, Rel::Le, a, b),
                    ">" => Cond::Cmp(ty, Rel::Lt, b, a),
                    _ => Cond::Cmp(ty, Rel::Le, b, a),
                }
            }
            _ => {
                let (x, ty) = self.expr(scope, e, None)?;
                if ty != BOOL {
                    return err(e.line, "expected a condition");
                }
                Cond::Cmp(BOOL, Rel::Eq, x, Expr::Lit(1))
            }
        })
    }

    fn branch_cond(&mut self, scope: &Scope, e: &ast::Expr, out: &mut Vec<core::Stmt>) -> Res<Cond> {
        match &e.kind {
            ExprKind::Call(..) => match self.value(scope, e, None, out)? {
                (parts, VTy::Scalar(BOOL)) => match &parts[..] {
                    [CallArg::Val(x)] => Ok(Cond::Cmp(BOOL, Rel::Eq, x.clone(), Expr::Lit(1))),
                    _ => err(e.line, "expected a condition"),
                },
                _ => err(e.line, "expected a condition"),
            },
            ExprKind::Not(a) => Ok(Cond::Not(Box::new(self.branch_cond(scope, a, out)?))),
            _ => self.cond(scope, e),
        }
    }

    fn value(
        &mut self,
        scope: &Scope,
        e: &ast::Expr,
        want: Option<&VTy>,
        out: &mut Vec<core::Stmt>,
    ) -> Res<(Vec<CallArg>, VTy)> {
        let line = e.line;
        match &e.kind {
            ExprKind::Make(name, variant, args) => {
                let (tag, offset, fields) = self.variant(line, name, variant)?;
                if fields.len() != args.len() {
                    return err(line, format!("{variant} has {} fields", fields.len()));
                }
                let ty = VTy::Enum(name.clone());
                let mut parts = vec![CallArg::Val(Expr::Lit(tag))];
                for (n, (_, slot)) in self.layout("", &ty).into_iter().enumerate().skip(1) {
                    let given = n.checked_sub(offset as usize).and_then(|i| args.get(i));
                    let (part, got) = match (slot, given) {
                        (Slot::Int(t), None) => (CallArg::Val(Expr::Lit(0)), VTy::Scalar(t)),
                        (Slot::Int(t), Some(a)) => {
                            let (x, got) = self.expr(scope, a, Some(t))?;
                            (CallArg::Val(x), VTy::Scalar(got))
                        }
                        (Slot::Slice(t) | Slot::MutSlice(t), None) => {
                            let tmp = self.alloc("empty", &VTy::Slice(t))[0];
                            out.push(core::Stmt { line, kind: core::StmtKind::SetView(tmp, View::Empty) });
                            (CallArg::Arr(tmp), VTy::Slice(t))
                        }
                        (Slot::Slice(_) | Slot::MutSlice(_), Some(a)) => {
                            let (mut x, got) = self.value(scope, a, None, out)?;
                            (x.remove(0), got)
                        }
                    };
                    let want = match slot {
                        Slot::Int(t) => VTy::Scalar(t),
                        Slot::Slice(t) | Slot::MutSlice(t) => VTy::Slice(t),
                    };
                    if got != want {
                        return err(line, format!("a field of {variant} has the wrong type"));
                    }
                    parts.push(part);
                }
                Ok((parts, ty))
            }
            ExprKind::Call(f, args) => {
                let (index, args) = self.call(scope, line, f, args)?;
                let Some(ty) = self.results[index as usize].clone() else {
                    return err(line, format!("{f} returns nothing"));
                };
                let slots = self.alloc("tmp", &ty);
                out.push(core::Stmt { line, kind: core::StmtKind::Call(slots.clone(), index, args) });
                Ok((self.parts(&slots), ty))
            }
            ExprKind::Var(x) if matches!(scope.get(x), Some(Bind::Enum(..))) => {
                let Some(Bind::Enum(name, base, _)) = scope.get(x) else { unreachable!() };
                let ty = VTy::Enum(name.clone());
                let n = self.layout("", &ty).len() as u32;
                Ok((self.parts(&(*base..base + n).collect::<Vec<_>>()), ty))
            }
            ExprKind::Var(x) if matches!(scope.get(x), Some(Bind::Arr(..))) => {
                let (slot, ty) = self.array(scope, e)?;
                Ok((vec![CallArg::Arr(slot)], VTy::Slice(ty)))
            }
            ExprKind::Part(x, lo, hi) => {
                let source = ast::Expr { line, kind: ExprKind::Var(x.clone()) };
                let (slot, ty) = self.array(scope, &source)?;
                let (lo, a) = self.expr(scope, lo, Some(self.size()))?;
                let (hi, b) = self.expr(scope, hi, Some(self.size()))?;
                if a != self.size() || b != self.size() {
                    return err(line, "slice range must be usize");
                }
                let tmp = self.alloc("part", &VTy::Slice(ty))[0];
                let view = View::Part(slot, lo, hi);
                out.push(core::Stmt { line, kind: core::StmtKind::SetView(tmp, view) });
                Ok((vec![CallArg::Arr(tmp)], VTy::Slice(ty)))
            }
            ExprKind::Not(_) | ExprKind::Bin(..) if self.is_bool(scope, e) => {
                let c = self.cond(scope, e)?;
                let tmp = self.alloc("tmp", &VTy::Scalar(BOOL))[0];
                let set = |n| vec![core::Stmt { line, kind: core::StmtKind::Set(tmp, Expr::Lit(n)) }];
                out.push(core::Stmt { line, kind: core::StmtKind::If(c, set(1), set(0)) });
                Ok((vec![CallArg::Val(Expr::Var(tmp))], VTy::Scalar(BOOL)))
            }
            _ => {
                let want = match want {
                    Some(VTy::Scalar(t)) => Some(*t),
                    _ => None,
                };
                let (x, ty) = self.expr(scope, e, want)?;
                Ok((vec![CallArg::Val(x)], VTy::Scalar(ty)))
            }
        }
    }

    fn parts(&self, slots: &[u32]) -> Vec<CallArg> {
        let part = |s: &u32| match self.slots[*s as usize].1 {
            Slot::Int(_) => CallArg::Val(Expr::Var(*s)),
            _ => CallArg::Arr(*s),
        };
        slots.iter().map(part).collect()
    }

    fn call(
        &mut self,
        scope: &Scope,
        line: u32,
        f: &str,
        args: &[ast::Expr],
    ) -> Res<(u32, Vec<CallArg>)> {
        let Some(&index) = self.funcs.get(f) else { return err(line, format!("unknown function {f}")) };
        let callee = &self.module.funcs[index as usize];
        if callee.ghost {
            return err(line, format!("{f} is a proof fn and has no value"));
        }
        let slots = callee.slots[..callee.params as usize].to_vec();
        if slots.len() != args.len() {
            return err(line, format!("{f} takes {} arguments", slots.len()));
        }
        let mut out = vec![];
        for ((_, slot), a) in slots.iter().zip(args) {
            out.push(match slot {
                Slot::Int(want) => {
                    let (x, got) = self.expr(scope, a, Some(*want))?;
                    if got != *want {
                        return err(a.line, format!("expected {want:?}, found {got:?}"));
                    }
                    CallArg::Val(x)
                }
                _ => CallArg::Arr(self.array(scope, a)?.0),
            });
        }
        Ok((index, out))
    }

    fn block(
        &mut self,
        scope: &Scope,
        body: &[ast::Stmt],
        result: &Option<VTy>,
    ) -> Res<Vec<core::Stmt>> {
        let mut scope = scope.clone();
        let mut out = vec![];
        for s in body {
            let line = s.line;
            let ok = matches!(s.kind, StmtKind::If(..) | StmtKind::Assert(_) | StmtKind::Call(..));
            if self.ghost && !ok {
                return err(line, "a proof fn allows only if, assert and lemma calls");
            }
            let kind = match &s.kind {
                StmtKind::Let(mutable, name, ty, e) => {
                    let want = ty.as_ref().map(|t| self.value_type(line, t)).transpose()?;
                    let (parts, ty) = self.value(&scope, e, want.as_ref(), &mut out)?;
                    if want.is_some_and(|w| w != ty) {
                        return err(line, "type annotation does not match the value");
                    }
                    let slots = self.alloc(name, &ty);
                    for (slot, x) in slots.iter().zip(parts) {
                        out.push(core::Stmt { line, kind: set(*slot, x) });
                    }
                    let bind = self.bind(&ty, slots[0], *mutable);
                    scope.insert(name.clone(), bind);
                    continue;
                }
                StmtKind::Assign(name, e) => {
                    let (base, want) = match scope.get(name) {
                        Some(Bind::Val(slot, ty, true)) => (*slot, VTy::Scalar(*ty)),
                        Some(Bind::Enum(en, slot, true)) => (*slot, VTy::Enum(en.clone())),
                        _ => return err(line, format!("{name} is not a mutable variable")),
                    };
                    let (parts, ty) = self.value(&scope, e, Some(&want), &mut out)?;
                    if ty != want {
                        return err(line, format!("wrong type for {name}"));
                    }
                    for (i, x) in parts.into_iter().enumerate() {
                        out.push(core::Stmt { line, kind: set(base + i as u32, x) });
                    }
                    continue;
                }
                StmtKind::Store(name, i, e) => {
                    let target = ast::Expr { line, kind: ExprKind::Var(name.clone()) };
                    let (a, want) = self.array(&scope, &target)?;
                    let (i, it) = self.expr(&scope, i, Some(self.size()))?;
                    let (x, got) = self.expr(&scope, e, Some(want))?;
                    if it != self.size() || got != want {
                        return err(line, "wrong type in slice store");
                    }
                    core::StmtKind::Store(a, i, x)
                }
                StmtKind::If(c, a, b) if self.ghost => {
                    let c = self.formula(&scope, c)?;
                    let a = self.block(&scope, a, result)?;
                    core::StmtKind::GhostIf(c, a, self.block(&scope, b, result)?)
                }
                StmtKind::If(c, a, b) => {
                    let c = self.branch_cond(&scope, c, &mut out)?;
                    let a = self.block(&scope, a, result)?;
                    core::StmtKind::If(c, a, self.block(&scope, b, result)?)
                }
                StmtKind::While(c, invs, m, body) => {
                    let c = self.cond(&scope, c)?;
                    let invs = self.formulas(&scope, invs)?;
                    let m = self.term(&scope, m)?;
                    core::StmtKind::While(c, invs, m, self.block(&scope, body, result)?)
                }
                StmtKind::Match(e, arms) => {
                    let (parts, ty) = self.value(&scope, e, None, &mut out)?;
                    let VTy::Enum(name) = &ty else { return err(line, "match needs an enum") };
                    self.arms(line, name, &arms.iter().map(|a| &a.0).collect::<Vec<_>>())?;
                    let slots = self.alloc("matched", &ty);
                    for (slot, x) in slots.iter().zip(parts) {
                        out.push(core::Stmt { line, kind: set(*slot, x) });
                    }
                    let mut chain: Vec<core::Stmt> = vec![];
                    for (n, (pat, body)) in arms.iter().rev().enumerate() {
                        let (tag, offset, fields) = self.variant(line, name, &pat.variant)?;
                        let mut inner = scope.clone();
                        for (i, (b, ty)) in pat.binds.iter().zip(&fields).enumerate() {
                            if b != "_" {
                                let slot = slots[0] + offset + i as u32;
                                inner.insert(b.clone(), field_bind(slot, *ty));
                            }
                        }
                        let body = self.block(&inner, body, result)?;
                        if n == 0 {
                            chain = body;
                            continue;
                        }
                        let tag_ty = Ty::Tag(arms.len() as u8);
                        let c = Cond::Cmp(tag_ty, Rel::Eq, Expr::Var(slots[0]), Expr::Lit(tag));
                        chain = vec![core::Stmt { line, kind: core::StmtKind::If(c, body, chain) }];
                    }
                    out.extend(chain);
                    continue;
                }
                StmtKind::Return(e) => {
                    let Some(want) = result else { return err(line, "this fn returns nothing") };
                    let (parts, ty) = self.value(&scope, e, Some(want), &mut out)?;
                    if ty != *want {
                        return err(line, "returned value has the wrong type");
                    }
                    core::StmtKind::Return(parts)
                }
                StmtKind::ReturnUnit if result.is_some() => {
                    return err(line, "this fn must return a value")
                }
                StmtKind::ReturnUnit => core::StmtKind::Return(vec![]),
                StmtKind::Assert(e) => core::StmtKind::Assert(self.formula(&scope, e)?),
                StmtKind::Array(name, _, wide) if self.typing => {
                    let t = self.machine(line, if *wide { "u64" } else { "u8" })?;
                    let slot = self.slots.len() as u32;
                    self.slots.push((name.clone(), Slot::MutSlice(t)));
                    scope.insert(name.clone(), Bind::Arr(slot, t));
                    continue;
                }
                StmtKind::Array(..) => return err(line, "a stack array needs pel build"),
                StmtKind::Break if self.typing => continue,
                StmtKind::Break => return err(line, "break needs pel build"),
                StmtKind::Call(f, _) if self.ghost && !self.funcs.contains_key(f) && (self.specs.contains_key(f) || self.preds.contains_key(f) || self.labels.contains(f)) => continue,
                StmtKind::Call(f, args) => {
                    let Some(&index) = self.funcs.get(f) else {
                        return err(line, format!("unknown function {f}"));
                    };
                    let callee = &self.module.funcs[index as usize];
                    if !callee.ghost {
                        let (index, args) = self.call(&scope, line, f, args)?;
                        if self.results[index as usize].is_some() && !self.quiet[index as usize] {
                            return err(line, format!("the result of {f} is unused"));
                        }
                        core::StmtKind::Call(vec![], index, args)
                    } else {
                        let slots = callee.slots[..callee.params as usize].to_vec();
                        if slots.len() != args.len() {
                            return err(line, format!("{f} takes {} arguments", slots.len()));
                        }
                        let mut out = vec![];
                        for ((_, slot), a) in slots.iter().zip(args) {
                            out.push(match slot {
                                Slot::Int(_) => Arg::Int(self.term(&scope, a)?),
                                _ => Arg::Arr(self.array(&scope, a)?.0),
                            });
                        }
                        core::StmtKind::Lemma(index, out)
                    }
                }
            };
            out.push(core::Stmt { line, kind });
        }
        Ok(out)
    }
}
