use crate::syntax::{self as ast, ExprKind, FnDef, Item, Pattern, SpecDef, StmtKind, Type};
use crate::Res;
use crate::ir::{self as core, Body, CallArg, Cond, Expr, Func, Module, Op, Rel, Slot, Ty, View, OLD};
use crate::ir::*;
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
    Sequence(Option<Ty>, Box<Sequence>),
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
    lending: Option<(crate::syntax::own::Pass, usize, String)>,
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

pub fn elaborate(name: &str, items: &[Item]) -> Res<()> {
    run(name, items, false)
}

pub fn check(name: &str, items: &[Item]) -> Res<()> {
    run(name, items, true)
}

fn run(name: &str, items: &[Item], typing: bool) -> Res<()> {
    extend(&mut initial(name, typing), items)
}

fn initial(name: &str, typing: bool) -> Elab {
    let mut el = Elab { typing, ..Elab::default() };
    el.module.name = name.into();
    for name in crate::lower::FLOATS {
        el.specs.insert(name.0.to_string(), el.module.specs.len() as u32);
        el.module.specs.push(SpecFn { name: name.0.to_string(), params: vec![Kind::Int, Kind::Int], measure: None, body: Tree::Leaf(lit(0)) });
    }
    el
}

pub(crate) struct Prefix(Elab);

impl Prefix {
    pub(crate) fn new(items: &[Item]) -> Res<Self> {
        let mut el = initial("module", true);
        extend(&mut el, items)?;
        Ok(Self(el))
    }

    pub(crate) fn check(&mut self, items: &[Item]) -> Res<()> {
        let el = &mut self.0;
        let m = &el.module;
        let (enums, specs, preds, funcs) = (m.enums.len(), m.specs.len(), m.preds.len(), m.funcs.len());
        let (slots, labels) = (std::mem::take(&mut el.slots), std::mem::take(&mut el.labels));
        let (ghost, binders) = (el.ghost, el.binders);
        let result = extend(el, items);
        (el.slots, el.labels, el.ghost, el.binders) = (slots, labels, ghost, binders);
        for d in el.module.enums.drain(enums..) {
            el.enums.remove(&d.name);
        }
        for d in el.module.specs.drain(specs..) {
            el.specs.remove(&d.name);
        }
        for d in el.module.preds.drain(preds..) {
            el.preds.remove(&d.name);
        }
        for d in el.module.funcs.drain(funcs..) {
            el.funcs.remove(&d.name);
        }
        el.results.truncate(funcs);
        el.quiet.truncate(funcs);
        result
    }
}

fn extend(el: &mut Elab, items: &[Item]) -> Res<()> {
    for item in items {
        match item {
            Item::Import(line, name, _) => return err(*line, format!("package {name} is not built yet")),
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
    Ok(())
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
            "[u8]" | "[u64]" if self.typing => {
                let element = self.machine(d.line, &d.result[1..d.result.len()-1])?;
                self.specs.insert(d.name.clone(), self.module.specs.len() as u32);
                self.module.specs.push(SpecFn { name: d.name.clone(), params, measure: None, body: Tree::Sequence(element) });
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
            ExprKind::Var(x) | ExprKind::Part(x, ..) => (x, 0),
            ExprKind::Old(x) => (x, OLD),
            _ => return err(e.line, "expected a slice name"),
        };
        match scope.get(name) {
            Some(Bind::Arr(slot, ty)) => Ok((base + slot, *ty)),
            _ => err(e.line, format!("{name} is not a slice")),
        }
    }

    fn spec_args(&mut self, scope: &Scope, e: &ast::Expr, name: &str, params: &[Kind], args: &[ast::Expr]) -> Res<Vec<Arg>> {
        if params.len() != args.len() {
            return err(e.line, format!("{name} takes {} arguments", params.len()));
        }
        params.iter().zip(args).map(|(kind, a)| match kind {
            Kind::Int => Ok(Arg::Int(self.term(scope, a)?)),
            Kind::Arr(t) if self.ghost && self.typing => self.sequence_arg(scope, a, *t),
            Kind::Arr(t) => {
                let (slot, element) = self.array(scope, a)?;
                if *t != element {
                    return err(a.line, "slice element type does not match");
                }
                Ok(Arg::Arr(slot))
            }
        }).collect()
    }

    fn sequence_arg(&mut self, scope: &Scope, e: &ast::Expr, expected: Ty) -> Res<Arg> {
        let (element, value) = self.sequence(scope, e)?;
        if element.is_some_and(|ty| ty != expected) {
            return err(e.line, "the proof argument must preserve its element type");
        }
        Ok(Arg::Sequence(expected, value))
    }

    fn sequence(&mut self, scope: &Scope, e: &ast::Expr) -> Res<(Option<Ty>, Box<Sequence>)> {
        let mut element = None;
        let mut seq = |this: &mut Self, a| {
            let (next, value) = this.sequence(scope, a)?;
            if let (Some(left), Some(right)) = (element, next) {
                if left != right {
                    return err(e.line, "the sequences must have the same element type");
                }
            }
            element = element.or(next);
            Ok(value)
        };
        let value = match &e.kind {
            ExprKind::Var(name) | ExprKind::Old(name) => {
                if let Some(Bind::Sequence(ty, value)) = scope.get(name) {
                    if matches!(e.kind, ExprKind::Old(_)) {
                        return err(e.line, "a logical let has no entry value");
                    }
                    return Ok((*ty, value.clone()));
                }
                let (slot, ty) = self.array(scope, e)?;
                element = Some(ty);
                Sequence::Read(slot)
            }
            ExprKind::Call(op, args) if op.starts_with('#') => match (op.as_str(), args.as_slice()) {
                ("#nil", []) => Sequence::Empty,
                ("#cat", [a, b]) => Sequence::Concat(seq(self, a)?, seq(self, b)?),
                ("#push", [a, x]) => Sequence::Push(seq(self, a)?, self.term(scope, x)?),
                ("#put", [a, i, x]) => Sequence::Set(seq(self, a)?, self.term(scope, i)?, self.term(scope, x)?),
                ("#sub", [a, lo, hi]) => {
                    if !matches!(a.kind, ExprKind::Var(_) | ExprKind::Old(_)) {
                        return err(a.line, "a proof range needs a named slice");
                    }
                    Sequence::Range(seq(self, a)?, self.term(scope, lo)?, self.term(scope, hi)?)
                }
                _ => return err(e.line, "expected a logical sequence"),
            },
            ExprKind::Call(name, args) => {
                let Some(&index) = self.specs.get(name) else {
                    return err(e.line, format!("{name} is not a spec fn returning a sequence"));
                };
                let spec = &self.module.specs[index as usize];
                let Tree::Sequence(ty) = spec.body else {
                    return err(e.line, format!("{name} does not return a logical sequence"));
                };
                element = Some(ty);
                let params = spec.params.clone();
                Sequence::Apply(index, self.spec_args(scope, e, name, &params, args)?)
            }
            ExprKind::If(c, a, b) => Sequence::If(self.formula(scope, c)?, seq(self, a)?, seq(self, b)?),
            _ => return err(e.line, "expected a logical sequence"),
        };
        Ok((element, Box::new(value)))
    }

    fn is_sequence(&self, scope: &Scope, e: &ast::Expr) -> bool {
        match &e.kind {
            ExprKind::Var(x) | ExprKind::Old(x) => matches!(scope.get(x), Some(Bind::Arr(..) | Bind::Sequence(..))),
            ExprKind::Call(f, _) => matches!(f.as_str(), "#nil" | "#push" | "#put" | "#sub" | "#cat")
                || self.specs.get(f).is_some_and(|i| matches!(self.module.specs[*i as usize].body, Tree::Sequence(_))),
            ExprKind::If(_, a, _) => self.is_sequence(scope, a),
            _ => false,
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
            ExprKind::Len(a) if self.ghost && self.typing => Term::SeqLen(self.sequence(scope, a)?.1),
            ExprKind::Index(a, i) if self.ghost && self.typing => Term::SeqAt(self.sequence(scope, a)?.1, Box::new(self.term(scope, i)?)),
            ExprKind::Len(a) => Term::Len(self.array(scope, a)?.0),
            ExprKind::Index(a, i) => {
                let (a, _) = self.array(scope, a)?;
                Term::Sel(a, Box::new(self.term(scope, i)?))
            }
            ExprKind::Neg(a) => mul(lit(-1), self.term(scope, a)?),
            ExprKind::Cast(a, ty) => match ast::cast_modulus(ty) {
                Some(n) => Term::Mod(Box::new(self.term(scope, a)?), n),
                None if ty == "int" || self.typing => self.term(scope, a)?,
                None => return err(e.line, "expected `as nat`, `as u8`, `as u16` or `as u32` in a specification"),
            },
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
                let spec = &self.module.specs[index as usize];
                if matches!(spec.body, Tree::Sequence(_)) {
                    return err(e.line, format!("{f} returns a logical sequence, expected a number"));
                }
                let params = spec.params.clone();
                Term::App(index, self.spec_args(scope, e, f, &params, args)?)
            }
            ExprKind::If(_, a, b) if self.typing => add(self.term(scope, a)?, self.term(scope, b)?),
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
                Formula::Pred(index, self.spec_args(scope, e, f, &params, args)?)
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
            for reference in &d.call_refs {
                let name = &reference.function;
                let Some(&id) = self.funcs.get(name) else { continue };
                let callee = &self.module.funcs[id as usize];
                let index = reference.index;
                if index < callee.params as usize {
                    use crate::syntax::Passing;
                    reference.check(match callee.slots[index].1 {
                        Slot::MutSlice(_) => Passing::Slice(true),
                        Slot::Slice(_) => Passing::Slice(false),
                        Slot::Int(_) => Passing::Value,
                    })?;
                }
            }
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
            ExprKind::Call(f, args) if args.len() == 2 && crate::lower::FLOATS.iter().any(|n| n.0 == f) => {
                self.expr(scope, &args[0], Some(Ty::U64))?;
                self.expr(scope, &args[1], Some(Ty::U64))?;
                (Expr::Lit(0), Ty::U64)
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
            ExprKind::Call(f, args) if !crate::lower::FLOATS.iter().any(|n| n.0 == f) => {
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
            ExprKind::Part(x, lo, hi, _) => {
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
        for (k, ((slot, _), arg)) in slots.iter().zip(args).enumerate() {
            if !crate::syntax::descriptor::fits_slot(slot, arg, args[..k].last()) {
                return err(line, format!("owner record layout does not match the parameter of {f}"));
            }
        }
        let owner = slots.iter().position(|(n, _)| crate::syntax::own::param_owner(n).is_some());
        let name = crate::syntax::instance::template(f);
        let result = callee.slots.get(callee.params as usize).filter(|_| callee.results > 0).map(|s| s.0.clone()).unwrap_or_default();
        let takes = crate::syntax::own::takes(&result);
        use crate::syntax::loan::Origin;
        let origin = slots.last().and_then(|s| Origin::from_slot(&s.0));
        if origin != args.last().and_then(Origin::from_arg) {
            return err(line, format!("bind the slice returned by {name} with its declared input and permission"));
        }
        use crate::syntax::own::{STATUS, VALUE_STATUS};
        let hidden = usize::from(origin.is_some());
        let tagged = slots.iter().rev().nth(hidden).map(|s| s.0.as_str()).filter(|s| matches!(*s, STATUS | VALUE_STATUS));
        let matched = args.iter().rev().nth(hidden).and_then(|e| crate::syntax::own::result_arg(e, self.lending.is_some()));
        if tagged != matched {
            return err(line, if tagged == Some(VALUE_STATUS) {
                format!("match the scalar Result from {name} or propagate its error")
            } else if matched == Some(VALUE_STATUS) {
                format!("{name} does not return a scalar Result")
            } else if tagged.is_some() {
                format!("match the returned owner and error from {name}")
            } else {
                format!("{name} does not return a Result with an owner")
            });
        }
        if result.starts_with("pel__allocated_") && self.lending.is_none() {
            return err(line, format!("{name} returns an allocation, use with and an else block"));
        }
        let show = |t: &Ty| format!("{t:?}").to_lowercase();
        use crate::syntax::own::Pass;
        let typed = |me: &mut Self, k: usize, b: &str| -> Res<()> {
            if let (Some(a), Some((_, Slot::MutSlice(want)))) = (args.get(k), slots.get(k)) {
                let (_, got) = me.array(scope, a)?;
                if got != *want {
                    return err(line, format!("{b} holds {}, {name} expects {}", show(&got), show(want)));
                }
            }
            Ok(())
        };
        match (self.lending.take(), owner) {
            (Some((Pass::Lend, k, b)), Some(j)) if k == j && !takes => typed(self, k, &b)?,
            (Some((Pass::Move, k, b)), Some(j)) if k == j && takes => typed(self, k, &b)?,
            (Some((Pass::Lend, k, b)), Some(j)) if k == j => return err(line, format!("argument {} of {name} takes the owner by value; pass it with move {b}", k + 1)),
            (Some((Pass::Move, k, b)), Some(j)) if k == j => return err(line, format!("argument {} of {name} borrows the owner; lend it with &mut own {b}", k + 1)),
            (Some((Pass::Receive, k, b)), None) if slots.get(k).is_some_and(|s| result.strip_prefix("pel__allocated_") == Some(&s.0)) => typed(self, k, &b)?,
            (Some((Pass::Receive, _, _)), _) => return err(line, format!("{name} must return an allocation of the supplied arena")),
            (Some((Pass::Make, k, b)), None) if slots.get(k).is_some_and(|s| crate::syntax::own::makes(&result, &s.0)) => typed(self, k, &b)?,
            (Some((Pass::Make, k, b)), _) => return err(line, format!("{name} does not make an owner from argument {}, so own {b}[..] cannot be given to it", k + 1)),
            (Some((Pass::Move, k, b)), _) => return err(line, format!("argument {} of {name} is not own, so {b} cannot be moved into it", k + 1)),
            (Some((Pass::Lend, k, b)), _) => return err(line, format!("argument {} of {name} is not &mut own, so {b} cannot be lent to it", k + 1)),
            (None, Some(j)) => {
                if let (_, Slot::MutSlice(t)) = &slots[j] {
                    return match takes {
                        true => err(line, format!("argument {} of {name} is own [{}], call it with move and an owner", j + 1, show(t))),
                        false => err(line, format!("argument {} of {name} is &mut own [{}], call it with &mut own and an owner", j + 1, show(t))),
                    };
                }
            }
            (None, None) => {}
        }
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
                Slot::Slice(want) | Slot::MutSlice(want) => {
                    let (index, got) = self.array(scope, a)?;
                    if got != *want {
                        return err(a.line, format!("{name} expects a slice of {}, found {}", show(want), show(&got)));
                    }
                    if matches!(slot, Slot::MutSlice(_)) && (matches!(a.kind, ExprKind::Part(_, _, _, false))
                        || !matches!(self.slots.get(index as usize), Some((_, Slot::MutSlice(_))))) {
                        return err(a.line, format!("{name} needs a writable slice"));
                    }
                    CallArg::Arr(index)
                }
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
            let ok = matches!(s.kind, StmtKind::If(..) | StmtKind::Assert(_) | StmtKind::Call(..) | StmtKind::Let(..));
            if self.ghost && !ok {
                return err(line, "a proof fn allows only let, if, assert and lemma calls");
            }
            if let (true, StmtKind::Let(_, name, _, e)) = (self.ghost, &s.kind) {
                let bind = if self.typing && self.is_sequence(&scope, e) {
                    let (ty, value) = self.sequence(&scope, e)?;
                    Bind::Sequence(ty, value)
                } else {
                    Bind::Term(self.term(&scope, e)?)
                };
                scope.insert(name.clone(), bind);
                continue;
            }
            let kind = match &s.kind {
                StmtKind::Let(mutable, name, ty, e) => {
                    let want = ty.as_ref().map(|t| self.value_type(line, t)).transpose()?;
                    self.lending = crate::syntax::own::passed(name).map(|(how, k, b)| (how, k, b.to_owned()));
                    let (parts, ty) = self.value(&scope, e, want.as_ref(), &mut out)?;
                    self.lending = None;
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
                    if !matches!(self.slots[a as usize].1, Slot::MutSlice(_)) {
                        return err(line, format!("cannot write through the read-only slice {name}"));
                    }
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
                        core::StmtKind::Call(vec![], index, args)
                    } else {
                        let slots = callee.slots[..callee.params as usize].to_vec();
                        if slots.len() < args.len() || (slots.len() != args.len() && !self.ghost) {
                            return err(line, format!("{f} takes {} arguments", slots.len()));
                        }
                        let mut out = vec![];
                        for ((_, slot), a) in slots.iter().zip(args) {
                            out.push(match slot {
                                Slot::Int(_) => Arg::Int(self.term(&scope, a)?),
                                Slot::Slice(t) if self.ghost && self.typing => self.sequence_arg(&scope, a, *t)?,
                                Slot::MutSlice(_) => return err(line, "a proof parameter cannot borrow mutably"),
                                Slot::Slice(t) => {
                                    let (slot, ty) = self.array(&scope, a)?;
                                    if ty != *t {
                                        return err(a.line, "slice element type does not match");
                                    }
                                    Arg::Arr(slot)
                                }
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

#[cfg(test)]
mod proof_ranges {
    use crate::{elab, spectype, syntax, Res};

    fn check(source: &str, expr: &str) -> Res<()> {
        let items = syntax::parse(&format!(
            "proof fn part(s: &[u8]) ensures s.len() == s.len() {{}}
             proof fn outer(a: &[{source}], b: &[u8], lo: nat, hi: nat, flag: bool)
                 ensures lo == lo {{ part({expr}); }}"
        ))?;
        elab::check("ranges", &spectype::check(&[], &items)?)
    }

    fn composed(elem: &str, input: &str, expr: &str) -> Res<()> {
        let src = format!(
            "spec fn append(a: &[{elem}], x: nat) -> [{elem}] {{ a.push(x) }}
             proof fn part(s: &[{elem}]) ensures s.len() >= 0 {{}}
             proof fn outer(a: &[{input}], n: nat) ensures n == n {{ part({expr}); }}"
        );
        let items = syntax::parse(&src)?;
        elab::check("composed", &spectype::check(&[], &items)?)
    }

    #[test]
    fn a_sequence_constructed_from_one_scalar_keeps_its_element_width() -> Res<()> {
        for (ty, other) in [("u8", "u64"), ("u64", "u8")] {
            let check = |arg: &str| {
                let items = syntax::parse(&format!(
                    "spec fn singleton(x: nat) -> [{ty}] {{ [].push(x) }}
                     proof fn part(s: &[{ty}]) ensures s.len() >= 0 {{}}
                     proof fn outer(s: &[{arg}], n: nat)
                         requires s == singleton(n)
                         ensures singleton(n).len() == 1, singleton(n)[0] == n
                     {{ part(singleton(n)); }}"
                ))?;
                elab::check("singleton", &spectype::check(&[], &items)?)
            };
            check(ty)?;
            assert!(check(other).is_err());
        }
        Ok(())
    }

    #[test]
    fn composes_logical_sequences_without_changing_width() -> Res<()> {
        for (ty, other) in [("u8", "u64"), ("u64", "u8")] {
            composed(ty, ty, "append(append(a[0..n], n), n).concat([])")?;
            composed(ty, ty, "append(a, append(a, n).len() + append(a, n)[n])")?;
            composed(ty, ty, "if n == 0 { [] } else { append(a.put(0, n), n) }")?;
            for arg in ["append(a, n)", "append([], n).concat(a)", "if n == 0 { [] } else { a }"] {
                let err = composed(ty, other, arg).unwrap_err();
                assert!(err.contains("element type"), "{arg}: {err}");
            }
            for arg in ["append(a)", "append(a, a)", "append(a, n).len()", "append(n, n)", "absent(a)"] {
                assert!(composed(ty, ty, arg).is_err(), "{arg}");
            }
        }
        Ok(())
    }

    #[test]
    fn logical_lets_preserve_the_result_type() -> Res<()> {
        for ty in ["u8", "u64"] {
            let items = syntax::parse(&format!(
                "spec fn next(a: &[u64]) -> [u64] {{ a.push(1) }}
                 proof fn part(s: &[{ty}], n: nat) ensures n == n {{}}
                 proof fn byte_width(s: &[u8]) ensures s.len() >= 0 {{}}
                 proof fn outer(a: &[u64], bytes: &[u8]) ensures a.len() >= 0 {{
                     let b = next(a);
                     if a.len() == 0 {{
                         let b = bytes;
                         byte_width(b);
                     }}
                     part(b, b.len());
                 }}"
            ))?;
            let result = spectype::check(&[], &items).and_then(|i| elab::check("logical", &i));
            assert_eq!(result.is_ok(), ty == "u64", "{result:?}");
        }
        Ok(())
    }

    #[test]
    fn logical_return_types_are_checked_and_cannot_supply_executable_values() -> Res<()> {
        let bad = syntax::parse("spec fn widen(a: &[u8]) -> [u64] { a }")?;
        assert!(spectype::check(&[], &bad).unwrap_err().contains("element type"));
        for arg in ["words(a)", "words(a).len()", "read(words(a))"] {
            let items = syntax::parse(&format!(
                "spec fn words(a: &[u64]) -> [u64] {{ a }}
                 pub fn read(a: &[u64]) -> (r: usize) {{ return a.len(); }}
                 pub fn use_words(a: &[u64]) -> (r: usize) {{ return {arg}; }}"
            ))?;
            assert!(spectype::check(&[], &items).unwrap_err().contains("not in code"), "{arg}");
        }
        Ok(())
    }

    #[test]
    fn preserves_ghost_range_types() -> Res<()> {
        check("u8", "a[lo..hi]")?;
        check("u8", "a[lo..lo]")?;
        for (ty, arg, expected) in [
            ("u64", "a[lo..hi]", "element type"),
            ("u8", "a[flag..hi]", "range start"),
            ("u8", "a[lo..flag]", "range end"),
            ("u8", "a[lo..hi][0..0]", "named slice"),
        ] {
            let err = check(ty, arg).unwrap_err();
            assert!(err.contains(expected), "{arg}: {err}");
        }
        Ok(())
    }

    #[test]
    fn checks_both_operands_of_a_proof_concatenation() -> Res<()> {
        check("u8", "a.concat(b)")?;
        check("u8", "a[lo..hi].concat(b.concat(a))")?;
        for (ty, arg, expected) in [
            ("u64", "b.concat(a)", "element type"),
            ("u64", "a.concat(b)", "element type"),
            ("u64", "a.concat(a)", "element type"),
            ("u8", "a.concat(b[flag..hi])", "range start"),
            ("u8", "b.concat(hi)", "slice"),
        ] {
            let err = check(ty, arg).unwrap_err();
            assert!(err.contains(expected), "{arg}: {err}");
        }
        Ok(())
    }
}
