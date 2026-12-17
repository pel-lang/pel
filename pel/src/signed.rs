use crate::syntax::{Expr, ExprKind as E, FnDef, Item, Stmt, StmtKind as S, Type};
use crate::Res;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

const BIAS: i128 = 1 << 31;
const MODULUS: i128 = 1 << 32;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Signature {
    pub args: Vec<bool>,
    pub returns: bool,
}

impl Signature {
    pub(crate) fn claim(&self, label: &str, outputs: usize) -> String {
        let inputs: Vec<_> = (0..self.args.len()).map(|i| format!("a{i}")).collect();
        let normalized: Vec<_> = inputs
            .iter()
            .zip(&self.args)
            .map(|(n, signed)| {
                if *signed {
                    format!("(MOD {n} {MODULUS})")
                } else {
                    n.clone()
                }
            })
            .collect();
        let raw = inputs.join(" ");
        let low = normalized.join(" ");
        let tail = (0..outputs).map(|i| format!("b{i} ")).collect::<String>() + "v";
        let ensures = format!("pel_main_ensures {raw} {tail}");
        let bound = if self.returns {
            format!(" /\\\n  ({ensures} ==> v < {MODULUS})")
        } else {
            String::new()
        };
        format!(
            "\ntheorem {label}_i32: !{raw} {tail}.\n  \
             (pel_main_requires {raw} <=> pel_main_requires {low}) /\\\n  \
             ({ensures} <=> pel_main_ensures {low} {tail}){bound}\nproof\n  \
             intro; unfold [pel_main_requires_def, pel_main_ensures_def]; simp [mod_mod32]; auto\nqed\n"
        )
    }
}

type Signatures = HashMap<String, Signature>;
type Env = HashSet<String>;

thread_local! {
    static SIGNATURES: RefCell<Signatures> = RefCell::new(HashMap::new());
}

pub(crate) fn reset() {
    SIGNATURES.with(|s| s.borrow_mut().clear());
}

fn no<T>(line: u32, reason: &str) -> Res<T> {
    Err(format!("line {line}: {reason}"))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Narrow {
    Byte,
    Half,
}

impl Narrow {
    fn named(name: &str) -> Option<Self> {
        match name {
            "i8" => Some(Self::Byte),
            "i16" => Some(Self::Half),
            _ => None,
        }
    }

    fn fields(self) -> (&'static str, &'static str, i128) {
        match self {
            Self::Byte => ("i8", "u8", 128),
            Self::Half => ("i16", "u16", 32768),
        }
    }

    fn encode(self, x: Expr, spec: bool) -> Expr {
        let line = x.line;
        let (_, unsigned, half) = self.fields();
        let bits = cast(cast(x, unsigned), "usize");
        let shifted = cast(bin("+", bits, num(line, half)), unsigned);
        let value = bin("+", cast(shifted, "usize"), num(line, BIAS - half));
        if spec { value } else { cast(value, "u32!") }
    }

    fn inferred(e: &Expr, widths: &HashMap<String, Self>) -> Option<Self> {
        match &e.kind {
            E::Var(n) | E::Old(n) => widths.get(n).copied(),
            E::Cast(_, ty) => Self::named(ty),
            E::If(_, a, b) => {
                let width = Self::inferred(a, widths)?;
                (Self::inferred(b, widths) == Some(width)).then_some(width)
            }
            _ => None,
        }
    }

    fn fit(self, value: Expr) -> Expr {
        let (_, _, half) = self.fields();
        let line = value.line;
        bin("&&", bin("<=", num(line, BIAS - half), value.clone()), bin("<", value, num(line, BIAS + half)))
    }
}

fn narrow(t: &Type) -> bool {
    matches!(t, Type::Name(n, _) if Narrow::named(n).is_some())
}

fn scalar(t: &Type) -> bool {
    matches!(t, Type::Name(n, None) if n == "i32")
}

fn plain(t: &mut Type) {
    if scalar(t) {
        *t = Type::Name("u32".to_string(), None);
    }
}

pub(crate) fn note(items: &[Item]) -> Res<()> {
    SIGNATURES.with(|cell| {
        let mut signatures = cell.borrow_mut();
        for item in items {
            let (name, line, args, returns) = match item {
                Item::Fn(f) => (
                    &f.name,
                    f.line,
                    &f.params,
                    f.result.as_ref().is_some_and(|(_, t)| scalar(t)),
                ),
                Item::Spec(d) => (&d.name, d.line, &d.params, d.result == "i32"),
                _ => continue,
            };
            if args.iter().any(|(_,t)| narrow(t)) || match item {
                Item::Fn(f) => f.result.as_ref().is_some_and(|(_,t)| narrow(t)),
                Item::Spec(d) => Narrow::named(&d.result).is_some(),
                _ => false,
            } {
                return no(line,"i8 and i16 are local values, use i32 or unsigned bits at a function boundary");
            }
            let sig = Signature {
                args: args.iter().map(|(_, t)| scalar(t)).collect(),
                returns,
            };
            if !returns && !sig.args.contains(&true) && !signatures.contains_key(name) {
                continue;
            }
            if signatures.get(name).is_some_and(|s| s != &sig) {
                return no(line, &format!("inconsistent i32 signature for {name}"));
            }
            signatures.insert(name.clone(), sig);
        }
        Ok(())
    })
}

fn num(line: u32, value: i128) -> Expr {
    Expr {
        line,
        kind: E::Num(value),
    }
}

fn bin(op: &'static str, a: Expr, b: Expr) -> Expr {
    Expr {
        line: a.line,
        kind: E::Bin(op, Box::new(a), Box::new(b)),
    }
}

fn cast(x: Expr, ty: &str) -> Expr {
    Expr {
        line: x.line,
        kind: E::Cast(Box::new(x), ty.to_string()),
    }
}

fn rotate(x: Expr) -> Expr {
    let line = x.line;
    cast(bin("+", cast(x, "usize"), num(line, BIAS)), "u32")
}

fn literal(e: &Expr) -> Option<i128> {
    match &e.kind {
        E::Num(n) => Some(*n),
        E::Neg(a) => literal(a)?.checked_neg(),
        _ => None,
    }
}

fn sum(a: Option<Expr>, b: Option<Expr>) -> Option<Expr> {
    match (a, b) {
        (Some(a), Some(b)) => Some(bin("+", a, b)),
        (a, b) => a.or(b),
    }
}

struct Difference {
    pos: Option<Expr>,
    neg: Option<Expr>,
    offset: i128,
}

impl Difference {
    fn value(encoded: Expr) -> Self {
        Self {
            pos: Some(encoded),
            neg: None,
            offset: -BIAS,
        }
    }

    fn opposite(self) -> Self {
        Self {
            pos: self.neg,
            neg: self.pos,
            offset: -self.offset,
        }
    }

    fn plus(self, other: Self) -> Self {
        Self {
            pos: sum(self.pos, other.pos),
            neg: sum(self.neg, other.neg),
            offset: self.offset + other.offset,
        }
    }

    fn compare(self, op: &'static str, other: Self, line: u32) -> Expr {
        let delta = self.offset - other.offset;
        let add = |a, b, d| {
            let c = (d > 0).then(|| num(line, d));
            sum(sum(a, b), c).unwrap_or_else(|| num(line, 0))
        };
        bin(
            op,
            add(self.pos, other.neg, delta),
            add(other.pos, self.neg, -delta),
        )
    }
}

struct Pass<'a> {
    signatures: &'a Signatures,
    spec: bool,
    wire: Env,
    result: Option<String>,
    entry: bool,
    checks: Vec<Expr>,
    origins: Vec<(u32, crate::syntax::Check)>,
}

impl Pass<'_> {
    fn signed(&self, e: &Expr, env: &Env) -> bool {
        match &e.kind {
            E::Var(x) | E::Old(x) => env.contains(x),
            E::Call(f, _) => self.signatures.get(f).is_some_and(|s| s.returns),
            E::Cast(_, t) => t == "i32" || Narrow::named(t).is_some(),
            E::Neg(a) => literal(a).is_some() || self.signed(a, env),
            E::Bin("+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | ">>" | "<<", a, b) => {
                self.signed(a, env) || self.signed(b, env)
            }
            E::If(_, a, b) => self.signed(a, env) || self.signed(b, env),
            _ => false,
        }
    }

    fn math(&mut self, e: &Expr, env: &Env) -> Res<Difference> {
        if let Some(n) = literal(e) {
            if !(-(1i128 << 63)..1i128 << 63).contains(&n) {
                return no(
                    e.line,
                    "integer literal in an i32 comparison exceeds 64 signed bits",
                );
            }
            return Ok(Difference {
                pos: None,
                neg: None,
                offset: n,
            });
        }
        Ok(match &e.kind {
            E::Bin("+", a, b) => self.math(a, env)?.plus(self.math(b, env)?),
            E::Bin("-", a, b) => self.math(a, env)?.plus(self.math(b, env)?.opposite()),
            E::Neg(a) => self.math(a, env)?.opposite(),
            _ => Difference::value(self.expr(e, env, true)?),
        })
    }

    fn arithmetic(&mut self, e: &Expr, env: &Env) -> Res<Expr> {
        let line = e.line;
        let n = |v| num(line, v);
        let up = |x| cast(x, "usize");
        let (lhs, rhs, upper, operation) = match &e.kind {
            E::Bin("+", a, b) => {
                let a = self.expr(a, env, true)?;
                let b = self.expr(b, env, true)?;
                let total = bin("+", up(a), up(b));
                let check = bin("<", total.clone(), n(BIAS + MODULUS));
                (total, n(BIAS), check, "addition")
            }
            E::Bin("-", a, b) => {
                let a = bin("+", up(self.expr(a, env, true)?), n(BIAS));
                let b = up(self.expr(b, env, true)?);
                let check = bin("<", a.clone(), bin("+", b.clone(), n(MODULUS)));
                (a, b, check, "subtraction")
            }
            E::Neg(a) => {
                let a = up(self.expr(a, env, true)?);
                let check = bin("<", n(0), a.clone());
                (n(MODULUS), a, check, "negation")
            }
            _ => {
                return no(
                    line,
                    "i32 arithmetic supports addition, subtraction and negation",
                )
            }
        };
        let mut check = bin("&&", bin("<=", rhs.clone(), lhs.clone()), upper);
        check.line = line;
        self.checks.push(check);
        self.origins.push((line, crate::syntax::Check::Signed(operation)));
        Ok(cast(bin("-", lhs, rhs), "u32!"))
    }

    fn args(&mut self, name: &str, args: &[Expr], env: &Env) -> Res<Vec<Expr>> {
        if name == "main" && self.signatures.contains_key(name) {
            return no(
                args.first().map_or(1, |x| x.line),
                "call a separate Pel function inside an i32 entry point",
            );
        }
        let sig = self.signatures.get(name);
        args.iter()
            .enumerate()
            .map(|(i, x)| {
                let want = sig.and_then(|s| s.args.get(i)).copied().unwrap_or(false);
                self.expr(x, env, want)
            })
            .collect()
    }

    fn bits(&self, e: &Expr, env: &Env) -> Option<Expr> {
        if let Some(n) = literal(e).filter(|n| (-BIAS..BIAS).contains(n)) {
            return Some(num(e.line, n.rem_euclid(MODULUS)));
        }
        match &e.kind {
            E::Var(n) if env.contains(n) && self.result.as_ref() == Some(n) => Some(e.clone()),
            E::Var(n) if env.contains(n) && self.wire.contains(n) => Some(cast(e.clone(), "u32")),
            _ => None,
        }
    }

    fn low_source(&mut self, e: &Expr, env: &Env) -> Res<Expr> {
        if let E::Var(n) | E::Old(n) = &e.kind {
            if env.contains(n) && (self.wire.contains(n) || self.result.as_ref() == Some(n)) {
                return Ok(if self.spec { cast(e.clone(), "u32") } else { e.clone() });
            }
        }
        self.expr(e, env, self.signed(e, env))
    }

    fn expr(&mut self, e: &Expr, env: &Env, want: bool) -> Res<Expr> {
        let line = e.line;
        let make = |kind| Expr { line, kind };
        let bx = Box::new;
        if want {
            if let E::Var(n) | E::Old(n) = &e.kind {
                if env.contains(n) && (self.wire.contains(n) || self.result.as_ref() == Some(n)) {
                    return Ok(rotate(cast(e.clone(), "u32")));
                }
            }
            if let Some(n) = literal(e) {
                if !(-BIAS..BIAS).contains(&n) {
                    return no(
                        line,
                        "i32 literal must be between -2147483648 and 2147483647",
                    );
                }
                let v = num(line, BIAS + n);
                return Ok(if self.spec { v } else { cast(v, "u32!") });
            }
            if let E::Cast(src, ty) = &e.kind {
                if let Some(width) = Narrow::named(ty) {
                    let bits = self.low_source(src, env)?;
                    return Ok(width.encode(bits, self.spec));
                }
                if ty == "i32" {
                    if self.signed(src, env) {
                        return self.expr(src, env, true);
                    }
                    return Ok(rotate(cast(self.expr(src, env, false)?, "u32")));
                }
            }
            if matches!(e.kind, E::Bin(..) | E::Neg(_)) {
                if self.spec {
                    return no(
                        line,
                        "use i32 arithmetic on one side of a comparison in a specification",
                    );
                }
                if crate::hoist::has_call(e) {
                    return no(
                        line,
                        "bind the call result with let before signed arithmetic",
                    );
                }
                return self.arithmetic(e, env);
            }
        }
        if matches!(e.kind, E::Var(_) | E::Old(_) | E::Call(..) | E::Cast(..))
            && self.signed(e, env) != want
        {
            return no(
                line,
                "i32 and unsigned values require an explicit conversion",
            );
        }
        if want && !matches!(e.kind, E::Var(_) | E::Old(_) | E::Call(..) | E::If(..)) {
            return no(line, "expected an i32 expression");
        }
        Ok(match &e.kind {
            E::Num(_) | E::Bool(_) | E::Var(_) | E::Old(_) => e.clone(),
            E::Cast(a, t) if self.signed(a, env) => {
                if matches!(t.as_str(), "u8" | "u16") {
                    return Ok(cast(self.low_source(a, env)?, t));
                }
                if t != "u32" {
                    return no(line, "use `as u32` for the two's complement bits of an i32");
                }
                if !self.spec && matches!(&a.kind, E::Var(n) if self.wire.contains(n) && env.contains(n)) {
                    return Ok(cast((**a).clone(), "u32"));
                }
                rotate(self.expr(a, env, true)?)
            }
            E::Cast(a, t) => cast(self.expr(a, env, false)?, t),
            E::Bin(op, a, b) if self.signed(a, env) || self.signed(b, env) => {
                if !matches!(*op, "==" | "!=" | "<" | "<=" | ">" | ">=") {
                    return no(
                        line,
                        "i32 and unsigned values require an explicit conversion",
                    );
                }
                if self.spec {
                    if matches!(*op, "==" | "!=")
                        && self.result.is_some()
                        && [a, b].iter().any(
                            |x| matches!(&x.kind, E::Var(n) if self.result.as_ref() == Some(n)),
                        )
                    {
                        if let (Some(x), Some(y)) = (self.bits(a, env), self.bits(b, env)) {
                            return Ok(bin(op, x, y));
                        }
                    }
                    self.math(a, env)?.compare(op, self.math(b, env)?, line)
                } else {
                    bin(op, self.expr(a, env, true)?, self.expr(b, env, true)?)
                }
            }
            E::Bin(op, a, b) => bin(op, self.expr(a, env, false)?, self.expr(b, env, false)?),
            E::Call(name, args) => make(E::Call(name.clone(), self.args(name, args, env)?)),
            E::Not(x) => make(E::Not(bx(self.expr(x, env, false)?))),
            E::Neg(_) => return no(line, "unary minus requires i32"),
            E::Len(x) => make(E::Len(bx(self.expr(x, env, false)?))),
            E::Index(x, i) => make(E::Index(
                bx(self.expr(x, env, false)?),
                bx(self.expr(i, env, false)?),
            )),
            E::Part(x, a, b, write) => make(E::Part(
                x.clone(),
                bx(self.expr(a, env, false)?),
                bx(self.expr(b, env, false)?),
                *write,
            )),
            E::If(c, a, b) => {
                let c = self.expr(c, env, false)?;
                let before = self.checks.len();
                let a = self.expr(a, env, want)?;
                let b = self.expr(b, env, want)?;
                if self.checks.len() != before {
                    return no(line, "use separate if branches for checked i32 arithmetic");
                }
                make(E::If(bx(c), bx(a), bx(b)))
            }
            E::Quant(all, x, a, b, body) => {
                let mut nested = env.clone();
                nested.remove(x);
                make(E::Quant(
                    *all,
                    x.clone(),
                    bx(self.expr(a, env, false)?),
                    bx(self.expr(b, env, false)?),
                    bx(self.expr(body, &nested, false)?),
                ))
            }
            E::Make(..) | E::Match(..) => {
                return no(
                    line,
                    "i32 does not support record construction or matching yet",
                )
            }
        })
    }

    fn fact(&self, e: &Expr, env: &Env) -> Res<Expr> {
        Pass {
            signatures: self.signatures,
            spec: true,
            wire: self.wire.clone(),
            result: self.result.clone(),
            entry: self.entry,
            checks: vec![],
            origins: vec![],
        }
        .expr(e, env, false)
    }

    fn block(&mut self, body: &mut Vec<Stmt>, mut env: Env, mut widths: HashMap<String, Narrow>, out: bool) -> Res<()> {
        let outer = self.wire.clone();
        for mut stmt in std::mem::take(body) {
            let line = stmt.line;
            let mut post = None;
            match &mut stmt.kind {
                S::Let(mutable, name, ty, value) => {
                    let target = match ty {
                        Some(t) => Narrow::named(t),
                        None => Narrow::inferred(value, &widths),
                    };
                    if let Some(w) = target {
                        if Narrow::inferred(value, &widths) != target {
                            post = Some((name.clone(), w));
                        }
                        widths.insert(name.clone(), w);
                    } else {
                        widths.remove(name);
                    }
                    let signed = ty
                        .as_ref()
                        .map_or_else(|| self.signed(value, &env), |t| t == "i32" || target.is_some());
                    if signed && !*mutable
                        && matches!(&value.kind, E::Var(n) if self.wire.contains(n) && env.contains(n))
                        && std::env::var("PEL_OPT").as_deref() == Ok("guided")
                    {
                        *ty = Some("usize".into());
                        self.wire.insert(name.clone());
                        env.insert(name.clone());
                    } else {
                        *value = self.expr(value, &env, signed)?;
                        if signed {
                            if ty.is_some() {
                                *ty = Some("u32".to_string());
                            }
                            env.insert(name.clone());
                        } else {
                            env.remove(name);
                        }
                    }
                }
                S::Assign(name, value) => {
                    if let Some(&w) = widths.get(name) {
                        if Narrow::inferred(value, &widths) != Some(w) {
                            post = Some((name.clone(), w));
                        }
                    }
                    *value = self.expr(value, &env, env.contains(name))?;
                }
                S::Store(_, index, value) => {
                    *index = self.expr(index, &env, false)?;
                    *value = self.expr(value, &env, false)?;
                }
                S::Call(name, args) => *args = self.args(name, args, &env)?,
                S::Return(e) if out && self.entry => {
                    let bits = match self.bits(e, &env) {
                        Some(bits) => bits,
                        None => rotate(self.expr(e, &env, true)?),
                    };
                    *e = cast(bits, "usize");
                }
                S::Return(e) => *e = self.expr(e, &env, out)?,
                S::If(test, a, b) => {
                    *test = self.expr(test, &env, false)?;
                    let checks = std::mem::take(&mut self.checks);
                    self.block(a, env.clone(), widths.clone(), out)?;
                    self.block(b, env.clone(), widths.clone(), out)?;
                    self.checks = checks;
                }
                S::While(test, inv, measure, block) => {
                    for e in inv.iter_mut() {
                        *e = self.fact(e, &env)?;
                    }
                    *measure = self.fact(measure, &env)?;
                    *test = self.expr(test, &env, false)?;
                    inv.append(&mut self.checks);
                    self.block(block, env.clone(), widths.clone(), out)?;
                }
                S::Assert(e) => *e = self.fact(e, &env)?,
                S::Array(name, ..) => {
                    widths.remove(name);
                    env.remove(name);
                }
                S::Match(..) => return no(line, "i32 does not support matching yet"),
                S::Break | S::ReturnUnit => {}
            }
            body.extend(self.checks.drain(..).map(|e| Stmt {
                line: e.line,
                kind: S::Assert(e),
            }));
            body.push(stmt);
            if let Some((name, width)) = post {
                self.origins.push((line, crate::syntax::Check::SignedFit(width.fields().0)));
                let value = self.expr(&Expr { line, kind: E::Var(name) }, &env, true)?;
                body.push(Stmt { line, kind: S::Assert(width.fit(value)) });
            }
        }
        self.wire = outer;
        Ok(())
    }

    fn function(&mut self, f: &mut FnDef) -> Res<()> {
        if f.ghost || f.trusted || f.given.is_some() {
            return no(f.line, "i32 needs a compiled function");
        }
        self.entry = f.public && f.name == "main" && self.signatures.contains_key("main");
        let env = parameters(&mut f.params);
        self.wire.clear();
        if self.entry {
            f.signed_abi = self.signatures.get("main").cloned();
            self.wire = env.clone();
            for (x, ty) in &mut f.params {
                if self.wire.contains(x) {
                    *ty = Type::Name("usize".into(), None);
                }
            }
        }
        let mut after = env.clone();
        let mut returns = false;
        if let Some((name, ty)) = &mut f.result {
            returns = scalar(ty);
            if returns {
                after.insert(name.clone());
                if self.entry {
                    *ty = Type::Name("usize".into(), None);
                } else {
                    plain(ty);
                }
            }
        }
        for e in &mut f.requires {
            *e = self.fact(e, &env)?;
        }
        if returns && self.entry {
            self.result = f.result.as_ref().map(|(n, _)| n.clone());
        }
        for e in &mut f.ensures {
            *e = self.fact(e, &after)?;
        }
        if let Some(name) = self.result.as_ref() {
            let result = Expr {
                line: f.line,
                kind: E::Var(name.clone()),
            };
            f.ensures.push(bin("<", result, num(f.line, MODULUS)));
        }
        for e in f.measure.iter_mut().chain(f.within.iter_mut()) {
            *e = self.fact(e, &env)?;
        }
        if let Some((count, size)) = &mut f.reads {
            *count = self.fact(count, &env)?;
            *size = self.fact(size, &env)?;
        }
        for (_, value) in &mut f.free {
            if let Some(e) = value {
                *e = self.fact(e, &after)?;
            }
        }
        self.result = None;
        if let Some(body) = &mut f.body {
            self.block(body, env, HashMap::new(), returns)?;
        }
        f.checks.append(&mut self.origins);
        self.wire.clear();
        self.entry = false;
        Ok(())
    }
}

fn parameters(args: &mut [(String, Type)]) -> Env {
    let mut env = Env::new();
    for (name, ty) in args {
        if scalar(ty) {
            env.insert(name.clone());
            plain(ty);
        }
    }
    env
}

pub(crate) fn checked(e: &Expr) -> bool {
    match &e.kind {
        E::Cast(a, t) if t == "u32!" && matches!(a.kind, E::Bin("-", ..)) => true,
        E::Cast(a, _) | E::Not(a) | E::Neg(a) => checked(a),
        E::Bin(_, a, b) | E::Index(a, b) => checked(a) || checked(b),
        E::If(c, a, b) => checked(c) || checked(a) || checked(b),
        E::Call(_, args) => args.iter().any(checked),
        _ => false,
    }
}

pub(crate) fn lower(
    items: &mut [Item],
    uses: impl Fn(usize, &dyn Fn(&str) -> bool) -> bool,
) -> Res<()> {
    note(items)?;
    SIGNATURES.with(|cell| {
        let signatures = cell.borrow();
        let mut pass = Pass { signatures: &signatures, spec: false, wire: Env::new(), result: None, entry: false, checks: vec![], origins: vec![] };
        for (i, item) in items.iter_mut().enumerate() {
            if !uses(i, &|name| signatures.contains_key(name)) {
                continue;
            }
            match item {
                Item::Fn(f) => pass.function(f)?,
                Item::Spec(d) => {
                    if d.result == "i32" {
                        return no(d.line, "an i32 specification function must return a proposition or a natural number");
                    }
                    let env = parameters(&mut d.params);
                    for (name, ty) in &mut d.params {
                        if env.contains(name) {
                            *ty = Type::Name("int".into(), None);
                        }
                    }
                    d.body = pass.fact(&d.body, &env)?;
                    if let Some(e) = &mut d.measure {
                        *e = pass.fact(e, &env)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    })
}
