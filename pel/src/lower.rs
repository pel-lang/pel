pub const DECODE: &str = "apply load_word { apply dec_by { simp [word_def, encode_def, vencode_def] } { { apply trip_mov >> simp [sext_def] } | { apply trip_addi >> simp [sext_def] } | { apply trip_strx >> simp [sext_def] } | { apply trip_movz >> simp [sext_def] } | { apply trip_add >> simp [sext_def] } | { apply trip_sub >> simp [sext_def] } | { apply trip_udiv >> simp [sext_def] } | { apply trip_andx >> simp [sext_def] } | { apply trip_orr >> simp [sext_def] } | { apply trip_eor >> simp [sext_def] } | { apply trip_mul >> simp [sext_def] } | { apply trip_lsr8 >> simp [sext_def] } | { apply trip_cmp >> simp [sext_def] } | { apply trip_cseteq >> simp [sext_def] } | { apply trip_csetlo >> simp [sext_def] } | { apply trip_ldrb >> simp [sext_def] } | { apply trip_strb >> simp [sext_def] } | { apply trip_subi >> simp [sext_def] } | { apply trip_subsp >> simp [sext_def] } | { apply trip_addsp >> simp [sext_def] } | { apply trip_blr >> simp [sext_def] } | { apply trip_ret >> simp [sext_def] } | { apply trip_vceq >> simp [sext_def] } | { apply trip_vmin >> simp [sext_def] } | { apply trip_vminv >> simp [sext_def] } | { apply trip_vmov >> simp [sext_def] } | { apply trip_vldr1 >> simp [sext_def] } | { apply trip_vldr4 >> simp [sext_def] } | { apply trip_vldr8 >> simp [sext_def] } | { apply trip_vldr16 >> simp [sext_def] } | { apply trip_ldrx >> simp [sext_def] } | { apply trip_adr >> simp [sext_def] } | { apply trip_cbz >> simp [sext_def] } | { apply trip_branch >> simp [sext_def] } | { apply trip_bne >> simp [sext_def] } | { apply trip_blo >> simp [sext_def] } } }";

use crate::syntax::{Expr, ExprKind, FnDef, Item, SpecDef, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;

#[derive(Clone)]
pub(crate) enum Place {
    Slice(usize, String),
    Unique(usize, String),
    Param(usize),
    Local(usize),
    Value(String),
    Truth(usize),
    Logic,
}

pub(crate) type Scope = HashMap<String, Place>;

thread_local! {
    static NAMES: std::cell::RefCell<Vec<(usize, String)>> = const { std::cell::RefCell::new(vec![]) };
    static LOOPS: std::cell::RefCell<Vec<(String, String, Option<(usize, usize)>)>> = const { std::cell::RefCell::new(vec![]) };
    static STOPS: std::cell::RefCell<Vec<Option<usize>>> = const { std::cell::RefCell::new(vec![]) };
}

pub fn take_stops() -> Vec<Option<usize>> {
    STOPS.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

thread_local! {
    static LINES: std::cell::RefCell<Vec<(char, u32)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn note(kind: char, line: u32) {
    LINES.with(|l| l.borrow_mut().push((kind, line)));
}

pub(crate) fn take_lines() -> Vec<(char, u32)> {
    LINES.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub(crate) fn record_loop(own: String, measure: String, ret: Option<(usize, usize)>) {
    LOOPS.with(|l| l.borrow_mut().push((own, measure, ret)));
    STOPS.with(|l| l.borrow_mut().push(None));
}

pub fn take_loops() -> Vec<(String, String, Option<(usize, usize)>)> {
    LOOPS.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub(crate) fn named(reg: usize, name: &str) {
    NAMES.with(|n| n.borrow_mut().push((reg, name.to_string())));
}

pub fn take_names() -> Vec<(usize, String)> {
    NAMES.with(|n| std::mem::take(&mut *n.borrow_mut()))
}

pub(crate) fn no<T>(line: u32, what: &str) -> Res<T> {
    Err(format!("line {line}: {what} cannot be lowered yet"))
}

pub(crate) fn join(parts: &[String], op: &str, empty: &str) -> String {
    match parts {
        [] => empty.into(),
        _ => parts.join(&format!(" {op} ")),
    }
}

pub(crate) fn assertion(e: &Expr, scope: &Scope) -> Res<String> {
    let mut inner = scope.clone();
    for place in inner.values_mut() {
        if let Place::Value(text) = place {
            *place = Place::Value(format!("(aval {text} s l a)"));
        }
    }
    Ok(format!("(Assert (\\s l a. {}))", spec(e, &inner, false)?))
}

pub(crate) fn spec(e: &Expr, scope: &Scope, measure: bool) -> Res<String> {
    let go = |e: &Expr| spec(e, scope, measure);
    Ok(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => n.to_string(),
        ExprKind::Bool(b) => if *b { "T" } else { "F" }.into(),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Local(n)) => format!("(s {n})"),
            Some(Place::Truth(n)) => format!("(s {n} = 1)"),
            Some(Place::Param(_) | Place::Logic) => format!("v_{x}"),
            Some(Place::Value(text)) => text.clone(),
            _ => return no(e.line, x),
        },
        ExprKind::Len(x) => match slice(x, scope)? {
            view => format!("len_{}", view.name),
        },
        ExprKind::Index(x, i) => match slice(x, scope)? {
            view => format!("({} {})", view.text, go(i)?),
        },
        ExprKind::Not(x) => format!("(~{})", go(x)?),
        ExprKind::If(c, x, y) => format!("(if {} then {} else {})", go(c)?, go(x)?, go(y)?),
        ExprKind::Bin("-", x, y) => format!("(DIFF {} {})", go(x)?, go(y)?),
        ExprKind::Bin(op, x, y) => {
            let (x, y) = (go(x)?, go(y)?);
            match *op {
                "+" | "*" | "<" | "<=" | "==>" => format!("({x} {op} {y})"),
                "/" => format!("(DIV {x} {y})"),
                "%" => format!("(MOD {x} {y})"),
                "&" => format!("(BAND {x} {y})"),
                "|" => format!("(BOR {x} {y})"),
                "^" => format!("(BXOR {x} {y})"),
                "<<" => format!("({x} * {})", shift(e.line, &y)?),
                ">>" => format!("(DIV {x} {})", shift(e.line, &y)?),
                ">" => format!("({y} < {x})"),
                ">=" => format!("({y} <= {x})"),
                "==" => format!("({x} = {y})"),
                "!=" => format!("(~({x} = {y}))"),
                "&&" => format!("({x} /\\ {y})"),
                "||" => format!("({x} \\/ {y})"),
                "<==>" => format!("({x} <=> {y})"),
                _ => return no(e.line, &format!("{op} in a specification")),
            }
        }
        ExprKind::Call(f, args) => {
            let mut out = format!("(spec_{f}");
            let mut rest = args.clone();
            if let Some(Place::Slice(at, g)) = scope.get(&format!("#{f}")) {
                if *at >= rest.len() || go(&rest[*at])? != "v_#" {
                    return no(e.line, "a recursive call that does not count down by one");
                }
                rest.remove(*at);
                out = format!("({g} v_#");
            }
            for a in &rest {
                match slice(a, scope) {
                    Ok(view) => out += &format!(" len_{} {}", view.name, view.text),
                    Err(_) => out += &format!(" {}", go(a)?),
                }
            }
            out + ")"
        }
        ExprKind::Quant(all, x, lo, hi, body) => {
            if scope.contains_key(x) {
                return no(e.line, "a quantified name that is already in use");
            }
            let (lo, hi) = (go(lo)?, go(hi)?);
            let mut inner = scope.clone();
            inner.insert(x.clone(), Place::Logic);
            let body = spec(body, &inner, measure)?;
            let (q, op) = if *all { ("!", "==>") } else { ("?", "/\\") };
            format!("({q}v_{x}. ({lo} <= v_{x} /\\ v_{x} < {hi}) {op} {body})")
        }
        _ => return no(e.line, "this specification expression"),
    })
}

pub(crate) struct View {
    pub(crate) name: String,
    pub(crate) slot: usize,
    pub(crate) text: String,
}

pub(crate) fn slice(e: &Expr, scope: &Scope) -> Res<View> {
    let (x, old) = match &e.kind {
        ExprKind::Var(x) => (x, false),
        ExprKind::Old(x) => (x, true),
        _ => return no(e.line, "this slice"),
    };
    match scope.get(x) {
        Some(Place::Slice(n, text) | Place::Unique(n, text)) => {
            let text = if old { format!("v_{x}") } else { text.clone() };
            Ok(View { name: x.clone(), slot: *n, text })
        }
        _ => no(e.line, "this slice"),
    }
}

fn current(e: &Expr, scope: &Scope) -> Res<usize> {
    match &e.kind {
        ExprKind::Var(_) => Ok(slice(e, scope)?.slot),
        _ => no(e.line, "old in code"),
    }
}

fn shift(line: u32, y: &str) -> Res<String> {
    match y.parse::<u32>() {
        Ok(k) if k < 64 => Ok((1u128 << k).to_string()),
        _ => no(line, "a shift by an amount that is not a literal below 64"),
    }
}

fn literal(n: i128) -> String {
    match n {
        0..65536 => format!("(Lit {n})"),
        _ if n % 4096 == 0 => format!("(Times {} (Lit 4096))", literal(n / 4096)),
        _ => format!("(Plus {} (Lit {}))", literal(n - n % 4096), n % 4096),
    }
}

fn power_of_256(mut k: i128) -> bool {
    while k % 256 == 0 {
        k /= 256;
    }
    k == 1
}

fn byte<'a>(e: &'a Expr) -> &'a Expr {
    match &e.kind {
        ExprKind::Cast(x, ty) if ty == "u8" => byte(x),
        ExprKind::Bin("%", x, y) if matches!(y.kind, ExprKind::Num(256)) => byte(x),
        _ => e,
    }
}

pub(crate) fn number(e: &Expr, scope: &Scope) -> Res<String> {
    Ok(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => literal(*n),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Param(n) | Place::Local(n)) => format!("(Var {n})"),
            Some(Place::Value(text)) => text.clone(),
            _ => return no(e.line, x),
        },
        ExprKind::Len(x) => format!("(Len {})", current(x, scope)?),
        ExprKind::Index(x, i) => format!("(Read {} {})", current(x, scope)?, number(i, scope)?),
        ExprKind::Bin("+", x, y) => format!("(Plus {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("*", x, y) => format!("(Times {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("-", x, y) => format!("(Minus {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("/", x, y) => match y.kind {
            ExprKind::Num(k) if k > 0 && power_of_256(k) => {
                let (mut out, mut k) = (number(x, scope)?, k);
                while k % 256 == 0 {
                    out = format!("(Shr8 {out})");
                    k /= 256;
                }
                out
            }
            _ => format!("(Quot {} {})", number(x, scope)?, number(y, scope)?),
        },
        ExprKind::Bin("%", x, y) => format!("(Rem {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("&", x, y) => format!("(Band {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("|", x, y) => format!("(Bor {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin("^", x, y) => format!("(Bxor {} {})", number(x, scope)?, number(y, scope)?),
        ExprKind::Bin(op @ ("<<" | ">>"), x, y) => {
            let ExprKind::Num(k) = y.kind else { return no(e.line, "a shift by an amount that is not a literal") };
            if !(0..64).contains(&k) {
                return no(e.line, "a shift by 64 or more");
            }
            let by = Expr { line: e.line, kind: ExprKind::Num(1i128 << k) };
            let kind = if *op == "<<" { "*" } else { "/" };
            number(&Expr { line: e.line, kind: ExprKind::Bin(kind, x.clone(), Box::new(by)) }, scope)?
        }
        ExprKind::Cast(x, ty) if ty != "u8" => number(x, scope)?,
        _ => return no(e.line, "this expression"),
    })
}

pub(crate) fn test(e: &Expr, scope: &Scope) -> Res<String> {
    let go = |e: &Expr| test(e, scope);
    Ok(match &e.kind {
        ExprKind::Bool(b) => format!("(Equal (Lit 0) (Lit {}))", u8::from(!b)),
        ExprKind::Var(x) => match scope.get(x) {
            Some(Place::Truth(n)) => format!("(Equal (Var {n}) (Lit 1))"),
            _ => return no(e.line, x),
        },
        ExprKind::Not(x) => format!("(Not {})", go(x)?),
        ExprKind::Bin("&&", x, y) => format!("(And {} {})", go(x)?, go(y)?),
        ExprKind::Bin("||", x, y) => format!("(Not (And (Not {}) (Not {})))", go(x)?, go(y)?),
        ExprKind::Bin(op @ ("<" | "<=" | ">" | ">=" | "==" | "!="), x, y) => {
            let (x, y) = (number(x, scope)?, number(y, scope)?);
            match *op {
                "<" => format!("(Less {x} {y})"),
                ">" => format!("(Less {y} {x})"),
                "<=" => format!("(Not (Less {y} {x}))"),
                ">=" => format!("(Not (Less {x} {y}))"),
                "==" => format!("(Equal {x} {y})"),
                _ => format!("(Not (Equal {x} {y}))"),
            }
        }
        _ => return no(e.line, "this condition"),
    })
}

pub(crate) fn fixed(e: &Expr, scope: &Scope) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Bool(_) => true,
        ExprKind::Var(x) => matches!(scope.get(x), Some(Place::Param(_))),
        ExprKind::Len(x) => slice(x, scope).is_ok(),
        ExprKind::Index(x, i) => {
            matches!(&x.kind, ExprKind::Var(x) if matches!(scope.get(x), Some(Place::Slice(..))))
                && fixed(i, scope)
        }
        ExprKind::Not(x) => fixed(x, scope),
        ExprKind::Bin(_, x, y) => fixed(x, scope) && fixed(y, scope),
        _ => false,
    }
}

pub(crate) fn may_return(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::If(_, a, b) => a.iter().chain(b).any(may_return),
        StmtKind::While(_, _, _, body) => body.iter().any(may_return),
        _ => false,
    }
}

pub(crate) fn must_return(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::If(_, a, b) => must_return(a) && must_return(b),
        _ => false,
    })
}

fn steady(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Let(_, _, _, e) => !matches!(e.kind, ExprKind::Call(..)),
        StmtKind::If(_, a, b) => a.iter().chain(b).all(steady),
        StmtKind::Return(_) | StmtKind::Assert(_) => true,
        _ => false,
    }
}

pub(crate) struct Lower<'a> {
    pub(crate) items: &'a [Item],
    pub(crate) depth: usize,
    pub(crate) scope: Scope,
    pub(crate) next: usize,
    pub(crate) result: usize,
    pub(crate) done: Option<usize>,
    pub(crate) truth: bool,
    pub(crate) frame: Vec<String>,
    pub(crate) post: String,
    pub(crate) quick: String,
    pub(crate) peak: usize,
    pub(crate) stops: Vec<usize>,
    pub(crate) nest: usize,
}

pub(crate) fn may_break(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Break => true,
        StmtKind::If(_, a, b) => a.iter().chain(b).any(may_break),
        _ => false,
    }
}

impl Lower<'_> {
    fn enter(&mut self, name: &str, args: &[Expr], line: u32) -> Res<(Scope, Vec<Stmt>)> {
        let found = self.items.iter().find_map(|item| match item {
            Item::Fn(f) if f.name == name && !f.ghost => Some(f),
            _ => None,
        });
        let Some(FnDef { params, body: Some(body), .. }) = found else {
            return no(line, &format!("a call to {name}"));
        };
        if self.depth == 8 || params.len() != args.len() {
            return no(line, &format!("the call to {name}"));
        }
        let mut scope = Scope::new();
        for ((x, ty), arg) in params.iter().zip(args) {
            let place = match ty {
                Type::Slice(..) => match &arg.kind {
                    ExprKind::Var(y) => match self.scope.get(y) {
                        Some(p @ (Place::Slice(..) | Place::Unique(..))) => p.clone(),
                        _ => return no(line, "this slice argument"),
                    },
                    _ => return no(line, "this slice argument"),
                },
                Type::Name(t, None) if limit(t).is_some() => Place::Value(number(arg, &self.scope)?),
                _ => return no(line, &format!("the type of {x}")),
            };
            scope.insert(x.clone(), place);
        }
        self.depth += 1;
        Ok((std::mem::replace(&mut self.scope, scope), body.clone()))
    }

    fn leave(&mut self, scope: Scope) {
        self.scope = scope;
        self.depth -= 1;
    }

    fn value(&mut self, e: &Expr) -> Res<(Vec<String>, String)> {
        let ExprKind::Call(name, args) = &e.kind else {
            return Ok((vec![], number(e, &self.scope)?));
        };
        let (old, body) = self.enter(name, args, e.line)?;
        let mut code = vec![];
        for (i, s) in body.iter().enumerate() {
            match &s.kind {
                StmtKind::Return(e) if i + 1 == body.len() => {
                    let (more, out) = self.value(e)?;
                    code.extend(more);
                    self.leave(old);
                    return Ok((code, out));
                }
                StmtKind::Assert(e) => {
                    note('a', s.line);
                    code.push(assertion(e, &self.scope)?)
                }
                _ if may_return(s) => break,
                _ => {
                    let text = self.stmt(s, &[], &body[i + 1..])?;
                    if !text.is_empty() {
                        code.push(text);
                    }
                }
            }
        }
        no(e.line, &format!("the body of {name}"))
    }

    pub(crate) fn fresh(&mut self, line: u32) -> Res<usize> {
        self.next += 1;
        self.peak = self.peak.max(self.next);
        match self.next {
            11.. => Err(format!("line {line}: there are not enough registers")),
            n => Ok(n - 1),
        }
    }

    fn block(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let Some((first, rest)) = body.split_first() else { return Ok("Skip".into()) };
        if matches!(first.kind, StmtKind::Break) && !rest.is_empty() {
            return no(rest[0].line, "code after break");
        }
        let head = self.stmt(first, known, rest)?;
        if rest.is_empty() || matches!(first.kind, StmtKind::Return(_) | StmtKind::Break) {
            return Ok(if head.is_empty() { "Skip".into() } else { head });
        }
        if head.is_empty() {
            return self.block(rest, known);
        }
        let mut known = known.to_vec();
        if let StmtKind::If(c, yes, other) = &first.kind {
            if must_return(yes) && other.is_empty() && fixed(c, &self.scope) {
                known.push(format!("~{}", spec(c, &self.scope, false)?));
            }
        }
        let tail = self.block(rest, &known)?;
        let mut guards = vec![];
        if let Some(done) = self.done.filter(|_| may_return(first)) {
            guards.push(format!("(Equal (Var {done}) (Lit 0))"));
        }
        if let Some(stop) = self.stops.last().filter(|_| may_break(first)) {
            guards.push(format!("(Equal (Var {stop}) (Lit 0))"));
        }
        Ok(match guards.as_slice() {
            [] => format!("(Seq {head}\n  {tail})"),
            [g] => format!("(Seq {head}\n  (If {g} {tail} Skip))"),
            [g, h] => format!("(Seq {head}\n  (If (And {g} {h}) {tail} Skip))"),
            _ => unreachable!(),
        })
    }

    fn scoped(&mut self, body: &[Stmt], known: &[String]) -> Res<String> {
        let old = self.scope.clone();
        self.nest += 1;
        let out = self.block(body, known);
        self.nest -= 1;
        self.scope = old;
        out
    }

    pub(crate) fn stmt(&mut self, s: &Stmt, known: &[String], rest: &[Stmt]) -> Res<String> {
        let (result, done) = (self.result, self.done);
        Ok(match &s.kind {
            StmtKind::Let(mutable, x, ty, e) => {
                if ty.as_deref().is_some_and(|t| limit(t).is_none()) {
                    return no(s.line, "the type of this local");
                }
                if self.scope.contains_key(x) {
                    return no(s.line, "a name that is already in use");
                }
                let (mut code, value) = self.value(e)?;
                if !mutable && rest.iter().all(steady) {
                    self.scope.insert(x.clone(), Place::Value(value));
                } else {
                    let n = self.fresh(s.line)?;
                    named(n, x);
                    self.scope.insert(x.clone(), Place::Local(n));
                    code.push(format!("(Assign {n} {value})"));
                }
                code.iter().rev().fold(String::new(), |rest, first| match rest.is_empty() {
                    true => first.clone(),
                    false => format!("(Seq {first}\n  {rest})"),
                })
            }
            StmtKind::Assign(x, e) => match self.scope.get(x) {
                Some(Place::Local(n)) => format!("(Assign {n} {})", number(e, &self.scope)?),
                _ => return no(s.line, "this assignment"),
            },
            StmtKind::Assert(e) => {
                note('a', s.line);
                assertion(e, &self.scope)?
            }
            StmtKind::Break => match self.stops.last() {
                Some(stop) => format!("(Assign {stop} (Lit 1))"),
                None => return no(s.line, "a break outside a loop"),
            },
            StmtKind::If(c, yes, other) => {
                let c = test(c, &self.scope)?;
                format!("(If {c}\n  {}\n  {})", self.scoped(yes, known)?, self.scoped(other, known)?)
            }
            StmtKind::While(c, invariants, measure, body) => {
                let cond = test(c, &self.scope)?;
                let breaks = body.iter().any(may_break);
                let after = match breaks {
                    false => None,
                    true if self.nest > 0 || self.depth > 0 => {
                        return no(s.line, "a loop with break that is not at the top of the function");
                    }
                    true => {
                        let saved = (self.scope.clone(), self.next);
                        let tail = self.block(rest, known)?;
                        (self.scope, self.next) = saved;
                        let stop = self.fresh(s.line)?;
                        Some((stop, tail))
                    }
                };
                let mut own: Vec<String> = done.iter().map(|d| format!("s {d} = 0")).collect();
                own.extend(self.stops.iter().chain(after.iter().map(|a| &a.0)).map(|d| format!("s {d} = 0")));
                for e in invariants {
                    own.push(spec(e, &self.scope, false)?);
                }
                let own = join(&own, "/\\", "T");
                let mut facts = self.frame.clone();
                facts.extend(known.iter().cloned());
                let returns = done.filter(|_| body.iter().any(may_return));
                let mut cases = vec![own.clone()];
                if let Some(done) = returns {
                    cases.push(format!("s {done} = 1 /\\ {}", self.post));
                }
                if let Some((stop, tail)) = &after {
                    let quiet = done.map(|d| format!(" /\\ s {d} = 0")).unwrap_or_default();
                    cases.push(format!("s {stop} = 1{quiet} /\\ wp {tail} (\\s l a. {}) s l a", self.quick));
                }
                facts.push(match cases.as_slice() {
                    [one] => one.clone(),
                    _ => format!("({})", cases.join(" \\/\n    ")),
                });
                let mut cond = match returns {
                    Some(done) => format!("(And (Equal (Var {done}) (Lit 0)) {cond})"),
                    None => cond,
                };
                if let Some((stop, _)) = &after {
                    cond = format!("(And (Equal (Var {stop}) (Lit 0)) {cond})");
                }
                let mut measure = spec(measure, &self.scope, true)?;
                let mut whole = vec![own.clone()];
                whole.extend(known.iter().cloned());
                let ret = returns.map(|d| (d, self.result));
                note('l', s.line);
                LOOPS.with(|l| l.borrow_mut().push((join(&whole, "/\\", "T"), measure.clone(), ret)));
                STOPS.with(|l| l.borrow_mut().push(after.as_ref().map(|a| a.0)));
                if let Some(done) = done {
                    measure = format!("(if s {done} = 1 then 0 else {measure} + 1)");
                }
                if let Some((stop, _)) = &after {
                    measure = format!("(if s {stop} = 1 then 0 else {measure} + 1)");
                }
                if let Some((stop, _)) = &after {
                    self.stops.push(*stop);
                }
                let body = self.scoped(body, known);
                if after.is_some() {
                    self.stops.pop();
                }
                let body = body?;
                let text = format!(
                    "(While {cond}\n  (\\s l a. {})\n  (\\s l a. {measure})\n  {body})",
                    facts.join(" /\\\n    ")
                );
                match &after {
                    Some((stop, _)) => format!("(Seq (Assign {stop} (Lit 0)) {text})"),
                    None => text,
                }
            }
            StmtKind::Return(e) => {
                let value = match (self.truth, &e.kind) {
                    (true, ExprKind::Bool(b)) => format!("(Assign {result} (Lit {}))", u8::from(*b)),
                    (true, _) => format!(
                        "(If {} (Assign {result} (Lit 1)) (Assign {result} (Lit 0)))",
                        test(e, &self.scope)?
                    ),
                    (false, _) => format!("(Assign {result} {})", number(e, &self.scope)?),
                };
                match done {
                    Some(done) => format!("(Seq {value} (Assign {done} (Lit 1)))"),
                    None => value,
                }
            }
            StmtKind::Call(name, args) => {
                let (old, body) = self.enter(name, args, s.line)?;
                if body.iter().any(may_return) {
                    return no(s.line, &format!("the body of {name}"));
                }
                let code = self.block(&body, &[])?;
                self.leave(old);
                code
            }
            StmtKind::Store(x, i, e) => match self.scope.get(x) {
                Some(Place::Unique(n, _)) => {
                    format!("(Write {n} {} {})", number(i, &self.scope)?, number(byte(e), &self.scope)?)
                }
                _ => return no(s.line, "this write"),
            },
            _ => return no(s.line, "this statement"),
        })
    }
}

pub(crate) fn limit(ty: &str) -> Option<&'static str> {
    match ty {
        "usize" => Some("WORD"),
        "u32" => Some("4294967296"),
        "u8" => Some("256"),
        _ => None,
    }
}

fn rebuild(e: &Expr, f: &dyn Fn(&Expr) -> Option<Expr>) -> Expr {
    if let Some(done) = f(e) {
        return done;
    }
    let go = |x: &Expr| Box::new(rebuild(x, f));
    let kind = match &e.kind {
        ExprKind::Len(x) => ExprKind::Len(go(x)),
        ExprKind::Index(x, i) => ExprKind::Index(go(x), go(i)),
        ExprKind::Not(x) => ExprKind::Not(go(x)),
        ExprKind::Neg(x) => ExprKind::Neg(go(x)),
        ExprKind::Bin(op, x, y) => ExprKind::Bin(op, go(x), go(y)),
        ExprKind::Cast(x, t) => ExprKind::Cast(go(x), t.clone()),
        ExprKind::Call(g, args) => ExprKind::Call(g.clone(), args.iter().map(|a| rebuild(a, f)).collect()),
        ExprKind::If(c, x, y) => ExprKind::If(go(c), go(x), go(y)),
        ExprKind::Quant(all, x, lo, hi, body) => ExprKind::Quant(*all, x.clone(), go(lo), go(hi), go(body)),
        other => other.clone(),
    };
    Expr { line: e.line, kind }
}

fn less(e: &Expr, n: &str) -> Option<Expr> {
    let var = |x: &str| Expr { line: e.line, kind: ExprKind::Var(x.into()) };
    match &e.kind {
        ExprKind::Var(x) if x == n => Some(var("#")),
        ExprKind::Bin("+", x, y) => match less(y, n) {
            Some(y) => Some(Expr { line: e.line, kind: ExprKind::Bin("+", x.clone(), Box::new(y)) }),
            None => less(x, n).map(|x| Expr { line: e.line, kind: ExprKind::Bin("+", Box::new(x), y.clone()) }),
        },
        _ => None,
    }
}

fn recursive(d: &SpecDef, measure: &Expr) -> Res<String> {
    let ExprKind::Var(n) = &measure.kind else { return no(d.line, "a measure that is not a parameter") };
    let ExprKind::If(c, base, step) = &d.body.kind else { return no(d.line, "a recursive spec fn without if n == 0") };
    let zero = matches!(&c.kind, ExprKind::Bin("==", x, y) if matches!(&x.kind, ExprKind::Var(v) if v == n) && matches!(y.kind, ExprKind::Num(0)));
    if !zero {
        return no(d.line, "a recursive spec fn without if n == 0");
    }
    let name = format!("spec_{}", d.name);
    let (mut scope, mut binders, mut typed, mut args) = (Scope::new(), vec![], vec![], vec![]);
    let mut at = None;
    for (i, (x, ty)) in d.params.iter().enumerate() {
        match ty {
            Type::Slice(false, t, _) if t == "u8" => {
                scope.insert(x.clone(), Place::Slice(0, format!("v_{x}")));
                binders.push(format!("(len_{x}:num) (v_{x}:num -> num)"));
                typed.extend(["num".to_string(), "(num -> num)".to_string()]);
                args.push(format!("len_{x} v_{x}"));
            }
            Type::Name(t, None) if t == "int" && x == n => at = Some(i),
            Type::Name(t, None) if t == "int" => {
                scope.insert(x.clone(), Place::Logic);
                binders.push(format!("(v_{x}:num)"));
                typed.push("num".into());
                args.push(format!("v_{x}"));
            }
            _ => return no(d.line, &format!("the type of {x}")),
        }
    }
    let Some(at) = at else { return no(d.line, "a measure that is not a nat parameter") };
    let result = if d.result == "bool" { "bool" } else { "num" };
    let gty = format!("{} -> {result}", typed.join(" -> "));
    let shift = rebuild(step, &|e| match &e.kind {
        ExprKind::Bin("-", x, y) if matches!(y.kind, ExprKind::Num(1)) => less(x, n),
        _ => None,
    });
    let mut base_scope = scope.clone();
    base_scope.insert(n.clone(), Place::Value("0".into()));
    let a = spec(base, &base_scope, false)?;
    let mut step_scope = scope.clone();
    step_scope.insert(n.clone(), Place::Value("(v_# + 1)".into()));
    step_scope.insert("#".into(), Place::Value("v_#".into()));
    let b = spec(&shift, &step_scope, false)?.replace("v_#", "v_rec");
    let mut raw_scope = step_scope.clone();
    raw_scope.insert(format!("#{}", d.name), Place::Slice(at, "g".into()));
    let raw = spec(&shift, &raw_scope, false)?.replace("v_#", "v_rec");
    let all = |n: &str| {
        let mut v = args.clone();
        v.insert(at.min(v.len()), n.to_string());
        v.join(" ")
    };
    let mut full = binders.clone();
    full.insert(at.min(full.len()), "(v_rec:num)".into());
    let (bs, list) = (binders.join(" "), args.join(" "));
    let names: Vec<String> = args.iter().flat_map(|a| a.split(' ').map(String::from)).collect();
    let names = names.join(" ");
    Ok(format!(
        "theorem {name}_exists: ?g. (!{bs}. g 0 {list} = {a}) /\\\n  (!v_rec {names}. g (SUC v_rec) {list} = {raw})\n\
         proof\n  use num_rec \"\\{bs}. {a}\" \"\\(g:{gty}) (v_rec:num) {bs}. {}\"\n  \
         exists \"g\"; split >> intro >> simp\nqed\n\n\
         specify {name}_raw_def {name}_raw {name}_exists;\n\n\
         define {name} {} = {name}_raw v_rec {list};\n\n\
         theorem {name}_zero [simp]: !{names}. {name} {} = {a}\n\
         proof intro; unfold [{name}_def]; simp [{name}_raw_def] qed\n\n\
         theorem {name}_next [simp]: !{names} v_rec. {name} {} = {b}\n\
         proof intro; have e \"v_rec + 1 = SUC v_rec\" {{ apply plus_one_suc }}; unfold [{name}_def]; rewrite [e]; simp [{name}_raw_def, e] qed\n\n\
         theorem {name}_one [simp]: !{names}. {name} {} = {}\n\
         proof intro; note t {name}_next {} \"0\"; simp_at t; simp; assumption qed\n\n",
        raw.replace("(g v_rec", "(g"),
        full.join(" "),
        all("0"),
        all("(v_rec + 1)"),
        all("1"),
        b.replace("v_rec", "0"),
        names.split(' ').map(|x| format!("\"{x}\"")).collect::<Vec<_>>().join(" "),
    ))
}

pub(crate) fn spec_fn(d: &SpecDef) -> Res<String> {
    if let Some(m) = &d.measure {
        return recursive(d, m);
    }
    let (mut scope, mut list) = (Scope::new(), String::new());
    for (x, ty) in &d.params {
        match ty {
            Type::Slice(false, t, _) if t == "u8" => {
                scope.insert(x.clone(), Place::Slice(0, format!("v_{x}")));
                list += &format!(" (len_{x}:num) (v_{x}:num -> num)");
            }
            Type::Name(t, None) if t == "int" => {
                scope.insert(x.clone(), Place::Logic);
                list += &format!(" (v_{x}:num)");
            }
            _ => return no(d.line, &format!("the type of {x}")),
        }
    }
    if scope.len() != d.params.len() {
        return no(d.line, "parameter names that clash");
    }
    let body = spec(&d.body, &scope, false)?;
    Ok(format!("define spec_{}{list} =\n  {body};\n\n", d.name))
}

#[derive(Default)]
pub(crate) struct Signature {
    pub(crate) args: Vec<String>,
    pub(crate) list: String,
    pub(crate) facts: Vec<String>,
    pub(crate) frame: Vec<String>,
    pub(crate) start: Vec<String>,
    pub(crate) entry: Vec<String>,
    pub(crate) entry_start: Vec<String>,
    pub(crate) memory: Vec<String>,
    pub(crate) actual: Vec<String>,
    pub(crate) shared: Vec<usize>,
    pub(crate) unique: Vec<usize>,
    pub(crate) numbers: Vec<usize>,
    pub(crate) before: Scope,
    pub(crate) inside: Scope,
    pub(crate) after: Scope,
    pub(crate) next: usize,
}

pub(crate) fn signature(f: &FnDef) -> Res<Signature> {
    let mut g = Signature::default();
    for (x, ty) in &f.params {
        let n = g.next;
        if g.before.contains_key(x) {
            return no(f.line, "parameter names that clash");
        }
        match ty {
            Type::Slice(unique, t, _) if t == "u8" => {
                let m = n + 1;
                let (v, len) = (format!("v_{x}"), format!("len_{x}"));
                let place = |text: String| match unique {
                    true => Place::Unique(n, text),
                    false => Place::Slice(n, text),
                };
                g.before.insert(x.clone(), place(v.clone()));
                let (now, then) = match unique {
                    true => (format!("(a {n})"), format!("w_{x}")),
                    false => (v.clone(), v.clone()),
                };
                g.inside.insert(x.clone(), place(now));
                g.after.insert(x.clone(), place(then));
                g.list += &format!(" ({len}:num) ({v}:num -> num)");
                g.facts.push(format!("{len} < WORD /\\ (!i. i < {len} ==> {v} i < 256)"));
                g.frame.push(format!("l {n} = {len}"));
                g.start.extend([format!("l {n} = {len}"), format!("a {n} = {v}")]);
                g.entry_start.extend([format!("l {n} = r {m}"), format!("a {n} = view r h {n}")]);
                g.entry.push(format!("r {n} + r {m} < WORD"));
                g.memory.push(format!("(!i. i < r {m} ==> R (r {n} + i))"));
                g.memory.push(format!("(!i. i < r {m} ==> h (r {n} + i) < 256)"));
                g.actual.extend([format!("(r {m})"), format!("(view r h {n})")]);
                match unique {
                    true => {
                        g.memory.push(format!("(!i. i < r {m} ==> W (r {n} + i))"));
                        g.unique.push(n);
                    }
                    false => {
                        g.frame.push(format!("a {n} = {v}"));
                        g.shared.push(n);
                    }
                }
                g.args.extend([len, v]);
                g.next += 2;
            }
            Type::Name(t, None) if limit(t).is_some() => {
                let bound = limit(t).unwrap_or_default();
                for scope in [&mut g.before, &mut g.inside, &mut g.after] {
                    scope.insert(x.clone(), Place::Param(n));
                }
                g.list += &format!(" (v_{x}:num)");
                g.facts.push(format!("v_{x} < {bound}"));
                g.frame.push(format!("s {n} = v_{x}"));
                g.start.push(format!("s {n} = v_{x}"));
                g.entry_start.push(format!("s {n} = r {n}"));
                g.entry.push(format!("r {n} < {bound}"));
                g.actual.push(format!("(r {n})"));
                g.numbers.push(n);
                g.args.push(format!("v_{x}"));
                g.next += 1;
            }
            _ => return no(f.line, &format!("the type of {x}")),
        }
    }
    match (g.shared.len(), g.unique.len()) {
        (0, 0) => no(f.line, "a function without a slice"),
        (_, 0) | (_, 1) => Ok(g),
        _ => no(f.line, "a second &mut slice"),
    }
}

pub(crate) fn function(items: &[Item], f: &FnDef, specs: &str, leaf: bool) -> Res<String> {
    let name = &format!("pel_{}", f.name);
    let g = signature(f)?;
    let body = f.body.as_ref().ok_or_else(|| format!("{} has no body", f.name))?;
    let mut after = g.after.clone();
    let result = match &f.result {
        None => None,
        Some((x, Type::Name(t, None))) if !after.contains_key(x) => {
            after.insert(x.clone(), Place::Logic);
            Some((x, t.as_str()))
        }
        _ => return no(f.line, "the result"),
    };
    let truth = matches!(result, Some((_, "bool")));
    if !truth && result.is_some_and(|(_, t)| limit(t).is_none()) {
        return no(f.line, "the result type");
    }
    if f.ghost || f.measure.is_some() {
        return no(f.line, "this function");
    }
    let clauses = |list: &[Expr], scope: &Scope| -> Res<String> {
        let parts: Res<Vec<_>> = list.iter().map(|e| spec(e, scope, false)).collect();
        Ok(join(&parts?, "/\\", "T"))
    };
    let (requires, ensures) = (clauses(&f.requires, &g.before)?, clauses(&f.ensures, &after)?);
    let reg = g.next;
    let early = match body.split_last() {
        Some((last, rest)) if matches!(last.kind, StmtKind::Return(_)) => rest.iter().any(may_return),
        _ => body.iter().any(may_return),
    };
    let after_args = |args: &[String], fresh: &str| -> String {
        let mut out = args.join(" ");
        if !g.unique.is_empty() {
            out += &format!(" {fresh}");
        }
        out
    };
    let holds = |args: &[String], fresh: &str, value: &str| -> String {
        let args = after_args(args, fresh);
        match result {
            None => format!("{name}_ensures {args}"),
            Some((_, "bool")) => {
                format!("{name}_ensures {args} ({value} = 1) /\\ ({value} = 0 \\/ {value} = 1)")
            }
            Some((_, "usize")) => format!("{name}_ensures {args} {value}"),
            Some((_, t)) => {
                format!("{name}_ensures {args} {value} /\\ {value} < {}", limit(t).unwrap_or("0"))
            }
        }
    };
    let finish = |args: &[String], len: &str| -> String {
        match g.unique.first() {
            Some(n) => format!(
                "(!g. (!i. i < {len} ==> g i = a {n} i) ==> {})",
                holds(args, "g", &format!("(s {reg})"))
            ),
            None => holds(args, "", &format!("(s {reg})")),
        }
    };
    if !leaf && !g.shared.is_empty() && !g.unique.is_empty() {
        return no(f.line, "a & slice next to a &mut slice outside a module");
    }
    let unique_len = f.params.iter().find(|(_, t)| matches!(t, Type::Slice(true, ..)));
    let first_len = f.params.iter().find(|(_, t)| matches!(t, Type::Slice(..)));
    let len_of = unique_len.or(first_len).map(|(x, _)| format!("len_{x}")).unwrap_or_default();
    let post = finish(&g.args, &len_of);
    let quick = match g.unique.first() {
        Some(n) => holds(&g.args, &format!("(a {n})"), &format!("(s {reg})")),
        None => post.clone(),
    };
    let mut lower = Lower {
        items,
        depth: 0,
        scope: g.inside.clone(),
        next: reg,
        result: reg,
        done: None,
        truth,
        frame: g.frame.clone(),
        post: post.clone(),
        quick,
        peak: 0,
        stops: vec![],
        nest: 0,
    };
    lower.fresh(f.line)?;
    if early {
        lower.done = Some(lower.fresh(f.line)?);
    }
    let mut code = lower.block(body, &[])?;
    if let Some(done) = lower.done {
        code = format!("(Seq (Assign {done} (Lit 0))\n  {code})");
    }
    code = format!("(Seq (Assign {reg} (Lit 0))\n  {code})");
    let scalars: Vec<String> = g
        .numbers
        .iter()
        .copied()
        .chain(reg..lower.peak.max(lower.next))
        .map(|n| format!("scalar {name}_slices {n}"))
        .collect();
    let slices: Vec<String> =
        g.shared.iter().chain(&g.unique).map(|n| format!("x = {n}")).collect();
    let mut perms = "(\\y. Dead)".to_string();
    for n in &g.unique {
        perms = format!("(UPDATE {perms} {n} Unique)");
    }
    let mut steps = "apply sharing_none".to_string();
    for n in &g.shared {
        perms = format!("(UPDATE {perms} {n} Shared)");
        let side = format!("{{ have e \"{n} + 1 = {0}\" {{ simp }}; rewrite [e]; assumption }}", n + 1);
        steps = format!("apply sharing_add\n    {{ {steps} }}\n    {side}\n    {side}");
    }
    let mut result_binders = String::new();
    for (x, ty) in &f.params {
        if matches!(ty, Type::Slice(true, ..)) {
            result_binders += &format!(" (w_{x}:num -> num)");
        }
    }
    if let Some((x, _)) = result {
        result_binders += &format!(" (v_{x}:{})", if truth { "bool" } else { "num" });
    }
    let (args, list) = (g.args.join(" "), &g.list);
    let mut out = String::new();
    let mut add = |text: String| {
        out += &text;
        out += "\n\n";
    };
    if !leaf {
        add(format!("define {name}_requires{list} =\n  {requires};"));
        add(format!("define {name}_ensures{list}{result_binders} =\n  {ensures};"));
    }
    add(format!("define {name}_com{list} =\n  {code};"));
    add(format!(
        "theorem {name}_verified: !{args}.\n  {name}_requires {args} /\\ {} ==>\n  \
         verified (\\s l a. {}) ({name}_com {args})\n    (\\s l a. {post})\nproof\n  \
         auto [verified_def, {name}_com_def, {name}_requires_def, {name}_ensures_def, {specs}UPDATE_def, WORD_def, cond_bool]\nqed",
        g.facts.join(" /\\ "),
        g.start.join(" /\\ "),
    ));
    add(format!("define {name}_perms = {perms};"));
    add(format!("define {name}_slices x = ({});", slices.join(" \\/ ")));
    add(format!(
        "evaluate {name}_code {name}_compiled = func ({name}_com {args}) {reg}\n  \
         [func_def, {name}_com_def, back_diff, WORD_def];"
    ));
    add(format!(
        "compute {name}_machine = assemble {name}_code [{name}_code_def, split_word_def];"
    ));
    add(format!("evaluate {name}_size {name}_sized = size {name}_code [{name}_code_def];"));
    let decode = DECODE;
    add(format!(
        "theorem {name}_installed: !mem p.\n  aligned p /\\ loaded {name}_machine mem p ==> \
         installed {name}_code (fetch mem) p\nproof\n  unfold [{name}_machine_def, {name}_code_def]\n  \
         repeat {{\n    {decode}\n  }}\n  \
         intro; apply load_nil >> assumption\nqed"
    ));
    add(format!(
        "theorem {name}_scalars: {}\nproof auto [scalar_def, {name}_slices_def] qed",
        scalars.join(" /\\ ")
    ));
    add(format!(
        "theorem {name}_layout: layout {name}_slices\nproof auto [layout_def, {name}_slices_def] qed"
    ));
    add(format!(
        "theorem {name}_fits: !{args}. cfits ({name}_com {args}) {name}_slices\n\
         proof simp [{name}_com_def, {name}_scalars, {name}_slices_def] qed"
    ));
    add(format!(
        "theorem {name}_checked: !{args}. ccheck ({name}_com {args}) {perms}\n\
         proof simp [{name}_com_def, readable_def, UPDATE_def] qed"
    ));
    if leaf {
        add(crate::modular::leaf_contract(f, &g, &perms, reg)?);
        return Ok(out);
    }
    let com = format!("({name}_com {})", g.actual.join(" "));
    let start = format!("(\\s l a. {})", g.entry_start.join(" /\\ "));
    let call = format!("func {com} {reg}");
    let pre = [g.entry.clone(), g.memory.clone(), vec![format!("{name}_requires {}", g.actual.join(" "))]];
    let outside = match g.unique.first() {
        Some(n) => format!("(!q. ~(r {n} <= q /\\ q < r {n} + r {}) ==> h1 q = h q)", n + 1),
        None => "(!q. h1 q = h q)".into(),
    };
    let fresh = g.unique.first().map(|n| format!("(view r h1 {n})")).unwrap_or_default();
    let bytes: String = g
        .shared
        .iter()
        .chain(&g.unique)
        .map(|n| {
            format!("  have \"!i. i < r {} ==> view r h {n} i < 256\" {{ unfold [view_def]; assumption }}\n", n + 1)
        })
        .collect();
    let actual_len = g.unique.first().map(|n| format!("r {}", n + 1)).unwrap_or_default();
    let last = match g.unique.first() {
        Some(n) => format!(
            "  note main mut_link \"R\" \"W\" \"h\" \"p\" \"r\" \"z\" \"w\" \"{start}\" \"{com}\" \
             \"\\g v. {}\" \"{name}_slices\" \"{n}\" \"{}\" \"{reg}\"\n",
            holds(&g.actual, "g", "v"),
            n + 1
        ),
        None => format!(
            "  have share \"sharing R W r {perms}\"\n  {{ {steps} }}\n  \
             note main shared_link \"R\" \"W\" \"h\" \"p\" \"r\" \"z\" \"w\" \"{start}\" \"{com}\" \
             \"\\v. {}\" \"{name}_slices\" \"{perms}\" \"{reg}\"\n",
            holds(&g.actual, "", "v")
        ),
    };
    add(format!(
        "theorem {name}_machine_code: !R W h p r z w.\n  \
         loaded {name}_machine h p /\\ aligned p /\\ p + {name}_size < WORD /\\ untouched W p (p + {name}_size) /\\\n  \
         {} ==>\n  \
         ?k z1 w1 h1. runs R W (Mach r z w p h) (Mach k z1 w1 (r 30) h1) /\\\n    \
         ({}) /\\\n    saved k r /\\ {outside}\nproof\n  intro\n{bytes}  \
         have code \"{call} = {name}_code\" {{ apply {name}_compiled }}\n  \
         have ver \"verified {start} {com} (\\s l a. {})\"\n    \
         {{ apply {name}_verified >> assumption | arith }}\n  \
         have chk \"ccheck {com} {perms}\" {{ apply {name}_checked }}\n  \
         have fit \"cfits {com} {name}_slices\" {{ apply {name}_fits }}\n  \
         have lay \"layout {name}_slices\" {{ apply {name}_layout }}\n  \
         have sc \"scalar {name}_slices {reg}\" {{ simp [{name}_scalars] }}\n  \
         have inst \"installed ({call}) (fetch h) p\" {{ rewrite [code]; apply {name}_installed >> assumption }}\n  \
         have room \"p + size ({call}) < WORD\" {{ rewrite [code, {name}_sized]; assumption }}\n  \
         have unt \"untouched W p (p + size ({call}))\" {{ rewrite [code, {name}_sized]; assumption }}\n\
         {last}  apply main >> assumption | simp [lens_def]\nqed",
        pre.concat().join(" /\\\n  "),
        holds(&g.actual, &fresh, "(k 0)"),
        finish(&g.actual, &actual_len),
    ));
    Ok(out)
}

pub fn lower(items: &[Item], names: &[&str]) -> Res<String> {
    let (mut out, mut specs) = (String::new(), String::new());
    for item in items {
        match item {
            Item::Spec(d) => {
                out += &spec_fn(d)?;
                if d.measure.is_none() {
                    specs += &format!("spec_{}_def, ", d.name);
                }
            }
            Item::Import(line, ..) => return no(*line, "an import"),
            _ => {}
        }
    }
    for name in names {
        let found = items.iter().find_map(|item| match item {
            Item::Fn(f) if f.name == *name => Some(f),
            _ => None,
        });
        let f = found.ok_or_else(|| format!("there is no function named {name}"))?;
        out += &function(items, f, &specs, false)?;
    }
    Ok(out)
}
