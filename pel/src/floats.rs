use crate::syntax::{Expr, ExprKind, FnDef, Item, SpecDef, Stmt, StmtKind, Type};
use std::collections::HashMap;

type Res<T> = Result<T, String>;

#[derive(Clone, Copy, PartialEq, Debug)]
enum K {
    Float,
    Floats,
    Other,
}

type Env = HashMap<String, K>;

thread_local! {
    static SIGS: std::cell::RefCell<HashMap<String, (Vec<K>, K)>> = std::cell::RefCell::new(HashMap::new());
}

fn kind(t: &Type) -> K {
    match t {
        Type::Name(n, _) if n == "f64" => K::Float,
        Type::Slice(_, n, _) if n == "f64" => K::Floats,
        _ => K::Other,
    }
}

fn plain(t: &Type) -> Type {
    match t {
        Type::Name(n, l) if n == "f64" => Type::Name("u64".into(), l.clone()),
        Type::Slice(m, n, l) if n == "f64" => Type::Slice(*m, "u64".into(), l.clone()),
        _ => t.clone(),
    }
}

pub fn note(items: &[Item]) {
    SIGS.with(|s| {
        let mut all = s.borrow_mut();
        for i in items {
            match i {
                Item::Fn(f) => {
                    let out = f.result.as_ref().map_or(K::Other, |r| kind(&r.1));
                    all.insert(f.name.clone(), (f.params.iter().map(|p| kind(&p.1)).collect(), out));
                }
                Item::Spec(d) => {
                    let out = if d.result == "f64" { K::Float } else { K::Other };
                    all.insert(d.name.clone(), (d.params.iter().map(|p| kind(&p.1)).collect(), out));
                }
                _ => {}
            }
        }
    });
}

fn expr(e: &Expr) -> bool {
    !crate::value::walk(e, &mut |e| match &e.kind {
        ExprKind::Cast(_, name) | ExprKind::Call(name, _) => !name.starts_with("f64"),
        _ => true,
    })
}

fn block(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Let(_, _, ty, e) => ty.as_deref() == Some("f64") || expr(e),
        StmtKind::Assign(_, e) | StmtKind::Return(e) | StmtKind::Assert(e) => expr(e),
        StmtKind::Store(_, i, e) => expr(i) || expr(e),
        StmtKind::If(c, a, b) => expr(c) || block(a) || block(b),
        StmtKind::While(c, invs, m, b) => expr(c) || invs.iter().any(expr) || expr(m) || block(b),
        StmtKind::Match(e, arms) => expr(e) || arms.iter().any(|(_, b)| block(b)),
        StmtKind::Call(name, args) => name.starts_with("f64") || args.iter().any(expr),
        StmtKind::Array(..) | StmtKind::ReturnUnit | StmtKind::Break => false,
    })
}

fn uses(items: &[Item]) -> bool {
    let float = |(_, t): &(String, Type)| kind(t) != K::Other;
    items.iter().any(|item| match item {
        Item::Fn(f) => {
            f.params.iter().any(float) || f.result.as_ref().is_some_and(float)
                || f.requires.iter().chain(&f.ensures).chain(&f.measure).any(expr)
                || f.body.as_deref().is_some_and(block)
        }
        Item::Spec(d) => {
            d.result == "f64" || d.params.iter().any(float)
                || d.measure.as_ref().is_some_and(expr) || expr(&d.body)
        }
        Item::Import(..) | Item::Enum(_) | Item::Type(_) => false,
    })
}

struct Pass {
    spec: bool,
}

fn no<T>(line: u32, what: &str) -> Res<T> {
    Err(format!("line {line}: {what}"))
}

impl Pass {
    fn list(&self, args: &[Expr], env: &Env) -> Res<(Vec<Expr>, Vec<K>)> {
        let mut out = (vec![], vec![]);
        for a in args {
            let (x, k) = self.expr(a, env)?;
            out.0.push(x);
            out.1.push(k);
        }
        Ok(out)
    }

    fn op(&self, f: &str, line: u32, args: Vec<Expr>) -> Expr {
        let call = Expr { line, kind: ExprKind::Call(f.into(), args) };
        match self.spec {
            true => call,
            false => Expr { line, kind: ExprKind::Cast(Box::new(call), "u64".into()) },
        }
    }

    fn expr(&self, e: &Expr, env: &Env) -> Res<(Expr, K)> {
        let line = e.line;
        let mk = |kind: ExprKind| Expr { line, kind };
        let boxed = |x: Expr| Box::new(x);
        Ok(match &e.kind {
            ExprKind::Num(_) | ExprKind::Bool(_) => (e.clone(), K::Other),
            ExprKind::Var(x) | ExprKind::Old(x) => (e.clone(), env.get(x).copied().unwrap_or(K::Other)),
            ExprKind::Len(a) => (mk(ExprKind::Len(boxed(self.expr(a, env)?.0))), K::Other),
            ExprKind::Index(a, i) => {
                let (a, ka) = self.expr(a, env)?;
                let (i, ki) = self.expr(i, env)?;
                if ki != K::Other {
                    return no(line, "an f64 cannot be an index");
                }
                (mk(ExprKind::Index(boxed(a), boxed(i))), if ka == K::Floats { K::Float } else { K::Other })
            }
            ExprKind::Not(a) => (mk(ExprKind::Not(boxed(self.expr(a, env)?.0))), K::Other),
            ExprKind::Neg(a) => match &a.kind {
                ExprKind::Cast(n, t) if t == "f64" && matches!(n.kind, ExprKind::Num(_)) => {
                    let ExprKind::Num(bits) = n.kind else { return no(line, "this number") };
                    (mk(ExprKind::Num(bits ^ (1i128 << 63))), K::Float)
                }
                _ => {
                    let (a, k) = self.expr(a, env)?;
                    if k != K::Other {
                        return no(line, "f64 has `+` and `*` only so far; there is no negation");
                    }
                    (mk(ExprKind::Neg(boxed(a))), K::Other)
                }
            },
            ExprKind::Cast(a, t) => {
                if let (ExprKind::Num(_), "f64") = (&a.kind, t.as_str()) {
                    return Ok(((**a).clone(), K::Float));
                }
                let (a, k) = self.expr(a, env)?;
                if k != K::Other || t == "f64" {
                    return no(line, "`as` does not convert to or from f64; f64_bits(x) gives the 64 bits of x and f64_from(b) the f64 with bits b");
                }
                (mk(ExprKind::Cast(boxed(a), t.clone())), K::Other)
            }
            ExprKind::Bin(op, a, b) => {
                let (a, ka) = self.expr(a, env)?;
                let (b, kb) = self.expr(b, env)?;
                match (ka, kb, *op) {
                    (K::Float, K::Float, "+") => (self.op("f64_add", line, vec![a, b]), K::Float),
                    (K::Float, K::Float, "*") => (self.op("f64_mul", line, vec![a, b]), K::Float),
                    (K::Float, K::Float, "==" | "!=") if self.spec => (mk(ExprKind::Bin(op, boxed(a), boxed(b))), K::Other),
                    (K::Float, K::Float, "==" | "!=") => return no(line, "f64 values are not compared in code so far (a specification compares their bits with ==)"),
                    (K::Float, K::Float, _) => return no(line, &format!("f64 has `+` and `*` only so far, not `{op}`")),
                    (K::Float, _, _) | (_, K::Float, _) => return no(line, &format!("`{op}` between an f64 and a value that is not an f64")),
                    (K::Floats, K::Floats, "==" | "!=") if self.spec => (mk(ExprKind::Bin(op, boxed(a), boxed(b))), K::Other),
                    (K::Floats, _, _) | (_, K::Floats, _) => return no(line, &format!("`{op}` on a slice of f64")),
                    _ => (mk(ExprKind::Bin(op, boxed(a), boxed(b))), K::Other),
                }
            }
            ExprKind::Part(x, a, b, write) => {
                let k = env.get(x).copied().unwrap_or(K::Other);
                (mk(ExprKind::Part(x.clone(), boxed(self.expr(a, env)?.0), boxed(self.expr(b, env)?.0), *write)), k)
            }
            ExprKind::Call(f, args) => {
                let (list, kinds) = self.list(args, env)?;
                let all = |k: K| kinds.iter().all(|x| *x == k);
                match f.as_str() {
                    "f64_add" | "f64_mul" => match (all(K::Float), all(K::Other)) {
                        (true, _) => (self.op(f, line, list), K::Float),
                        (_, true) => (mk(ExprKind::Call(f.clone(), list)), K::Other),
                        _ => return no(line, &format!("{f} of an f64 and a value that is not an f64")),
                    },
                    "f64_bits" => match (list.as_slice(), kinds.as_slice()) {
                        ([x], [K::Float]) => (x.clone(), K::Other),
                        _ => return no(line, "f64_bits takes one f64"),
                    },
                    "f64_from" => match (list.as_slice(), kinds.as_slice()) {
                        ([x], [K::Other]) => (x.clone(), K::Float),
                        _ => return no(line, "f64_from takes one u64"),
                    },
                    _ => {
                        let sig = SIGS.with(|s| s.borrow().get(f.as_str()).cloned());
                        let out = match sig {
                            Some((params, out)) => {
                                if params.len() == kinds.len() {
                                    for (n, (want, got)) in params.iter().zip(&kinds).enumerate() {
                                        if want != got {
                                            return no(line, &format!("argument {} of {f}: {}", n + 1, if *want == K::Other { "an f64 where none is taken" } else { "an f64 is wanted here" }));
                                        }
                                    }
                                }
                                out
                            }
                            None => K::Other,
                        };
                        (mk(ExprKind::Call(f.clone(), list)), out)
                    }
                }
            }
            ExprKind::Make(a, b, args) => (mk(ExprKind::Make(a.clone(), b.clone(), self.list(args, env)?.0)), K::Other),
            ExprKind::If(c, a, b) => {
                let c = self.expr(c, env)?.0;
                let (a, ka) = self.expr(a, env)?;
                let (b, kb) = self.expr(b, env)?;
                if ka != kb {
                    return no(line, "an `if` with an f64 on one side only");
                }
                (mk(ExprKind::If(boxed(c), boxed(a), boxed(b))), ka)
            }
            ExprKind::Match(s, arms) => {
                let s = self.expr(s, env)?.0;
                let mut out = vec![];
                let mut kind = None;
                for (p, x) in arms {
                    let mut inner = env.clone();
                    p.binds.iter().for_each(|b| {
                        inner.remove(b);
                    });
                    let (x, k) = self.expr(x, &inner)?;
                    if kind.is_some_and(|old| old != k) {
                        return no(line, "a `match` with an f64 in some arms only");
                    }
                    kind = Some(k);
                    out.push((p.clone(), x));
                }
                (mk(ExprKind::Match(boxed(s), out)), kind.unwrap_or(K::Other))
            }
            ExprKind::Quant(all, x, lo, hi, body) => {
                let mut inner = env.clone();
                let typed = matches!(&lo.kind, ExprKind::Call(f, _) if f == "#ty:f64");
                inner.insert(x.clone(), if typed { K::Float } else { K::Other });
                let lo = match typed {
                    true => mk(ExprKind::Call("#ty:u64".into(), vec![])),
                    false => self.expr(lo, env)?.0,
                };
                let hi = self.expr(hi, env)?.0;
                let body = self.expr(body, &inner)?.0;
                let picked = typed && matches!(hi.kind, ExprKind::Num(1)) && !*all;
                (mk(ExprKind::Quant(*all, x.clone(), boxed(lo), boxed(hi), boxed(body))), if picked { K::Float } else { K::Other })
            }
        })
    }

    fn facts(&self, list: &[Expr], env: &Env) -> Res<Vec<Expr>> {
        let p = Pass { spec: true };
        list.iter().map(|e| p.expr(e, env).map(|x| x.0)).collect()
    }

    fn block(&self, body: &[Stmt], env: &mut Env, out: K) -> Res<Vec<Stmt>> {
        let mut list = vec![];
        for s in body {
            let line = s.line;
            let kind = match &s.kind {
                StmtKind::Let(m, x, ty, e) => {
                    let (e, k) = self.expr(e, env)?;
                    let want = ty.as_deref().map(|t| if t == "f64" { K::Float } else { K::Other });
                    if want.is_some_and(|w| (w == K::Float) != (k == K::Float)) {
                        return no(line, &format!("{x} is declared {} and its value is {}", if k == K::Float { "not an f64" } else { "an f64" }, if k == K::Float { "an f64" } else { "not one" }));
                    }
                    env.insert(x.clone(), k);
                    let ty = match (ty.as_deref(), k, &e.kind) {
                        (Some("f64"), _, _) | (None, K::Float, ExprKind::Num(_)) => Some("u64".to_string()),
                        _ => ty.clone(),
                    };
                    StmtKind::Let(*m, x.clone(), ty, e)
                }
                StmtKind::Assign(x, e) => {
                    let (e, k) = self.expr(e, env)?;
                    if (env.get(x).copied().unwrap_or(K::Other) == K::Float) != (k == K::Float) {
                        return no(line, &format!("{x} and the value assigned to it are not both f64"));
                    }
                    StmtKind::Assign(x.clone(), e)
                }
                StmtKind::Store(x, i, e) => {
                    let i = self.expr(i, env)?.0;
                    let (e, k) = self.expr(e, env)?;
                    if (env.get(x).copied().unwrap_or(K::Other) == K::Floats) != (k == K::Float) {
                        return no(line, &format!("the elements of {x} and the value stored are not both f64"));
                    }
                    StmtKind::Store(x.clone(), i, e)
                }
                StmtKind::If(c, a, b) => {
                    let c = self.expr(c, env)?.0;
                    StmtKind::If(c, self.block(a, &mut env.clone(), out)?, self.block(b, &mut env.clone(), out)?)
                }
                StmtKind::While(c, invs, m, b) => {
                    let c = self.expr(c, env)?.0;
                    let invs = self.facts(invs, env)?;
                    let m = Pass { spec: true }.expr(m, env)?.0;
                    StmtKind::While(c, invs, m, self.block(b, &mut env.clone(), out)?)
                }
                StmtKind::Match(e, arms) => {
                    let e = self.expr(e, env)?.0;
                    let mut list = vec![];
                    for (p, b) in arms {
                        let mut inner = env.clone();
                        p.binds.iter().for_each(|x| {
                            inner.remove(x);
                        });
                        list.push((p.clone(), self.block(b, &mut inner, out)?));
                    }
                    StmtKind::Match(e, list)
                }
                StmtKind::Return(e) => {
                    let (e, k) = self.expr(e, env)?;
                    if (k == K::Float) != (out == K::Float) {
                        return no(line, "the value returned and the declared result are not both f64");
                    }
                    StmtKind::Return(e)
                }
                StmtKind::Assert(e) => StmtKind::Assert(Pass { spec: true }.expr(e, env)?.0),
                StmtKind::Call(g, args) => {
                    let call = Expr { line, kind: ExprKind::Call(g.clone(), args.clone()) };
                    match self.expr(&call, env)?.0.kind {
                        ExprKind::Call(g, args) => StmtKind::Call(g, args),
                        _ => return no(line, "this call"),
                    }
                }
                StmtKind::Array(x, ..) => {
                    env.remove(x);
                    s.kind.clone()
                }
                StmtKind::ReturnUnit | StmtKind::Break => s.kind.clone(),
            };
            list.push(Stmt { line, kind });
        }
        Ok(list)
    }

    fn function(&self, f: &FnDef) -> Res<FnDef> {
        let mut env = Env::new();
        for (x, t) in &f.params {
            env.insert(x.clone(), kind(t));
        }
        let out = f.result.as_ref().map_or(K::Other, |r| kind(&r.1));
        let mut after = env.clone();
        if let Some((x, _)) = &f.result {
            after.insert(x.clone(), out);
        }
        let mut g = f.clone();
        g.params = f.params.iter().map(|(x, t)| (x.clone(), plain(t))).collect();
        g.result = f.result.as_ref().map(|(x, t)| (x.clone(), plain(t)));
        g.requires = self.facts(&f.requires, &env)?;
        g.ensures = self.facts(&f.ensures, &after)?;
        g.measure = f.measure.as_ref().map(|m| Pass { spec: true }.expr(m, &env).map(|x| x.0)).transpose()?;
        g.body = match &f.body {
            Some(b) => Some(Pass { spec: f.ghost }.block(b, &mut env.clone(), out)?),
            None => None,
        };
        Ok(g)
    }

    fn spec_fn(&self, d: &SpecDef) -> Res<SpecDef> {
        let mut env = Env::new();
        for (x, t) in &d.params {
            env.insert(x.clone(), kind(t));
        }
        let (body, k) = Pass { spec: true }.expr(&d.body, &env)?;
        if (k == K::Float) != (d.result == "f64") {
            return no(d.line, &format!("the body of {} and its declared result are not both f64", d.name));
        }
        let mut g = d.clone();
        g.params = d.params.iter().map(|(x, t)| (x.clone(), plain(t))).collect();
        g.result = if d.result == "f64" { "u64".into() } else { d.result.clone() };
        g.measure = d.measure.as_ref().map(|m| Pass { spec: true }.expr(m, &env).map(|x| x.0)).transpose()?;
        g.body = body;
        Ok(g)
    }
}

pub fn erase(items: Vec<Item>) -> Res<Vec<Item>> {
    if !uses(&items) {
        return Ok(items);
    }
    note(&items);
    let p = Pass { spec: false };
    items
        .into_iter()
        .map(|i| {
            Ok(match i {
                Item::Fn(f) => Item::Fn(p.function(&f)?),
                Item::Spec(d) => Item::Spec(p.spec_fn(&d)?),
                other => other,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_conversions_are_checked_without_a_float_signature() -> Res<()> {
        let items = crate::syntax::parse("fn bits(x: u64) -> (r: u64) { return f64_bits(f64_from(x)); }")?;
        let [Item::Fn(f)] = items.as_slice() else { panic!() };
        let [s] = f.body.as_deref().unwrap() else { panic!() };
        assert!(matches!(&s.kind, StmtKind::Return(Expr { kind: ExprKind::Var(x), .. }) if x == "x"));
        let bad = crate::syntax::parse("fn bad(x: u64) -> (r: u64) { if x == 0 { return f64_bits(x); } return x; }");
        assert!(bad.unwrap_err().contains("f64_bits takes one f64"));
        Ok(())
    }

    #[test]
    fn declarations_and_loop_annotations_trigger_float_lowering() -> Res<()> {
        let items = crate::syntax::parse("fn identity(x: f64) -> (r: f64) { return x; }")?;
        let [Item::Fn(f)] = items.as_slice() else { panic!() };
        assert!(matches!(&f.params[0].1, Type::Name(n, _) if n == "u64"));
        assert!(matches!(&f.result, Some((_, Type::Name(n, _))) if n == "u64"));
        let bad = crate::syntax::parse("fn bad_loop(x: u64) -> (r: u64) { while x > 0 invariant f64_bits(x) == x decreases x { break; } return x; }");
        assert!(bad.unwrap_err().contains("f64_bits takes one f64"));
        Ok(())
    }
}
