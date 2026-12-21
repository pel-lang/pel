use crate::alias::names;
use crate::syntax::{Expr, ExprKind, Item, Stmt, StmtKind};
use crate::Res;

pub(crate) const FLAG: &str = "pel_break";

thread_local! {
    static EARLY: std::cell::RefCell<Option<(String, String, Vec<Expr>)>> = const { std::cell::RefCell::new(None) };
}

fn leave(list: Vec<Stmt>, flag: &str, value: &str) -> Vec<Stmt> {
    let mut out = vec![];
    for s in list {
        let line = s.line;
        match s.kind {
            StmtKind::Return(e) => {
                out.push(Stmt { line, kind: StmtKind::Assign(value.to_string(), e) });
                out.push(Stmt { line, kind: StmtKind::Assign(flag.to_string(), num(line, 1)) });
                out.push(Stmt { line, kind: StmtKind::Break });
                return out;
            }
            StmtKind::If(c, a, b) => out.push(Stmt { line, kind: StmtKind::If(c, leave(a, flag, value), leave(b, flag, value)) }),
            StmtKind::Match(e, arms) => {
                let arms = arms.into_iter().map(|(p, b)| (p, leave(b, flag, value))).collect();
                out.push(Stmt { line, kind: StmtKind::Match(e, arms) });
            }
            kind => out.push(Stmt { line, kind }),
        }
    }
    out
}

fn early(line: u32, invs: &mut Vec<Expr>, body: Vec<Stmt>) -> (Vec<Stmt>, Vec<Stmt>, Vec<Stmt>) {
    let Some((result, ty, ensures)) = EARLY.with(|e| e.borrow().clone()) else { return (vec![], body, vec![]) };
    if !has(&body, &|s| matches!(s.kind, StmtKind::Return(_))) {
        return (vec![], body, vec![]);
    }
    let (flag, value) = (format!("pel_ret{line}"), format!("pel_retv{line}"));
    let done = bin("==", var(line, &flag), num(line, 1));
    invs.push(bin("<=", var(line, &flag), num(line, 1)));
    let stop = var(line, &format!("{FLAG}{line}"));
    invs.push(match has(&body, &|s| matches!(s.kind, StmtKind::Break)) {
        true => bin("==>", done.clone(), bin("==", stop, num(line, 1))),
        false => bin("==", stop, var(line, &flag)),
    });
    for e in &ensures {
        let held = crate::lower::rebuild(e, &|x| match &x.kind {
            ExprKind::Var(v) if *v == result => Some(var(x.line, &value)),
            _ => None,
        });
        invs.push(bin("==>", done.clone(), held));
    }
    let before = vec![
        Stmt { line, kind: StmtKind::Let(true, flag.clone(), Some("u64".into()), num(line, 0)) },
        Stmt { line, kind: StmtKind::Let(true, value.clone(), Some(ty), num(line, 0)) },
    ];
    let after = vec![Stmt { line, kind: StmtKind::If(done, vec![Stmt { line, kind: StmtKind::Return(var(line, &value)) }], vec![]) }];
    (before, leave(body, &flag, &value), after)
}


fn ex(line: u32, kind: ExprKind) -> Expr {
    Expr { line, kind }
}

fn var(line: u32, x: &str) -> Expr {
    ex(line, ExprKind::Var(x.into()))
}

fn num(line: u32, n: i128) -> Expr {
    ex(line, ExprKind::Num(n))
}

fn bin(op: &'static str, a: Expr, b: Expr) -> Expr {
    ex(a.line, ExprKind::Bin(op, Box::new(a), Box::new(b)))
}

pub(crate) fn is_continue(s: &Stmt) -> bool {
    matches!(&s.kind, StmtKind::Call(f, _) if f == "#continue")
}

fn exits(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Break => true,
        _ if is_continue(s) => true,
        StmtKind::If(_, a, b) => a.iter().chain(b).any(exits),
        StmtKind::Match(_, arms) => arms.iter().any(|(_, b)| b.iter().any(exits)),
        _ => false,
    }
}

pub(crate) fn has(body: &[Stmt], what: &dyn Fn(&Stmt) -> bool) -> bool {
    body.iter().any(|s| {
        what(s)
            || match &s.kind {
                StmtKind::If(_, a, b) => has(a, what) || has(b, what),
                StmtKind::Match(_, arms) => arms.iter().any(|(_, b)| has(b, what)),
                StmtKind::While(_, _, _, b) => has(b, what),
                _ => false,
            }
    })
}

fn calling(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(f, _) if !f.starts_with('#') && !crate::lower::FLOATS.iter().any(|n| n.0 == f) => true,
        ExprKind::Call(_, a) | ExprKind::Make(_, _, a) => a.iter().any(calling),
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => calling(a),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) | ExprKind::Part(_, a, b, _) => calling(a) || calling(b),
        ExprKind::If(a, b, c) => calling(a) || calling(b) || calling(c),
        ExprKind::Match(a, arms) => calling(a) || arms.iter().any(|(_, e)| calling(e)),
        _ => false,
    }
}

fn calls(body: &[Stmt]) -> bool {
    has(body, &|s| match &s.kind {
        StmtKind::Call(f, _) => !f.starts_with('#'),
        StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) | StmtKind::Store(_, _, e) => calling(e),
        StmtKind::If(c, _, _) | StmtKind::While(c, _, _, _) | StmtKind::Match(c, _) => calling(c),
        _ => false,
    })
}

fn touches(n: &str, x: &str) -> bool {
    n == x || n.strip_prefix(x).is_some_and(|r| r.starts_with('.'))
}

#[derive(Clone)]
struct Path {
    conds: Vec<Expr>,
    lets: Vec<(String, Option<Expr>)>,
}

impl Path {
    fn of(e: &Expr) -> Vec<String> {
        let mut out = vec![];
        names(e, &mut out);
        out
    }

    fn after_call(&mut self, e: &Expr) {
        if self.conds.is_empty() {
            return;
        }
        let arguments = Self::of(e);
        self.conds.retain(|fact| crate::value::walk(fact, &mut |term| match &term.kind {
            ExprKind::Var(name) => !name.contains('.')
                && !arguments.iter().any(|arg| touches(name, arg) || touches(arg, name))
                && !self.lets.iter().any(|(x, _)| name == x),
            ExprKind::Num(_) | ExprKind::Bool(_) | ExprKind::Bin(..) | ExprKind::Cast(..) |
            ExprKind::Not(_) | ExprKind::Neg(_) => true,
            _ => false,
        }));
    }

    fn after(&mut self, s: &Stmt) {
        let drop = |conds: &mut Vec<Expr>, x: &str| conds.retain(|c| Self::of(c).iter().all(|n| !touches(n, x)));
        match &s.kind {
            StmtKind::Assign(x, e) => {
                drop(&mut self.conds, x);
                self.lets.retain(|l| &l.0 != x);
                if calling(e) {
                    self.after_call(e);
                }
                if matches!(e.kind, ExprKind::Num(_)) && !x.contains('.') {
                    self.conds.push(bin("==", var(s.line, x), e.clone()));
                }
            }
            StmtKind::Store(x, _, e) => {
                drop(&mut self.conds, x);
                if calling(e) {
                    self.after_call(e);
                }
            }
            StmtKind::Let(mutable, x, _, e) => {
                let pure = !mutable && !calling(e);
                self.lets.push((x.clone(), pure.then(|| e.clone())));
                if calling(e) {
                    self.after_call(e);
                }
            }
            StmtKind::Assert(_) => {}
            StmtKind::Call(marker, args) if marker == "#retire" => {
                for x in args.iter().flat_map(Self::of) {
                    drop(&mut self.conds, &x);
                    self.lets.retain(|(name, _)| name != &x);
                }
            }
            _ => self.conds.clear(),
        }
    }

    fn fact(&self) -> Option<Expr> {
        let mut out: Option<Expr> = None;
        for c in &self.conds {
            let mut c = c.clone();
            for (x, e) in self.lets.iter().rev() {
                let Some(e) = e else {
                    if Self::of(&c).iter().any(|n| touches(n, x)) {
                        c = ex(c.line, ExprKind::Bool(true));
                    }
                    continue;
                };
                c = crate::lower::rebuild(&c, &|y| match &y.kind {
                    ExprKind::Var(v) if v == x => Some(e.clone()),
                    _ => None,
                });
            }
            if matches!(c.kind, ExprKind::Bool(true)) || calling(&c) {
                continue;
            }
            out = Some(match out {
                None => c,
                Some(o) => bin("&&", o, c),
            });
        }
        out
    }
}

struct Exits {
    flag: Option<String>,
    facts: Vec<Option<Expr>>,
}

fn elim(list: &[Stmt], path: &Path, how: &mut Exits) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    let mut path = path.clone();
    for (k, s) in list.iter().enumerate() {
        let rest = &list[k + 1..];
        match &s.kind {
            StmtKind::Break => {
                let Some(flag) = how.flag.clone() else { return Err(format!("line {}: a break outside a loop", s.line)) };
                how.facts.push(path.fact());
                out.push(Stmt { line: s.line, kind: StmtKind::Assign(flag.clone(), num(s.line, 1)) });
                return Ok(out);
            }
            _ if is_continue(s) => return Ok(out),
            StmtKind::Return(_) | StmtKind::ReturnUnit => {
                out.push(s.clone());
                return Ok(out);
            }
            StmtKind::If(c, a, b) if exits(s) => {
                let falls = |b: &[Stmt]| !crate::lower::must_return(b) && !b.iter().any(|x| matches!(x.kind, StmtKind::Break) || is_continue(x));
                if falls(a) && falls(b) && has(rest, &|x| matches!(x.kind, StmtKind::While(..))) {
                    return Err(format!("line {}: a loop after an if that may break or continue on one side only cannot be lowered yet; put the rest in an else", s.line));
                }
                let side = |body: &[Stmt], fact: Expr, how: &mut Exits| -> Res<Vec<Stmt>> {
                    let mut p = path.clone();
                    if !calling(&fact) {
                        p.conds.push(fact);
                    }
                    let whole: Vec<Stmt> = body.iter().chain(rest).cloned().collect();
                    elim(&whole, &p, how)
                };
                let yes = side(a, c.clone(), how)?;
                let no = side(b, ex(c.line, ExprKind::Not(Box::new(c.clone()))), how)?;
                out.push(Stmt { line: s.line, kind: StmtKind::If(c.clone(), yes, no) });
                return Ok(out);
            }
            StmtKind::Match(e, arms) if exits(s) => {
                let mut list = vec![];
                for (p, body) in arms {
                    let mut q = path.clone();
                    q.conds.clear();
                    let whole: Vec<Stmt> = body.iter().chain(rest).cloned().collect();
                    list.push((p.clone(), elim(&whole, &q, how)?));
                }
                out.push(Stmt { line: s.line, kind: StmtKind::Match(e.clone(), list) });
                return Ok(out);
            }
            _ => {
                path.after(s);
                out.push(s.clone());
            }
        }
    }
    Ok(out)
}

fn pull(e: &Expr, out: &std::cell::RefCell<Vec<Stmt>>) -> Expr {
    crate::lower::rebuild(e, &|x| match &x.kind {
        ExprKind::Call(f, args) if !f.starts_with('#') => {
            let args = args.iter().map(|a| pull(a, out)).collect();
            let t = format!("pel_call{}_{}", x.line, out.borrow().len());
            let call = ex(x.line, ExprKind::Call(f.clone(), args));
            out.borrow_mut().push(Stmt { line: x.line, kind: StmtKind::Let(false, t.clone(), None, call) });
            Some(var(x.line, &t))
        }
        _ => None,
    })
}

fn hoist(s: &Stmt) -> Option<Vec<Stmt>> {
    let out = std::cell::RefCell::new(vec![]);
    let inner = |args: &[Expr]| args.iter().any(calling);
    let top = |e: &Expr| match &e.kind {
        ExprKind::Call(f, args) if !f.starts_with('#') => match inner(args) {
            true => Some(ex(e.line, ExprKind::Call(f.clone(), args.iter().map(|a| pull(a, &out)).collect()))),
            false => None,
        },
        _ if calling(e) => Some(pull(e, &out)),
        _ => None,
    };
    let kind = match &s.kind {
        StmtKind::Let(m, x, t, e) => StmtKind::Let(*m, x.clone(), t.clone(), top(e)?),
        StmtKind::Assign(x, e) => StmtKind::Assign(x.clone(), top(e)?),
        StmtKind::Return(e) => StmtKind::Return(top(e)?),
        StmtKind::Call(f, args) if !f.starts_with('#') && inner(args) => StmtKind::Call(f.clone(), args.iter().map(|a| pull(a, &out)).collect()),
        StmtKind::If(c, a, b) if calling(c) => StmtKind::If(pull(c, &out), a.clone(), b.clone()),
        StmtKind::Store(x, i, e) if calling(i) || calling(e) => StmtKind::Store(x.clone(), pull(i, &out), pull(e, &out)),
        _ => return None,
    };
    let mut list = out.into_inner();
    list.push(Stmt { line: s.line, kind });
    Some(list)
}

fn walk(list: Vec<Stmt>, top: bool, fors: &mut Vec<String>) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    let later: Vec<bool> = (0..list.len()).map(|k| calls(&list[k + 1..])).collect();
    for (k, s) in list.into_iter().enumerate() {
        let line = s.line;
        let top = top && !later[k];
        match s.kind {
            StmtKind::If(c, a, b) if matches!(&c.kind, ExprKind::Call(f, _) if f == "#for") => {
                let ExprKind::Call(_, args) = c.kind else { unreachable!() };
                let [Expr { kind: ExprKind::Var(i), .. }, lo, hi] = args.as_slice() else { return Err(format!("line {line}: a for loop")) };
                let Some(Stmt { kind: StmtKind::While(cond, mut invs, m, body), .. }) = a.into_iter().next() else {
                    return Err(format!("line {line}: a for loop"));
                };
                let _ = b;
                let mut moved = vec![];
                crate::syntax::changed(&body, false, &mut moved);
                if moved.iter().any(|m| &m.0 == i) {
                    return Err(format!("line {line}: the counter {i} of a for loop is assigned in its body"));
                }
                let steady = Path::of(lo).iter().all(|n| moved.iter().all(|m| !touches(n, &m.0)));
                if steady && !calling(lo) {
                    invs.insert(0, bin("<=", lo.clone(), var(line, i)));
                }
                let body = walk(body, false, &mut vec![])?;
                let (before, body, after) = early(line, &mut invs, body);
                let step = Stmt { line, kind: StmtKind::Assign(i.clone(), bin("+", var(line, i), num(line, 1))) };
                let start = match fors.contains(i) {
                    true => StmtKind::Assign(i.clone(), lo.clone()),
                    false => {
                        fors.push(i.clone());
                        StmtKind::Let(true, i.clone(), Some("usize".into()), lo.clone())
                    }
                };
                let _ = hi;
                out.push(Stmt { line, kind: start });
                out.extend(before);
                out.extend(looped(Stmt { line, kind: StmtKind::While(cond, invs, m, body) }, false, Some(step))?);
                out.extend(after);
            }
            StmtKind::If(c, a, b) => {
                let kind = StmtKind::If(c, walk(a, false, &mut vec![])?, walk(b, false, &mut vec![])?);
                out.push(Stmt { line, kind });
            }
            StmtKind::Match(e, arms) => {
                let mut list = vec![];
                for (p, b) in arms {
                    list.push((p, walk(b, false, &mut vec![])?));
                }
                out.push(Stmt { line, kind: StmtKind::Match(e, list) });
            }
            StmtKind::While(c, mut invs, m, body) => {
                let body = walk(body, false, &mut vec![])?;
                let (before, body, after) = early(line, &mut invs, body);
                out.extend(before);
                out.extend(looped(Stmt { line, kind: StmtKind::While(c, invs, m, body) }, top, None)?);
                out.extend(after);
            }
            StmtKind::Break => out.push(Stmt { line, kind: StmtKind::Break }),
            kind => out.push(Stmt { line, kind }),
        }
    }
    Ok(out)
}

fn looped(s: Stmt, top: bool, step: Option<Stmt>) -> Res<Vec<Stmt>> {
    let line = s.line;
    let StmtKind::While(c, mut invs, m, body) = s.kind else { unreachable!() };
    let breaks = body.iter().any(|x| has(std::slice::from_ref(x), &|y| matches!(y.kind, StmtKind::Break)) && !matches!(x.kind, StmtKind::While(..)));
    for e in invs.iter_mut() {
        if let ExprKind::Call(f, a) = &e.kind {
            if f == "#unless_break" || f == "#on_break" {
                let inner = a[0].clone();
                let op = if f == "#unless_break" { "==" } else { "!=" };
                *e = match breaks {
                    true => bin("==>", bin(op, var(line, &format!("{FLAG}{line}")), num(line, 0)), inner),
                    false if f == "#on_break" => return Err(format!("line {}: invariant on break needs a loop with a break", e.line)),
                    false => inner,
                };
            }
        }
    }
    let goes = body.iter().any(|x| has(std::slice::from_ref(x), &is_continue) && !matches!(x.kind, StmtKind::While(..)));
    let plain = |mut body: Vec<Stmt>, step: Option<Stmt>, invs: Vec<Expr>| {
        body.extend(step);
        Ok(vec![Stmt { line, kind: StmtKind::While(c.clone(), invs, m.clone(), body) }])
    };
    if !breaks && !goes {
        return plain(body, step, invs);
    }
    let _ = top;
    let mut whole = body.clone();
    whole.extend(step.clone());
    for g in crate::syntax::bounds(&c, &whole) {
        invs.push(g);
    }
    let flag = format!("{FLAG}{line}");
    let mut how = Exits { flag: breaks.then(|| flag.clone()), facts: vec![] };
    let mut body = elim(&body, &Path { conds: vec![], lets: vec![] }, &mut how)?;
    if !breaks {
        return plain(body, step, invs);
    }
    if let Some(step) = step {
        body.push(Stmt { line, kind: StmtKind::If(bin("==", var(line, &flag), num(line, 0)), vec![step], vec![]) });
    }
    let fact = match how.facts.iter().all(|f| f.is_some()) {
        true => how.facts.iter().flatten().cloned().reduce(|a, b| bin("||", a, b)),
        false => None,
    };
    if let Some(p) = fact {
        invs.push(bin("==>", bin("!=", var(line, &flag), num(line, 0)), p));
    }
    let cond = bin("&&", bin("==", var(line, &flag), num(line, 0)), c);
    let mut out = vec![Stmt { line, kind: StmtKind::Let(true, flag.clone(), Some("u64".into()), num(line, 0)) }];
    out.push(Stmt { line, kind: StmtKind::While(cond, invs, m, body) });
    measures(&mut out);
    Ok(out)
}

fn kind_of(e: &Expr, known: &[(String, String)]) -> Option<String> {
    match &e.kind {
        ExprKind::Cast(_, t) => Some(t.clone()),
        ExprKind::Len(_) => Some("usize".into()),
        ExprKind::Bool(_) | ExprKind::Not(_) => Some("bool".into()),
        ExprKind::Var(x) => known.iter().rev().find(|k| k.0 == *x).map(|k| k.1.clone()),
        ExprKind::Index(s, _) => match &s.kind {
            ExprKind::Var(x) => known.iter().rev().find(|k| k.0 == format!("{x}[]")).map(|k| k.1.clone()),
            _ => None,
        },
        ExprKind::Bin(op, a, b) => match *op {
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "==>" => Some("bool".into()),
            _ => kind_of(a, known).or_else(|| kind_of(b, known)),
        },
        ExprKind::If(_, a, b) => kind_of(a, known).or_else(|| kind_of(b, known)),
        _ => None,
    }
}

fn chosen(body: Vec<Stmt>, known: &mut Vec<(String, String)>, fixed: &mut Vec<String>) -> Res<Vec<Stmt>> {
    let mut out = vec![];
    let (types, names) = (known.len(), fixed.len());
    for s in body {
        let line = s.line;
        let kind = match s.kind {
            StmtKind::Let(mutable, name, ty, Expr { kind: ExprKind::If(c, a, b), .. }) => {
                let Some(ty) = ty.or_else(|| kind_of(&a, known)).or_else(|| kind_of(&b, known)) else {
                    return Err(format!("line {line}: write the type of {name}, as in `let {name}: usize = if ...`"));
                };
                let start = match ty.as_str() {
                    "bool" => ExprKind::Bool(false),
                    _ => ExprKind::Num(0),
                };
                known.push((name.clone(), ty.clone()));
                out.push(Stmt { line, kind: StmtKind::Let(true, name.clone(), Some(ty), Expr { line, kind: start }) });
                let set = |e: Expr| vec![Stmt { line, kind: StmtKind::Assign(name.clone(), e) }];
                out.push(Stmt { line, kind: StmtKind::If(*c, set(*a), set(*b)) });
                fixed.retain(|x| *x != name);
                if !mutable {
                    fixed.push(name);
                }
                continue;
            }
            StmtKind::Let(mutable, name, ty, e) => {
                if let Some(t) = ty.clone().or_else(|| kind_of(&e, known)) {
                    known.push((name.clone(), t));
                }
                fixed.retain(|x| *x != name);
                StmtKind::Let(mutable, name, ty, e)
            }
            StmtKind::Assign(name, _) if fixed.contains(&name) => return Err(format!("line {line}: {name} is not a mutable variable")),
            StmtKind::If(c, a, b) => StmtKind::If(c, chosen(a, known, fixed)?, chosen(b, known, fixed)?),
            StmtKind::While(c, invs, m, b) => StmtKind::While(c, invs, m, chosen(b, known, fixed)?),
            StmtKind::Match(e, arms) => StmtKind::Match(e, arms.into_iter().map(|(p, b)| Ok((p, chosen(b, known, fixed)?))).collect::<Res<Vec<_>>>()?),
            other => other,
        };
        out.push(Stmt { line, kind });
    }
    known.truncate(types);
    fixed.truncate(names);
    Ok(out)
}

pub fn desugar(items: &mut [Item]) -> Res<()> {
    for item in items.iter_mut() {
        if let Item::Fn(f) = item {
            if let Some(body) = f.body.take() {
                let body = match f.ghost {
                    true => body,
                    false => {
                        let mut known: Vec<(String, String)> = f.params.iter().map(|(x, ty)| match ty {
                            crate::syntax::Type::Name(t, _) => (x.clone(), t.clone()),
                            crate::syntax::Type::Slice(_, t, _) => (format!("{x}[]"), t.clone()),
                        }).collect();
                        chosen(body, &mut known, &mut vec![])?
                    }
                };
                let plain = match &f.result {
                    Some((r, crate::syntax::Type::Name(t, None))) if t != "bool" && !f.ghost && (f.reads.is_some() || f.writes) => Some((r.clone(), t.clone(), f.ensures.clone())),
                    _ => None,
                };
                EARLY.with(|e| *e.borrow_mut() = plain);
                let walked = walk(body, true, &mut vec![]);
                EARLY.with(|e| *e.borrow_mut() = None);
                let body = walked?;
                if has(&body, &is_continue) {
                    return Err(format!("line {}: a continue outside a loop", f.line));
                }
                f.body = Some(body);
            }
        }
    }
    Ok(())
}

pub fn hoisted(body: &mut Vec<Stmt>) {
    let list: Vec<Stmt> = std::mem::take(body).into_iter().flat_map(|s| hoist(&s).unwrap_or_else(|| vec![s])).collect();
    *body = list;
    for s in body.iter_mut() {
        match &mut s.kind {
            StmtKind::If(_, a, b) => {
                hoisted(a);
                hoisted(b);
            }
            StmtKind::While(_, _, _, b) => hoisted(b),
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| hoisted(b)),
            _ => {}
        }
    }
}

pub fn measures(body: &mut [Stmt]) {
    for s in body.iter_mut() {
        match &mut s.kind {
            StmtKind::While(c, _, m, inner) => {
                if let ExprKind::Bin("&&", f, _) = &c.kind {
                    if let ExprKind::Bin("==", v, _) = &f.kind {
                        if let ExprKind::Var(x) = &v.kind {
                            let wrapped = matches!(&m.kind, ExprKind::If(t, _, _) if matches!(&t.kind, ExprKind::Bin("==", a, _) if matches!(&a.kind, ExprKind::Var(y) if y == x)));
                            if x.starts_with(FLAG) && !crate::syntax::missing(m) && !wrapped {
                                let line = m.line;
                                let one = bin("==", var(line, x), num(line, 1));
                                *m = ex(line, ExprKind::If(Box::new(one), Box::new(num(line, 0)), Box::new(bin("+", m.clone(), num(line, 1)))));
                            }
                        }
                    }
                }
                measures(inner);
            }
            StmtKind::If(_, a, b) => {
                measures(a);
                measures(b);
            }
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| measures(b)),
            _ => {}
        }
    }
}

fn test_flag(e: &Expr, flag: &str, value: i128) -> bool {
    matches!(&e.kind, ExprKind::Bin("==", a, b)
        if matches!(&a.kind, ExprKind::Var(x) if x == flag) && matches!(b.kind, ExprKind::Num(n) if n == value))
}

pub(crate) fn continuing<'a>(line: u32, cond: &Expr, measure: &'a Expr) -> Option<(String, &'a Expr)> {
    let flag = format!("{FLAG}{line}");
    let ExprKind::Bin("&&", test, _) = &cond.kind else { return None };
    let ExprKind::If(ended, zero, next) = &measure.kind else { return None };
    let ExprKind::Bin("+", base, one) = &next.kind else { return None };
    if test_flag(test, &flag, 0) && test_flag(ended, &flag, 1)
        && matches!(zero.kind, ExprKind::Num(0)) && matches!(one.kind, ExprKind::Num(1)) {
        Some((flag, base))
    } else {
        None
    }
}

pub(crate) fn exit_fact(e: &Expr, flag: &str) -> bool {
    matches!(&e.kind, ExprKind::Bin("==>", a, _)
        if matches!(&a.kind, ExprKind::Bin("!=", x, zero)
            if matches!(&x.kind, ExprKind::Var(v) if v == flag) && matches!(zero.kind, ExprKind::Num(0))))
}
