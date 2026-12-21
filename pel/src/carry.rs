use crate::alias::names;
use crate::syntax::{changed, Expr, ExprKind, FnDef, Stmt, StmtKind, Type};

thread_local! {
    static CONTRACTS: std::cell::RefCell<Vec<FnDef>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn know(fns: Vec<FnDef>) {
    CONTRACTS.with(|c| *c.borrow_mut() = fns);
}

fn contract(name: &str) -> Option<FnDef> {
    CONTRACTS.with(|c| c.borrow().iter().find(|f| f.name == name).cloned())
}

pub fn heads(name: &str) -> Vec<String> {
    let Some(f) = contract(name) else { return vec![] };
    f.ensures.iter().filter_map(|e| match &e.kind {
        ExprKind::Call(g, _) => Some(format!("spec_{g}")),
        _ => None,
    }).collect()
}

fn conjuncts(e: &Expr, out: &mut Vec<Expr>) {
    match &e.kind {
        ExprKind::Bin("&&", a, b) => {
            conjuncts(a, out);
            conjuncts(b, out);
        }
        _ => out.push(e.clone()),
    }
}

fn olds(e: &Expr) -> bool {
    let found = std::cell::Cell::new(false);
    crate::lower::rebuild(e, &|x| {
        match &x.kind {
            ExprKind::Old(_) => found.set(true),
            ExprKind::Quant(_, q, ..) => {
                if CLASH.with(|c| c.borrow().contains(q)) {
                    found.set(true);
                }
            }
            _ => {}
        }
        None
    });
    found.get()
}

thread_local! {
    static FIXED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn fixed(params: &[(String, Type)]) {
    let names = params.iter().filter(|p| matches!(p.1, Type::Slice(false, ..))).map(|p| p.0.clone()).collect();
    FIXED.with(|f| *f.borrow_mut() = names);
}

thread_local! {
    static CLASH: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn ensured(g: &str, list: &[Expr], result: Option<&str>) -> Vec<Expr> {
    let Some(d) = contract(g) else { return vec![] };
    if d.ghost || d.params.len() != list.len() || list.iter().any(calls) {
        return vec![];
    }
    let mut map: Vec<(String, Expr)> = d.params.iter().map(|p| p.0.clone()).zip(list.iter().cloned()).collect();
    let mut clash: Vec<String> = map.iter().map(|m| m.0.clone()).collect();
    list.iter().for_each(|a| clash.extend(of(a)));
    match (&d.result, result) {
        (Some((r, _)), Some(x)) => {
            clash.push(r.clone());
            clash.push(x.to_string());
            map.push((r.clone(), Expr { line: 0, kind: ExprKind::Var(x.to_string()) }));
        }
        (Some((r, _)), None) => clash.push(r.clone()),
        _ => {}
    }
    CLASH.with(|c| *c.borrow_mut() = clash);
    let mut all = vec![];
    d.ensures.iter().for_each(|e| conjuncts(e, &mut all));
    let bound = |e: &Expr| {
        let out = std::cell::RefCell::new(vec![]);
        crate::lower::rebuild(e, &|x| {
            if let ExprKind::Quant(_, q, ..) = &x.kind {
                out.borrow_mut().push(q.clone());
            }
            None
        });
        out.into_inner()
    };
    let out = all
        .iter()
        .filter(|e| !olds(e) && of(e).iter().all(|n| bound(e).contains(n) || map.iter().any(|m| &m.0 == n)))
        .map(|e| {
            crate::lower::rebuild(e, &|x| match &x.kind {
                ExprKind::Var(n) => map.iter().find(|m| &m.0 == n).map(|m| m.1.clone()),
                _ => None,
            })
        })
        .collect();
    CLASH.with(|c| c.borrow_mut().clear());
    out
}

fn lasting(e: &Expr, rest: &[Stmt]) -> bool {
    let (mut vars, mut stores) = (vec![], vec![]);
    touched(rest, &mut vars, &mut stores);
    vars.extend(stores.into_iter().map(|s| s.0));
    !olds(e) && of(e).iter().all(|n| !hit(n, &vars))
}

fn pure(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(a) => matches!(a.kind, ExprKind::Var(_)),
        ExprKind::Not(a) => pure(a),
        ExprKind::Bin(_, a, b) => pure(a) && pure(b),
        _ => false,
    }
}

fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ExprKind::Num(x), ExprKind::Num(y)) => x == y,
        (ExprKind::Var(x), ExprKind::Var(y)) => x == y,
        (ExprKind::Len(x), ExprKind::Len(y)) | (ExprKind::Not(x), ExprKind::Not(y)) => same(x, y),
        (ExprKind::Bin(o, x, y), ExprKind::Bin(p, z, w)) => o == p && same(x, z) && same(y, w),
        _ => false,
    }
}

fn simple(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Num(_) | ExprKind::Var(_) => true,
        ExprKind::Len(a) => matches!(a.kind, ExprKind::Var(_)),
        _ => false,
    }
}

fn of(e: &Expr) -> Vec<String> {
    let mut out = vec![];
    names(e, &mut out);
    out
}

fn breaks(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Break => true,
        StmtKind::If(_, a, b) => breaks(a) || breaks(b),
        StmtKind::Match(_, arms) => arms.iter().any(|(_, b)| breaks(b)),
        _ => false,
    })
}

fn kept(e: &Expr, rest: &[Stmt]) -> bool {
    if of(e).iter().any(|n| n == "read" || n == "write") {
        return false;
    }
    let mut moved = vec![];
    changed(rest, false, &mut moved);
    match pure(e) {
        true => of(e).iter().all(|n| moved.iter().all(|m| &m.0 != n)),
        false => lasting(e, rest),
    }
}

fn quantified(e: &Expr) -> bool {
    let found = std::cell::Cell::new(false);
    crate::lower::rebuild(e, &|x| {
        if matches!(&x.kind, ExprKind::Quant(..)) {
            found.set(true);
        }
        None
    });
    found.get()
}

fn bulk(e: &Expr, rest: &[Stmt]) -> bool {
    let fixed = FIXED.with(|f| of(e).iter().any(|n| f.borrow().contains(n)));
    !(quantified(e) && fixed) && kept(e, rest)
}

pub fn standing(body: &mut [Stmt], known: &[Expr]) {
    let mut facts = known.to_vec();
    for k in 0..body.len() {
        let (head, rest) = body.split_at_mut(k + 1);
        let s = &mut head[k];
        let line = s.line;
        match &mut s.kind {
            StmtKind::While(c, invs, _, inner) => {
                for f in facts.clone() {
                    if invs.iter().all(|i| !same(i, &f)) {
                        invs.push(Expr { line, kind: f.kind });
                    }
                }
                standing(inner, &facts);
                if !breaks(inner) {
                    let done = Expr { line, kind: ExprKind::Not(Box::new(c.clone())) };
                    let after: Vec<Expr> = invs.iter().chain([&done]).filter(|i| kept(i, rest)).cloned().collect();
                    for a in after {
                        if facts.iter().all(|f| !same(f, &a)) {
                            facts.push(a);
                        }
                    }
                }
            }
            StmtKind::Assert(e) if kept(e, rest) => facts.push(e.clone()),
            StmtKind::Let(_, x, _, Expr { kind: ExprKind::Call(g, list), .. }) | StmtKind::Assign(x, Expr { kind: ExprKind::Call(g, list), .. }) => {
                for f in ensured(g, list, Some(x)) {
                    if bulk(&f, rest) && facts.iter().all(|k| shape(k) != shape(&f)) {
                        facts.push(f);
                    }
                }
            }
            StmtKind::Call(g, list) => {
                for f in ensured(g, list, None) {
                    if bulk(&f, rest) && facts.iter().all(|k| shape(k) != shape(&f)) {
                        facts.push(f);
                    }
                }
            }
            StmtKind::Let(false, x, _, e) if simple(e) || (pure(e) && !truth(e) && !of(e).contains(x)) => {
                let var = Expr { line, kind: ExprKind::Var(x.clone()) };
                let same = Expr { line, kind: ExprKind::Bin("==", Box::new(var), Box::new(e.clone())) };
                if kept(&same, rest) {
                    facts.push(same);
                }
            }
            StmtKind::If(c, a, b) => {
                standing(a, &facts);
                standing(b, &facts);
                let leaves = matches!(a.last().map(|s| &s.kind), Some(StmtKind::Return(_) | StmtKind::ReturnUnit | StmtKind::Break));
                if leaves && b.is_empty() && !calls(c) {
                    let no = Expr { line, kind: ExprKind::Not(Box::new(c.clone())) };
                    if kept(&no, rest) && facts.iter().all(|f| !same(f, &no)) {
                        facts.push(no);
                    }
                }
            }
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| standing(b, &facts)),
            _ => {}
        }
    }
}

fn shape(e: &Expr) -> String {
    let text = format!("{:?}", e.kind);
    let mut out = String::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find("line: ") {
        out += &rest[..at];
        rest = rest[at + 6..].trim_start_matches(|c: char| c.is_ascii_digit()).trim_start_matches(", ");
    }
    out + rest
}

fn calls(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call(..) | ExprKind::Make(..) | ExprKind::Part(..) | ExprKind::Match(..) => true,
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => calls(a),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => calls(a) || calls(b),
        ExprKind::If(a, b, c) | ExprKind::Quant(_, _, a, b, c) => calls(a) || calls(b) || calls(c),
        _ => false,
    }
}

fn args(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Call(g, list) => {
            let mine = contract(g).filter(|d| d.params.len() == list.len());
            for (k, a) in list.iter().enumerate() {
                if mine.as_ref().is_some_and(|d| !matches!(d.params[k].1, Type::Slice(true, ..))) {
                    args(a, out);
                    continue;
                }
                match &a.kind {
                    ExprKind::Var(x) | ExprKind::Part(x, ..) if FIXED.with(|f| f.borrow().contains(x)) => {}
                    ExprKind::Var(x) | ExprKind::Part(x, ..) => out.push(x.clone()),
                    _ => args(a, out),
                }
            }
        }
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => args(a, out),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => {
            args(a, out);
            args(b, out);
        }
        ExprKind::If(a, b, c) => {
            args(a, out);
            args(b, out);
            args(c, out);
        }
        _ => {}
    }
}

fn touched(body: &[Stmt], vars: &mut Vec<String>, stores: &mut Vec<(String, Expr)>) {
    for s in body {
        match &s.kind {
            StmtKind::Assign(x, e) | StmtKind::Let(_, x, _, e) => {
                vars.push(x.clone());
                args(e, vars);
            }
            StmtKind::Array(x, ..) => vars.push(x.clone()),
            StmtKind::Store(x, i, e) => {
                stores.push((x.clone(), i.clone()));
                args(i, vars);
                args(e, vars);
            }
            StmtKind::Call(g, list) => args(&Expr { line: s.line, kind: ExprKind::Call(g.clone(), list.clone()) }, vars),
            StmtKind::Return(e) | StmtKind::Assert(e) => args(e, vars),
            StmtKind::If(c, a, b) => {
                args(c, vars);
                touched(a, vars, stores);
                touched(b, vars, stores);
            }
            StmtKind::While(c, _, _, b) => {
                args(c, vars);
                touched(b, vars, stores);
            }
            StmtKind::Match(e, arms) => {
                args(e, vars);
                arms.iter().for_each(|(p, b)| {
                    vars.extend(p.binds.iter().cloned());
                    touched(b, vars, stores);
                });
            }
            _ => {}
        }
    }
}

fn hit(name: &str, moved: &[String]) -> bool {
    let base = |n: &str| n.split('.').next().unwrap_or(n).to_string();
    moved.iter().any(|m| m == name || base(m) == name || base(name) == *m)
}

fn only_at(e: &Expr, s: &str, p: &str) -> bool {
    match &e.kind {
        ExprKind::Var(x) | ExprKind::Old(x) => x != s,
        ExprKind::Index(a, i) if matches!(&a.kind, ExprKind::Var(x) if x == s) => matches!(&i.kind, ExprKind::Var(j) if j == p),
        ExprKind::Len(a) if matches!(&a.kind, ExprKind::Var(x) if x == s) => true,
        ExprKind::Part(x, a, b, _) => x != s && only_at(a, s, p) && only_at(b, s, p),
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => only_at(a, s, p),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => only_at(a, s, p) && only_at(b, s, p),
        ExprKind::Call(_, list) | ExprKind::Make(_, _, list) => list.iter().all(|a| only_at(a, s, p)),
        ExprKind::If(a, b, c) => only_at(a, s, p) && only_at(b, s, p) && only_at(c, s, p),
        ExprKind::Match(a, arms) => only_at(a, s, p) && arms.iter().all(|(_, e)| only_at(e, s, p)),
        ExprKind::Quant(_, q, a, b, c) => q != p && only_at(a, s, p) && only_at(b, s, p) && only_at(c, s, p),
        ExprKind::Num(_) | ExprKind::Bool(_) => true,
    }
}

fn beyond(at: &Expr, hi: &Expr) -> bool {
    shape(at) == shape(hi) || matches!(&at.kind, ExprKind::Bin("+", a, _) if shape(a) == shape(hi))
}

fn lasts(fact: &Expr, body: &[Stmt]) -> bool {
    let (mut vars, mut stores) = (vec![], vec![]);
    touched(body, &mut vars, &mut stores);
    let used = of(fact);
    if used.iter().any(|n| hit(n, &vars) || n == "read" || n == "write") {
        return false;
    }
    let written: Vec<&(String, Expr)> = stores.iter().filter(|(s, _)| used.contains(s)).collect();
    if written.is_empty() {
        return true;
    }
    let ExprKind::Quant(true, p, lo, hi, inner) = &fact.kind else { return false };
    written.iter().all(|(s, at)| !of(lo).contains(s) && !of(hi).contains(s) && only_at(inner, s, p) && beyond(at, hi))
}

fn unmark(e: &Expr) -> Expr {
    match &e.kind {
        ExprKind::Bin("&&", a, b) => match &a.kind {
            ExprKind::Bin("==", x, y) if shape(x) == shape(y) => unmark(b),
            _ => e.clone(),
        },
        _ => e.clone(),
    }
}

fn truth(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bool(_) | ExprKind::Not(_) | ExprKind::Quant(..) => true,
        ExprKind::Bin(op, ..) => ["<", "<=", ">", ">=", "==", "!=", "&&", "||", "==>", "<==>"].contains(op),
        ExprKind::If(_, a, _) => truth(a),
        _ => false,
    }
}

pub fn frame(body: &mut [Stmt], known: &[Expr], inside: bool, arrays: &mut Vec<String>) {
    let mut facts = known.to_vec();
    let drop = |facts: &mut Vec<Expr>, moved: &[String]| facts.retain(|f| of(f).iter().all(|n| !hit(n, moved)));
    for s in body.iter_mut() {
        let line = s.line;
        match &mut s.kind {
            StmtKind::While(c, invs, _, inner) => {
                if inside {
                    for f in &facts {
                        if lasts(f, inner) && invs.iter().all(|i| shape(i) != shape(f)) && of(f).iter().all(|n| !arrays.contains(n)) {
                            invs.push(Expr { line, kind: f.kind.clone() });
                        }
                    }
                }
                let mut start = invs.clone();
                if !calls(c) {
                    start.push(c.clone());
                }
                frame(inner, &start, true, arrays);
                facts.retain(|f| lasts(f, inner));
            }
            StmtKind::Assert(e) => facts.push(unmark(e)),
            StmtKind::Let(_, x, _, e) => {
                let mut moved = vec![x.clone()];
                args(e, &mut moved);
                drop(&mut facts, &moved);
                if !calls(e) && !truth(e) && !matches!(e.kind, ExprKind::Cast(..)) && !of(e).contains(x) {
                    let var = Expr { line, kind: ExprKind::Var(x.clone()) };
                    facts.push(Expr { line, kind: ExprKind::Bin("==", Box::new(var), Box::new(e.clone())) });
                }
            }
            StmtKind::Array(x, ..) => {
                arrays.push(x.clone());
                drop(&mut facts, &[x.clone()]);
            }
            StmtKind::If(c, a, b) => {
                let mut yes = facts.clone();
                let mut no = facts.clone();
                if !calls(c) {
                    yes.push(c.clone());
                    no.push(Expr { line, kind: ExprKind::Not(Box::new(c.clone())) });
                }
                frame(a, &yes, inside, arrays);
                frame(b, &no, inside, arrays);
                let (mut vars, mut stores) = (vec![], vec![]);
                touched(a, &mut vars, &mut stores);
                touched(b, &mut vars, &mut stores);
                vars.extend(stores.into_iter().map(|s| s.0));
                drop(&mut facts, &vars);
            }
            StmtKind::Match(e, arms) => {
                let mut vars = vec![];
                args(e, &mut vars);
                for (p, b) in arms.iter_mut() {
                    let mut here = facts.clone();
                    drop(&mut here, &p.binds);
                    frame(b, &here, inside, arrays);
                    let mut stores = vec![];
                    vars.extend(p.binds.iter().cloned());
                    touched(b, &mut vars, &mut stores);
                    vars.extend(stores.into_iter().map(|s| s.0));
                }
                drop(&mut facts, &vars);
            }
            _ => {
                let (mut vars, mut stores) = (vec![], vec![]);
                touched(std::slice::from_ref(s), &mut vars, &mut stores);
                vars.extend(stores.into_iter().map(|s| s.0));
                drop(&mut facts, &vars);
            }
        }
    }
}

pub fn ranges(body: &mut [Stmt], typed: &mut Vec<(String, i128)>) {
    for s in body.iter_mut() {
        let line = s.line;
        match &mut s.kind {
            StmtKind::Let(true, x, Some(t), _) => {
                let top = match t.as_str() {
                    "u8" => 255,
                    "u16" => 65535,
                    "u32" => 4294967295,
                    _ => continue,
                };
                typed.retain(|(n, _)| n != x);
                typed.push((x.clone(), top));
            }
            StmtKind::While(_, invs, _, inner) => {
                ranges(inner, &mut typed.clone());
                let (mut vars, mut stores) = (vec![], vec![]);
                touched(inner, &mut vars, &mut stores);
                for (x, top) in typed.iter() {
                    let var = Expr { line, kind: ExprKind::Var(x.clone()) };
                    let fact = Expr { line, kind: ExprKind::Bin("<=", Box::new(var), Box::new(Expr { line, kind: ExprKind::Num(*top) })) };
                    if vars.contains(x) && invs.iter().all(|i| shape(i) != shape(&fact)) {
                        invs.push(fact);
                    }
                }
            }
            StmtKind::If(_, a, b) => {
                ranges(a, &mut typed.clone());
                ranges(b, &mut typed.clone());
            }
            StmtKind::Match(_, arms) => arms.iter_mut().for_each(|(_, b)| ranges(b, &mut typed.clone())),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::syntax::{parse, with_hints, Expr, ExprKind, Item, StmtKind};

    fn kept(src: &str) -> Vec<Expr> {
        let mut items = parse(src).unwrap();
        with_hints(&mut items, &[]).unwrap();
        let Some(Item::Fn(f)) = items.into_iter().find(|i| matches!(i, Item::Fn(f) if f.name == "main")) else { panic!() };
        f.body.iter().flatten().find_map(|s| match &s.kind {
            StmtKind::While(_, invs, _, _) => Some(invs.clone()),
            _ => None,
        }).unwrap()
    }

    fn is_not_lt(e: &Expr, x: &str) -> bool {
        matches!(&e.kind, ExprKind::Not(c) if matches!(&c.kind, ExprKind::Bin("<", a, _) if matches!(&a.kind, ExprKind::Var(v) if v == x)))
    }

    fn calls(e: &Expr, g: &str) -> bool {
        let found = std::cell::Cell::new(false);
        crate::lower::rebuild(e, &|x| {
            if matches!(&x.kind, ExprKind::Call(n, _) if n == g) {
                found.set(true);
            }
            None
        });
        found.get()
    }

    const HEAD: &str = "spec fn ok(s: &[u8], k: nat) -> bool { k <= s.len() }\nproof fn note(s: &[u8], k: nat) ensures k == k { }\n";

    #[test]
    fn a_condition_that_left_early_stands_in_a_later_loop() {
        let src = format!("{HEAD}pub fn main(s: &[u8], a: usize) -> (r: usize) {{\n    if a < 3 {{ return 0; }}\n    let mut i: usize = 0;\n    while i < 4 invariant i <= 4 {{ i = i + 1; }}\n    return i;\n}}\n");
        assert!(kept(&src).iter().any(|e| is_not_lt(e, "a")));
    }

    #[test]
    fn a_condition_over_a_name_the_loop_assigns_does_not_stand() {
        let src = format!("{HEAD}pub fn main(s: &[u8], a: usize) -> (r: usize) {{\n    let mut b: usize = a;\n    if b < 3 {{ return 0; }}\n    let mut i: usize = 0;\n    while i < 4 invariant i <= 4 {{ i = i + 1; b = 0; }}\n    return b;\n}}\n");
        assert!(!kept(&src).iter().any(|e| is_not_lt(e, "b")));
    }

    #[test]
    fn an_assert_over_a_read_only_slice_stands_past_a_call_that_takes_it() {
        let src = format!("{HEAD}pub fn main(s: &[u8], a: usize) -> (r: usize) {{\n    assert ok(s, a);\n    note(s, 0);\n    let mut i: usize = 0;\n    while i < 4 invariant i <= 4 {{ i = i + 1; }}\n    return i;\n}}\n");
        assert!(kept(&src).iter().any(|e| calls(e, "ok")));
    }

    #[test]
    fn a_callee_guarantee_over_a_read_only_slice_stands_unless_it_is_quantified() {
        let callee = "pub fn find(s: &[u8], from: usize) -> (r: usize)\n    requires from <= s.len()\n    ensures r <= s.len(), forall j in from..r: s[j] != 0\n{ return from; }\n";
        let fns = parse(callee).unwrap().into_iter().filter_map(|i| match i {
            Item::Fn(f) => Some(f),
            _ => None,
        }).collect();
        super::know(fns);
        let src = format!("{HEAD}pub fn main(s: &[u8], a: usize) -> (r: usize) {{\n    let x = find(s, 0);\n    note(s, 0);\n    let mut i: usize = 0;\n    while i < 4 invariant i <= 4 {{ i = i + 1; }}\n    return i;\n}}\n");
        let invs = kept(&src);
        super::know(vec![]);
        assert!(invs.iter().any(|e| matches!(&e.kind, ExprKind::Bin("<=", a, _) if matches!(&a.kind, ExprKind::Var(v) if v == "x"))));
        assert!(!invs.iter().any(super::quantified));
    }

    #[test]
    fn an_assert_over_a_mutable_slice_does_not_stand_past_a_call_that_takes_it() {
        let src = format!("{HEAD}pub fn main(s: &mut [u8], a: usize) -> (r: usize) {{\n    assert ok(s, a);\n    note(s, 0);\n    let mut i: usize = 0;\n    while i < 4 invariant i <= 4 {{ i = i + 1; }}\n    return i;\n}}\n");
        assert!(!kept(&src).iter().any(|e| calls(e, "ok")));
    }
}
