use super::*;

fn only(text: &str) -> Res<FnDef> {
    parse(text)?.into_iter().find_map(|i| match i {
        Item::Fn(f) => Some(f),
        _ => None,
    }).ok_or_else(|| "no function".to_string())
}

fn first_loop(body: &[Stmt]) -> Option<&Stmt> {
    body.iter().find(|s| matches!(s.kind, StmtKind::While(..)))
}

#[test]
fn bare_reads_is_unbounded_and_writes() -> Res<()> {
    let f = only("pub fn main(out: &mut [u8]) -> (r: usize) ensures r == 0 reads writes may not return { while true { break; } return 0; }")?;
    assert!(f.unbounded && f.writes && f.diverges);
    let g = only("pub fn main(out: &mut [u8]) -> (r: usize) ensures r == 0 reads at most 2 times, at most 8 bytes { return 0; }")?;
    assert!(!g.unbounded && !g.diverges);
    Ok(())
}

#[test]
fn invariant_unless_break_is_guarded_by_the_break_flag() -> Res<()> {
    let f = only("pub fn main(out: &mut [u8]) -> (r: usize) ensures r == 0 writes may not return { let mut i: usize = 0; while true invariant i <= 1 invariant unless break i == 0 { if i == 0 { break; } } return 0; }")?;
    let body = f.body.ok_or("no body")?;
    let Some(Stmt { kind: StmtKind::While(_, invs, _, _), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    assert!(invs.iter().all(|e| !matches!(&e.kind, ExprKind::Call(n, _) if n == "#unless_break")));
    assert!(invs.iter().any(|e| matches!(&e.kind, ExprKind::Bin("==>", a, _) if matches!(&a.kind, ExprKind::Bin("==", _, z) if matches!(z.kind, ExprKind::Num(0))))));
    Ok(())
}

#[test]
fn invariant_unless_break_is_plain_without_a_break() -> Res<()> {
    let f = only("pub fn f(n: usize) -> (r: usize) ensures r == 0 { let mut i: usize = 0; while i < n invariant unless break i <= n decreases n - i { i = i + 1; } return 0; }")?;
    let body = f.body.ok_or("no body")?;
    let Some(Stmt { kind: StmtKind::While(_, invs, _, _), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    assert!(invs.iter().any(|e| matches!(&e.kind, ExprKind::Bin("<=", _, _))));
    Ok(())
}

#[test]
fn break_invariants_cover_only_early_exits() -> Res<()> {
    let f = only("pub fn f(n: usize) -> (r: usize) ensures r <= n { let mut i: usize = 0; while i < n invariant i <= n invariant on break i == 4, i < n decreases n - i { if i == 4 { break; } i = i + 1; } return i; }")?;
    let body = f.body.ok_or("no body")?;
    let Some(Stmt { kind: StmtKind::While(_, invs, _, _), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    for inv in &invs[1..3] {
        let ExprKind::Bin("==>", a, _) = &inv.kind else { return Err("unguarded break invariant".into()) };
        assert!(matches!(&a.kind, ExprKind::Bin("!=", flag, z)
            if matches!(&flag.kind, ExprKind::Var(name) if name.starts_with(crate::flow::FLAG))
            && matches!(z.kind, ExprKind::Num(0))));
    }
    let err = only("pub fn f(n: usize) -> (r: usize) ensures r <= n { let mut i: usize = 0; while i < n invariant on break i == 0 decreases n - i { i = i + 1; } return i; }").err().ok_or("missing break")?;
    assert!(err.contains("invariant on break"), "{err}");
    Ok(())
}

#[test]
fn a_return_inside_a_loop_of_an_event_function_leaves_by_break() -> Res<()> {
    let f = only("pub fn main(out: &mut [u8]) -> (r: usize) ensures r <= 1 writes may not return { let mut i: usize = 0; while true invariant i <= 1 { if i == 1 { return 1; } i = 1; } return 0; }")?;
    let body = f.body.ok_or("no body")?;
    let has_return = |list: &[Stmt]| crate::flow::has(list, &|s| matches!(s.kind, StmtKind::Return(_)));
    let Some(Stmt { kind: StmtKind::While(_, invs, _, inner), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    assert!(!has_return(inner));
    let named = |e: &Expr, prefix: &str| matches!(&e.kind, ExprKind::Var(x) if x.starts_with(prefix));
    let carried = |e: &Expr| match &e.kind {
        ExprKind::Bin("==>", a, b) => matches!(&a.kind, ExprKind::Bin("==", v, _) if named(v, "pel_ret")) && matches!(&b.kind, ExprKind::Bin("<=", v, _) if named(v, "pel_retv")),
        _ => false,
    };
    assert!(invs.iter().any(carried));
    let at = body.iter().position(|s| matches!(s.kind, StmtKind::While(..))).ok_or("no loop")?;
    assert!(matches!(&body[at + 1].kind, StmtKind::If(_, yes, _) if has_return(yes)));
    let g = only("pub fn f(n: usize) -> (r: usize) ensures r <= 1 { let mut i: usize = 0; while i < n invariant i <= n decreases n - i { if i == 1 { return 1; } i = i + 1; } return 0; }")?;
    let body = g.body.ok_or("no body")?;
    let Some(Stmt { kind: StmtKind::While(_, _, _, inner), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    assert!(has_return(inner));
    Ok(())
}

#[test]
fn a_constant_set_before_a_break_is_known_after_the_loop() -> Res<()> {
    let f = only("pub fn f(n: usize) -> (r: usize) ensures r <= 2 { let mut i: usize = 0; let mut st: usize = 0; while i < n invariant i <= n, st <= 2 decreases n - i { if i == 7 { st = 1; break; } if i == 9 { st = 2; break; } i = i + 1; } return st; }")?;
    let body = f.body.ok_or("no body")?;
    let Some(Stmt { kind: StmtKind::While(_, invs, _, _), .. }) = first_loop(&body) else { return Err("no loop".into()) };
    let text = format!("{invs:?}");
    let set = |n: i128| invs.iter().any(|e| !crate::value::walk(e, &mut |x| !matches!(&x.kind, ExprKind::Bin("==", a, b) if matches!(&a.kind, ExprKind::Var(v) if v == "st") && matches!(b.kind, ExprKind::Num(k) if k == n))));
    assert!(set(1) && set(2), "{text}");
    Ok(())
}
