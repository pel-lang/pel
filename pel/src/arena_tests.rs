use super::*;

type Vars = BTreeMap<String, u64>;

fn eval(e: &Expr, vars: &Vars) -> u64 {
    match &e.kind {
        ExprKind::Num(n) => u64::try_from(*n).unwrap(),
        ExprKind::Var(x) => vars[x],
        ExprKind::Len(x) => eval(x, vars),
        ExprKind::Bin(op, a, b) => {
            let (a, b) = (eval(a, vars), eval(b, vars));
            match *op {
                "+" => a.checked_add(b).unwrap(),
                "-" => a.checked_sub(b).unwrap(),
                "==" => u64::from(a == b),
                "!=" => u64::from(a != b),
                "<" => u64::from(a < b),
                "<=" => u64::from(a <= b),
                "&&" => a & b,
                "||" => a | b,
                _ => panic!("{op}"),
            }
        }
        _ => panic!("{e:?}"),
    }
}

fn run(body: &[Stmt], vars: &mut Vars) {
    for s in body {
        match &s.kind {
            StmtKind::Let(_, _, _, Expr { kind: ExprKind::Part(..), .. }) => {}
            StmtKind::Let(_, _, _, Expr { kind: ExprKind::Call(f, args), .. }) => {
                assert_eq!(f, "copy_from__pel_u64");
                let count = eval(&args[4], vars);
                for (j, label) in [(0, "src"), (2, "dst")] {
                    let ExprKind::Part(pool, lo, hi, write) = &args[j].kind else { panic!() };
                    assert_eq!(*write, j == 2);
                    let offset = if pool == "s" {
                        0
                    } else {
                        assert_eq!(j, 0);
                        assert_eq!(pool, "buffer");
                        vars["base"]
                    };
                    assert_eq!(eval(&args[j+1], vars), 0);
                    let start = eval(lo, vars);
                    assert_eq!(start.checked_add(count), Some(eval(hi, vars)));
                    vars.insert(label.into(), start.checked_add(offset).unwrap());
                }
                assert!(vars.insert("copied".into(), count).is_none());
            }
            StmtKind::Let(_, x, _, e) | StmtKind::Assign(x, e) => {
                vars.insert(x.clone(), eval(e, vars));
            }
            StmtKind::Call(name, args) if name == "#update" => {
                assert!(matches!(&args[0].kind, ExprKind::Var(v) if v == "buffer"));
                assert!(vars.insert("updated".into(), 1).is_none());
            }
            StmtKind::Call(name, args) if name == "#reserve" => {
                assert_eq!(vars["updated"], 1);
                assert!(matches!(&args[0].kind, ExprKind::Var(v) if v == "buffer"));
                assert!(matches!(&args[1].kind, ExprKind::Var(v) if v == "s"));
                let (lo, hi) = (eval(&args[2], vars), eval(&args[3], vars));
                assert!(lo <= hi && hi <= vars["s"]);
                assert!(vars.insert("next".into(), lo).is_none());
                assert!(vars.insert("top".into(), hi).is_none());
            }
            StmtKind::Assert(expr) => assert_eq!(eval(expr, vars), 1),
            StmtKind::If(c, yes, no) => run(if eval(c, vars) == 1 { yes } else { no }, vars),
            _ => panic!("{s:?}"),
        }
    }
}

fn allocations(cap: u64, occupied: &[(u64, u64)], lengths: &[u64]) {
    let mut vars = Vars::from([("s".into(), cap)]);
    let mut live = vec![];
    for (i, &(lo, hi)) in occupied.iter().enumerate() {
        let low = format!("lo{i}");
        let end = format!("hi{i}");
        vars.insert(low.clone(), lo);
        vars.insert(end.clone(), hi);
        live.push(Owner {
            name: format!("p{i}"),
            pool: "s".into(),
            start: if lo == 0 {
                Expr { line: 1, kind: ExprKind::Num(0) }
            } else {
                var(1, &low)
            },
            end,
            length: None,
            mutable: false,
            relocatable: false,
            window: false,
        });
    }
    let a = Allocation {
        line: 1,
        pool: "s".into(),
        name: "x".into(),
        request: var(1, "n"),
        count: "size".into(),
        end: "end".into(),
        scratch: "pos".into(),
        success: vec![],
        failure: vec![],
    };
    let mut prelude = vec![];
    let (x, fits, success) = placement::plan(&a, &live, None, &mut prelude);
    for &n in lengths {
        vars.insert("n".into(), n);
        run(&prelude, &mut vars);
        let actual = if eval(&fits, &vars) == 1 {
            run(&success, &mut vars);
            let pos = eval(&x.start, &vars);
            assert_eq!(vars[&x.end], pos.checked_add(n).unwrap());
            assert!(vars[&x.end] <= cap);
            Some(pos)
        } else {
            None
        };
        if n == 0 {
            assert!(actual.is_some());
            continue;
        }
        let candidates = if cap <= 64 {
            (0..=cap).collect::<Vec<_>>()
        } else {
            let mut all = vec![0];
            all.extend(occupied.iter().map(|r| r.1));
            all.sort_unstable();
            all
        };
        let expected = candidates.into_iter().find(|&start| {
            let end = u128::from(start) + u128::from(n);
            end <= u128::from(cap) && occupied.iter().all(|&(lo, hi)| {
                lo == hi || start >= hi || end <= u128::from(lo)
            })
        });
        assert_eq!(actual, expected, "cap {cap}, active {occupied:?}, request {n}");
    }
}

#[test]
fn first_fit_across_holes_and_empty_allocations() {
    fn visit(cap: u64, live: &mut Vec<(u64, u64)>) {
        allocations(cap, live, &[0, 1, 2, 3, 4, 5, 6, 7, u64::MAX]);
        if live.len() == 3 {
            return;
        }
        for lo in 0..=cap {
            for hi in lo..=cap {
                if live.iter().all(|&(a, b)| a == b || lo == hi || hi <= a || b <= lo) {
                    live.push((lo, hi));
                    visit(cap, live);
                    live.pop();
                }
            }
        }
    }
    for cap in 0..=6 {
        visit(cap, &mut vec![]);
    }
}

#[test]
fn placement_arithmetic_near_word_limit() {
    let m = u64::MAX;
    for live in [
        vec![],
        vec![(0, m)],
        vec![(m, m), (m - 1, m)],
        vec![(0, 1), (m - 2, m)],
        vec![(m - 3, m - 1), (m - 6, m - 4), (0, m - 9)],
    ] {
        allocations(m, &live, &[0, 1, 2, 3, 4, m - 3, m - 1, m]);
    }
}

fn parse_reader(body: &str) -> Res<()> {
    super::super::parse(&format!(
        "pub fn sample(b: &mut [u8]) -> (r: usize) {{ let input = stdin(); {body} }}"
    ))
    .map(|_| ())
}

#[test]
fn reader_use_ends_at_move_or_close() {
    for body in [
        "let i = move input; let n = i.read(b); i.close(); return n;",
        "if b.len() == 0 { input.close(); return 0; } return input.read(b);",
        "if b.len() == 0 { input.close(); } else { input.close(); } return 0;",
        "input.close(); let next = stdin(); return next.read(b);",
    ] {
        parse_reader(body).unwrap();
    }
    for (body, reason) in [
        ("input.close(); return input.read(b);", "closed"),
        ("input.close(); input.close(); return 0;", "closed"),
        ("let i = move input; return input.read(b);", "moved"),
        ("let i = move input; input.close(); return 0;", "moved"),
        ("let i = move input; i.close(); return i.read(b);", "closed"),
        ("let i = input; return 0;", "can only be"),
        ("let input = 0; return 0;", "cannot rebind"),
        ("let i = stdin(); return 0;", "already open"),
        ("return input;", "can only be"),
        ("return b.read(b);", "not an open reader"),
        ("b.close(); return 0;", "not an open reader"),
        ("input = 0; return 0;", "can only be"),
        ("if b.len() == 0 { input.close(); } return 0;", "inconsistent ownership"),
        ("while b.len() > 0 decreases b.len() { input.close(); } return 0;", "loop must preserve"),
    ] {
        let issue = parse_reader(body).unwrap_err();
        assert!(issue.contains(reason), "{body}: {issue}");
    }
}

fn check_resize(cap: u64, regions: &[(u64, u64)], from: usize, chain: bool, lengths: &[u64]) {
    resize_cases(cap, regions, from, chain, lengths, None);
}

fn resize_cases(cap: u64, regions: &[(u64, u64)], from: usize, chain: bool, lengths: &[u64], used: Option<u64>) {
    let mut base = Vars::from([("s".into(), cap)]);
    let mut live = vec![];
    for (i, &(lo, hi)) in regions.iter().enumerate() {
        let low = format!("lo{i}");
        let end = format!("hi{i}");
        base.insert(low.clone(), lo);
        base.insert(end.clone(), hi);
        let start = if chain && i > 0 && lo == regions[i - 1].1 {
            var(1, &format!("hi{}", i - 1))
        } else if lo == 0 {
            Expr { line: 1, kind: ExprKind::Num(0) }
        } else {
            var(1, &low)
        };
        live.push(Owner { pool: "s".into(), name: format!("p{i}"), start, end, length: None, mutable: false, relocatable: false, window: false });
    }
    if let Some(n) = used {
        live[from].length = Some("used".into());
        base.insert("used".into(), n);
    }
    let old = live[from].clone();
    let a = Allocation {
        line: 1, pool: "s".into(), name: "new".into(), request: var(1, "request"),
        count: "size".into(), end: "end".into(), scratch: "pos".into(),
        success: vec![], failure: vec![],
    };
    let mut code = vec![];
    let mut state = State::default();
    state.elements.insert("s".into(), "u64".into());
    state.owners = live.clone();
    let mut accepted = vec![];
    let (slot, test) = state.allocate(&a, Request::Resize(old.name.clone()), &live, &mut code, &mut accepted).unwrap();
    assert_eq!(slot.length, old.length);
    assert!(matches!(&accepted[0].kind, StmtKind::Call(f, _) if f == "#retire"));
    let accepted = &accepted[1..];
    let (lo, hi) = regions[from];
    for &count in lengths {
        let mut vars = base.clone();
        vars.insert("request".into(), count);
        run(&code, &mut vars);
        let actual = if eval(&test, &vars) == 1 {
            run(accepted, &mut vars);
            let start = eval(&slot.start, &vars);
            assert_eq!(start.checked_add(count), Some(vars[&slot.end]));
            assert!(vars[&slot.end] <= cap);
            let copied = used.unwrap_or(hi - lo);
            let moved = start != lo && copied != 0 && count > 0;
            assert_eq!(vars.contains_key("copied"), moved);
            if moved {
                assert_eq!((vars["src"], vars["dst"], vars["copied"]), (lo, start, copied));
                assert!(hi - lo < count && (start >= hi || vars[&slot.end] <= lo));
            }
            Some(start)
        } else {
            assert!(!vars.contains_key("copied"));
            None
        };
        if used.is_some_and(|n| count < n) {
            assert!(actual.is_none());
            continue;
        }
        if count == 0 {
            assert!(actual.is_some());
            continue;
        }
        let clear = |x: u64, inplace| {
            let end = u128::from(x) + u128::from(count);
            end <= u128::from(cap) && regions.iter().enumerate().all(|(i, &(a, b))| {
                i == from && inplace || a == b || x >= b || end <= u128::from(a)
            })
        };
        let expected = if clear(lo, true) {
            Some(lo)
        } else if cap <= 64 {
            (0..=cap).find(|&x| clear(x, false))
        } else {
            std::iter::once(0).chain(regions.iter().map(|r| r.1)).filter(|&x| clear(x, false)).min()
        };
        assert_eq!(actual, expected, "cap {cap}, spans {regions:?}, old {from}, length {count}, chain {chain}");
    }
}

#[test]
fn resize_in_place_or_first_separate_span() {
    fn visit(cap: u64, regions: &mut Vec<(u64, u64)>) {
        let adjacent = regions.windows(2).any(|w| w[0].1 == w[1].0);
        for i in 0..regions.len() {
            for &chain in if adjacent { &[false, true][..] } else { &[false][..] } {
                check_resize(cap, regions, i, chain, &[0, 1, 2, 3, 4, 5, u64::MAX]);
            }
        }
        if regions.len() < 3 {
            for lo in 0..=cap {
                for hi in lo..=cap {
                    if regions.iter().all(|&(a, b)| a == b || lo == hi || hi <= a || b <= lo) {
                        regions.push((lo, hi));
                        visit(cap, regions);
                        regions.pop();
                    }
                }
            }
        }
    }
    for capacity in 0..=4 {
        visit(capacity, &mut vec![]);
    }
    let m = u64::MAX;
    for spans in [[(m-1,m), (m-4,m-3), (0,m-5)], [(0,1), (1,m-2), (m,m)], [(m,m), (0,m), (m-1,m-1)]] {
        for i in 0..spans.len() {
            check_resize(m, &spans, i, true, &[0, 1, 2, 3, 4, m - 1, m]);
        }
    }
}

fn resize_source(body: &str) -> Res<()> {
    super::super::parse(&format!(
        "pub fn sample(s: &mut [u8], t: &mut [u8], n: usize) -> (r: usize) {{ with a = s.alloc(n) {{ {body} }} else {{ return 0; }} }}"
    )).map(|_| ())
}

#[test]
fn resize_changes_the_owner_only_on_success() {
    for body in [
        "with b = s.resize(a, a.len()) { return b.len(); } else { return a.len(); }",
        "let x = move a; with b = s.resize(x, n) { let c = move b; s.free(c); } else { s.free(x); } return 1;",
        "let v = &a[0..n]; with b = s.resize(a, n) { return b.len(); } else { return v.len(); }",
        "with b = s.resize(a, n) { return b.len(); } else {} s.free(a); return 1;",
        "with x = a.alloc(n) { with b = a.resize(x, n) { return b.len(); } else { return x.len(); } } else { return 0; }",
    ] {
        resize_source(body).unwrap();
    }
    for (body, expected) in [
        ("with b = s.resize(a, n) { let a = n; return a; } else { return 0; }", "cannot rebind a"),
        ("with b = s.resize(a, n) { let s = n; return s; } else { return 0; }", "cannot rebind s"),
        ("let x = &mut a[0..n]; let y = &x[0..n]; with b = s.resize(a, n) { return y.len(); } else { return 0; }", "after owner a was resized"),
        ("with b = s.resize(a, n) { with c = s.resize(b, n) { return b.len(); } else { return 0; } } else { return 0; }", "after owner b was resized"),
        ("with b = t.resize(a, n) { return 1; } else { return 0; }", "belongs to s"),
        ("with b = s.resize(t, n) { return 1; } else { return 0; }", "not an allocation owner"),
        ("with b = s.resize(a, n) { return a.len(); } else { return 0; }", "was resized"),
        ("with b = s.resize(a, n) { s.free(a); return 1; } else { return 0; }", "was resized"),
        ("with b = s.resize(a, n) {} else {} return 0;", "inconsistent ownership"),
        ("let v = &a[0..n]; with b = s.resize(a, n) { return v.len(); } else { return 0; }", "was resized"),
        ("with x = a.alloc(n) { with b = s.resize(a, n) { return b.len(); } else { return 0; } } else { return 0; }", "holds allocation"),
        ("s.free(a); with b = s.resize(a, n) { return 1; } else { return 0; }", "was freed"),
        ("let x = move a; with b = s.resize(a, n) { return 1; } else { return 0; }", "was moved"),
        ("with b = s.resize(a, n) { return 1; }", "failure block"),
        ("with a = s.resize(a, n) { return 1; } else { return 0; }", "new name"),
        ("while n < 3 invariant n < 3 decreases n { with b = s.resize(a, n) { continue; } else { return 1; } } return 0;", "preserve ownership"),
    ] {
        let err = resize_source(body).unwrap_err();
        assert!(err.contains(expected), "{body}: {err}");
    }
}

fn buffer_source(body: &str) -> Res<()> {
    super::super::parse(&format!(
        "pub fn sample(s: &mut [u8], n: usize) -> (r: usize) {{ with a = s.buffer(n, n) {{ {body} }} else {{ return 0; }} }}"
    )).map(|_| ())
}

#[test]
fn buffer_ownership_changes_only_on_success() {
    for body in [
        "let b = move a; return b.capacity();",
        "with b = a.push(a[0]) { return b.len(); } else { return a.capacity(); }",
        "let p = &a[0..n]; with b = a.truncate(p.len()) { return b.capacity(); } else { return p.len(); }",
        "with b = s.resize(a, a.capacity()) { let q = move b; return q.capacity(); } else { return a.len(); }",
        "with b = a.push(1) { s.free(b); } else { s.free(a); } return 0;",
        "with b = a.truncate(0) { with c = b.push(0) { return c.capacity(); } else { return b.len(); } } else { return a.len(); }",
        "with b = a.buffer(0, a.len()) { return b.capacity(); } else { return a.len(); }",
    ] {
        buffer_source(body).unwrap();
    }
    for (body, expected) in [
        ("return s.capacity();", "live buffer"),
        ("let p = &mut a[0..n]; return p.capacity();", "live buffer"),
        ("let b = move a; return a.capacity();", "live buffer"),
        ("s.free(a); return a.capacity();", "live buffer"),
        ("with b = a.push(a) { return b.len(); } else { return 0; }", "cannot copy owner"),
        ("with b = a.push(1) { return a.len(); } else { return 0; }", "was consumed"),
        ("with b = a.truncate(1) { return a[0]; } else { return 0; }", "was consumed"),
        ("let p = &a[0..n]; with b = a.push(0) { return p[0]; } else { return 0; }", "after owner a was consumed"),
        ("let p = &mut a[0..n]; with b = a.truncate(n) { p[0] = 1; return 0; } else { return 0; }", "was consumed"),
        ("with b = s.resize(a, n) { return a.capacity(); } else { return 0; }", "live buffer"),
        ("with b = a.alloc(n) { with c = a.push(1) { return 1; } else { return 0; } } else { return 0; }", "holds allocation"),
        ("with b = a.push(0) {} else {} return 1;", "inconsistent ownership"),
        ("with b = a.truncate(n) { return 1; }", "failure block"),
        ("while n < 3 invariant n < 3 decreases n { with b = a.push(1) { continue; } else { return 1; } } return 0;", "preserve ownership"),
    ] {
        let err = buffer_source(body).unwrap_err();
        assert!(err.contains(expected), "{body}: {err}");
    }
    for body in [
        "return a.capacity();",
        "with b = a.push(1) { return 0; } else { return 1; }",
        "with b = a.truncate(0) { return 0; } else { return 1; }",
    ] {
        assert!(resize_source(body).unwrap_err().contains("buffer"));
    }
}

#[test]
fn resize_buffer_transfers_only_the_live_prefix() {
    for cap in 0..=4 {
        let mut spans = vec![];
        for x in 0..=cap {
            for y in x..=cap {
                spans.push((x, y));
            }
        }
        for &(lo, hi) in &spans {
            for &(a, b) in &spans {
                if lo != hi && a != b && lo < b && a < hi {
                    continue;
                }
                for used in 0..=hi - lo {
                    for (regions, from) in [([(lo, hi), (a, b)], 0), ([(a, b), (lo, hi)], 1)] {
                        resize_cases(cap, &regions, from, false, &[0, 1, 2, 3, 4, 5, u64::MAX], Some(used));
                        if regions[0].1 == regions[1].0 {
                            resize_cases(cap, &regions, from, true, &[0, 1, 2, 3, 4, 5, u64::MAX], Some(used));
                        }
                    }
                }
            }
        }
    }
    let m = u64::MAX;
    for (spans, used) in [
        ([(0, m - 1), (m, m)], m - 1),
        ([(m - 3, m), (m - 4, m - 3)], 2),
        ([(0, 3), (4, m - 8)], 1),
        ([(m, m), (0, m - 2)], 0),
    ] {
        resize_cases(m, &spans, 0, false, &[0, 1, 2, 4, 5, m - 1, m], Some(used));
    }
}

fn mutable_buffer(body: &str) -> Res<()> {
    super::super::parse(&format!(
        "pub fn sample(s: &mut [u8], n: usize) -> (r: usize) {{ with mut a = s.buffer(n, s.len()) {{ {body} }} else {{ return 0; }} }}"
    )).map(|_| ())
}

#[test]
fn mutable_length_rejoins_without_consuming_the_owner() {
    for body in [
        "if a.try_push(1) { } return a.len();",
        "if a.try_truncate(n) { } else if a.try_push(3) { } return a.capacity();",
        "let p = &mut a[0..n]; p[0] = 1; if a.try_truncate(0) {} return a.len();",
        "let p = &a[0..n]; if a.try_truncate(0) {} else { return p[0]; } return a.len();",
        "let b = move a; if b.try_push(0) { return b.len(); } return b.len();",
        "with mut b = s.resize(a, n) { if b.try_push(0) { } return b.len(); } else { return a.len(); }",
        "while a.len() > 0 invariant a.len() <= n decreases a.len() { if a.try_truncate(a.len() - 1) { continue; } else { break; } } return a.len();",
    ] {
        mutable_buffer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn live_parts_cannot_outlast_a_length_change() {
    for (body, expected) in [
        ("let p = &a[0..n]; if a.try_push(0) { return p[0]; } return 0;", "part p is live"),
        ("let p = &mut a[0..n]; if a.try_truncate(0) { } p[0] = 1; return 0;", "part p is live"),
        ("let p = &a[0..n]; let t = &p[0..n]; if a.try_push(1) { } return t[0];", "part t is live"),
        ("let p = &a[0..n]; if p.try_push(0) {} return 0;", "mutable buffer owner"),
        ("with c = a.alloc(n) { if a.try_truncate(0) { } return 0; } else { return 0; }", "holds allocation"),
        ("let b = move a; if a.try_truncate(1) { } return b.len();", "was moved"),
        ("s.free(a); if a.try_push(1) { } return 0;", "was freed"),
        ("if a.try_push(1) { s.free(a); } return 0;", "inconsistent ownership"),
        ("if a.try_truncate(0) { } else { s.free(a); } return 0;", "inconsistent ownership"),
        ("if s.try_push(1) { } return 0;", "mutable buffer owner"),
    ] {
        let error = mutable_buffer(body).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
    for op in ["try_push", "try_truncate", "try_reserve"] {
        assert!(buffer_source(&format!("if a.{op}(1) {{}} return 0;")).unwrap_err().contains("mutable buffer owner"));
    }
    assert!(mutable_buffer("with mut b = a.alloc(1) { return b.len(); } else { return 0; }")
        .unwrap_err().contains("with mut requires a buffer"));
}

fn reserve_cases(cap: u64, spans: &[(u64, u64)], index: usize, used: u64, requests: &[u64]) {
    let (base, end) = spans[index];
    let mut initial = Vars::from([("s".into(), cap), ("used".into(), used)]);
    let mut live = vec![];
    for (i, &(lo, hi)) in spans.iter().enumerate() {
        let owner = i == index;
        let start = if owner { "base".to_string() } else { format!("from_{i}") };
        let limit = if owner { "limit".to_string() } else { format!("to_{i}") };
        initial.insert(start.clone(), lo);
        initial.insert(limit.clone(), hi);
        live.push(Owner {
            pool: "s".into(),
            name: if owner { "buffer".into() } else { format!("p{i}") },
            start: if !owner && lo == 0 { Expr { line: 1, kind: ExprKind::Num(0) } } else { var(1, &start) },
            end: limit,
            length: owner.then(|| "used".into()),
            mutable: owner,
            relocatable: owner,
            window: false,
        });
    }
    let request = Allocation {
        line: 1, pool: "s".into(), name: "new".into(), request: var(1, "request"),
        count: "size".into(), end: "end".into(), scratch: "pos".into(),
        success: vec![], failure: vec![],
    };
    let mut code = vec![];
    let (condition, success) = placement::reserve(&request, &live, &live[index], "u64", &mut code).unwrap();
    for &n in requests {
        let mut vars = initial.clone();
        vars.insert("request".into(), n);
        run(&code, &mut vars);
        let ok = eval(&condition, &vars) == 1;
        if ok {
            run(&success, &mut vars);
        }
        let fits = |p: u64, inplace| {
            let top = u128::from(p) + u128::from(n);
            top <= u128::from(cap) && spans.iter().enumerate().all(|(k, &(x, y))| {
                inplace && k == index || x == y || y <= p || top <= u128::from(x)
            })
        };
        let extra = n > end - base;
        let expected = if !extra || fits(base, true) {
            Some(base)
        } else if cap < 100 {
            (0..=cap).find(|&p| fits(p, false))
        } else {
            std::iter::once(0).chain(spans.iter().map(|s| s.1)).filter(|&p| fits(p, false)).min()
        };
        let which = format!("pool {cap}, spans {spans:?}, index {index}, used {used}, request {n}");
        assert_eq!(ok, expected.is_some(), "{which}");
        let start = expected.unwrap_or(base);
        let limit = if extra && ok { start.checked_add(n).unwrap() } else { end };
        assert_eq!((vars["base"], vars["limit"], vars["used"]), (start, limit, used), "{which}");
        assert_eq!(vars.contains_key("updated"), ok, "{which}");
        assert_eq!(vars.get("next").copied(), (extra && ok).then_some(start), "{which}");
        assert_eq!(vars.get("top").copied(), (extra && ok).then_some(limit), "{which}");
        for (k, v) in &initial {
            if k != "base" && k != "limit" {
                assert_eq!(&vars[k], v, "{which}");
            }
        }
        let moved = base != start && used > 0;
        assert_eq!(vars.get("copied").copied(), moved.then_some(used), "{which}");
        if moved {
            assert_eq!((vars["src"], vars["dst"]), (base, start), "{which}");
            assert!(limit <= base || end <= start);
        }
    }
}

#[test]
fn reservation_only_grows_and_preserves_the_live_prefix() {
    let request = &[0, 1, 2, 3, 4, 5, u64::MAX];
    for cap in 0..=4 {
        for lo in 0..=cap {
            for hi in lo..=cap {
                for used in 0..=hi-lo {
                    reserve_cases(cap, &[(lo, hi)], 0, used, request);
                    for a in 0..=cap {
                        for b in a..=cap {
                            if lo == hi || a == b || hi <= a || b <= lo {
                                reserve_cases(cap, &[(lo, hi), (a, b)], 0, used, request);
                                reserve_cases(cap, &[(a, b), (lo, hi)], 1, used, request);
                            }
                        }
                    }
                }
            }
        }
    }
    let m = u64::MAX;
    for (spans, used) in [
        ([(0, m - 1), (m, m)], m - 1),
        ([(m - 3, m), (m - 4, m - 3)], 2),
        ([(0, 3), (4, m - 8)], 1),
        ([(m, m), (0, m - 2)], 0),
    ] {
        reserve_cases(m, &spans, 0, used, &[0, 1, 2, 4, 5, m - 1, m]);
    }
    for i in 0..3 {
        reserve_cases(15, &[(9, 11), (1, 4), (11, 13)], i, 2, &[0, 2, 3, 4, 5, 6, m]);
    }
}

#[test]
fn mutable_storage_rejoins_and_preserves_ownership() {
    for body in [
        "if a.try_reserve(n) { } return a.capacity();",
        "if a.try_reserve(n) { if a.try_push(2) {} } else { if a.try_truncate(0) {} } return a.len();",
        "let p = &a[0..n]; if a.try_reserve(n) { } else { return p[0]; } return a.len();",
        "let p = &mut a[0..n]; p[0] = 1; if a.try_reserve(n) { } return a[0];",
        "let b = move a; if b.try_reserve(n) {} return b.len();",
        "if a.try_reserve(n) { } let b = move a; if b.try_reserve(n) {} return b.capacity();",
        "if a.try_reserve(n) {} with b = s.resize(a, n) { return b.len(); } else { return a.len(); }",
        "with mut b = s.resize(a, n) { if b.try_reserve(n) { } return b.len(); } else { return a.len(); }",
        "while a.len() > 0 invariant a.len() <= n decreases a.len() { if a.try_reserve(n) { if a.try_truncate(0) { continue; } } break; } return a.len();",
    ] {
        mutable_buffer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
}

#[test]
fn relocation_cannot_invalidate_a_live_loan_or_resurrect_an_owner() {
    for (body, expected) in [
        ("let p = &a[0..n]; if a.try_reserve(n) { return p[0]; } return 0;", "part p is live"),
        ("let p = &mut a[0..n]; if a.try_reserve(n) {} p[0] = 1; return 0;", "part p is live"),
        ("let p = &a[0..n]; let t = &p[0..n]; if a.try_reserve(n) {} return t[0];", "part t is live"),
        ("with b = a.alloc(0) { if a.try_reserve(n) {} return 0; } else { return 0; }", "holds allocation"),
        ("let b = move a; if a.try_reserve(n) {} return b.len();", "was moved"),
        ("s.free(a); if a.try_reserve(n) {} return 0;", "was freed"),
        ("if a.try_reserve(n) { s.free(a); } return 0;", "inconsistent ownership"),
        ("if s.try_reserve(2) {} return 0;", "mutable buffer owner"),
        ("let p = &mut a[0..n]; if p.try_reserve(n) {} return 0;", "mutable buffer owner"),
    ] {
        let error = mutable_buffer(body).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
}

fn batch_buffer(body: &str) -> Res<()> {
    super::super::parse(&format!(
        "pub fn sample(s: &mut [u8], src: &[u8], n: usize) -> (r: usize) {{ with mut a = s.buffer(n, s.len()) {{ {body} }} else {{ return 0; }} }}"
    )).map(|_| ())
}

#[test]
fn extension_preserves_the_owner_and_respects_loans() {
    for body in [
        "if a.try_extend(src) { return a.len(); } return n;",
        "if a.try_extend_within(0, n) { return a.len(); } return n;",
        "if a.try_extend_within(a.len(), 0) {} return a.capacity();",
        "if a.try_extend_within(0, a.len()) { if a.try_push(0) {} } return a.len();",
        "let b = move a; if b.try_reserve(n) { if b.try_extend_within(0, n) {} } return b.len();",
        "let p = &a[0..n]; if a.try_extend_within(0, n) {} else { return p[0]; } return a.len();",
        "if a.try_extend_from(src, n, 0) { } else if a.try_extend_within(0, n) {} return a.len();",
        "if a.try_extend_from(src, n, 0) {} return a.len();",
        "let p = &src[0..n]; if a.try_extend(p) {} return a.len();",
        "if a.try_extend_from(src, n, src.len() - n) { if a.try_push(0) {} } return a.len();",
        "let p = &a[0..n]; if a.try_extend(src) {} else { return p[0]; } return a.len();",
        "let b = move a; if b.try_reserve(n) { if b.try_extend_from(src, 0, n) {} } return b.len();",
        "if a.try_extend(src) { } else if a.try_extend_from(src, n, 0) {} return a.len();",
        "while a.len() > 0 invariant a.len() <= n decreases a.len() { if a.try_extend(src) { break; } if a.try_truncate(0) {} } return a.len();",
    ] {
        batch_buffer(body).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for (body, expected) in [
        ("if a.try_extend(a) {} return 0;", "from itself"),
        ("if a.try_extend_within(a, 1) {} return n;", "cannot copy owner"),
        ("if a.try_extend_within(1, a) {} return n;", "cannot copy owner"),
        ("let p = &a[0..n]; if a.try_extend_within(0, n) { return p[0]; } return n;", "part p is live"),
        ("let p = &mut a[0..n]; if a.try_extend_within(0, 0) {} p[0] = 1; return n;", "part p is live"),
        ("let b = move a; if a.try_extend_within(0, n) {} return n;", "was moved"),
        ("s.free(a); if a.try_extend_within(0, n) {} return n;", "was freed"),
        ("if s.try_extend_within(0, n) {} return n;", "mutable buffer owner"),
        ("if a.try_extend_from(a, 0, 0) {} return 0;", "from itself"),
        ("let p = &a[0..n]; if a.try_extend(src) { return p[0]; } return n;", "part p is live"),
        ("let p = &mut a[0..n]; if a.try_extend_from(src, 0, n) {} p[0] = 1; return n;", "part p is live"),
        ("let p = &a[0..n]; if a.try_extend(p) {} return n;", "part p is live"),
        ("let p = &a[0..n]; let q = &p[0..n]; if a.try_extend(src) { return q[0]; } return n;", "part q is live"),
        ("let p = &mut a[0..n]; let q = &mut p[0..n]; if a.try_extend_from(src, 0, n) {} q[0] = 0; return n;", "part q is live"),
        ("if a.try_extend_from(src, a, 1) {} return n;", "cannot copy owner"),
        ("if a.try_extend_from(src, 0, a) {} return n;", "cannot copy owner"),
        ("if a.try_extend(0) {} return n;", "named slice"),
        ("let b = move a; if a.try_extend(src) {} return 0;", "was moved"),
        ("s.free(a); if a.try_extend(src) {} return 0;", "was freed"),
        ("if a.try_extend(src) { s.free(a); } return 0;", "inconsistent ownership"),
        ("if s.try_extend(src) {} return n;", "mutable buffer owner"),
    ] {
        let error = batch_buffer(body).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
    for call in ["try_extend()", "try_extend(src, 0)", "try_extend_from(src)", "try_extend_from(src, n)", "try_extend_from(src, 0, n, n)"] {
        assert!(batch_buffer(&format!("if a.{call} {{}} return n;")).is_err());
    }
}

#[test]
fn extension_checks_both_ranges_before_changing_length() {
    fn test(expr: &Expr, vars: &Vars) -> u64 {
        match &expr.kind {
            ExprKind::Bin("-", a, b) => test(a, vars).wrapping_sub(test(b, vars)),
            ExprKind::Bin("<=", a, b) => u64::from(test(a, vars) <= test(b, vars)),
            ExprKind::Bin("&&", a, b) => test(a, vars) & test(b, vars),
            _ => eval(expr, vars),
        }
    }
    let owner = Owner {
        pool: "s".into(), name: "buffer".into(), start: var(1, "base"),
        end: "end".into(), length: Some("used".into()), mutable: true, relocatable: true, window: false,
    };
    let m = u64::MAX;
    for elem in ["u8", "u64"] {
        let mut state = State::default();
        state.elements.insert("s".into(), elem.into());
        state.owners.push(owner.clone());
        for (full, within) in [(true, false), (false, false), (false, true)] {
            let mut setup = vec![];
            let (value, extension) = if within {
                (var(1, "at"), Extension::Within(Box::new(var(1, "count"))))
            } else {
                let range = (!full).then(|| Box::new((var(1, "at"), var(1, "count"))));
                (var(1, "input"), Extension::Slice(range))
            };
            let (check, yes) = state.extend(&owner, &value, &extension, "tmp", &mut setup).unwrap();
            let (copy, success) = yes.split_last().unwrap();
            let StmtKind::Let(_, _, _, Expr { kind: ExprKind::Call(name, args), .. }) = &copy.kind else { panic!() };
            let (write, start_arg, dst, amount) = if within {
                assert_eq!(name, &format!("copy_within__pel_{elem}"));
                assert_eq!(args.len(), 4);
                (&args[0], &args[1], &args[2], &args[3])
            } else {
                assert_eq!(name, &format!("copy_from__pel_{elem}"));
                assert_eq!(args.len(), 5);
                assert!(matches!(&args[0].kind, ExprKind::Var(x) if x == "input"));
                (&args[2], &args[1], &args[3], &args[4])
            };
            let ExprKind::Part(x, lo, hi, true) = &write.kind else { panic!() };
            assert_eq!(x, "buffer");
            for (base, end, used) in [(0, 0, 0), (0, 4, 0), (2, 9, 3), (6, 8, 2), (m-7, m, 1), (0, m, m-1), (0, m, 0)] {
                for input in [0, 1, 4, 5, 8, m-1, m] {
                    for at in [0, 1, 4, 9, input, m-1, m] {
                        for count in [0, 1, 2, 4, 7, input, m-1, m] {
                            let (start, n) = if full { (0, input) } else { (at, count) };
                            let available = if within { used } else { input };
                            let ok = u128::from(start) + u128::from(n) <= u128::from(available)
                                && u128::from(used) + u128::from(n) <= u128::from(end - base);
                            let mut vars = Vars::from([
                                ("input".into(), input), ("at".into(), at), ("count".into(), count),
                                ("base".into(), base), ("end".into(), end), ("used".into(), used),
                            ]);
                            run(&setup, &mut vars);
                            assert_eq!(vars["used"], used);
                            assert_eq!(test(&check, &vars), u64::from(ok));
                            assert!(!vars.contains_key("updated"));
                            if ok {
                                run(success, &mut vars);
                                assert_eq!(vars["updated"], 1);
                                assert_eq!((eval(start_arg, &vars), eval(dst, &vars), eval(amount, &vars)), (start, used, n));
                                assert_eq!((eval(lo, &vars), eval(hi, &vars)), (0, used + n));
                                assert_eq!(vars["used"], used + n);
                            }
                        }
                    }
                }
            }
        }
    }
}

const LENDER: &str = "pub fn give(b: &mut own [u8], src: &[u8]) ensures old(b).len() <= b.len(), forall j in 0..old(b).len(): b[j] == old(b)[j] { if b.try_push(1) { } }\n";

fn owner_source(body: &str) -> Res<Vec<super::super::Item>> {
    super::super::parse(&format!(
        "{LENDER}pub fn sample(s: &mut [u8], src: &[u8], k: usize) -> (r: usize) requires k <= s.len() {{ with mut b = s.buffer(0, k) {{ {body} }} else {{ return 0; }} }}"
    ))
}

fn function<'a>(items: &'a [super::super::Item], name: &str) -> &'a super::super::FnDef {
    items.iter().find_map(|i| match i {
        super::super::Item::Fn(f) if f.name == name => Some(f),
        _ => None,
    }).unwrap()
}

fn flat(body: &[Stmt], out: &mut Vec<Stmt>) {
    for s in body {
        out.push(s.clone());
        match &s.kind {
            StmtKind::If(_, a, b) => {
                flat(a, out);
                flat(b, out);
            }
            StmtKind::While(_, _, _, b) => flat(b, out),
            _ => {}
        }
    }
}

#[test]
fn borrowed_owner_signature_expands_to_storage_and_length() {
    let items = super::super::parse(LENDER).unwrap();
    let f = function(&items, "give");
    let names: Vec<_> = f.params.iter().map(|(n, t)| (n.as_str(), t.clone())).collect();
    assert_eq!(names, vec![
        ("pel__own_b", Type::Slice(true, "u8".into(), None)),
        ("pel__len_b", Type::Name("usize".into(), None)),
        ("src", Type::Slice(false, "u8".into(), None)),
    ]);
    assert_eq!(f.result, Some(("pel__new_b".into(), Type::Name("usize".into(), None))));
    let v = |x: &str| Expr { line: 1, kind: ExprKind::Var(x.into()) };
    let len = |x: &str| Expr { line: 1, kind: ExprKind::Len(Box::new(v(x))) };
    assert_eq!(f.requires.last().unwrap().kind, ExprKind::Bin("<=", Box::new(v("pel__len_b")), Box::new(len("pel__own_b"))));
    assert_eq!(f.ensures.last().unwrap().kind, ExprKind::Bin("<=", Box::new(v("pel__new_b")), Box::new(len("pel__own_b"))));
    assert_eq!(f.ensures[0].kind, ExprKind::Bin("<=", Box::new(v("pel__len_b")), Box::new(v("pel__new_b"))));
    let ExprKind::Quant(true, j, _, hi, body) = &f.ensures[1].kind else { panic!() };
    assert_eq!(hi.kind, ExprKind::Var("pel__len_b".into()));
    let at = |old: bool| Expr { line: 1, kind: ExprKind::Index(
        Box::new(Expr { line: 1, kind: if old { ExprKind::Old("pel__own_b".into()) } else { ExprKind::Var("pel__own_b".into()) } }),
        Box::new(v(j)),
    ) };
    assert_eq!(body.kind, ExprKind::Bin("==", Box::new(at(false)), Box::new(at(true))));
    assert_eq!(f.free, vec![("pel__own_b".into(), Some(v("pel__new_b")))]);
    let mut all = vec![];
    flat(f.body.as_ref().unwrap(), &mut all);
    assert!(matches!(&all.last().unwrap().kind, StmtKind::Return(Expr { kind: ExprKind::Var(x), .. }) if x == "pel__used_b"));
    assert!(all.iter().any(|s| matches!(&s.kind, StmtKind::Let(true, x, _, Expr { kind: ExprKind::Var(n), .. }) if x == "pel__used_b" && n == "pel__len_b")));
}

#[test]
fn tail_loans_forward_only_the_returned_owner() {
    let sample = |body: &str| {
        let items = super::super::parse(&format!(
            "{LENDER}pub fn forward(x: &mut own [u8], src: &[u8]) {{ {body} }}"
        )).unwrap();
        function(&items, "forward").body.clone().unwrap()
    };
    for suffix in ["", "return;"] {
        let body = sample(&format!("give(&mut own x, src); {suffix}"));
        let [.., call, ret] = body.as_slice() else { panic!() };
        let StmtKind::Let(_, local, _, _) = &call.kind else { panic!() };
        assert_eq!(crate::syntax::own::lent(local), Some((0, "x")));
        assert!(matches!(&ret.kind, StmtKind::Return(e) if &e.kind == &ExprKind::Var(local.clone())));
    }
    let body = sample("give(&mut own x, src); assert x.len() <= x.capacity(); return;");
    let [.., assign, bound, check, ret] = body.as_slice() else { panic!() };
    assert!(matches!(&assign.kind, StmtKind::Assign(x, _) if x == "pel__used_x"));
    assert!(matches!(&bound.kind, StmtKind::Assert(_)));
    assert!(matches!(&check.kind, StmtKind::Assert(_)));
    assert!(matches!(&ret.kind, StmtKind::Return(Expr { kind: ExprKind::Var(x), .. }) if x == "pel__used_x"));
}

#[test]
fn lending_updates_the_length_from_the_callee_result() {
    let items = owner_source("give(&mut own b, src); give(&mut own b, src); return b.len();").unwrap();
    let mut all = vec![];
    flat(function(&items, "sample").body.as_ref().unwrap(), &mut all);
    let lends: Vec<usize> = (0..all.len()).filter(|&i| matches!(&all[i].kind, StmtKind::Let(_, x, _, _) if x.starts_with("pel__lend_0_b_"))).collect();
    assert_eq!(lends.len(), 2);
    for &i in &lends {
        let StmtKind::Let(_, local, _, Expr { kind: ExprKind::Call(f, args), .. }) = &all[i].kind else { panic!() };
        assert_eq!(f, "give");
        assert_eq!(crate::syntax::own::lent(local), Some((0, "b")));
        let ExprKind::Part(pool, lo, hi, true) = &args[0].kind else { panic!("{:?}", args[0]) };
        assert_eq!((pool.as_str(), &lo.kind), ("s", &ExprKind::Num(0)));
        assert!(matches!(&hi.kind, ExprKind::Var(_)));
        let ExprKind::Var(used) = &args[1].kind else { panic!() };
        assert_eq!(args[2].kind, ExprKind::Var("src".into()));
        assert!(matches!(&all[i + 1].kind, StmtKind::Assign(x, Expr { kind: ExprKind::Var(y), .. }) if x == used && y == local));
        assert!(matches!(&all[i + 2].kind, StmtKind::Assert(Expr { kind: ExprKind::Bin("<=", a, _), .. }) if a.kind == ExprKind::Var(used.clone())));
    }
    owner_source("while b.len() < k invariant b.len() <= k decreases k - b.len() { give(&mut own b, src); if b.len() == k { break; } } return b.len();").unwrap();
    owner_source("if k > 3 { if b.try_push(1) { } } give(&mut own b, src); if b.try_push(2) { } return b.len();").unwrap();
}

#[test]
fn borrowed_owner_rejections() {
    for (body, expected) in [
        ("give(&mut own s, src); return 0;", "s is not an owner"),
        ("let c = move b; give(&mut own b, src); return 0;", "cannot use b after owner b was moved"),
        ("let h = &b[0..1]; give(&mut own b, src); return h.len();", "cannot update b while part h is live"),
        ("let x = b; return 0;", "cannot copy owner b"),
        ("give(&mut own b, &b[0..1]); return 0;", "uses b while b is lent"),
        ("let x = give(&mut own b, src); return x;", "can only be an argument of a call statement"),
        ("s.free(b); give(&mut own b, src); return 0;", "cannot use b after owner b was freed"),
    ] {
        let error = owner_source(body).map(|_| ()).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
    let fixed = super::super::parse(&format!("{LENDER}pub fn sample(s: &mut [u8], src: &[u8], k: usize) -> (r: usize) requires k <= s.len() {{ with b = s.buffer(0, k) {{ give(&mut own b, src); return 0; }} else {{ return 0; }} }}"));
    assert!(fixed.unwrap_err().contains("needs a mutable buffer owner"));
    for (source, expected) in [
        ("pub fn f(a: &mut own [u8], b: &mut own [u8]) { }", "a function accepts at most one owner parameter"),
        ("pub fn f(b: &mut own [u8]) -> (r: usize) ensures r == 0 { return 0; }", "can only return the length of the owned buffer"),
        ("pub fn f(b: &mut own [u8]) ensures b[0] == 1 { }", "b[i] may name spare capacity"),
        ("pub fn f(b: &mut own [u8]) ensures forall j in 0..b.capacity(): b[j] == 1 { }", "b[i] may name spare capacity"),
        ("pub fn f(b: &mut own [u8]) ensures forall j in 0..b.len(): old(b)[j] == 1 { }", "old(b)[i] may name spare capacity"),
        ("pub fn f(b: &mut own [u8]) ensures b == b { }", "is not a value in a contract"),
        ("pub fn f(b: &mut own [u8]) { return 1; }", "use `return;` to return the length of the owned buffer"),
        ("pub fn f(b: &mut own [u8]) { if b.try_reserve(3) { } }", "resizing the owner parameter b requires its arena"),
        ("pub fn f(b: &mut own [u8]) { let c = move b; }", "cannot give away the borrowed owner b"),
        ("pub fn f(b: &mut own [u16]) { }", "unsupported owner element u16, expected u8 or u64"),
    ] {
        let error = super::super::parse(source).map(|_| ()).unwrap_err();
        assert!(error.contains(expected), "{source}: {error}");
    }
    for ok in [
        "pub fn f(b: &mut own [u64]) ensures b.len() <= b.capacity(), forall j in 0..b.len(): j < old(b).len() ==> b[j] == old(b)[j] { }",
        "pub fn f(b: &mut own [u8], i: usize) ensures i < b.len() ==> b[i] == 0 { }",
    ] {
        super::super::parse(ok).unwrap_or_else(|e| panic!("{ok}: {e}"));
    }
}

#[test]
fn own_is_still_an_ordinary_name() {
    super::super::parse("pub fn f(own: &mut [u8]) -> (r: usize) requires own.len() > 1 { let x = &mut own[0..1]; x[0] = 1; return own.len(); }").unwrap();
}

const TAKER: &str = "pub fn take(b: own [u8], src: &[u8]) -> (c: own b) ensures b.len() <= c.len(), forall j in 0..b.len(): c[j] == b[j] { give(&mut own b, src); return b; }\npub fn make(space: &mut [u8], src: &[u8]) -> (b: own space) ensures b.len() <= b.capacity(), forall j in 0..b.len(): b[j] == 0 { let mut b = space.adopt(0); give(&mut own b, src); return b; }\n";

#[test]
fn owners_taken_by_value_and_made_from_space() {
    let items = super::super::parse(&format!("{LENDER}{TAKER}")).unwrap();
    let v = |x: &str| Expr { line: 2, kind: ExprKind::Var(x.into()) };
    let w = |x: &str| Expr { line: 3, kind: ExprKind::Var(x.into()) };
    let len = |x: &str| Expr { line: 3, kind: ExprKind::Len(Box::new(w(x))) };
    let take = function(&items, "take");
    assert_eq!(take.params[0].0, "pel__own_b");
    assert_eq!(take.params[1].0, "pel__len_b");
    assert_eq!(take.result, Some(("pel__give_b".into(), Type::Name("usize".into(), None))));
    assert_eq!(take.ensures[0].kind, ExprKind::Bin("<=", Box::new(v("pel__len_b")), Box::new(v("pel__give_b"))));
    let ExprKind::Quant(true, j, _, hi, body) = &take.ensures[1].kind else { panic!() };
    assert_eq!(hi.kind, ExprKind::Var("pel__len_b".into()));
    let at = |old: bool| Expr { line: 2, kind: ExprKind::Index(
        Box::new(Expr { line: 2, kind: if old { ExprKind::Old("pel__own_b".into()) } else { ExprKind::Var("pel__own_b".into()) } }),
        Box::new(v(j)),
    ) };
    assert_eq!(body.kind, ExprKind::Bin("==", Box::new(at(false)), Box::new(at(true))));
    assert_eq!(take.free, vec![("pel__own_b".into(), Some(v("pel__give_b")))]);
    let make = function(&items, "make");
    assert_eq!(make.params[0].0, "space");
    assert_eq!(make.result, Some(("pel__made_space".into(), Type::Name("usize".into(), None))));
    assert_eq!(make.ensures[0].kind, ExprKind::Bin("<=", Box::new(w("pel__made_space")), Box::new(len("space"))));
    assert_eq!(make.ensures.last().unwrap().kind, ExprKind::Bin("<=", Box::new(w("pel__made_space")), Box::new(len("space"))));
    assert_eq!(make.free, vec![("space".into(), Some(w("pel__made_space")))]);
    assert!(crate::syntax::own::spare("space", Some(&v("pel__made_space"))));
    assert!(crate::syntax::own::spare("pel__own_b", Some(&v("pel__give_b"))));
    for f in [take, make] {
        let mut all = vec![];
        flat(f.body.as_ref().unwrap(), &mut all);
        assert!(matches!(&all.last().unwrap().kind, StmtKind::Return(Expr { kind: ExprKind::Var(_), .. })));
    }
}

#[test]
fn moved_and_made_owners_bind_the_callee_result() {
    let source = format!("{LENDER}{TAKER}pub fn chain(s: &mut [u8], src: &[u8]) -> (r: usize) {{ let b = make(own s[0..s.len()], src); let c = take(move b, src); return c.len(); }}");
    let items = super::super::parse(&source).unwrap();
    let mut all = vec![];
    flat(function(&items, "chain").body.as_ref().unwrap(), &mut all);
    let locals: Vec<_> = all.iter().filter_map(|s| match &s.kind {
        StmtKind::Let(_, x, _, Expr { kind: ExprKind::Call(f, _), .. }) => crate::syntax::own::passed(x).map(|(how, k, b)| (how, k, b.to_string(), f.clone())),
        _ => None,
    }).collect();
    use crate::syntax::own::Pass;
    assert_eq!(locals, vec![(Pass::Make, 0, "s".into(), "make".into()), (Pass::Move, 0, "b".into(), "take".into())]);
    for (body, expected) in [
        ("let b = make(own s[0..s.len()], src); let c = take(move b, src); return b.len();", "cannot use b after owner b was moved"),
        ("let b = make(own s[0..s.len()], src); take(move b, src); return 0;", "bind it with let c = take(..)"),
        ("let b = make(own s[0..s.len()], src); let c = make(own s[0..1], src); return 0;", "while owner b lives on s"),
        ("let b = make(own s[0..s.len()], src); let c = take(move b, &b[0..1]); return 0;", "uses b while b is moved"),
        ("let x = 1 + take(move s, src); return 0;", "can only be an argument of a call in let c = f(..)"),
    ] {
        let error = super::super::parse(&format!("{LENDER}{TAKER}pub fn chain(s: &mut [u8], src: &[u8]) -> (r: usize) {{ {body} }}")).map(|_| ()).unwrap_err();
        assert!(error.contains(expected), "{body}: {error}");
    }
    for (source, expected) in [
        ("pub fn f(b: own [u8]) -> (c: own b) { }", "the owner of b must be returned on every path"),
        ("pub fn f(b: own [u8], t: &mut [u8]) -> (c: own b) { let mut d = t.adopt(0); return d; }", "d holds other storage than b"),
        ("pub fn f(b: own [u8]) -> (c: own b) { return 0; }", "return the owner of b"),
        ("pub fn f(b: own [u8]) { }", "b is taken by value"),
        ("pub fn f(b: &mut own [u8]) -> (c: own b) { }", "goes back by itself"),
        ("pub fn f(b: own [u8]) -> (c: own b) requires c.len() == 0 { return b; }", "cannot appear in requires"),
        ("pub fn f(t: &mut [u16]) -> (b: own t) { }", "needs a parameter t: &mut [u8] or &mut [u64]"),
        ("pub fn f(t: &mut [u8]) -> (b: own t) ensures old(b).len() == 0 { let mut b = t.adopt(0); return b; }", "old(b) has no meaning"),
        ("pub fn f(t: &mut [u8]) -> (b: own t) ensures b[0] == 0 { let mut b = t.adopt(0); return b; }", "b[i] may name spare capacity"),
        ("pub fn f(t: &mut [u8]) -> (b: own t) { let mut b = t.adopt(0); let mut d = t.adopt(0); return b; }", "cannot adopt t while owner b lives on it"),
    ] {
        let error = super::super::parse(source).map(|_| ()).unwrap_err();
        assert!(error.contains(expected), "{source}: {error}");
    }
}
