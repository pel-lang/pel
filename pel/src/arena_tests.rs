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
            StmtKind::Let(_, x, _, e) | StmtKind::Assign(x, e) => {
                vars.insert(x.clone(), eval(e, vars));
            }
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
    let (x, fits, success) = placement::plan(&a, &live, &mut prelude);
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
