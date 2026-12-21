use super::super::{parse, reset_shared, share_files, Check, Declarations, FnDef, Item};
use super::*;

const VIEWS: &str = include_str!("../../examples/borrows/parts.peli");

fn function(src: &str) -> Res<FnDef> {
    let items = parse(src)?;
    crate::elab::check("test", &crate::spectype::normalize(&[], &items)?)?;
    let [Item::Fn(f)] = &items[..] else { panic!() };
    Ok(f.clone())
}

#[test]
fn origins_are_declared_before_substitution() {
    for (source, why) in [
        ("view fn f(a: &[u8], b: &[u8]) -> (r: &[u8]) { return &a[0..0]; }", "lifetime"),
        ("view fn f(a: &'a [u8], b: &'b [u8]) -> (r: &'b [u8]) { return &a[0..1]; }", "source a"),
        ("view fn f(a: &[u8]) -> (r: &'b [u8]) { return &a[0..1]; }", "lifetime"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) { return &local[0..0]; }", "input slice"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) { return &a[i..i]; }", "bounds"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) { return &a[0..a[0]]; }", "bounds"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) requires r.len() == 1 { return &a[0..0]; }", "contracts"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) ensures r.len() == i { return &a[0..0]; }", "contracts"),
        ("view fn f(a: &[u8]) -> (r: &[u64]) { return &a[0..0]; }", "element"),
        ("view fn f(a: &[u8]) -> (r: &mut [u8]) { return &mut a[0..1]; }", "permission"),
        ("view fn f(a: &mut [u8]) -> (r: &mut [u8]) { return &a[0..1]; }", "permission"),
        ("view fn f(a: &[u8], n: u8) -> (r: &[u8]) { return &a[0..n]; }", "parameters"),
        ("view fn f(a: &[u8]) -> (a: &[u8]) { return &a[0..1]; }", "duplicate"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) { return other(a); }", "input slice"),
        ("view fn f(a: &[u8]) -> (r: &[u8]) { let t = a; return &t[0..1]; }", "return"),
    ] {
        let err = parse(source).unwrap_err();
        assert!(err.contains(why), "{source}: {err}");
    }
}

#[test]
fn permissions_follow_each_level_of_reborrowing() {
    for (body, why) in [
        ("let a = target(s, 0, 1);", "permission"),
        ("let a = target(&out, 0, 1);", "permission"),
        ("let a = prefix(out, 1); let b = target(a, 0, 1);", "permission"),
        ("let a = prefix(out, 1); a[0] = 2;", "read-only"),
        ("let a = target(out, 0, 1); let b = prefix(a, 1); b[0] = 1;", "read-only"),
        ("let a = words(out, 0, 1);", "element"),
        ("let a = prefix(s, 1, 1);", "arguments"),
        ("let a = prefix(missing, 1);", "unknown view source"),
        ("let a = prefix(&out[0..1], 1);", "named input"),
        ("let mut a = prefix(out, 1);", "plain let"),
        ("let out = target(out, 0, 1);", "hides"),
        ("if s.len() > 0 { let a = prefix(s, 1); } let b = prefix(a, 1);", "unknown view source"),
    ] {
        let source = format!("{VIEWS} pub fn main(s: &[u8], out: &mut [u8]) -> (r: usize) {{ {body} return 0; }}");
        let err = parse(&source).unwrap_err();
        assert!(err.contains(why), "{body}: {err}");
    }
}

#[test]
fn lengths_and_exclusivity_are_obligations() -> Res<()> {
    let body = |steps| function(&format!("{VIEWS} pub fn main(s: &mut [u8], n: usize) -> (r: usize) {{ let a = target(s, 0, n); {steps} }}"));
    let live = body("s[0] = 0; return a.len();")?;
    let done = body("let count = a.len(); s[0] = 0; return count;")?;
    let blocked = |f: &FnDef| f.checks.iter().any(|(_, c)| matches!(c, Check::Separate(x, y) if x == "s" && y == "a"));
    assert!(blocked(&live));
    assert!(!blocked(&done));
    assert!(live.checks.iter().filter(|(_, c)| matches!(c, Check::Bounds(_))).count() >= 2);
    assert!(!format!("{:?}", live.body).contains("#view_fact"));
    Ok(())
}

#[test]
fn argument_permissions_survive_same_line_calls_and_reordering() -> Res<()> {
    let check = |extra: &str, steps: &str| -> Res<FnDef> {
        let items = parse(&format!("{VIEWS}
            {extra}
            pub trust fn set(a: &mut [u8]) -> (r: usize) ensures r == 1;
            pub trust fn get(a: &[u8]) -> (r: usize) ensures r == 1;
            pub trust fn take(n: usize) -> (r: usize) ensures r == n;
            pub fn go(a: &mut [u8]) -> (r: usize) {{ {steps} }}"))?;
        crate::elab::check("loans", &items)?;
        let Some(Item::Fn(f)) = items.last() else { panic!() };
        Ok(f.clone())
    };
    for extra in ["", "struct Pair { x: u8, y: u8 }"] {
        for calls in [
            "let x = set(&mut a); let y = get(&a);",
            "let y = get(&a); let x = set(&mut a);",
            "let x = set((&mut a));\nlet y = get((&a));",
        ] {
            let f = check(extra, &format!("let p = prefix(a, 1); {calls} return p[0] as usize;"))?;
            let count = f.checks.iter().filter(|(_, c)| matches!(c, Check::Separate(x, y) if x == "a" && y == "p")).count();
            assert_eq!(count, 1, "{extra} {calls}");
        }
        check(extra, "let x = get(&a); let p = target(&mut a, 0, 1); p[0] = 2; return x;")?;
        for (call, diagnostic) in [
            ("return set(&a);", "set takes argument 1 as &mut; write &mut a"),
            ("return get(&mut a);", "get takes argument 1 as &; write &a"),
            ("let n = 1; return take(&n);", "take takes argument 1 as a value; write n"),
        ] {
            let reason = check(extra, call).unwrap_err();
            assert!(reason.contains(diagnostic), "{extra} {call} {reason}");
        }
        for bad in [
            "let x = get((&mut a)); let y = set(&mut a); return 0;",
            "let x = set(&a); let y = get(&a); return 0;",
            "let x = set(&mut a); let p = target((&a), 0, 1); return 0;",
            "let p = prefix(&mut a, 1); let q = prefix(&a, 1); return 0;",
            "let n = 1; let p = prefix(a, &n); return 0;",
        ] {
            assert!(check(extra, bad).is_err(), "{extra} {bad}");
        }
    }
    Ok(())
}

#[test]
fn resetting_shared_inputs_discards_record_signatures() -> Res<()> {
    let decls = "struct Pair { x: u8, y: u8 }";
    let caller = format!("{decls} pub fn go(a: &[u8]) -> (r: usize) {{ return consume(&a); }}");
    reset_shared();
    parse(&format!("{decls} pub trust fn consume(a: &mut [u8]) -> (r: usize) ensures r == 1;"))?;
    assert!(parse(&caller).unwrap_err().contains("takes argument 1 as &mut"));
    reset_shared();
    let items = parse(&caller)?;
    let Item::Fn(f) = &items[0] else { panic!() };
    assert_eq!(f.call_refs.len(), 1);
    assert!(!f.call_refs[0].write);
    reset_shared();
    Ok(())
}

#[test]
fn view_bounds_do_not_capture_changing_values() -> Res<()> {
    let source = format!("{VIEWS} pub fn main(s: &[u8], n: usize) -> (r: usize) {{
        let mut i: usize = n;
        let q = prefix(s, i);
        i = 0;
        return q.len();
    }}");
    let f = function(&source)?;
    let body = f.body.unwrap();
    let Some(Stmt { kind: StmtKind::Return(v), .. }) = body.last() else { panic!() };
    assert!(matches!(&v.kind, ExprKind::Var(x) if x.starts_with("pel__origin_")));
    assert!(parse(&source.replace("i = 0", "let pel__origin_0 = 0")).is_err());
    Ok(())
}

#[test]
fn declarations_survive_a_resident_request_without_leaking() -> Res<()> {
    reset_shared();
    let f = include_str!("../../examples/views/extract.pel");
    share_files(vec![("parts.peli", VIEWS)])?;
    let expected = function(f)?;
    let state = Declarations::capture(&[]);
    reset_shared();
    assert!(function(f).is_err());
    state.install(&[]);
    assert_eq!(function(f)?, expected);
    reset_shared();
    let other = VIEWS.replace("return &s[0..n]", "return &s[1..n]");
    share_files(vec![("parts.peli", &other)])?;
    assert_ne!(function(f)?, expected);
    reset_shared();
    assert!(share_files(vec![("parts.peli", VIEWS), ("other.peli", VIEWS)]).is_err());
    reset_shared();
    Ok(())
}

#[test]
fn nested_views_and_cross_input_lengths_are_fully_expanded() -> Res<()> {
    for f in [
        include_str!("../../examples/views/extract.pel"),
        include_str!("../../examples/views/limit.pel"),
        include_str!("../../examples/views/length.pel"),
        include_str!("../../examples/views/patch.pel"),
        include_str!("../../examples/views/put16.pel"),
        include_str!("../../examples/views/replace.pel"),
    ] {
        let fun = function(&format!("{VIEWS}{f}"))?;
        assert!(!fun.checks.is_empty());
        let body = format!("{:?}", fun.body);
        assert!(!body.contains("Call("), "{body}");
        assert!(!body.contains("Part("), "{body}");
    }
    Ok(())
}

fn buffer(steps: &str) -> Res<Vec<Item>> {
    parse(&format!("{VIEWS} pub fn sample(s: &mut [u8], n: usize) -> (r: usize) {{
        with a = s.buffer(n, n) {{ {steps} }} else {{ return 0; }}
    }}"))
}

#[test]
fn a_returned_borrow_does_not_outlive_its_owner() {
    for (steps, why) in [
        ("let p = prefix(a, 0); let b = move a; return p.len();", "was moved"),
        ("let p = tail(a, 0); let q = prefix(p, 1); let b = move a; return q[0] as usize;", "was moved"),
        ("let p = tail(a, 0); with b = a.truncate(0) { return p.len(); } else { return 0; }", "was consumed"),
        ("let p = prefix(a, n); with b = s.resize(a, n) { return p.len(); } else { return 0; }", "was resized"),
    ] {
        let err = buffer(steps).unwrap_err();
        assert!(err.contains(why), "{steps}: {err}");
    }
    buffer("let p = prefix(a, n); let k = p.len(); let b = move a; return k;").unwrap();
    buffer("let p = tail(a, 0); with b = a.truncate(0) { return b.len(); } else { return p.len(); }").unwrap();
}

const LINKED: &str = "view fn linked<T>(v: &'a [u64], a: &'a [T], other: &'b [u64]) -> (p: &'a [T])
    ensures p.len() == (v[1] as usize)
    { return &a[(v[0] as usize)..(v[0] as usize) + (v[1] as usize)]; }";

fn with_linked(body: &str) -> Res<FnDef> {
    function(&format!("{LINKED} pub fn main(v: &mut [u64], a: &mut [u8], b: &mut [u64]) -> (r: usize) {{
        let row = linked::<u8>(v, a, b);
        let cells = &row[0..row.len()];
        {body}
    }}"))
}

#[test]
fn dependent_loans_survive_reborrowing_until_the_last_read() -> Res<()> {
    let uses = |f: &FnDef, x: &str| f.checks.iter().any(|(_, c)| matches!(c, Check::Separate(v, _) if v == x));
    let live = with_linked("v[0] = 1; b[0] = 1; return cells[0] as usize;")?;
    assert!(uses(&live, "v"));
    assert!(!uses(&live, "b"));
    let finished = with_linked("let first = cells[0] as usize; v[0] = 1; return first;")?;
    assert!(!uses(&finished, "v"));
    let branch = with_linked("if b.len() > 0 { v[1] = 0; return 0; } return cells.len();")?;
    assert!(!uses(&branch, "v"));
    assert!(!format!("{:?}", live.body).contains("#view_lenders"));
    Ok(())
}

#[test]
fn element_views_reject_incompatible_types_and_lenders() {
    for (source, reason) in [
        (LINKED.replace("v: &'a [u64]", "v: &'a mut [u64]"), "must be shared"),
        (LINKED.replace("<T>", "<T, U>"), "one element type"),
        (LINKED.replace("[T]", "[u8]"), "element type parameter"),
        (LINKED.replace("v[1]", "v[other.len()]"), "bounds"),
        (LINKED.replace("v[1]", "a[0]"), "bounds"),
    ] {
        let error = parse(&source).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    let text = format!("{LINKED} pub fn main(s: &[u8], v: &[u64]) -> (r: usize) {{
        let row = linked::<u64>(v, s, v);
        return row.len();
    }}");
    assert!(parse(&text).unwrap_err().contains("element type"));
}

#[test]
fn transferred_metadata_invalidates_a_dependent_range() {
    let source = "view fn borrow<T>(key: &'a [T], x: &'a [T]) -> (p: &'a [T]) { return &x[0..x.len()]; }
        pub fn example(s: &mut [u8], x: &[u8], n: usize) -> (r: usize) {
            with a = s.buffer(n, n) {
                let p = borrow::<u8>(a, x);
                let q = &p[0..p.len()];
                let b = move a;
                return q.len();
            } else { return 0; }
        }";
    assert!(parse(source).unwrap_err().contains("owner a was moved"));
    parse(&source.replace("let b = move a;\n                return q.len();", "let k = q.len(); let b = move a; return k;")).unwrap();
}

#[test]
fn indexed_iteration_uses_shared_and_exclusive_loans() -> Res<()> {
    let source = "pub fn main(a: &mut [u8]) -> (r: usize) {
        for (i, x) in &a { if x == 0 { continue; } a[i] = 1; }
        for (j, y) in &mut a { y[0] = 4; }
        return a.len();
    }";
    let f = function(source)?;
    assert!(f.checks.iter().any(|(_, c)| matches!(c, Check::Separate(x, _) if x == "a")));
    for (bad, reason) in [
        (source.replace("(i, x)", "(x, x)"), "distinct names"),
        (source.replace("(j, y)", "(j, a)"), "distinct names"),
        (source.replace("a[i] = 1", "i = 1"), "counter"),
        (source.replace("return a.len()", "return y.len()"), "out of scope"),
    ] {
        let error = parse(&bad).unwrap_err();
        assert!(error.contains(reason), "{error}");
    }
    Ok(())
}

#[test]
fn view_layout_constants_follow_the_specialized_element() -> Res<()> {
    let view = "view fn page<T>(a: &[T], k: usize) -> (p: &[T])
        requires (k + 1) * (64 / T::size()) <= a.len()
        ensures p.len() == 64 / T::align()
        { return &a[k * (64 / T::size())..(k + 1) * (64 / T::size())]; }";
    for (ty, scale) in [("u8", 64), ("u64", 8)] {
        let source = |spec: &str| format!("{spec} pub fn main(a: &[{ty}], k: usize) -> (r: usize) {{
            let xs = page::<{ty}>(a, k);
            return xs.len();
        }}");
        let expected = view.replace("64 / T::size()", &scale.to_string()).replace("64 / T::align()", &scale.to_string());
        assert_eq!(function(&source(view))?.body, function(&source(&expected))?.body);
    }
    for bad in ["T::offset(x)", "T::align(8)", "Other::size()", "T::bad()", "0", "k"] {
        assert!(parse(&view.replace("T::size()", bad)).is_err(), "{bad}");
    }
    Ok(())
}

const CHECKED: &str = include_str!("../../examples/checkedviews/range.peli");

#[test]
fn checked_loan_binds_a_slice_only_on_success() -> Res<()> {
    let source = "pub fn take(s: &mut [u8], lo: usize, hi: usize, code: usize) -> (r: Result<usize, usize>) {
        let part = checked_target::<u8>(s, lo, hi, code)?;
        if part.len() > 0 { part[0] = 1; }
        return Ok(part.len());
    }";
    let f = function(&format!("{CHECKED}\n{source}"))?;
    let b = f.body.unwrap();
    assert!(matches!(&b[0].kind, StmtKind::If(..)));
    assert!(b.iter().any(|s| matches!(&s.kind, StmtKind::If(_, yes, _) if yes.iter().any(|stmt| matches!(&stmt.kind, StmtKind::Store(v, ..) if v == "s")))));
    Ok(())
}

#[test]
fn match_checked_lends_only_in_the_ok_arm() -> Res<()> {
    let source = "pub fn pick(s: &mut [u64], i: usize) -> (r: usize) {
        match checked_range::<u64>(s, 0, i, 7) {
            Err(e) => { if s.len() > 0 { s[0] = 0; } return e; }
            Ok(x) => { return x.len(); }
        }
    }";
    function(&format!("{CHECKED}\n{source}"))?;
    Ok(())
}

#[test]
fn unchecked_views_cannot_skip_the_failure() {
    for (line, cause) in [
        ("let part = checked_range::<u8>(s, 0, 1, 4);", "match the Result"),
        ("let part = checked_range::<u8>(s, 0, 1, 4)?;", "requires a Result"),
        ("match checked_range::<u8>(s, 0, 1, 4) { Ok(x) => { return x.len(); } }", "both Ok and Err"),
        ("match checked_range::<u8>(s, 0, 1, 4) { Ok(x) => { x[0] = 2; } Err(e) => { return e; } }", "read-only"),
        ("match checked_target::<u8>(s, 0, 1, 4) { Ok(x) => { return 1; } Err(e) => { return e; } }", "permission"),
        ("match checked_range::<u8>(s, 0, 1, 4) { Ok(x) => { return 1; } Ok(y) => { return 2; } }", "once each"),
    ] {
        let src = format!("{CHECKED}\npub fn f(s: &[u8]) -> (r: usize) {{ {line} return 0; }}");
        let e = function(&src).unwrap_err();
        assert!(e.contains(cause), "{line} {e}");
    }
}

#[test]
fn checked_ranges_keep_dependent_loans_for_the_success_path() -> Res<()> {
    let checked = "view fn maybe<T>(v: &'a [u64], s: &'a [T]) -> (part: Result<&'a [T], usize>)
        requires v.len() == 1
        ensures part.len() == v[0] as usize
        {
            if v[0] as usize > s.len() { return Err(2); }
            return Ok(&s[0..v[0] as usize]);
        }";
    let usage = |body: &str| function(&format!("{checked}
        pub fn use_view(v: &mut [u64], s: &[u8]) -> (r: Result<usize, usize>) {{
            let part = maybe::<u8>(v, s)?;
            let row = &part[0..part.len()];
            {body}
        }}"));
    let live = usage("v[0] = 0; return Ok(row.len());")?;
    let finished = usage("let k = row.len(); v[0] = 0; return Ok(k);")?;
    let guards = |f: &FnDef| f.checks.iter().any(|(_, c)| matches!(c, Check::Separate(parent, _) if parent == "v"));
    assert!(guards(&live));
    assert!(!guards(&finished));
    let body = live.body.unwrap();
    assert!(matches!(&body[0].kind, StmtKind::Assert(_)));
    Ok(())
}

#[test]
fn failure_of_a_view_after_move_returns_the_live_owner() -> Res<()> {
    let source = format!("{CHECKED}
        fn transfer(b: own [u8], src: &[u8], n: usize) -> (r: Result<own b, usize>) {{
            let next = move b;
            let input = checked_range::<u8>(src, 0, n, 17)?;
            return Ok(next);
        }}");
    function(&source)?;
    let err = parse(&source.replace("return Ok(next);", "return Ok(b);")).unwrap_err();
    assert!(err.contains("owner b was moved"), "{err}");
    Ok(())
}

#[test]
fn malformed_checked_range_definitions_fail_before_use() {
    for (old, new) in [
        ("Err(code)", "Err(s)"),
        ("if lo > hi || hi > s.len()", "if lo"),
        ("return Ok(&s[lo..hi]);", "return &s[lo..hi];"),
        ("Result<&'a [T], usize>", "Result<&'a [T], u8>"),
        ("Result<&'a [T], usize>", "Result<&'b [T], usize>"),
        ("return Ok(&s[lo..hi]);", "return Ok(&other[lo..hi]);"),
        ("if lo > hi || hi > s.len()", "if part.len() > 0"),
    ] {
        assert!(parse(&CHECKED.replace(old, new)).is_err(), "{new}");
    }
}
