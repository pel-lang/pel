use pel_core::parse::{declaration, define, parse};
use pel_core::{route, Goal, Route};

const PACKETS: &str = "fn packets(items: usize, size: usize) -> usize
    requires items < 65536
    ensures result <= 65536
{
    if size == 0 || items == 0 { return 0; }
    let mut count = items / size;
    if items % size != 0 { count = count + 1; }
    return count;
}";

fn image(src: &str) -> Vec<u8> {
    let Route::Graph(unit) = route(src, Goal::Image).unwrap() else {
        panic!("expected a control graph");
    };
    unit.image
}

fn proved(src: &str) -> bool {
    matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.whole())
}

#[test]
fn a_weaker_promise_allows_different_bytes() {
    let original = define(PACKETS).unwrap();
    let edit = |text: &str| text.replace("count = count + 1;", "count = count + 0;");
    let other = edit(PACKETS);
    let changed = define(&other).unwrap();
    assert_ne!(original.interface, changed.interface);
    assert_ne!(image(PACKETS), image(&other));
    assert_eq!(image(PACKETS), image(&original.source));
    assert_eq!(image(&other), image(&edit(&original.source)));
    assert!(proved(PACKETS) && proved(&other));
    assert!(proved(&original.source));
    assert!(!proved(&edit(&original.source)));
}

#[test]
fn the_declaration_keeps_the_authors_claims() {
    let definition = define(PACKETS).unwrap();
    let header = declaration(&definition.interface).unwrap();
    let candidate = parse(&definition.source).unwrap();
    let mut shifted = "\n".repeat(candidate.line - 1);
    shifted.push_str(PACKETS);
    let original = parse(&shifted).unwrap();
    assert_eq!(original.body, candidate.body);
    assert_eq!(original.signature, candidate.signature);
    assert_eq!(original.requires, candidate.requires);
    assert_eq!(original.ensures, candidate.ensures[2..]);
    assert_eq!(candidate.ensures, header.ensures);
    assert_eq!(candidate.specs, header.specs);
    let stronger = PACKETS.replace("result <= 65536", "result == 0");
    assert_eq!(define(&stronger).unwrap().executable, definition.executable);
}

#[test]
fn guards_are_lazy_and_unused_arithmetic_still_has_to_succeed() {
    let source = "fn share(n: usize, d: usize) -> usize {
        if d != 0 && n / d > 1 { return 1; }
        return 0;
    }";
    let definition = define(source).unwrap();
    assert!(proved(&definition.source));
    let bad = source.replace("return 0;", "let unused = n / d; return 0;");
    let broken = define(&bad).unwrap();
    assert_ne!(definition.interface, broken.interface);
    assert!(!proved(&broken.source));
    let dead = define("fn f(x: usize) -> usize { let unused = x - 1; return 0; }").unwrap();
    assert!(dead.executable.contains("ok: false"));
    assert!(!proved(&dead.source));
}

#[test]
fn assignments_take_effect_in_their_scope() {
    let definition = define(
        "fn f(x: u64, y: u64) -> u64 {
        let mut z = x;
        if x > y { z = y; } else { let z = 0; }
        return z;
    }",
    )
    .unwrap();
    assert!(definition.executable.contains("ok: true, value: y"));
    assert!(definition.executable.contains("ok: true, value: x"));
    assert!(!definition.executable.contains("ok: true, value: 0"));
}

#[test]
fn undefined_names_and_unsupported_bodies_have_no_fallback() {
    for src in [
        "fn f(x: usize) -> usize { if x != 0 { return x; } }",
        "fn f(x: usize) -> usize { if x != 0 { let y = x; } return y; }",
        "fn f(x: usize) -> usize { x = 0; return x; }",
        "fn f(x: usize) -> usize { while x > 0 { return 1; } return 0; }",
        "fn f(x: usize) -> usize { return x; } fn g() -> usize { return 0; }",
        "fn f(x: &mut [u8]) -> usize { while x[0] > 0 { x[0] = 0; } return 0; }",
        "fn path_result(x: usize) -> usize { return x; }",
        "fn f(x: usize) -> usize { let PathResult = x; return PathResult; }",
        "fn f(path_word_1: usize) -> usize { return path_word_1; }",
        "fn f(path_step_0: usize) -> usize { return path_step_0; }",
    ] {
        assert!(define(src).is_err(), "{src}");
    }
}

#[test]
fn a_constant_denominator_is_total_only_when_nonzero() {
    let src = "const N: usize = 3 + 2;
        fn charge(amount: usize) -> usize {
            if amount % N != 0 { return 0; }
            return amount / N;
        }";
    let result = define(src).unwrap();
    assert!(!result.executable.contains("ok: false"));
    assert!(proved(&result.source));
    let invalid = define(&src.replace("3 + 2", "0")).unwrap();
    assert!(invalid.executable.contains("ok: false"));
    assert!(!proved(&invalid.source));
}

#[test]
fn a_caller_can_use_the_exact_number_of_blocks() {
    let leaf = "fn blocks(n: usize) -> usize
        requires n <= 4096
        ensures result <= 512, n <= 8 * result
    {
        if n == 0 { return 0; }
        return (n + 7) / 8;
    }";
    let caller = "fn with_tail(k: usize) -> usize
        requires k <= 511
        ensures result == k + 1
    {
        return blocks(8 * k + 1);
    }";
    let original = format!("{leaf}\n{caller}");
    let exact = format!("{}\n{caller}", define(leaf).unwrap().source);
    assert_eq!(image(&original), image(&exact));
    assert!(proved(&exact));
    assert!(!proved(&original));
}

#[test]
fn a_shared_tail_preserves_distinct_mutable_slots() {
    let body = "fn choose(x: usize, y: usize, z: usize) -> usize {
        let mut a = x;
        let mut b = x;
        if y < x { a = y; } else { b = z; }
        let saved = b;
        if z < x { b = y; } else { let a = z; b = a; }
        if a == 0 { return saved; }
        if b == 0 { return a; }
        return b;
    }";
    let exact = define(body).unwrap();
    assert!(exact.interface.contains("spec fn path_step_"));
    assert!(proved(&exact.source));
    let swapped = exact.source.replace("a = y;", "b = y;");
    assert!(!proved(&swapped));
}

#[test]
fn reconverging_branches_grow_by_statements() {
    let mut source = String::from("fn f(x: usize) -> usize { let mut a = x;");
    for k in 1..=30 {
        source.push_str(&format!("if x == {k} {{ a = {k}; }}"));
    }
    source.push_str("return a; }");
    let exact = define(&source).unwrap();
    let count = exact.interface.matches("spec fn path_step_").count();
    assert_eq!(count, 29);
    assert_eq!(exact.interface.matches("if ").count(), 30);
    assert_eq!(exact.executable.matches("if ").count(), 30);
    let mut more = source.replace("return a; }", "");
    more.push_str(&"if x == 0 { a = 1; }".repeat(400));
    more.push_str("return a; }");
    assert!(define(&more).is_err());
}

#[test]
fn long_decisions_have_bounded_parts() {
    let mut source = String::from("fn f(x: usize) -> usize {");
    for k in 1..=40 {
        source.push_str(&format!("if x == {k} {{ return {}; }}", 41 - k));
    }
    source.push_str("return 0; }");
    let exact = define(&source).unwrap();
    assert!(exact.interface.contains("spec fn path_step_"));
    assert_eq!(exact.interface.matches("if ").count(), 40);
    assert_eq!(image(&source), image(&exact.source));
    assert!(proved(&exact.source));
}

#[test]
fn a_shared_guard_keeps_partial_arithmetic_lazy() {
    let source = "fn f(x: usize, y: usize) -> usize {
        let mut d = x;
        if y > 0 { d = y; }
        if d == 0 || x / d == 0 { return d; }
        return x % d;
    }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    let bad = source.replace("if d == 0", "let discarded = 1 / d; if d == 0");
    let altered = define(&bad).unwrap();
    assert_ne!(altered.interface, exact.interface);
    assert!(!proved(&altered.source));
}

#[test]
fn quantified_binders_keep_the_authorized_domain() {
    let source = "fn settle(x: usize, y: usize) -> usize
        requires forall x in 0..x: x < 4
    { return x; }";
    let exact = define(source).unwrap();
    let page = declaration(&exact.interface).unwrap();
    let requested = parse(&exact.source).unwrap();
    assert_eq!(page.requires, requested.requires);
    assert_eq!(page.ensures, requested.ensures);
    assert_eq!(image(source), image(&exact.source));
    assert!(proved(&exact.source));
}

#[test]
fn six_binary_digits_keep_their_checked_accumulator() {
    let mut body = String::from(
        "fn rank(x: usize) -> usize {
            let mut v = x;
            let mut rank = 0;",
    );
    for bits in [32, 16, 8, 4, 2, 1] {
        let scale = 1u64 << bits;
        body.push_str(&format!(
            "if v >= {scale} {{ v = v / {scale}; rank = rank + {bits}; }}"
        ));
    }
    body.push_str("return rank; }");
    let exact = define(&body).unwrap();
    assert_eq!(image(&body), image(&exact.source));
    assert!(proved(&exact.source));
    let changed = exact.source.replace("rank + 4;", "rank + 3;");
    assert!(!proved(&changed));
}

#[test]
fn two_nested_calls_use_the_authored_bodies() {
    let source = "const TOP: usize = 65535;
        inline fn lower(a: usize, b: usize) -> usize
            ensures result <= a, result <= b, result == a || result == b
        {
            if a < b { return a; }
            return b;
        }
        inline fn higher(a: usize, b: usize) -> usize
            ensures a <= result, b <= result, result == a || result == b
        {
            if a < b { return b; }
            return a;
        }
        fn window(n: usize) -> usize
            requires n <= TOP
            ensures result <= 10 * TOP
        {
            return lower(10 * n, higher(2 * n, 14600));
        }";
    let exact = define(source).unwrap();
    let entry = declaration(&exact.interface).unwrap();
    assert_eq!(entry.name, "window");
    assert_eq!(entry.specs.len(), 3);
    assert!(entry.helpers.is_empty());
    let original = parse(source).unwrap();
    let candidate = parse(&exact.source).unwrap();
    assert_eq!(candidate.helpers.len(), 2);
    for (before, after) in original.helpers.iter().zip(&candidate.helpers) {
        assert_eq!(after.ensures.len(), before.ensures.len() + 2);
        assert_eq!(before.signature, after.signature);
    }
    assert_eq!(image(source), image(&exact.source));
    assert!(proved(&exact.source));
    let edit = |text: &str| text.replace("if a < b { return b; }", "if a < b { return a; }");
    assert_ne!(exact.interface, define(&edit(source)).unwrap().interface);
    assert!(
        edit(&exact.source).starts_with(&exact.interface[..exact.interface.find("\n\n").unwrap()])
    );
    assert!(!proved(&edit(&exact.source)));
}

#[test]
fn discarded_calls_keep_their_failure_and_argument_checks() {
    let safe = "fn half(n: usize) -> usize { return n / 2; }
        fn keep(v: usize) -> usize { let ignored = half(v); return v; }";
    let exact = define(safe).unwrap();
    assert!(proved(&exact.source));
    for bad in [
        safe.replace("n / 2", "1 / n"),
        safe.replace("half(v)", "half(v - 1)"),
    ] {
        let invalid = define(&bad).unwrap();
        assert_ne!(exact.interface, invalid.interface);
        assert!(invalid.executable.contains("ok: false"));
        assert!(!proved(&invalid.source));
    }
}

#[test]
fn helpers_need_available_pure_word_bodies() {
    for source in [
        "fn recursive(x: usize) -> usize { return recursive(x); }",
        "fn f(x: usize) -> bool { return x == 0; }
            fn g(x: usize) -> usize { return f(x); }",
        "fn f(x: usize) -> usize { return x; }
            fn g(x: usize) -> usize { return f(x, x); }",
        "fn f(x: usize) -> usize { return x; }
            fn g(x: usize) -> usize { return missing(x); }",
        "fn path_step_3(x: usize) -> usize { return x; }
            fn g(x: usize) -> usize { return path_step_3(x); }",
    ] {
        assert!(define(source).is_err(), "{source}");
    }
}

#[test]
fn a_helper_on_the_right_of_or_receives_only_evaluated_arguments() {
    let source = "fn half(n: usize) -> usize { return n / 2; }
        fn capped(n: usize, d: usize, cap: usize) -> usize {
            if d == 0 || half(n / d) <= cap { return d; }
            return n % d;
        }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    let unsafe_guard = source.replace("d == 0 ||", "d != 0 ||");
    let invalid = define(&unsafe_guard).unwrap();
    assert!(!proved(&invalid.source));
}

#[test]
fn a_helper_can_change_while_satisfying_a_weak_contract() {
    let source = "fn pick(a: usize, b: usize) -> usize
            ensures result == a || result == b
        {
            if a < b { return a; }
            return b;
        }
        fn select(x: usize, y: usize, z: usize) -> usize {
            let mut early = pick(x, y);
            if z < x { early = pick(z, x); }
            if y < z { return pick(early, z); }
            return early;
        }";
    let edit = |text: &str| text.replace("if a < b { return a; }", "if a > b { return a; }");
    let exact = define(source).unwrap();
    let other = define(&edit(source)).unwrap();
    assert_ne!(exact.interface, other.interface);
    assert!(proved(&exact.source));
    assert!(proved(&other.source));
    assert!(
        edit(&exact.source).starts_with(&exact.interface[..exact.interface.find("\n\n").unwrap()])
    );
    assert!(!proved(&edit(&exact.source)));
}

#[test]
fn a_continuation_can_use_stack_arguments() {
    let source = "fn residues(x: usize, y: usize) -> usize {
        let r2 = x % 2;
        let r3 = x % 3;
        let r4 = x % 4;
        let r5 = x % 5;
        let r6 = x % 6;
        let r7 = x % 7;
        let r8 = x % 8;
        let r9 = x % 9;
        let mut extra = 0;
        if x < y { extra = 1; }
        return extra + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9;
    }";
    let exact = define(source).unwrap();
    assert!(route(&exact.executable, Goal::Image).is_ok());
    assert!(proved(&exact.source));
}
