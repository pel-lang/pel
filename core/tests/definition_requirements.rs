use pel_core::parse::{define, definition_example};
use pel_core::{flow, Goal};

const MAX: &str = "18446744073709551615";

fn example(source: &str, arguments: &str, expected: &str) {
    let report = definition_example(source, &format!("example\n{arguments}")).unwrap();
    assert!(report.contains(expected), "expected {expected} in {report}");
}

fn ordinary(source: &str) -> String {
    let exact = define(source).unwrap();
    let image = |src| flow::compile(src, Goal::Image).unwrap().image;
    assert_eq!(image(source), image(&exact.source));
    assert!(!image(&exact.executable).is_empty());
    exact.source
}

fn proved(src: &str) -> bool {
    flow::compile(src, Goal::Proof).is_ok_and(|unit| unit.whole())
}

fn caller(requirement: &str) -> String {
    format!(
        "fn prior(x: usize, y: usize) -> usize
        requires {requirement}
        {{ return 17; }}
        fn check(x: usize, y: usize) -> usize {{ return prior(x, y); }}"
    )
}

#[test]
fn a_carry_changes_the_comparison_without_failing_the_call() {
    let source = caller("x + 1 > x");
    let defined = ordinary(&source);
    assert!(defined.contains(" = x + 1;"));
    assert!(!defined.contains("wrapping_add"));
    assert!(proved(&defined));
    let args = format!("x={MAX}\ny=42");
    example(&source, &args, "defined, value 17");
    let invalid = caller("x + 1 <= x");
    example(&invalid, &args, "helper requires failed");
    assert!(!proved(&ordinary(&invalid)));
    let body = source.replace("return 17;", "return x + 1;");
    example(&body, &args, "undefined at line 3");
    assert!(!proved(&ordinary(&body)));
}

#[test]
fn entry_and_helper_contracts_share_the_natural_boundary() {
    for (guard, args) in [
        ("x - y == 0", "x=0\ny=1".to_string()),
        ("x / 0 == 0", "x=2\ny=1".to_string()),
        ("x % 0 == 0", "x=2\ny=1".to_string()),
        ("x / (y - y) == 0", "x=2\ny=1".to_string()),
        ("(x + 1) >> 0 == x + 1", format!("x={MAX}\ny=1")),
        ("x / y == 0", "x=2\ny=0".to_string()),
        ("x % y == 0", "x=41\ny=0".to_string()),
        ("x << y == 0", "x=4\ny=64".to_string()),
        ("x >> y == 0", format!("x=4\ny={MAX}")),
        ("(x + 1) >> y == 1", format!("x={MAX}\ny=64")),
        ("(x + 1) & 255 == 0", format!("x={MAX}\ny=0")),
    ] {
        let helper = caller(guard);
        ordinary(&helper);
        let entry =
            format!("fn check(x: usize, y: usize) -> usize requires {guard} {{ return 17; }}");
        example(&helper, &args, "defined, value 17");
        example(&entry, &args, "defined, value 17");
        example(&entry.replace("==", "!="), &args, "outside requires");
        example(&helper.replace("==", "!="), &args, "helper requires failed");
    }
}

#[test]
fn executable_arithmetic_stays_checked_on_ordinary_paths() {
    for (op, args) in [
        ("-", "x=0\ny=1"),
        ("/", "x=4\ny=0"),
        ("%", "x=2\ny=0"),
        ("<<", "x=5\ny=64"),
        (">>", "x=7\ny=64"),
    ] {
        let expr = format!("x {op} y");
        let source =
            caller(&format!("{expr} == 0")).replace("return 17;", &format!("return {expr};"));
        example(&source, args, "undefined at line 3");
    }
}

#[test]
fn product_tails_and_resumed_calls_keep_the_helper_requirement() {
    let source = "fn prior(buf: &mut [u8], x: usize) -> (u8, bool)
        requires x + 1 > x, x - 1 <= x
        {
            if buf.len() == 0 { return (0, false); }
            let saved = buf[0];
            buf[0] = 9;
            return (saved, true);
        }
        fn precall(buf: &mut [u8], x: usize) -> (u8, bool) {
            return prior(buf, x);
        }";
    let resumed = source.replace(
        "return prior(buf, x);",
        "if buf.len() == 0 { return (0, false); }
        buf[0] = 33;
        let (saved, ok) = prior(buf, x);
        return (saved, ok);",
    );
    ordinary(source);
    ordinary(&resumed);
    for x in ["0", MAX] {
        let request = format!("buf=[41,50]\nx={x}");
        example(source, &request, "defined, value (41, true), buf[0]=9");
        example(&resumed, &request, "defined, value (33, true), buf[0]=9");
    }
    let bad = resumed.replace("x + 1 > x", "x + 1 <= x");
    example(
        &bad,
        &format!("buf=[41,50]\nx={MAX}"),
        "helper requires failed",
    );
}

#[test]
fn both_sides_keep_their_high_words_until_the_test() {
    let args = format!("x={MAX}\ny={MAX}");
    for guard in [
        "x * y > x + y",
        "x + y == y + x",
        "x + 1 - y == 1",
        "x - (y + 1) == 0",
        "(x + 1) * 2 > x * 2",
        "(x * y >> 63) > x",
    ] {
        let source = caller(guard);
        ordinary(&source);
        example(&source, &args, "defined, value 17");
    }
}

#[test]
fn a_contract_index_observes_the_current_slice_and_the_ordered_guard() {
    let source = "fn prior(xs: &[u8], i: usize) -> usize
        requires xs.len() == 0 || xs[i - 1] == 42
        { return 1; }
        fn check(xs: &mut [u8], i: usize) -> usize {
            if xs.len() > 0 { xs[0] = 42; }
            return prior(xs,i);
        }";
    ordinary(source);
    example(source, "xs=[1,2]\ni=0", "defined, value 1, xs[0]=42");
    example(source, "xs=[1,2]\ni=2", "helper requires failed");
    example(source, "xs=[]\ni=0", "defined, value 1");
    let wide = source.replace("xs[i - 1]", "xs[i + 1]");
    ordinary(&wide);
    example(&wide, &format!("xs=[42]\ni={MAX}"), "inconclusive");
}

#[test]
fn the_executable_subset_never_truncates_an_unbounded_formula() {
    for (guard, reason) in [
        ("x * y * x > 0", "128 bits"),
        ("(x + 1) / y > 0", "word-sized"),
        ("x % (y + 1) == 0", "word-sized"),
    ] {
        let message = define(&caller(guard)).err().unwrap();
        assert!(message.contains(reason), "{message}");
    }
}
