use pel_core::parse::{declaration, define, parse};
use pel_core::{flow, Goal};

fn proved(source: &str) -> bool {
    flow::compile(source, Goal::Proof).is_ok_and(|unit| unit.whole())
}

fn image(source: &str) -> Vec<u8> {
    flow::compile(source, Goal::Image).unwrap().image
}

#[test]
fn a_bit_field_preserves_the_body_and_strengthens_the_contract() {
    let source = "fn field(bits: usize, n: usize) -> usize
        requires n < 64
        ensures result < 256
    {
        return (bits >> n) & 255;
    }";
    let exact = define(source).unwrap();
    let declared = declaration(&exact.interface).unwrap();
    let request = parse(&exact.source).unwrap();
    let original = parse(&("\n".repeat(request.line - 1) + source)).unwrap();
    assert_eq!(original.body, request.body);
    assert_eq!(original.requires, request.requires);
    assert_eq!(original.ensures, request.ensures[2..]);
    assert_eq!(declared.specs, request.specs);
    assert_eq!(declared.ensures, request.ensures);
    assert_eq!(image(source), image(&exact.source));
    assert!(proved(&exact.source));
    let change = |s: &str| s.replace("return (bits >>", "return (bits <<");
    let changed = change(source);
    assert!(proved(&changed));
    assert_ne!(image(source), image(&changed));
    assert_ne!(exact.interface, define(&changed).unwrap().interface);
    assert!(!proved(&change(&exact.source)));
}

#[test]
fn a_shift_checks_the_count_only_on_the_evaluated_path() {
    for op in ["<<", ">>"] {
        let source = format!(
            "fn look(xs: &[u8], i: usize, n: usize) -> usize {{
                if n >= 64 || i >= xs.len() || xs[i] {op} n == 0 {{ return 0; }}
                return xs[i] {op} n;
            }}"
        );
        let exact = define(&source).unwrap();
        assert!(proved(&exact.source));
        assert_eq!(image(&source), image(&exact.source));
        for wrong in [
            source.replace("n >= 64", "n > 64"),
            source.replace("if n >=", &format!("let unused = 0 {op} n; if n >=")),
            source.replace(
                "if n >=",
                &format!("let unused = (xs[i] {op} n) & 0; if n >="),
            ),
        ] {
            let wrong = define(&wrong).unwrap();
            assert_ne!(exact.interface, wrong.interface);
            assert!(wrong.executable.contains("ok: false"));
            assert!(!proved(&wrong.source));
        }
    }
}

#[test]
fn shifts_drop_high_bits_without_truncating_the_count() {
    for (expr, value) in [
        ("18446744073709551615 << 1", u64::MAX - 1),
        ("18446744073709551615 >> 63", 1),
        ("2 << 63", 0),
        ("1 << 63", 1 << 63),
        ("!0", u64::MAX),
        ("(6 | 1) ^ (6 & 3)", 5),
        ("1.swap_bytes()", 1 << 56),
        ("4294967297.rotate_left_u32(31)", 1 << 31),
    ] {
        let source = format!("fn f(x: usize) -> usize {{ return {expr}; }}");
        let exact = define(&source).unwrap();
        let folded = format!("ok: true, value: {value}");
        assert!(exact.interface.contains(&folded), "{expr}");
        assert!(exact.executable.contains(&folded), "{expr}");
    }
    for count in [64, 4294967297, u64::MAX] {
        for left in ["0", "x"] {
            for op in ["<<", ">>"] {
                let source = format!("fn f(x: usize) -> usize {{ return {left} {op} {count}; }}");
                let exact = define(&source).unwrap();
                assert!(exact.executable.contains("ok: false, value: 0"));
                assert!(!exact.executable.contains(op));
                assert!(!proved(&exact.source));
            }
        }
    }
}

#[test]
fn total_word_operations_survive_calls_and_partial_operands() {
    let source = "fn mix(x: usize, y: usize) -> usize {
        return (!x & y) | (x ^ y).swap_bytes();
    }
    fn take(x: usize, y: usize) -> usize {
        if y == 0 { return 0; }
        let a = mix(x / y, y);
        return a.rotate_left_u32(1);
    }";
    for expr in [
        "a.rotate_left_u32(1)",
        "a.leading_zeros()",
        "a.trailing_zeros()",
    ] {
        let program = source.replace("a.rotate_left_u32(1)", expr);
        let exact = define(&program).unwrap();
        assert!(proved(&exact.source), "{expr}");
        assert_eq!(image(&program), image(&exact.source), "{expr}");
        let unsafe_call = program.replace("if y == 0 { return 0; }", "");
        assert!(!proved(&define(&unsafe_call).unwrap().source), "{expr}");
    }
    for expr in [
        "a.rotate_left_u32(y)",
        "a.rotate_left_u32(0)",
        "a.rotate_left_u32(32)",
        "a.leading_zeros(y)",
        "a.trailing_zeros(y)",
    ] {
        assert!(
            define(&source.replace("a.rotate_left_u32(1)", expr)).is_err(),
            "{expr}"
        );
    }
}
