use pel_core::parse::{declaration, define, parse};
use pel_core::{flow, Goal};

const COMMAND: &str = include_str!("../examples/command.pel");
const RECORD: &str = include_str!("../examples/record_size.pel");

fn proved(source: &str) -> bool {
    flow::compile(source, Goal::Proof).is_ok_and(|unit| unit.whole())
}

#[test]
fn a_decoded_command_is_more_than_a_range() {
    let exact = define(COMMAND).unwrap();
    let change = |s: &str| s.replace("return 2;", "return 1;");
    let other = change(COMMAND);
    assert!(proved(COMMAND) && proved(&other));
    assert_ne!(exact.interface, define(&other).unwrap().interface);
    assert!(proved(&exact.source));
    assert!(!proved(&change(&exact.source)));
}

#[test]
fn the_record_definition_preserves_the_authored_contract_and_load() {
    let exact = define(RECORD).unwrap();
    let declared = declaration(&exact.interface).unwrap();
    let requested = parse(&exact.source).unwrap();
    let shifted = "\n".repeat(requested.line - 1) + RECORD;
    let original = parse(&shifted).unwrap();
    assert_eq!(requested.body, original.body);
    assert_eq!(original.signature, requested.signature);
    assert_eq!(original.requires, requested.requires);
    assert_eq!(original.ensures, requested.ensures[2..]);
    assert_eq!(declared.specs, requested.specs);
    assert_eq!(declared.ensures, requested.ensures);
    assert!(exact.executable.contains("data.read_u32_le(at)"));
    assert!(proved(&exact.source));
}

#[test]
fn only_evaluated_reads_must_be_in_bounds() {
    let source = "fn peek(data: &[u8], i: usize) -> usize {
        if i >= data.len() || data[i] == 0 { return 0; }
        return data[i];
    }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    for wrong in [
        source.replace("i >= data.len()", "i > data.len()"),
        source.replace("if i >=", "let unused = data[i]; if i >="),
        source.replace("if i >=", "let unused = data[i + 1]; if i >="),
    ] {
        let changed = define(&wrong).unwrap();
        assert_ne!(exact.interface, changed.interface);
        assert!(changed.executable.contains("ok: false"));
        assert!(!proved(&changed.source));
    }
}

#[test]
fn wide_loads_take_their_full_width_after_checking_the_offset() {
    for n in [2, 4, 8] {
        let bits = n * 8;
        let s = format!(
            "fn read(data: &[u8], at: usize) -> usize {{
                if at > data.len() || data.len() - at < {n} {{ return 0; }}
                return data.read_u{bits}_le(at);
            }}"
        );
        let exact = define(&s).unwrap();
        assert!(proved(&exact.source), "{s}");
        let short = s.replace(&format!("< {n}"), &format!("< {}", n - 1));
        assert!(!proved(&define(&short).unwrap().source));
        let constant = s.replace("le(at)", "le(18446744073709551615)");
        let impossible = define(&constant).unwrap();
        assert!(impossible.executable.contains("ok: false"));
        assert!(!impossible.executable.contains("read_u"));
    }
}

#[test]
fn slots_and_slice_arguments_survive_a_shared_tail_and_calls() {
    let source = "fn peek(xs: &[u16], at: usize) -> usize {
        if at < xs.len() { return xs[at]; }
        return 0;
    }
    fn take(i: usize, data: &[u16], j: usize, footer: &[u8]) -> usize {
        let mut k = i;
        if i > j { k = j; }
        if k >= data.len() || peek(data, k) == 0 { return footer.len(); }
        if k < footer.len() { return footer[k]; }
        return peek(data, k);
    }";
    let exact = define(source).unwrap();
    assert!(exact.executable.contains("path_step_1(j, data, footer)"));
    assert!(exact
        .interface
        .contains("path_result(i, data, j, footer).ok"));
    assert!(proved(&exact.source));
    let other = source.replace("peek(data, k)", "peek(footer, k)");
    assert!(define(&other).is_err());
}

#[test]
fn the_length_of_a_typed_slice_counts_elements() {
    for ty in ["u8", "u16", "u32", "u64", "usize"] {
        let source = format!(
            "fn first(xs: &[{ty}]) -> usize {{
                if xs.len() == 0 {{ return 0; }}
                return xs[0];
            }}"
        );
        let exact = define(&source).unwrap();
        assert!(exact.executable.contains("if 0 < xs.len()"));
        assert!(proved(&exact.source), "{ty}");
    }
    let nested = "fn nested(a: &[u16], b: &[u32], k: usize) -> usize {
        if k < a.len() && a[k] < b.len() { return b[a[k]]; }
        return 0;
    }";
    let exact = define(nested).unwrap();
    assert!(proved(&exact.source));
    assert!(!proved(
        &exact.source.replace("return b[a[k]]", "return a[k]")
    ));
}

#[test]
fn unsupported_borrows_and_untyped_access_are_refused() {
    for source in [
        "fn f(xs: &mut [i8]) -> usize { return xs.len(); }",
        "fn f(xs: &[i16]) -> usize { return xs.len(); }",
        "fn f(xs: &[u8; 8]) -> usize { return xs.len(); }",
        "fn f(xs: &[u16]) -> usize { return xs.read_u16_le(0); }",
        "fn f(xs: &[u8]) -> usize { return xs.read_i64_le(0); }",
        "fn f(xs: &[u8]) -> usize { return xs; }",
        "fn f(xs: &[u8]) -> usize { return xs[0..2]; }",
        "fn f(xs: &[u8]) -> usize { xs[0] = 1; return xs[0]; }",
        "fn f(xs: &[u8]) -> usize { let xs = 1; return xs[0]; }",
        "fn f(x: usize) -> usize { return x.len(); }",
        "fn f(x: usize) -> usize { return x[0]; }",
        "fn f(x: &[u8]) -> usize { return y[0]; }",
        "fn f(x: &[u8]) -> usize { return x.len(); }
            fn g(y: &[u8]) -> usize { return f(y[0..1]); }",
    ] {
        assert!(define(source).is_err(), "{source}");
    }
}
