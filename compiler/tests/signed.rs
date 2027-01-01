mod support;

use pel_compiler::{arm64, build};

#[test]
fn checked_signed_execution() {
    let program = build(include_str!("signed.pel")).unwrap();
    for linux in [false, true] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        for image in [
            arm64::compile(&program, &options).unwrap(),
            arm64::compile_without_search(&program, &options).unwrap(),
        ] {
            support::function(&image, "widen", false, &[]);
            if linux == cfg!(target_os = "linux") {
                support::run(&image, include_str!("signed.c"));
            } else {
                image.encode(linux).unwrap();
            }
        }
    }
}

#[test]
fn operands_and_conversions_are_explicit() {
    for term in [
        "a + b",
        "b < a",
        "a == b",
        "a.wrapping_add(b)",
        "a.mul_high(a)",
        "a.add_high(a)",
        "a >> a",
        "b << a",
        "a | b",
        "a + 9223372036854775808",
        "a * MAX",
    ] {
        let s = format!("const MAX:u16=7; fn f(a:i32,b:u16)->usize{{let x={term};return 0;}}");
        let err = build(&s).unwrap_err();
        assert!(err.contains("incompatible integer operands"), "{s}\n{err}");
    }
    for (term, why) in [
        ("-u", "unary minus"),
        ("-(u + 1)", "unary minus"),
        ("-9223372036854775809", "outside i64"),
        ("true as i8", "integer operand"),
        ("u as bool", "integer type"),
        ("data as usize", "integer operand"),
    ] {
        let s = format!("fn f(u:u8,data:&[u8])->usize{{let x={term};return 0;}}");
        let err = build(&s).unwrap_err();
        assert!(err.contains(why), "{s}\n{err}");
    }
}

#[test]
fn signed_claims_use_raw_inputs_and_typed_equations() {
    let inferred = |source: &str| {
        let package = build(source).unwrap();
        pel_compiler::contracts::exact_result(&package.graphs[0], 0).unwrap()
    };
    let source = "pub fn diff(x:i32, y:i32)->i64 { return y - x; }";
    let law = "fn diff(x: u32, y: u32) -> i64
    stack 0
    ensures result == (y as i32) - (x as i32);";
    assert_eq!(inferred(source).trim(), law);
    let manual = source.replace("{", "ensures result == y - x {");
    let package = build(&manual).unwrap();
    assert_eq!(
        pel_compiler::contracts::page(&package.graphs[0], 0)
            .unwrap()
            .trim(),
        law
    );
    let page = inferred("pub fn fit(x:i64)->(i16,error) { return (x,0); }");
    assert!(page.contains("x >= -32768 && x <= 32767"));
    assert!(page.contains("result.1 == 34"));
    assert!(page.contains("result.0 == x && result.1 == 0"));
    let page = inferred("pub fn fit(x:i32)->(i8,error) { return (-x,0); }");
    assert!(page.contains("-((x as i32)) >= -128 && -((x as i32)) <= 127"));
    assert!(page.contains("result.0 == -((x as i32)) && result.1 == 0"));
    let page = inferred("pub fn low(x:i64)->i16 { return x as i16; }");
    assert!(page.contains("result == (x as i16);"));
    assert!(
        inferred("pub fn low(x:usize)->i64 { return x as i16; }").contains("result == (x as i16);")
    );
    assert!(
        inferred("pub fn load(x:&[u8])->i64 requires x.len() >= 4 { return x[0:be i32]; }")
            .contains("(x[0: be u32] as i32)")
    );
}

#[test]
fn signed_contracts_require_typed_bounds() {
    let source = "pub fn at(s:&[u8], i:i32)->usize requires i >= 0, (i as usize) < s.len()
        ensures result == s[i as usize] { return s[i]; }";
    build(source).unwrap();
    for (bad, why) in [
        (source.replace("[i as usize]", "[i]"), "unsigned integer"),
        (source.replace("(i as usize)", "i"), "ill-typed"),
        (source.replace("s[i as usize]", "true as i16"), "cast needs"),
        (
            source.replace(
                "result == s[i as usize]",
                "forall j in i..s.len(): s[j] < 256",
            ),
            "unsigned bounds",
        ),
    ] {
        let err = build(&bad).unwrap_err();
        assert!(err.contains(why), "{bad}\n{err}");
    }
}
