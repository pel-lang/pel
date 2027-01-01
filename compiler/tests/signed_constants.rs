use pel_compiler::{
    ir::Op,
    parse,
    tree::{Action, Kind, NumberSource, Type, Unit},
    workspace::Workspace,
};

fn folded(defs: &str, ty: &str, expr: &str) -> Kind {
    let text =
        format!("pub fn read_value()->{ty}{{return ANSWER;}} const ANSWER:{ty}={expr}; {defs}");
    let p = parse::parse(&text).unwrap_or_else(|e| panic!("{text}\n{e}"));
    let Action::Return(values) = &p.functions[0].body[0].kind else {
        panic!("{text}")
    };
    values[0].kind.clone()
}

fn number(defs: &str, ty: &str, expr: &str) -> (u64, Unit) {
    let Kind::Number(bits, unit, NumberSource::Constant) = folded(defs, ty, expr) else {
        panic!("{expr}")
    };
    (bits, unit)
}

fn reject(source: &str, reason: &str) {
    let error = parse::parse(source).unwrap_err();
    assert!(error.contains(reason), "{source}\n{error}");
}

#[test]
fn signed_widths_check_values_but_casts_keep_low_bits() {
    for (width, unit) in [
        (8, Unit::I8),
        (16, Unit::I16),
        (32, Unit::I32),
        (64, Unit::I64),
    ] {
        let ty = format!("i{width}");
        let limit = 1i128 << (width - 1);
        for n in [-limit, -1, 0, limit - 1] {
            assert_eq!(number("", &ty, &n.to_string()), (n as u64, unit));
        }
        reject(&format!("const A:{ty}={limit};"), "declared width");
        if width < 64 {
            reject(&format!("const A:{ty}=-{};", limit + 1), "declared width");
        }
        assert_eq!(
            number("", "i64", &format!("{limit} as {ty}")).0,
            (-limit) as u64
        );
        assert_eq!(
            number("", "u64", &format!("-1 as u{width}")).0,
            (2 * limit - 1) as u64
        );
    }
    assert_eq!(number("const N:i16=255;", "u8", "N"), (255, Unit::BYTE));
    assert_eq!(number("const N:u8=255;", "i16", "N"), (255, Unit::I16));
    assert_eq!(number("", "i32", "65535 as i16 as i32").0, u64::MAX);
    reject("const A:u64=-1;", "declared width");
    reject("const A:i64=0xffffffffffffffff;", "declared width");
    reject("const A:i64=-9223372036854775809;", "outside i64");
    reject("const A:i64=true as i64;", "incompatible");
    reject("const A:i64=-B; const B:i32=A as i32;", "cyclic");
}

const SIGNED: &str = "const MIN:i64=-9223372036854775808; const MAX:i64=9223372036854775807;
    const A:i8=-128; const B:i16=3;";

#[test]
fn signed_operations_widen_and_preserve_the_sign() {
    for (expr, want) in [
        ("-A", 128),
        ("A - 1", -129),
        ("1 + A", -127),
        ("A * B", -384),
        ("A / B", -42),
        ("A % B", -2),
        ("8 / -3", -2),
        ("8 % -3", 2),
        ("MIN << 1", 0),
        ("B << 63", i64::MIN),
        ("-9 >> 2", -3),
        ("A >> 63", -1),
        ("A & 255", 128),
        ("1 | A", -127),
        ("A ^ -1", 127),
        ("!A", 127),
        ("MIN.wrapping_sub(1)", i64::MAX),
        ("MAX.wrapping_add(1)", i64::MIN),
        ("2.wrapping_mul(MIN)", 0),
        ("(-1).leading_zeros()", 0),
        ("MIN.trailing_zeros()", 63),
    ] {
        assert_eq!(number(SIGNED, "i64", expr).0 as i64, want, "{expr}");
    }
    assert_eq!(number("const A:u8=1;", "usize", "!A").0, !1u64);
    for expr in [
        "A < B",
        "0 > A",
        "MIN <= -1",
        "MAX >= 9223372036854775807",
        "3 == B",
        "A != 0",
        "!(A >= 1) && !false",
        "0xffffffffffffffff > 0",
    ] {
        assert!(
            matches!(folded(SIGNED, "bool", expr), Kind::Truth(true)),
            "{expr}"
        );
    }
}

#[test]
fn overflowing_subexpressions_are_errors_before_conversion() {
    for expr in [
        "-MIN",
        "MIN / -1",
        "MIN % -1",
        "MIN - 1",
        "MAX + 1",
        "MIN * -1",
        "(MAX + 1) as u8",
        "0 - MIN",
        "MAX + 1 - 1",
    ] {
        reject(
            &format!("{SIGNED}\nconst X:i64={expr};"),
            "line 3: signed overflow",
        );
    }
    for expr in ["MIN / 0", "B % 0", "B / (A - A)"] {
        reject(&format!("{SIGNED}const X:i64={expr};"), "zero divisor");
    }
    for expr in ["A << 64", "MIN >> 0xffffffffffffffff"] {
        reject(&format!("{SIGNED}const X:i64={expr};"), "invalid shift");
    }
    reject("const X:i64=0 - 1;", "unsigned overflow");
    reject("const X:i64=0x8000000000000000 << 1;", "unsigned overflow");
}

#[test]
fn only_plain_fitting_literals_mix_with_signed_operands() {
    for expr in [
        "A + U",
        "U - A",
        "A ^ U",
        "U.wrapping_mul(A)",
        "A == U",
        "U < A",
        "B + (1 as u8)",
        "B + (1 + 1)",
        "A < 0x8000000000000000",
        "0xffffffffffffffff + B",
        "-U",
        "-true",
        "B << B",
        "U >> B",
        "A << -1",
        "A.mul_high(1)",
        "1.add_high(B)",
        "A + B.leading_zeros()",
        "A && B",
    ] {
        reject(
            &format!("{SIGNED}const U:usize=1;const X:i64={expr};"),
            "incompatible",
        );
    }
    assert_eq!(number(SIGNED, "i64", "B << (B as u8)").0, 24);
}

#[test]
fn signed_byte_fields_extend_after_endian_decoding() {
    let data = r#"const K:i8=1; const RAW:&[u8]="x\xFE\xFF\0\0\0\0\0\x80";
        const PART:&[u8]=RAW[K..9 as i32];"#;
    for (expr, want) in [
        ("RAW[K: le i8]", -2),
        ("PART[0: be i8]", -2),
        ("PART[0: le i16]", -2),
        ("PART[0: be i16]", -257),
        ("PART[0: le i32]", 65534),
        ("PART[0: be i32]", -16842752),
        ("PART[0: le i64]", i64::MIN + 65534),
        ("PART[0: be i64]", -0x100ffffffffff80),
        ("PART[0: le i16] * 3", -6),
    ] {
        assert_eq!(number(data, "i64", expr).0 as i64, want, "{expr}");
    }
    for expr in ["PART[-1]", "PART[K: le i64]", "PART[..-1].len()"] {
        reject(&format!("{data}const X:i64={expr};"), "out of bounds");
    }
}

#[test]
fn imported_constants_retain_the_declared_type_after_an_edit() {
    let mut w = Workspace::default();
    w.set(
        w.revision(),
        "app",
        "use sensor: DELTA as SHIFT; const OFFSET:i32=-SHIFT * 2;
           pub fn offset()->i32{return OFFSET;}",
    )
    .unwrap();
    for (value, want) in [(-321, 642), (7, -14)] {
        w.set(w.revision(), "sensor", &format!("const DELTA:i16={value};"))
            .unwrap();
        let module = w.snapshot("app", "offset").unwrap().compile(false).unwrap();
        let g = &module.graphs[module.find("offset").unwrap()];
        let constants = g
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| match s.op {
                Op::Constant(n) => Some((n as i64, g.regs[s.value.unwrap()].ty)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(constants, [(want, Type::Number(Unit::I32))]);
    }
}
