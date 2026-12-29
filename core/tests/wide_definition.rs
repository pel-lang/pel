use pel_core::parse::{declaration, define, parse};
use pel_core::{flow, Goal};

fn proved(source: &str) -> bool {
    flow::compile(source, Goal::Proof).is_ok_and(|unit| unit.whole())
}

const PATCH: &str = include_str!("../examples/patch_field.pel");

#[test]
fn a_field_inside_the_returned_word_retains_the_original_contract() {
    let exact = define(PATCH).unwrap();
    let requested = parse(&exact.source).unwrap();
    let policy = declaration(&exact.interface).unwrap();
    let original = parse(&("\n".repeat(requested.line - 1) + PATCH)).unwrap();
    assert_eq!(requested.body, original.body);
    assert_eq!(requested.signature, original.signature);
    assert_eq!(requested.requires, original.requires);
    assert!(requested.ensures.ends_with(&original.ensures));
    assert_eq!(requested.ensures, policy.ensures);
    assert_eq!(requested.specs, policy.specs);
    assert!(proved(&exact.source));
    let image = |s| flow::compile(s, Goal::Image).unwrap().image;
    assert_eq!(image(PATCH), image(&exact.source));
    assert!(!image(&exact.executable).is_empty());
    for change in [
        exact
            .source
            .replace("write_u16_le(at + 1", "write_u16_le(at + 2"),
        exact
            .source
            .replace("return buf.read_u32_le(at);", "return v;"),
        exact.source.replace(
            "return buf.read_u32_le(at);",
            "buf[at] = 1; return buf.read_u32_le(at);",
        ),
    ] {
        assert!(!proved(&change));
    }
}

#[test]
fn too_short_writes_and_subsequent_reads_are_partial() {
    for (body, n) in [
        ("xs.write_u32_le(0, 1); return 0;", 4),
        ("xs[0] = 1; return xs.read_u16_le(0);", 2),
    ] {
        let src = format!("fn f(xs: &mut [u8]) -> usize {{ {body} }}");
        let exact = define(&src).unwrap();
        assert!(!proved(&exact.source));
        let guarded =
            format!("fn f(xs: &mut [u8]) -> usize {{ if xs.len() < {n} {{ return 0; }} {body} }}");
        assert!(proved(&define(&guarded).unwrap().source));
    }
}

#[test]
fn little_endian_stores_check_width_offset_and_fitting_before_commit() {
    for size in [2, 4, 8] {
        let bits = size * 8;
        let largest = (1u128 << bits) - 1;
        let source = format!(
            "fn change(b: &mut [u8], p: usize, v: usize) -> usize {{
            if p > b.len() || b.len() - p < {size} || v > {largest} {{ return 0; }}
            b.write_u{bits}_le(p, v);
            return b.read_u{bits}_le(p);
        }}"
        );
        let exact = define(&source).unwrap();
        assert!(proved(&exact.source), "{bits}");
        for wrong in [
            source.replace(&format!("< {size}"), &format!("< {}", size - 1)),
            source.replace(
                &format!("write_u{bits}_le(p,"),
                &format!("write_u{bits}_le(p + 1,"),
            ),
        ] {
            let bad = define(&wrong).unwrap();
            assert_ne!(bad.interface, exact.interface);
            assert!(!proved(&bad.source));
        }
        if size < 8 {
            let overwritten = source.replace(&format!(" || v > {largest}"), "").replace(
                "return b.read",
                &format!("b.write_u{bits}_le(p, 1); return b.read"),
            );
            let bad = define(&overwritten).unwrap();
            assert!(!proved(&bad.source));
        }
    }
}

#[test]
fn guarded_reads_of_different_widths_select_their_own_bytes() {
    let source = "fn branch(b: &mut [u8], pos: usize, field: usize) -> usize {
        if pos >= b.len() || b.len() - pos < 4 || field > 255 { return 0; }
        if field == 0 {
            b.write_u16_le(pos, 65281);
            return b.read_u32_le(pos);
        }
        b[pos + 1] = field;
        return b.read_u16_le(pos);
    }";
    let exact = define(source).unwrap();
    assert!(exact.interface.contains(".result_row <= 2"));
    assert!(proved(&exact.source));
    for change in [
        exact
            .source
            .replace("return b.read_u32_le(pos);", "return b.read_u16_le(pos);"),
        exact
            .source
            .replace("b[pos + 1] = field;", "b[pos] = field;"),
        exact.source.replace(
            "if field == 0 {\n            b.write_u16",
            "if field == 1 {\n            b.write_u16",
        ),
    ] {
        assert!(!proved(&change));
    }
}

#[test]
fn overlapping_stores_and_intervening_reads_survive_staging() {
    let source = "fn rotate(b: &mut [u8], p: usize, q: usize, value: usize) -> usize {
        if p > b.len() || b.len() - p < 4 || q > b.len() || b.len() - q < 2 || value > 4294967295 { return 0; }
        b.write_u32_le(p, value);
        b.write_u16_le(q, b.read_u16_le(p + 1));
        return b.read_u32_le(p);
    }";
    let exact = define(source).unwrap();
    assert!(exact.interface.contains("spec fn path_step_1"));
    assert!(flow::compile(&exact.source, Goal::Image).is_ok());
    assert!(flow::compile(&exact.executable, Goal::Image).is_ok());
    let earlier = source
        .replace(
            "b.write_u32_le(p, value);",
            "let stale = b.read_u16_le(p + 1); b.write_u32_le(p, value);",
        )
        .replace(
            "write_u16_le(q, b.read_u16_le(p + 1))",
            "write_u16_le(q, stale)",
        );
    assert_ne!(exact.interface, define(&earlier).unwrap().interface);
}

#[test]
fn the_last_store_takes_only_its_part_of_an_earlier_word() {
    let source = "fn overlap(b: &mut [u8], left: usize, right: usize) -> usize {
        if b.len() < 4 || left > 65535 || right > 65535 { return 0; }
        b.write_u16_le(0, left);
        b.write_u16_le(1, right);
        return b.read_u32_le(0);
    }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    let reversed = exact.source.replace(
        "b.write_u16_le(0, left);\n        b.write_u16_le(1, right);",
        "b.write_u16_le(1, right); b.write_u16_le(0, left);",
    );
    assert!(!proved(&reversed));
}
