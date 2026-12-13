use super::*;
use crate::syntax::{parse, reset_shared, share_files};

fn one(src: &str) -> Layout {
    let mut parser = Parser::new(src).unwrap();
    parser.layout().unwrap();
    parser.layouts.remove("R").unwrap()
}

#[test]
fn offsets_alignment_and_tail_padding() {
    let body = "{ a: u8, b: u16be, c: u32, d: u64le, e: [u16; 3] }";
    for (name, offsets, align, size) in [
        ("R", [0, 2, 4, 8, 16], 8, 24),
        ("R align(16)", [0, 2, 4, 8, 16], 16, 32),
        ("packed R", [0, 1, 3, 7, 15], 1, 21),
    ] {
        let r = one(&format!("layout {name} {body}"));
        assert_eq!((r.align, r.size), (align, size));
        assert_eq!(
            r.fields.iter().map(|f| f.offset).collect::<Vec<_>>(),
            offsets
        );
        let last = r.fields.last().unwrap();
        assert_eq!((last.stride(), last.bytes, last.elements), (2, 6, Some(3)));
    }
    assert_eq!(
        one("layout R { a: [u8; 18446744073709551615] }").size,
        u64::MAX
    );
}

#[test]
fn invalid_layouts() {
    for src in [
        "layout R {}",
        "layout R { p: u32, p: u32 }",
        "layout R { p: i32 }",
        "layout R { p: [u64; 0] }",
        "layout R { p: [u64; 2305843009213693952] }",
        "layout R { p: [u8; 18446744073709551615], y: u8 }",
        "layout R { p: [u8; 18446744073709551615], y: u64 }",
        "layout R align(16) { p: [u8; 18446744073709551615] }",
        "layout R align(3) { p: u8 }",
        "layout R align(2) { p: u32 }",
        "layout packed R align(16) { p: u32 }",
        "layout R { p: [u32; n] }",
        "layout R { p: u32 } layout R { p: u32 }",
        "layout u64 { p: u32 }",
    ] {
        assert!(describe(src).is_err(), "{src}");
    }
}

#[test]
fn constants_across_interfaces() {
    let mut files = vec![
        ("first", "const BYTES: usize = R::width(points);"),
        ("second", "layout R { points: [u16be; N] }"),
        ("third", "const N: usize = 1 + 2;"),
    ];
    for _ in 0..2 {
        reset_shared();
        share_files(files.clone()).unwrap();
        let result =
            parse("pub fn main() -> (r: usize) ensures r == BYTES { return R::size(); }").unwrap();
        let Item::Fn(f) = &result[0] else { panic!() };
        let ExprKind::Bin("==", _, n) = &f.ensures[0].kind else {
            panic!()
        };
        assert_eq!(n.kind, ExprKind::Num(6));
        assert!(share_files(vec![("other", "layout R { points: u16 }")]).is_err());
        assert!(parse("struct R { a: u8 }").is_err());
        files.reverse();
    }
    reset_shared();
    assert!(share_files(vec![(
        "bad",
        "layout R { a: u8 } const N: usize = UNKNOWN;"
    )])
    .is_err());
    assert!(share_files(vec![("good", "layout R { a: u64 }")]).is_ok());
    reset_shared();
    assert!(share_files(vec![
        ("a", "const A: usize = B;"),
        ("b", "const B: usize = A;")
    ])
    .is_err());
}

fn value(expr: &Expr, input: &[u8]) -> u64 {
    let eval = |e: &Expr| value(e, input);
    match &expr.kind {
        ExprKind::Num(n) => u64::try_from(*n).unwrap(),
        ExprKind::Cast(x, ty) if ty == "u8" => eval(x) & 255,
        ExprKind::Cast(x, ty) if ty == "usize" => eval(x),
        ExprKind::Bin("+", x, y) => eval(x) + eval(y),
        ExprKind::Bin("*", x, y) => eval(x) * eval(y),
        ExprKind::Bin("/", x, y) => eval(x) / eval(y),
        ExprKind::Index(_, i) => input[eval(i) as usize] as u64,
        other => panic!("{other:?}"),
    }
}

#[test]
fn access_matches_integer_encodings() {
    for ty in [
        "u8", "u16", "u16be", "u16le", "u32", "u32be", "u32le", "u64", "u64le", "u64be", "usize",
    ] {
        let r = one(&format!("layout packed R {{ tag: u8, words: [{ty}; 3] }}"));
        let access = Access {
            action: Action::Read,
            field: r.fields[1].clone(),
            size: r.size,
            align: r.align,
            layout: r.name,
            temporary: "saved".into(),
        };
        let n = access.field.stride() as usize;
        for slot in 0..3 {
            let args = [num(1, 0), num(1, 3), num(1, slot)];
            for word in [0u64, 1, u64::MAX, 1 << 63, 0x1256_f3a0_ffcd_0045] {
                let mut actual = [0x5a; 32];
                let mut expected = actual;
                let start = 4 + slot as usize * n;
                let target = &mut expected[start..start + n];
                if ty.ends_with("be") {
                    target.copy_from_slice(&word.to_be_bytes()[8 - n..]);
                } else {
                    target.copy_from_slice(&word.to_le_bytes()[..n]);
                }
                for (pos, data) in access.bytes(&args, num(1, word)) {
                    actual[value(&pos, &[]) as usize] = value(&data, &[]) as u8;
                }
                assert_eq!(actual, expected);
                assert_eq!(
                    value(&access.read(&args), &actual),
                    word & (u64::MAX >> (64 - 8 * n))
                );
            }
        }
    }
}
