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
        "layout R { p: i64 }",
        "layout R { p: i8be }",
        "layout R { p: i64le }",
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
            axes: vec![(3, r.fields[1].stride())],
            tags: vec![],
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

#[test]
fn nested_axes_use_the_full_stride_of_each_owner() {
    let mut sources = vec![
        ("root", "layout Tree { ver: u32, rows: [Row; 5], id: u16 }"),
        ("row", "layout packed Row { tag: u8, pairs: [Pair; 3] }"),
        ("pair", "layout Pair align(16) { x: u8, y: [u16be; 2] }"),
    ];
    for _ in 0..2 {
        reset_shared();
        share_files(sources.clone()).unwrap();
        let leaf = field_bytes("Tree", "rows.pairs.y").unwrap();
        assert_eq!((leaf.size, leaf.align), (252, 4));
        assert_eq!((leaf.offset, leaf.width), (7, 2));
        assert_eq!(leaf.axes, [(5, 49), (3, 16), (2, 2)]);
        assert!(field_bytes("Tree", "rows").is_err());
        assert!(field_bytes("Tree", "rows.pairs.y.x").is_err());
        assert!(field_bytes("Tree", "rows.missing").is_err());
        for (op, expected) in [
            ("offset(rows.pairs.y)", 7),
            ("count(rows.pairs)", 3),
            ("width(rows.pairs)", 48),
            ("stride(rows)", 49),
            ("width(rows.pairs.y)", 4),
            ("stride(rows.pairs.y)", 2),
        ] {
            let source = format!(
                "pub fn main() -> (r: usize) ensures r == Tree::{op} {{ return {expected}; }}"
            );
            let result = parse(&source).unwrap();
            let Item::Fn(f) = &result[0] else { panic!() };
            let ExprKind::Bin("==", _, n) = &f.ensures[0].kind else {
                panic!()
            };
            assert_eq!(n.kind, ExprKind::Num(expected));
        }
        sources.reverse();
    }
    reset_shared();
}

#[test]
fn layout_cycles_and_size_overflow_fail_without_leaking_types() {
    for body in [
        "layout R { x: R }",
        "layout R { x: [R; 3] }",
        "layout R { x: u8 } layout S { v: [R; 18446744073709551615], y: u8 }",
        "layout R align(32) { x: u16 } layout S align(16) { v: R }",
        "layout R align(8) { x: u8 } layout S { v: [R; 2305843009213693952] }",
    ] {
        reset_shared();
        assert!(share_files(vec![("invalid", body)]).is_err(), "{body}");
        assert!(field_bytes("R", "x").is_err());
    }
    assert!(share_files(vec![
        ("first", "layout A { v: [B; 3] }"),
        ("second", "layout B { v: A }"),
    ])
    .is_err());
    reset_shared();
}

#[test]
fn tagged_layouts_align_one_shared_payload() {
    for (head, align, size, offset) in [
        ("R", 4, 12, 4),
        ("R align(16)", 16, 16, 4),
        ("packed R", 1, 8, 1),
    ] {
        let r = one(&format!(
            "layout {head} tagged(kind) {{ x: u8 = 0, y: [u8; 7] = 255, z: u32be = 3 }}"
        ));
        assert_eq!((r.align, r.size), (align, size));
        assert_eq!(r.discriminator.as_deref(), Some("kind"));
        assert_eq!((r.fields[0].offset, r.fields[0].stride()), (0, 1));
        assert!(r.fields[1..].iter().all(|f| f.offset == offset));
        assert_eq!(
            r.fields.iter().map(|f| f.tag).collect::<Vec<_>>(),
            [None, Some(0), Some(255), Some(3)]
        );
    }
    for s in [
        "layout R tagged(k) {}",
        "layout R tagged(k) { k: u8 = 42 }",
        "layout R tagged(k) { x: u8 = 3, x: u16 = 7 }",
        "layout R tagged(k) { x: u8 = 3, y: u32 = 2+1 }",
        "layout R tagged(k) { x: u8 = 256 }",
        "layout R tagged(k) { x: u8 = -1 }",
        "layout R tagged(k) { x: u8 }",
        "layout R tagged(k) { x: [u8; 18446744073709551615] = 255 }",
        "layout R tagged(k) { x: [u8; 18446744073709551611] = 0, y: u32 = 1 }",
    ] {
        assert!(describe(s).is_err(), "{s}");
    }
}

#[test]
fn nested_discriminants_use_the_indices_of_their_owning_arrays() {
    reset_shared();
    share_files(vec![(
        "records",
        "
        layout Choice tagged(k) { id: u16 = 4, kind: [u8; 3] = 9 }
        layout packed Event tagged(t) { body: [Choice; 4] = 1, other: u64 = 2 }
        layout Row { prefix: u16, events: [Event; 5] }
    ",
    )])
    .unwrap();
    let id = field_bytes("Row", "events.body.id").unwrap();
    assert_eq!((id.offset, id.width), (5, 2));
    assert_eq!(id.axes, [(5, 25), (4, 6)]);
    assert_eq!(
        id.tags,
        [
            Tag {
                offset: 2,
                depth: 1,
                value: 1
            },
            Tag {
                offset: 3,
                depth: 2,
                value: 4
            },
        ]
    );
    let k = field_bytes("Row", "events.body.k").unwrap();
    assert_eq!(k.tags, id.tags[..1]);
    let kind = field_bytes("Row", "events.body.kind").unwrap();
    assert_eq!(kind.axes, [(5, 25), (4, 6), (3, 1)]);
    assert_eq!(kind.tags.last().unwrap().depth, 2);
    for (op, n) in [
        ("tag(events.body)", 1),
        ("tag(events.body.kind)", 9),
        ("offset(events.body.k)", 3),
    ] {
        let result = parse(&format!(
            "pub fn main() -> (r: usize) ensures r == Row::{op} {{ return {n}; }}"
        ))
        .unwrap();
        let Item::Fn(f) = &result[0] else { panic!() };
        let ExprKind::Bin("==", _, v) = &f.ensures[0].kind else {
            panic!()
        };
        assert_eq!(v.kind, ExprKind::Num(n));
    }
    reset_shared();
}

#[test]
fn construct_only_complete_scalar_variants() {
    reset_shared();
    share_files(vec![(
        "records",
        "
        layout R tagged(k) { x: u16be = 12, xs: [u16; 3] = 42 }
        layout Outer tagged(t) { a: R = 3 }
    ",
    )])
    .unwrap();
    let program = |body: &str| {
        parse(&format!(
            "pub fn main(b: &mut [u8], v: usize) -> (r: usize) {{ {body} return 0; }}"
        ))
    };
    for body in [
        "R::init(b, 0, k, 1);",
        "R::write(b, 0, k, 12);",
        "R::init(b, 0, xs, 1, v);",
        "R::init(b, 0, x, 0, 1);",
        "Outer::init(b, 0, a, v);",
        "Outer::write(b, 0, a.k, v);",
        "Outer::write(b, 0, a.x, f(b));",
        "Outer::init(b, 0, a.x, f(b));",
        "let n = f(b) + R::read(b, 0, x);",
        "let n = R::read(b, 0, x) + f(b);",
        "let t = R::tag(k);",
    ] {
        assert!(program(body).is_err(), "{body}");
    }
    for (stmt, active, stores) in [
        ("R::write(b, 0, x, v);", 1, 2),
        ("R::init(b, 0, x, v);", 0, 3),
        ("Outer::write(b, 0, a.x, v);", 2, 2),
        ("Outer::init(b, 0, a.x, v);", 1, 3),
    ] {
        let items = program(stmt).unwrap();
        let Item::Fn(f) = &items[0] else { panic!() };
        assert_eq!(
            f.checks
                .iter()
                .filter(
                    |(_, c)| matches!(c, Check::Layout(label) if label.starts_with("active tag"))
                )
                .count(),
            active
        );
        let writes: Vec<_> = f
            .body
            .as_ref()
            .unwrap()
            .iter()
            .filter(|s| matches!(s.kind, StmtKind::Store(..)))
            .collect();
        assert_eq!(writes.len(), stores);
        if stores == 3 {
            let StmtKind::Store(_, pos, _) = &writes[2].kind else {
                panic!()
            };
            assert_eq!(
                pos.kind,
                ExprKind::Num(if stmt.starts_with("R::") { 0 } else { 2 })
            );
        }
    }
    reset_shared();
}
