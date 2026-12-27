use pel_compiler::{
    arm64, build, contracts, range,
    workspace::{Session, Workspace},
};

fn decl(order: &str, width: usize, n: usize) -> String {
    format!(
        "pub fn word_at(x:&[u8], i:usize)->usize
        requires i<=x.len(), {n}<=x.len()-i
        ensures result == x[i: {order} u{width}]
        {{ return x[i: {order} u{width}]; }}"
    )
}

fn reject(text: &str, why: &str) {
    let got = build(text).unwrap_err();
    assert!(got.contains(why), "{text}\n{got}");
}

#[test]
fn byte_fields_reject_wrong_base_width_and_permission() {
    let original = decl("be", 16, 2);
    for text in [
        original.replace("&[u8]", "&[u16]"),
        format!(
            "struct Part {{ x:usize }} {}",
            original.replace("u16", "Part")
        ),
        original
            .replace("x[i: be u16];", "x[i: be Part];")
            .replace("pub fn", "struct Part { x:usize } pub fn"),
    ] {
        reject(&text, "byte access");
    }
    for text in [
        original.replace("be", "network"),
        original.replace("u16", "bool"),
        original.replace("u16", "u128"),
        original.replace("be u16", "u16"),
    ] {
        build(&text).unwrap_err();
    }
    reject(
        "pub fn f(x:&[u8])->error{x[1: le u16]=0;return 0;}",
        "shared slice",
    );
    let mut ix = "i".to_owned();
    for _ in 0..8 {
        ix = format!("x[{ix}: le u64]");
    }
    reject(
        &original.replace("result == x[i: be u16]", &format!("result == {ix}")),
        "expanded contract",
    );
}

#[test]
fn loan_effects_cover_the_whole_integer() {
    let body = "pub fn f(x:&mut[u8])->usize{
        let v=x[9..];x[1: le u64]=23;return v[0];}";
    build(body).unwrap();
    reject(&body.replace("9..", "8.."), "conflict");
    let erase = body.replace("x[1: le u64]=23;", "let y=take(x[1: be u64]);");
    build(&erase).unwrap();
    reject(&erase.replace("9..", "8.."), "conflict");
    for lo in ["0", "1", "5", "18446744073709551615"] {
        reject(
            &body
                .replace("9..", "7..")
                .replace("1: le", &format!("{lo}: le")),
            "conflict",
        );
    }
    let nested = "pub fn f(x:&mut[u8])->usize{
        let mut data=x[2..];let v=data[5..]; data[1: be u32]=0;return v[0];}";
    build(nested).unwrap();
    reject(&nested.replace("5..", "4.."), "conflict");
}

#[test]
fn range_requires_every_address_and_contract_uses_byte_meaning() {
    for (bits, order) in [8, 16, 32, 64]
        .into_iter()
        .flat_map(|w| [(w, "be"), (w, "le")])
    {
        let n = bits / 8;
        let m = build(&decl(order, bits, n)).unwrap();
        let graph = &m.graphs[0];
        let plan = range::plan(graph);
        assert_eq!(
            plan.removable().len(),
            plan.decisions.len(),
            "{bits} {order}"
        );
        let fewer = build(&decl(order, bits, n - 1)).unwrap();
        let other = range::plan(&fewer.graphs[0]);
        assert_eq!(
            other.removable().len() + 1,
            other.decisions.len(),
            "{bits} {order}"
        );
        let page = contracts::page(graph, 0).unwrap();
        let expected = (0..n)
            .map(|i| {
                let b = if i == 0 {
                    "x[i]".to_string()
                } else {
                    format!("x[i + {i}]")
                };
                let shift = if order == "le" { i } else { n - i - 1 } * 8;
                if shift == 0 {
                    b
                } else {
                    format!("{b} << {shift}")
                }
            })
            .collect::<Vec<_>>()
            .join(" | ");
        assert!(page.contains(&format!("result == {expected}")), "{page}");
    }
    let text = decl("be", 16, 2).replace("x[i: be u16]\n", "old(x[i: be u16])\n");
    let m = build(&text).unwrap();
    assert!(contracts::page(&m.graphs[0], 0)
        .unwrap()
        .contains("old(x[i] << 8 | x[i + 1])"));
}

#[test]
fn edits_rebuild_byte_width_order_and_proof_expression() {
    let mut w = Workspace::default();
    let mut session = Session::default();
    for (order, width) in [
        ("be", 16),
        ("le", 16),
        ("le", 64),
        ("be", 64),
        ("be", 128),
        ("be", 16),
    ] {
        let source = decl(order, width, 2);
        w.set(w.revision(), "lib", &source).unwrap();
        let update = session.analyze(&mut w, "lib", "word_at");
        let cached = session.program(&w, "lib", "word_at");
        if width == 128 {
            update.unwrap_err();
            assert!(cached.is_none());
            continue;
        }
        update.unwrap();
        let fresh = build(&source).unwrap();
        let known = cached.unwrap();
        assert_eq!(
            contracts::page(&fresh.graphs[0], 0),
            contracts::page(&known.graphs[0], 0)
        );
        let opt = arm64::Options {
            ranges: true,
            ..Default::default()
        };
        assert_eq!(arm64::emit(&fresh, &opt), arm64::emit(known, &opt));
    }
}
