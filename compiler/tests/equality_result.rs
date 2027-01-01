use pel_compiler::{build, contracts, ir::Op};

const EQUAL: &str = "pub fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..a.len() {
        if a[i] != b[i] { return false; }
    }
    return true;
}";

const PAGE: &str = "spec fn agrees(a: &[u8], b: &[u8], n: usize) -> bool {
    if n == 0 { true } else {
        agrees(a, b, n - 1) && a[n - 1] == b[n - 1]
    }
}

fn equal(a: &[u8], b: &[u8]) -> bool
    stack 0
    ensures a.len() != b.len() ==> result == false,
        a.len() == b.len() ==> result == agrees(a, b, b.len());
";

fn project(source: &str) -> Result<String, String> {
    let m = build(source).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let id = m.find("equal").unwrap();
    let page = contracts::program_page(&m, id, 0)?;
    assert_eq!(contracts::exact_result(&m.graphs[id], 0)?, page);
    assert_eq!(contracts::entry(&m, id, "equal", true)?, page);
    assert!(contracts::entry(&m, id, "equal", false).is_err());
    Ok(page)
}

#[test]
fn equality_covers_the_empty_prefix_and_both_length_cases() {
    assert_eq!(project(EQUAL).unwrap(), PAGE);
    for source in [
        EQUAL.replace("0..a.len()", "0..b.len()"),
        EQUAL.replace("a.len() != b.len()", "!(b.len() == a.len())"),
        EQUAL.replace("a[i] != b[i]", "b[i] != a[i]"),
        EQUAL.replace("a[i] != b[i]", "(a[i] ^ 0) != (b[i] & 255)"),
        EQUAL.replace("a[i] != b[i]", "!(b[i] == (a[i] | 0))"),
        EQUAL.replace(
            "if a[i] != b[i] { return false; }",
            "let x=a[i]; let y=b[i]; if x==y {continue;} return false;",
        ),
    ] {
        assert_eq!(project(&source).unwrap(), PAGE, "{source}");
    }
}

#[test]
fn a_mask_is_attached_to_the_first_slice_in_either_comparison_order() {
    for mask in 1..=255 {
        let expected = PAGE.replace("a[n - 1]", &format!("(a[n - 1] | {mask})"));
        let left = format!("(a[i] | {mask}) != b[i]");
        let right = format!("b[i] != ({mask} | a[i])");
        for comparison in [left, right] {
            let source = EQUAL.replace("a[i] != b[i]", &comparison);
            assert_eq!(project(&source).unwrap(), expected);
        }
    }
}

#[test]
fn recursive_names_avoid_parameters_and_the_exported_symbol() {
    let m = build(
        "pub fn agrees(n:&[u8], agrees_:&[u8])->bool ensures result==false {
        let high = n.len();
        if high != agrees_.len() {return false;}
        for j in 0..high {if n[j]!=agrees_[j] {return false;}}
        return true;
    }",
    )
    .unwrap();
    let page = contracts::program_page(&m, m.find("agrees").unwrap(), 128).unwrap();
    for piece in [
        "spec fn agrees__(n: &[u8], agrees_: &[u8], n_: usize) -> bool",
        "agrees__(n, agrees_, n_ - 1) && n[n_ - 1] == agrees_[n_ - 1]",
        "fn agrees(n: &[u8], agrees_: &[u8]) -> bool\n    stack 128",
        "ensures result == false",
        "result == agrees__(n, agrees_, agrees_.len())",
    ] {
        assert!(page.contains(piece), "{piece}\n{page}");
    }
}

#[test]
fn byte_relations_preserve_the_input_order_and_each_mask() {
    for (fail, reversed, relation) in [
        ("!=", "!=", "=="),
        ("==", "==", "!="),
        ("<", ">", ">="),
        (">", "<", "<="),
        ("<=", ">=", ">"),
        (">=", "<=", "<"),
    ] {
        let page = PAGE.replace(
            "a[n - 1] == b[n - 1]",
            &format!("((a[n - 1] | 32) & 127) {relation} (b[n - 1] ^ 1)"),
        );
        for test in [
            format!("((a[i] | 32) & 127) {fail} (1 ^ b[i])"),
            format!("(b[i] ^ 1) {reversed} (127 & (32 | a[i]))"),
        ] {
            let source = EQUAL.replace("a[i] != b[i]", &test);
            assert_eq!(project(&source).unwrap(), page, "{source}");
        }
    }
}

#[test]
fn unrelated_expressions_effects_and_loop_domains_are_refused() {
    for (old, new) in [
        ("a.len() !=", "a.len() <"),
        ("0..a.len()", "1..a.len()"),
        ("a[i]", "a[0]"),
        ("a[i]", "a[i+1]"),
        ("a[i]", "(a[i] | 256)"),
        ("a[i]", "(a[i] ^ b[i])"),
        ("b[i]", "(b[i] | 512)"),
        ("a[i] != b[i]", "(a[i] | 32) != a[i]"),
        ("if a[i]", "if a[i] == 1 {return false;} if a[i]"),
        ("if a[i]", "let x=1/b[i]; if a[i]"),
        ("return true", "return false"),
        ("return false", "return true"),
        ("a: &[u8]", "a: &mut [u8]"),
        ("[u8]", "[u16]"),
        ("-> bool", "-> bool with io"),
        ("-> bool", "-> bool requires a.len() > 0"),
        ("b: &[u8]", "b: &[u8], extra: usize"),
    ] {
        let source = EQUAL.replace(old, new);
        assert_ne!(source, EQUAL);
        assert!(project(&source).is_err(), "{source}");
    }
}

#[test]
fn mismatched_parameter_names_or_byte_offsets_are_refused() {
    let mut m = build(EQUAL).unwrap();
    let id = m.find("equal").unwrap();
    let g = &mut m.graphs[id];
    g.contract.names.swap(0, 1);
    assert!(contracts::exact_result(g, 0).is_err());
    g.contract.names.swap(0, 1);
    assert_eq!(contracts::exact_result(g, 0).unwrap(), PAGE);
    let lane = g
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.steps)
        .find_map(|s| match &mut s.op {
            Op::Read(_, lane) => Some(lane),
            _ => None,
        })
        .unwrap();
    lane.offset = 1;
    assert!(contracts::exact_result(g, 0).is_err());
}
