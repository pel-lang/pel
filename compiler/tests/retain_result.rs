use pel_compiler::{
    arm64, build, contracts,
    ir::{End, Op},
};

const SOURCE: &str = "pub fn filter(data: &mut [u8]) -> usize {
    let mut used = 0;
    for pos in 0..data.len() {
        let b = data[pos];
        if b != 0 {
            data[used] = b;
            used = used + 1;
        }
    }
    return used;
}";

fn project(source: &str) -> Result<String, String> {
    let m = build(source).unwrap();
    let id = m.find("filter").unwrap();
    let page = contracts::program_page(&m, id, 0)?;
    assert_eq!(page, contracts::exact_result(&m.graphs[id], 0)?);
    assert_eq!(page, contracts::entry(&m, id, "filter", true)?);
    Ok(page)
}

#[test]
fn the_original_prefix_count_places_each_byte_and_leaves_the_suffix() {
    let page = project(SOURCE).unwrap();
    let expected = "spec fn kept(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        kept(s, n - 1) + if s[n - 1] != 0 { 1 } else { 0 }
    }
}
fn filter(data: &mut [u8]) -> usize
    stack 0
    ensures result == old(kept(data, data.len())),
        forall i in 0..data.len(): old(data[i]) != 0 ==> data[old(kept(data, i))] == old(data[i]),
        forall j in result..data.len(): data[j] == old(data[j]);
";
    assert_eq!(page, expected);
    let saved = SOURCE.replace(
        "for pos in 0..data.len()",
        "let size = data.len(); for pos in 0..size",
    );
    assert_eq!(project(&saved).unwrap(), page);
    let direct = SOURCE
        .replace("let b = data[pos];", "")
        .replace("b !=", "data[pos] !=")
        .replace("] = b;", "] = data[pos];");
    assert_eq!(project(&direct).unwrap(), page);
    let named = SOURCE
        .replace("if b != 0", "let take = !(b == 0); if take")
        .replace("used + 1", "1 + used");
    assert_eq!(project(&named).unwrap(), page);
}

#[test]
fn the_rank_and_the_selection_use_the_same_literal_and_polarity() {
    for (op, reverse, opposite) in [
        ("==", "==", "!="),
        ("!=", "!=", "=="),
        ("<", ">", ">="),
        ("<=", ">=", ">"),
        (">", "<", "<="),
        (">=", "<=", "<"),
    ] {
        for k in [0, 127, 255, 256, u64::MAX] {
            let page = project(&SOURCE.replace("b != 0", &format!("b {op} {k}"))).unwrap();
            assert!(page.contains(&format!("if s[n - 1] {op} {k} ")), "{page}");
            assert!(
                page.contains(&format!("old(data[i]) {op} {k} ==>")),
                "{page}"
            );
            let swapped = SOURCE.replace("b != 0", &format!("{k} {reverse} b"));
            assert_eq!(project(&swapped).unwrap(), page);
            let skip = SOURCE
                .replace(
                    "if b != 0 {",
                    &format!("if b {opposite} {k} {{ continue; }}"),
                )
                .replace("1;\n        }", "1;");
            assert_eq!(project(&skip).unwrap(), page);
        }
    }
}

#[test]
fn runtime_key_is_captured_in_the_original_prefix() {
    for ty in ["u8", "u16", "u32", "usize"] {
        let src = SOURCE
            .replace("data: &mut [u8]", &format!("data: &mut [u8], x: {ty}"))
            .replace("b != 0", "x < b");
        let page = project(&src).unwrap();
        assert!(page.contains(&format!("kept(s: &[u8], x: {ty}, n: usize)")));
        assert!(page.contains("kept(s, x, n - 1) + if s[n - 1] > x"));
        assert!(page.contains("result == old(kept(data, x, data.len()))"));
        assert!(page.contains("old(data[i]) > x ==> data[old(kept(data, x, i))] == old(data[i])"));
        assert_eq!(project(&src.replace("x < b", "b > x")).unwrap(), page);
    }
}

#[test]
fn authored_requirements_and_even_contradictory_goals_survive() {
    let source = SOURCE
        .replace(
            "data: &mut [u8]",
            "data: &mut [u8], kept: usize, i: usize, j: usize",
        )
        .replace(
            "usize {",
            "usize requires data.len() <= kept ensures result == i, result > j {",
        );
    let page = project(&source).unwrap();
    assert!(page.contains("spec fn kept_("));
    assert!(page.contains("requires data.len() <= kept"));
    assert!(page.contains("ensures result == i, result > j"));
    assert!(page.contains("result == old(kept_(data, data.len()))"));
    assert!(page.contains("forall i_ in 0..data.len(): old(data[i_]) != 0 ==> data[old(kept_(data, i_))] == old(data[i_])"));
    assert!(page.contains("forall j_ in result..data.len(): data[j_] == old(data[j_])"));
    let m = build(&SOURCE.replace("fn filter", "fn kept")).unwrap();
    assert!(contracts::exact_result(&m.graphs[0], 0)
        .unwrap()
        .contains("spec fn kept_("));
}

#[test]
fn only_the_checked_single_write_and_increment_can_be_summarized() {
    let source = SOURCE.replace("data: &mut [u8]", "data: &mut [u8], src: &[u8], k: usize");
    assert!(project(&source).is_ok());
    for (from, to) in [
        ("0..", "1.."),
        ("0..data.len()", "0..src.len()"),
        ("0..data.len()", "0..k"),
        ("used = 0", "used = 1"),
        ("data[pos]", "data[used]"),
        ("data[pos]", "data[0]"),
        ("data[pos]", "src[pos]"),
        ("b != 0", "b != k + 1"),
        ("b != 0", "b != used"),
        ("b != 0", "b != 0 && b != 1"),
        ("b != 0", "b != 0 || src[pos] == 3"),
        ("let b", "let mut b"),
        ("data[used]", "data[pos]"),
        ("data[used]", "data[used + 1]"),
        ("] = b;", "] = 3;"),
        ("] = b;", "] = data[0];"),
        ("] = b;", "] = b ^ 1;"),
        ("] = b;", "] = b; data[pos] = 0;"),
        ("used + 1", "used + 2"),
        ("used + 1", "used.wrapping_add(1)"),
        ("used + 1", "pos + 1"),
        ("used + 1;", "used + 1; break;"),
        ("used + 1;", "used + 1; return used;"),
        ("used + 1;", "used + 1; used = used + 1;"),
        ("for pos", "data[0] = 5; for pos"),
        ("for pos", "let unused = 1 / k; for pos"),
        ("if b", "data[pos] = 1; if b"),
        ("if b", "if b == 0 {data[pos] = 3;} if b"),
        ("if b", "if k == pos {break;} if b"),
        ("return used;", "data[used] = 0; return used;"),
        ("return used;", "return used + 1;"),
        ("return used;", "return data.len();"),
        ("data: &mut [u8]", "data: &mut [u16]"),
        ("src: &[u8]", "src: &mut [u8]"),
    ] {
        let changed = source.replace(from, to);
        assert!(project(&changed).is_err(), "{changed}");
    }
    let changed = SOURCE.replace("] = b;", "] = b; data[pos] = 0;");
    let m = build(&changed).unwrap();
    let options = arm64::Options::default();
    assert!(!arm64::emit(&m, &options).unwrap().is_empty());
    assert!(!arm64::compile_without_search(&m, &options)
        .unwrap()
        .encode(options.linux)
        .unwrap()
        .is_empty());
}

#[test]
fn aliased_places_wrong_cells_and_recovered_checks_are_rejected() {
    let mut m = build(SOURCE).unwrap();
    let g = &mut m.graphs[0];
    for p in 0..g.places.len() {
        g.places[p].reborrow = Some(0);
        assert!(contracts::exact_result(g, 0).is_err());
        g.places[p].reborrow = None;
    }
    assert!(contracts::exact_result(g, 0).is_ok());
    for change in 0..7 {
        let mut m = build(SOURCE).unwrap();
        let g = &mut m.graphs[0];
        for block in &mut g.blocks {
            if change == 0 && matches!(block.end, End::Fail(_)) {
                block.end = End::Return(Some(0), None);
            }
            for step in &mut block.steps {
                match &mut step.op {
                    Op::Write(_, lane, _) if change == 1 => lane.offset = 1,
                    Op::Read(_, lane) if change == 2 => lane.offset = 1,
                    Op::Write(cell, _, _) if change == 3 => *cell = 0,
                    Op::Write(_, _, value) if change == 4 => *value = 0,
                    Op::Locate(_, _, access) if change == 5 && access.write => access.extent = 2,
                    Op::Locate(_, _, access) if change == 6 && !access.write => access.write = true,
                    _ => {}
                }
            }
        }
        assert!(contracts::exact_result(g, 0).is_err(), "{change}");
    }
}

#[test]
fn the_returned_counter_must_be_the_written_index() {
    let source = SOURCE.replace("for pos", "let mut offset = 0; for pos");
    for changed in [
        source.replace("return used;", "return offset;"),
        source.replace("data[used]", "data[offset]"),
        source.replace("used = used + 1", "offset = offset + 1"),
        source.replace("used = used + 1", "used = offset + 1"),
        source.replace("data[used] = b;", "data[used] = b; offset = 1;"),
    ] {
        assert!(project(&changed).is_err(), "{changed}");
    }
}
