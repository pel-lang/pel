use pel_compiler::{
    build, contracts,
    ir::{End, Graph, Module, Op},
    tree::{Type, Unit},
};
use std::fmt::Write;

const SAME: &str = r#"
fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    for i in 0..b.len() {
        if a[i] != b[i] { return false; }
    }
    return true;
}
"#;

const ROLE: &str = r#"
pub fn role(tag: &[u8]) -> usize {
    if same(tag, "Meta") { return 31; }
    if same("body", tag) { return 65; }
    if same(tag, "Meta") { return 72; }
    return 9;
}
"#;

fn module(source: &str) -> Module {
    build(source).unwrap_or_else(|e| panic!("{e}\n{source}"))
}

fn proposal(source: &str) -> Result<String, String> {
    let m = module(source);
    contracts::program_page(&m, m.find("role").unwrap(), 0)
}

#[test]
fn source_order_and_selected_symbols_survive() {
    let m = module(&format!("{SAME}{ROLE}"));
    let id = m.find("role").unwrap();
    let page = contracts::program_page(&m, id, 0).unwrap();
    assert_eq!(
        page,
        r#"spec fn code(word: usize) -> usize {
    if word == b"Meta" { 31 }
    else if word == b"body" { 65 }
    else if word == b"Meta" { 72 }
    else { 9 }
}

fn role(tag: &[u8]) -> usize
    stack 0
    ensures tag.len() == 4 ==> result == code(tag[0: le u32]),
        tag.len() != 4 ==> result == 9;
"#
    );
    assert_eq!(
        contracts::entry(&m, id, "pel_body_role", true).unwrap(),
        page.replace("fn role(", "fn pel_body_role(")
    );
    assert!(contracts::entry(&m, id, "another", true).is_err());
    assert!(contracts::entry(&m, id, "role", false).is_err());
    assert!(contracts::exact_result(&m.graphs[id], 0).is_err());
    let local = module(&format!("{SAME}{}", ROLE.replace("pub fn", "fn")));
    let id = local
        .graphs
        .iter()
        .position(|g| g.symbol() == "pel_local.role")
        .unwrap();
    let symbol = local.graphs[id].local_entry().unwrap();
    assert_eq!(
        contracts::entry(&local, id, &symbol, true).unwrap(),
        page.replace("fn role(", "fn pel_local_role(")
    );
}

#[test]
fn constraints_are_retained_and_the_specification_has_its_own_name() {
    let source = ROLE.replace("tag", "code").replace(
        "-> usize",
        "-> usize requires code.len() > 0, code.len() <= 8 ensures result < 99, result != 8",
    );
    let m = module(&format!("{SAME}{source}"));
    let id = m.find("role").unwrap();
    let page = contracts::program_page(&m, id, 128).unwrap();
    for piece in [
        "spec fn code_(word: usize)",
        "fn role(code: &[u8]) -> usize\n    stack 128",
        "requires code.len() > 0, code.len() <= 8",
        "ensures result < 99, result != 8",
        "code.len() == 4 ==> result == code_(code[0: le u32])",
        "code.len() != 4 ==> result == 9",
    ] {
        assert!(page.contains(piece), "{piece}\n{page}");
    }
    let source = source.replace("fn role(", "fn code_(");
    let m = module(&format!("{SAME}{source}"));
    let page = contracts::program_page(&m, m.find("code_").unwrap(), 0).unwrap();
    assert!(page.contains("spec fn code__(word: usize)"));
}

#[test]
fn a_public_predicate_and_a_single_branch_need_no_lookup_table() {
    let source = format!(
        r#"{}
        pub fn role(entry: &[u8]) -> usize ensures result == 999 {{
            if same("path", entry) {{ return 40; }}
            return 101;
        }}"#,
        SAME.replace("fn same", "pub fn same")
    );
    let page = proposal(&source).unwrap();
    assert!(page.contains(r#"if word == b"path" { 40 }"#));
    assert!(page.contains("else { 101 }"));
    assert!(page.contains("ensures result == 999"));
    assert!(page.contains("entry.len() != 4 ==> result == 101"));
}

#[test]
fn the_accepted_byte_set_determines_the_key_and_mask() {
    let fold = SAME.replace("a[i] != b[i]", "(a[i] | 32) != (b[i] | 32)");
    let source = format!("{fold}{}", ROLE.replace("body", "meta"));
    let page = proposal(&source).unwrap();
    assert_eq!(page.matches("word == b\"META\"").count(), 3);
    assert!(page.contains("result == code(tag[0: le u32] & 0xdfdfdfdf)"));
    assert!(page.find("{ 31 }").unwrap() < page.find("{ 65 }").unwrap());
    let left = SAME.replace("a[i] != b[i]", "(a[i] | 32) != b[i]");
    let source = format!("{left}{}", ROLE.replace("Meta", "meta"));
    assert!(proposal(&source).is_err());
    let source = source.replace("same(\"body\", tag)", "same(tag, \"body\")");
    let page = proposal(&source).unwrap();
    assert!(page.contains("b\"BODY\" { 65 }"));
    assert!(page.contains("0xdfdfdfdf"));
}

fn rows(width: usize, count: usize) -> String {
    let mut source = format!("{SAME}pub fn role(kind:&[u8])->usize {{\n");
    for i in 0..count {
        let key = format!(
            "{}{}",
            char::from(b'A' + i as u8 % 26),
            "a".repeat(width - 1)
        );
        writeln!(
            source,
            "if same(kind,\"{key}\") {{return {};}}",
            4294967296u64 + i as u64
        )
        .unwrap();
    }
    source.push_str("return 18446744073709551615;}");
    source
}

#[test]
fn supported_widths_literals_and_nesting_budget() {
    for width in [1, 2, 4, 8] {
        let page = proposal(&rows(width, 9)).unwrap();
        assert!(page.contains(&format!(
            "kind.len() == {width} ==> result == code(kind[0: le u{}])",
            8 * width
        )));
        assert!(page.contains(&format!(
            "kind.len() != {width} ==> result == 18446744073709551615"
        )));
        assert!(page.contains("{ 4294967304 }"));
    }
    let escaped = ROLE
        .replace("Meta", r#"z\"\\z"#)
        .replace("body", r#"\xff\0z\x01"#);
    let page = proposal(&format!("{SAME}{escaped}")).unwrap();
    assert!(page.contains(r#"b"z\"\\z" { 31 }"#));
    assert!(page.contains("0x017a00ff { 65 }"));
    assert!(proposal(&rows(2, 48)).is_ok());
    assert!(proposal(&rows(2, 49)).is_err());
    for width in [3, 5, 6, 7, 9] {
        assert!(proposal(&rows(width, 8)).is_err());
    }
}

#[test]
fn unsupported_callers_and_partial_predicates_decline() {
    let source = format!("{SAME}{ROLE}");
    for (from, to) in [
        ("body", "lo"),
        ("body", ""),
        ("a[i] != b[i]", "a[i] < b[i]"),
        ("a[i] != b[i]", "a[i] - b[i] != 0"),
        ("a[i] != b[i]", "a[0] != b[i]"),
        ("-> bool", "-> bool requires a.len() == b.len()"),
        ("a.len() != b.len()", "a.len() < b.len()"),
        ("if same(tag", "if !same(tag"),
        ("return 9;", "return tag.len();"),
        ("return 31;", "let unused=1/tag.len(); return 31;"),
        ("return 65;", "return tag[1];"),
        ("tag: &[u8]", "tag: &[u8], extra: usize"),
        ("tag: &[u8]", "tag: &mut [u8]"),
        ("-> usize", "-> u8"),
        ("-> usize", "-> usize with io"),
        ("-> usize", "-> usize requires tag[0] != 0"),
    ] {
        let changed = source.replace(from, to);
        assert_ne!(source, changed);
        assert!(proposal(&changed).is_err(), "{changed}");
    }
}

#[test]
fn malformed_calls_guard_paths_or_aliases_decline() {
    let source = format!(
        "{SAME}{}",
        ROLE.replace("-> usize", "-> usize requires tag.len() > 0")
    );
    assert!(proposal(&source).is_ok());
    let mutations: &[fn(&mut Graph)] = &[
        |g| g.sig.by_address[0] = true,
        |g| g.sig.parameters[0].leaves[0].address = true,
        |g| g.places[0].parent = Some(1),
        |g| g.places[1].address = Some((0, 0)),
        |g| g.regs[0].from = Some(1),
        |g| g.regs[0].ty = Type::Number(Unit::WORD),
        |g| g.blocks[0].unwind = Some(0),
        |g| g.blocks[0].steps[g.body.1 - 1].op = Op::Guard(usize::MAX),
        |g| g.blocks[0].steps[g.body.1 + 1].value = Some(usize::MAX),
        |g| g.blocks[0].steps[g.body.1 + 2].error = Some(0),
        |g| g.blocks[0].end = End::Jump(1),
        |g| g.blocks[1].end = End::Return(Some(0), None),
        |g| g.body.1 = 0,
        |g| g.contract.pre.clear(),
    ];
    for (id, edit) in mutations.iter().enumerate() {
        let mut m = module(&source);
        let f = m.find("role").unwrap();
        edit(&mut m.graphs[f]);
        assert!(contracts::program_page(&m, f, 0).is_err(), "edit {id}");
    }
}
