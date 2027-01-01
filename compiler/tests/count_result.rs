use pel_compiler::{arm64, build, contracts};

const SCAN: &str = "pub fn f(text: &[u8], key: u8) -> usize {
    let mut hits = 0;
    for i in 0..text.len() {
        if text[i] > key { hits = hits + 1; }
    }
    return hits;
}";

fn project(source: &str) -> Result<String, String> {
    let module = build(source).unwrap();
    let id = module.find("f").unwrap();
    let page = contracts::program_page(&module, id, 0)?;
    assert_eq!(page, contracts::exact_result(&module.graphs[id], 0)?);
    assert_eq!(page, contracts::entry(&module, id, "f", true)?);
    Ok(page)
}

#[test]
fn counts_describe_every_byte_from_the_original_slice() {
    let literal = SCAN.replace(", key: u8", "").replace("> key", "== 10");
    let page = project(&literal).unwrap();
    let expected = "spec fn counting(s: &[u8], x: u8, n: usize) -> usize {
        if n == 0 { 0 } else { counting(s, x, n - 1) + if s[n - 1] == x { 1 } else { 0 } }
    }
    fn f(text: &[u8]) -> usize
        stack 0
        ensures result == counting(text, 10, text.len());";
    assert!(
        page.split_whitespace().eq(expected.split_whitespace()),
        "{page}"
    );
    let skipped = literal.replace(
        "if text[i] == 10 { hits = hits + 1; }",
        "if text[i] != 10 { continue; } let next = 1; hits = next + hits;",
    );
    assert_eq!(project(&skipped).unwrap(), page);
    for (op, reverse) in [
        ("==", "=="),
        ("!=", "!="),
        ("<", ">"),
        ("<=", ">="),
        (">", "<"),
        (">=", "<="),
    ] {
        let text = SCAN.replace("> key", &format!("{op} key"));
        let page = project(&text).unwrap();
        let swapped = SCAN.replace("text[i] > key", &format!("key {reverse} text[i]"));
        assert_eq!(project(&swapped).unwrap(), page);
        assert!(page.contains(&format!("s[n - 1] {op} x")));
        assert!(page.contains("ensures result == counting(text, key, text.len());"));
        let saved = text.replace("if text[i]", "let byte = text[i]; if byte");
        assert_eq!(project(&saved).unwrap(), page);
    }
}

#[test]
fn an_initial_offset_does_not_narrow_the_domain_or_hide_a_contradiction() {
    let source = SCAN
        .replace("hits = 0", "hits = 17")
        .replace("hits + 1", "1 + hits")
        .replace("usize {", "usize requires key > 1 ensures result < 17 {");
    let page = project(&source).unwrap();
    let suffix = "requires key > 1
        ensures result < 17, 17 + counting(text, key, text.len()) <= 18446744073709551615,
            result == 17 + counting(text, key, text.len());";
    let actual = &page[page.find("requires").unwrap()..];
    assert!(
        actual.split_whitespace().eq(suffix.split_whitespace()),
        "{page}"
    );
    let collision = project(&source.replace("key", "counting")).unwrap();
    assert!(collision.starts_with("spec fn counting_("));
    assert!(collision.contains("result == 17 + counting_(text, counting, text.len());"));
}

#[test]
fn a_hit_must_be_the_only_update_and_independent_of_the_count() {
    for (old, new) in [
        ("0..", "1.."),
        ("hits + 1", "hits + 2"),
        ("hits + 1", "hits.wrapping_add(1)"),
        ("hits + 1", "i + 1"),
        ("text[i]", "text[0]"),
        ("> key", "> hits"),
        ("> key", "> i"),
        ("> key", "> 256"),
        ("if text[i] > key", "let v = hits; if text[i] > v"),
        ("if text[i]", "hits = 0; if text[i]"),
        ("hits = hits + 1;", "let saved = i; hits = saved + 1;"),
        ("hits = hits + 1;", "hits = hits + 1; hits = hits + 1;"),
        ("hits = hits + 1;", "hits = hits + 1; break;"),
        ("hits = hits + 1;", "hits = hits + 1; return hits;"),
        ("hits = hits + 1;", "hits = hits + 1; let risk = 1 / i;"),
        ("hits + 1; }", "hits + 1; } else { hits = 0; }"),
        ("return hits;", "return hits + 1;"),
        ("text: &[u8]", "text: &[u16]"),
        ("key: u8", "key: usize"),
        ("if text[i]", "let bad = key / i; if text[i]"),
        ("for i", "let unused = 1 / key; for i"),
        ("let mut hits = 0", "let mut hits = text.len()"),
    ] {
        let source = SCAN.replace(old, new);
        assert!(project(&source).is_err(), "{source}");
        let module = build(&source).unwrap();
        assert!(!arm64::emit(&module, &arm64::Options::default())
            .unwrap()
            .is_empty());
    }
}
