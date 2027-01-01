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

#[test]
fn a_count_preserves_the_members_of_overlapping_byte_classes() {
    let cases = |test: &str| {
        project(
            &SCAN
                .replace(", key: u8", "")
                .replace("if text[i] > key", &format!("let c = text[i]; if {test}")),
        )
    };
    let page = cases("(65 <= c && c < 83) || (c > 79 && c <= 90) || c == 95").unwrap();
    assert_eq!(page, cases("c == 95 || (text[i] >= 65 && c < 91)").unwrap());
    assert!(page.contains("((s[n - 1] >= 65 && s[n - 1] <= 90) || s[n - 1] == 95)"));
    assert!(page.contains("result == counting(text, text.len());"));
    let other = cases("c != 95 && c != 32").unwrap();
    assert!(other.contains("!((s[n - 1] == 32 || s[n - 1] == 95))"));
    for test in [
        "c == 0 || c == hits",
        "c == 32 || text[i + 1] == 65",
        "c < 12 || 1 / (c - 12) == 1",
    ] {
        assert!(cases(test).is_err(), "{test}");
    }
}

const WEIGHTED: &str = "pub fn f(data: &[u8]) -> usize {
    let mut size = data.len();
    for i in 0..data.len() {
        let x = data[i];
        if x == 34 || x == 92 || (x >= 8 && x <= 10) || x == 12 || x == 13 {
            size = size + 1;
        } else if x < 32 {
            size = size + 5;
        }
    }
    return size;
}";

#[test]
fn length_and_ordered_contributions_determine_the_full_result() {
    let page = project(WEIGHTED).unwrap();
    let saved = WEIGHTED
        .replace(
            "let mut size = data.len();",
            "let n = data.len(); let mut size = n;",
        )
        .replace("0..data.len()", "0..n");
    assert_eq!(project(&saved).unwrap(), page);
    let expected = "spec fn counting(s: &[u8], n: usize) -> usize {
        if n == 0 { 0 } else {
            counting(s, n - 1) +
                if s[n - 1] <= 7 { 5 } else
                if s[n - 1] <= 10 { 1 } else
                if s[n - 1] == 11 { 5 } else
                if s[n - 1] <= 13 { 1 } else
                if s[n - 1] <= 31 { 5 } else
                if s[n - 1] == 34 { 1 } else
                if s[n - 1] == 92 { 1 } else { 0 }
        }
    }
    fn f(data: &[u8]) -> usize
        stack 0
        ensures data.len() + counting(data, data.len()) <= 18446744073709551615,
            result == data.len() + counting(data, data.len());";
    assert!(
        page.split_whitespace().eq(expected.split_whitespace()),
        "{page}"
    );
}

#[test]
fn adjacent_equal_weights_merge_and_zero_seed_still_needs_room() {
    let source = "pub fn f(bytes: &[u8]) -> usize {
        let mut score = 0;
        for i in 0..bytes.len() {
            let x = bytes[i];
            if x == 0 || x == 42 || x == 127 { score = score + 255; }
            else if x < 10 { score = 7 + score; }
            else if x == 10 { let step = 7; let old = score; score = old + step; }
            else if x < 128 { continue; }
            else { score = score + 3; }
        }
        return score;
    }";
    let page = project(source).unwrap();
    let expected = "if s[n - 1] == 0 { 255 } else
        if s[n - 1] <= 10 { 7 } else
        if s[n - 1] == 42 { 255 } else
        if s[n - 1] == 127 { 255 } else
        if s[n - 1] < 128 { 0 } else
        if s[n - 1] <= 255 { 3 } else { 0 }";
    let normalized = |s: &str| s.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(normalized(&page).contains(&normalized(expected)), "{page}");
    let claims = "ensures counting(bytes, bytes.len()) <= 18446744073709551615,
        result == counting(bytes, bytes.len());";
    assert!(normalized(&page).ends_with(&normalized(claims)), "{page}");
    let high = source
        .replace("score = 0", "score = 18446744073709551614")
        .replace(
            "usize {",
            "usize requires bytes.len() <= 7 ensures result < 3 {",
        );
    let page = project(&high).unwrap();
    let claims = "requires bytes.len() <= 7
        ensures result < 3, 18446744073709551614 + counting(bytes, bytes.len()) <= 18446744073709551615,
            result == 18446744073709551614 + counting(bytes, bytes.len());";
    assert!(normalized(&page).ends_with(&normalized(claims)), "{page}");
}

#[test]
fn weights_do_not_depend_on_a_short_machine_pattern() {
    let tests = (1..=47)
        .step_by(2)
        .map(|x| format!("x == {x}"))
        .collect::<Vec<_>>()
        .join(" || ");
    let source = format!(
        "pub fn f(data: &[u8]) -> usize {{
        let mut score = 0;
        for i in 0..data.len() {{
            let x = data[i];
            if {tests} {{ score = score + 9; }} else {{ score = score + 7; }}
        }}
        return score;
    }}"
    );
    let page = project(&source).unwrap();
    assert!(page.matches("counting(s, n - 1) +").count() > 1);
    for x in 0..48 {
        let amount = if x % 2 == 0 { 7 } else { 9 };
        assert!(
            page.contains(&format!("s[n - 1] == {x} {{ {amount} }}")),
            "{page}"
        );
    }
    assert!(page.contains("s[n - 1] <= 255 { 7 }"));
}

#[test]
fn separated_runs_close_unmatched_gaps_without_compound_guards() {
    let tests = (1..=45)
        .step_by(4)
        .map(|x| format!("({x} <= x && x <= {})", x + 1))
        .collect::<Vec<_>>()
        .join(" || ");
    let source = format!(
        "pub fn f(data: &[u8]) -> usize {{
        let mut total = 0;
        for i in 0..data.len() {{
            let x = data[i];
            if {tests} {{ total = total + 3; }}
        }}
        return total;
    }}"
    );
    let page = project(&source).unwrap();
    assert!(!page.contains("&&"));
    for x in (1..=45).step_by(4) {
        assert!(page.contains(&format!("s[n - 1] < {x} {{ 0 }}")), "{page}");
        assert!(
            page.contains(&format!("s[n - 1] <= {} {{ 3 }}", x + 1)),
            "{page}"
        );
    }
}

#[test]
fn weighted_claims_require_the_same_input_bounds_and_checked_updates() {
    let source = WEIGHTED.replace("data: &[u8]", "data: &[u8], other: &[u8], k: usize");
    assert!(project(&source).is_ok());
    for (old, new) in [
        ("0..", "1.."),
        ("0..data.len()", "0..other.len()"),
        ("0..data.len()", "0..k"),
        ("0..data.len()", "0..data.len() - 1"),
        ("data[i]", "data[0]"),
        ("data[i]", "other[i]"),
        ("data: &[u8]", "data: &mut [u8]"),
        ("data: &[u8]", "data: &[u16]"),
        ("size = data.len()", "size = other.len()"),
        ("size = data.len()", "size = k"),
        ("x < 32", "other[i] < 32"),
        ("x < 32", "x < size"),
        ("size + 5", "size.wrapping_add(5)"),
        ("size + 1", "size.wrapping_add(1)"),
        ("size + 5", "size - 5"),
        ("size + 5", "size + k"),
        ("size + 5", "size + 256"),
        ("size + 5", "size + 0"),
        ("size + 5", "size + 5; size = size + 2"),
        ("size + 5", "size + 5; break"),
        ("size + 5", "size + 5; return size"),
        ("size + 5", "size + 5; let risk = 1 / i"),
        ("for i", "let risk = 1 / k; for i"),
        ("return size;", "return size + 1;"),
    ] {
        let changed = source.replace(old, new);
        assert!(project(&changed).is_err(), "{changed}");
    }
    let alias = WEIGHTED
        .replace("for i", "let view = data; for i")
        .replace("data[i]", "view[i]");
    assert!(project(&alias).is_err());
    let fallible = WEIGHTED
        .replace("-> usize", "-> (usize, error)")
        .replace("return size;", "return (size, 0);");
    assert!(project(&fallible).is_err());
    let unrelated = WEIGHTED
        .replace("for i", "let saved = size; for i")
        .replace("return size;", "return saved;");
    assert!(project(&unrelated).is_err());
    let mut module = build(WEIGHTED).unwrap();
    let g = &mut module.graphs[0];
    for name in ["data", "size", "i", "x"] {
        let slot = g.places.iter().position(|p| p.name == name).unwrap();
        g.places[slot].reborrow = Some(0);
        assert!(contracts::exact_result(g, 0).is_err(), "{name}");
        g.places[slot].reborrow = None;
    }
    assert!(contracts::exact_result(g, 0).is_ok());
}

#[test]
fn a_saved_length_can_still_be_the_first_match_default() {
    let source = "pub fn f(data: &[u8]) -> usize {
        let n = data.len();
        for i in 0..n { if data[i] == 9 { return i; } }
        return n;
    }";
    let page = project(source).unwrap();
    assert_eq!(
        page,
        project(&source.replace("return n;", "return data.len();")).unwrap()
    );
    assert!(page.contains("forall j in 0..result: data[j] != 9"));
}
