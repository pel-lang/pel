use pel_core::{flow, parse, route, Goal, Route};

fn selected(constants: &str, body: &str, expected: u64) -> String {
    let src = format!(
        "{constants}
         fn count(s: &[u8]) -> usize ensures result == s.len() {{ return s.len(); }}
         pub fn size(args: &[u8]) -> usize stack 256 ensures result == {expected}
         {{ {body} }}"
    );
    parse::module::select(&src, "size", &[]).unwrap()
}

fn compile(src: &str, goal: Goal) -> Box<flow::Unit> {
    let Route::Graph(unit) = route(src, goal).unwrap() else {
        panic!("a constant table needs a control graph");
    };
    unit
}

#[test]
fn an_empty_literal_has_no_storage_or_readable_element() {
    let source = selected("", r#"return count(b"");"#, 0);
    let parsed = parse::parse(&source).unwrap();
    assert_eq!(parsed.tables.len(), 1);
    let table = &parsed.tables[0];
    assert_eq!(table.count, 0);
    assert_eq!(parsed.signature.buffer(&table.name).unwrap().fixed, Some(0));
    let proof = compile(&source, Goal::Proof);
    assert!(proof.whole());
    assert!(proof.candidate.contains("define data0 = End;"));
    assert_eq!(proof.image, compile(&source, Goal::Image).image);
    for goal in [Goal::Checked, Goal::Needed] {
        assert!(!compile(&source, goal).image.is_empty());
    }
}

#[test]
fn empty_arguments_do_not_change_the_shared_bytes() {
    let source = selected(
        "",
        r#"let a = count(b""); let b = count(b"x\0"); return a + b + count(b"");"#,
        2,
    );
    let parsed = parse::parse(&source).unwrap();
    assert_eq!(parsed.tables.len(), 1);
    assert_eq!(parsed.tables[0].count, 2);
    assert!(compile(&source, Goal::Proof).whole());
}

#[test]
fn zero_length_tables_allow_empty_ranges_and_reject_indexing() {
    let literal = selected("", r#"return count(b"");"#, 0);
    for values in [r#"b"""#, "[]", "[7; 0]", "[for i in 0..0: i]"] {
        let table = format!("const NIL: [u8; 0] = {values};");
        let source = selected(&table, "return count(NIL[0..0]);", 0);
        let proof = compile(&source, Goal::Proof);
        assert!(proof.whole());
        assert_eq!(proof.image, compile(&literal, Goal::Image).image);
    }
    let table = r#"const NIL: [u8; 0] = b"";"#;
    let src = selected(table, "return count(NIL);", 0);
    let wider = src.replace("count(NIL)", "count(NIL[0..1])");
    assert!(!compile(&wider, Goal::Proof).whole());
    for bad in [
        src.replace("count(NIL)", "NIL[0]"),
        src.replace("result == 0", "result == NIL[0]"),
    ] {
        let error = parse::parse(&bad).err().unwrap();
        assert!(error.contains("has no elements"), "{error}");
    }
}

#[test]
fn nonempty_preconditions_and_unguarded_reads_stay_open() {
    let src = selected("", r#"return count(b"");"#, 0);
    for bad in [
        src.replace(
            "ensures result == s.len()",
            "requires s.len() > 0 ensures result == s.len()",
        ),
        src.replace("return s.len();", "let first = s[0]; return s.len();"),
        src.replace("result == 0", "result == 1"),
    ] {
        assert!(!compile(&bad, Goal::Proof).whole());
    }
}
