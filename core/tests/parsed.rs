use pel_core::parse;

fn selected(source: &str) -> parse::Function {
    let src = parse::module::select(source, "read", &[]).unwrap();
    parse::parse(&src).unwrap()
}

#[test]
fn parsed_functions_include_shared_declarations_and_locations() {
    let source = r#"
        const WORDS: [u8; 2] = [1, 2];
        spec fn first(s: &[u8]) -> usize { s[0] }
        fn get(s: &[u8]) -> usize requires s.len() == 2
            ensures result == first(s) { return s[0]; }
        pub fn read() -> usize stack 128 { return get(WORDS); }
    "#;
    let parsed = selected(source);
    assert!(parsed == selected(source));
    for (old, new) in [
        ("1, 2", "1, 3"),
        ("{ s[0] }", "{ s[1] }"),
        ("== 2", ">= 2"),
        ("return s[0]", "return s[1]"),
        ("stack 128", "stack 256"),
        ("fn get", "\nfn get"),
    ] {
        assert!(parsed != selected(&source.replace(old, new)), "{old}");
    }
}
