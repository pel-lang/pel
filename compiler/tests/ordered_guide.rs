use pel_compiler::{build, contracts};

fn guide(text: &str, name: &str) -> contracts::OrderedGuide {
    let module = build(text).unwrap();
    let page = contracts::program_page(&module, module.find(name).unwrap(), 0).unwrap();
    let guide = contracts::ordered_guide(&module, name, 0).unwrap();
    assert_eq!(guide.declaration, page);
    let signature = page.trim_end_matches(";\n").replace("\n    stack 0", "");
    assert!(guide.source.contains(&format!("\n{signature}\n{{")));
    assert!(!guide.source.contains("pub fn"));
    guide
}

#[test]
fn ordered_cuts_use_the_original_exact_declaration() {
    for bits in [8, 16, 32, 64] {
        for (order, hit, miss, suffix) in [
            ("<=", ">", "<=", "<"),
            ("<", ">=", "<", "<="),
            (">=", "<", ">=", ">"),
            (">", "<=", ">", ">="),
        ] {
            let source = format!(
                "pub fn cut(data: &[u{bits}], key: usize) -> usize
                    requires forall k in 1..data.len(): data[k - 1] {order} data[k]
                {{
                    for t in 0..data.len() {{
                        if data[t] {hit} key {{ return t; }}
                    }}
                    return data.len();
                }}"
            );
            let output = guide(&source, "cut");
            let module = build(&source).unwrap();
            for start in [1, 7] {
                let tail = contracts::ordered_guide(&module, "cut", start).unwrap();
                let premise =
                    format!("{start} <= data.len(), forall i in 0..{start}: data[i] {miss} key, ");
                assert_eq!(tail.declaration.replace(&premise, ""), output.declaration);
                assert!(tail.source.contains(&premise));
                assert!(tail.source.contains(&format!("let mut lo = {start};")));
            }
            for clause in [
                format!("lemma sorted(data: &[u{bits}],"),
                format!("forall i in 0..lo: data[i] {miss} key"),
                format!("forall i in hi..data.len(): key {suffix} data[i]"),
                format!("if data[mid] {miss} key"),
                format!("result < data.len() ==> data[result] {hit} key"),
                format!("forall j in 0..result: data[j] {miss} key"),
            ] {
                assert!(output.source.contains(&clause), "{}", output.source);
            }
        }
    }
}

#[test]
fn reverse_operands_keep_premises_and_avoid_capturing_names() {
    let source = "pub fn sorted(hi: usize, lo: &[u32], mid: usize, n: usize) -> usize
        requires mid <= n, forall i in 1..lo.len(): lo[i] >= lo[i - 1]
        ensures result <= n
    {
        for t in 0..lo.len() {
            if hi <= lo[t] { return t; }
        }
        return lo.len();
    }";
    let output = guide(source, "sorted");
    for clause in [
        "lemma sorted_(lo: &[u32], i_: usize, n_: usize)",
        "requires mid <= n",
        "ensures result <= n",
        "while lo_ < hi_",
        "forall i_ in 0..mid_: sorted_(lo, i_, mid_)",
        "if lo[mid_] < hi",
    ] {
        assert!(output.source.contains(clause), "{}", output.source);
    }
    let (lemma, _) = output.source.split_once("\nfn ").unwrap();
    assert!(!lemma.contains("result"));
    assert!(!lemma.contains("mid"));
}

const SCAN: &str = "pub fn cut(a: &[u64], key: usize) -> usize
    requires forall k in 1..a.len(): a[k - 1] <= a[k]
{
    for i in 0..a.len() {
        if a[i] > key { return i; }
    }
    return a.len();
}";

#[test]
fn literal_cut_uses_the_actual_unsigned_key() {
    let text = SCAN.replace("a[i] > key", "a[i] > 18446744073709551614");
    let output = guide(&text, "cut");
    assert!(output.source.contains("if a[mid] <= 18446744073709551614"));
}

#[test]
fn reject_scans_without_a_full_ordered_cut_and_exact_returns() {
    for source in [
        SCAN.replace("pub fn", "fn"),
        SCAN.replace("requires", "ensures"),
        SCAN.replace("a[k - 1] <= a[k]", "a[k - 1] >= a[k]"),
        SCAN.replace("a[i] > key", "a[i] == key"),
        SCAN.replace("a[i] > key", "a[i] != key"),
        SCAN.replace("0..a.len()", "1..a.len()"),
        SCAN.replace("0..a.len()", "0..key"),
        SCAN.replace("return i;", "return key;"),
        SCAN.replace("return a.len();", "return 0;"),
        SCAN.replace("key: usize", "key: u8"),
        SCAN.replace("for i", "let local = key; for i")
            .replace("a[i] > key", "a[i] > local"),
    ] {
        let module = build(&source).unwrap();
        assert!(
            contracts::ordered_guide(&module, "cut", 0).is_err(),
            "{source}"
        );
    }
}

#[test]
fn command_reads_the_selected_module_and_refuses_stale_output() {
    use std::{env, fs, process};

    let dir = env::temp_dir().join(format!("pel-ordered-guide-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    fs::create_dir(dir.join("lib")).unwrap();
    fs::write(
        dir.join("main.pel"),
        "use index: cut;
        fn main() -> error {
            let mut table = local_array[u64](1);
            if cut(table, 6) > 1 { return 1; }
            return 0;
        }",
    )
    .unwrap();
    let module = dir.join("index.pel");
    fs::write(&module, SCAN).unwrap();
    let invoke = |name, output| {
        process::Command::new(env!("CARGO_BIN_EXE_pel-compiler"))
            .current_dir(&dir)
            .args(["ordered-guide", "linux", "main.pel", "lib", name, output])
            .output()
            .unwrap()
    };
    let generate = |name, output| {
        let reply = invoke(name, output);
        assert!(
            reply.status.success(),
            "{}",
            String::from_utf8_lossy(&reply.stderr)
        );
    };
    generate("cut", "first");
    let expected = guide(SCAN, "cut");
    fs::write(&module, SCAN.replace("a[i] > key", "a[i] >= key")).unwrap();
    assert!(!invoke("cut", "first").status.success());
    assert_eq!(
        fs::read_to_string(dir.join("first/guide.pel")).unwrap(),
        expected.source
    );
    assert_eq!(
        fs::read_to_string(dir.join("first/guide.peli")).unwrap(),
        expected.declaration
    );
    generate("cut", "second");
    assert!(fs::read_to_string(dir.join("second/guide.peli"))
        .unwrap()
        .contains("a[result] >= key"));
    fs::write(&module, SCAN.replace("a[i] > key", "a[i] == key")).unwrap();
    assert!(!invoke("cut", "unsupported").status.success());
    assert!(!dir.join("unsupported").exists());
    fs::write(&module, SCAN.replace("pub fn", "fn")).unwrap();
    let missing = |name| {
        let wrong = invoke(name, "wrong");
        assert!(!wrong.status.success());
        assert!(!dir.join("wrong").exists());
        String::from_utf8(wrong.stderr).unwrap()
    };
    let wrong = missing("main.cut");
    assert!(wrong.contains("index.cut"), "{wrong}");
    generate("index.cut", "local");
    for (file, text) in [
        ("guide.peli", expected.declaration),
        ("guide.pel", expected.source),
    ] {
        assert_eq!(
            fs::read_to_string(dir.join("local").join(file)).unwrap(),
            text.replace("fn cut(", "fn pel_local_cut(")
        );
    }
    fs::write(
        dir.join("other.pel"),
        SCAN.replace("pub fn cut(a: &[u64]", "fn cut[T](a: &[T]"),
    )
    .unwrap();
    fs::write(
        dir.join("main.pel"),
        r#"use index: cut;
        use other: cut as locate;
        fn main() -> error {
            let mut table = local_array[u64](1);
            return cut(table, 6) + locate("x", 6);
        }"#,
    )
    .unwrap();
    let instance = missing("other.cut[u16]");
    assert!(instance.contains("other.cut[u8]"), "{instance}");
    assert!(!instance.contains("index.cut"), "{instance}");
    generate("other.cut[u8]", "generic");
    let alias = missing("main.locate[u8]");
    assert!(alias.contains("renamed import"), "{alias}");
    fs::remove_dir_all(dir).unwrap();
}
