use pel_compiler::{arm64, build, contracts};
use std::{
    env, fs,
    io::Write,
    path::Path,
    process::{self, Command, Stdio},
    thread,
};

const TOKENS: &str = r#"
fn same(a:&[u8], b:&[u8])->bool {
    if a.len()!=b.len() {return false;}
    for i in 0..b.len() {
        if (a[i] | 32)!=b[i] {return false;}
    }
    return true;
}
fn classify(a:&[u8])->usize {
    if same(a, "open") {return 1;}
    if same(a, "save") {return 2;}
    if same(a, "quit") {return 3;}
    return 0;
}"#;
const MAIN: &str = r#"fn main()->error {
    if classify("Save")==2 {return 0;}
    return 1;
}"#;
const SAME: &str = "pel_local.same";

#[test]
fn retaining_a_predicate_keeps_the_internal_abi_and_invalidates_inlining() {
    let source = format!("{TOKENS}\n{MAIN}");
    let original = build(&source).unwrap();
    let edited = build(&source.replace("| 32", "| 0")).unwrap();
    let id = original
        .graphs
        .iter()
        .position(|g| g.symbol() == SAME)
        .unwrap();
    let graph = &original.graphs[id];
    assert_eq!(graph.retained_entry().as_deref(), Some("pel_local_same"));
    assert_eq!(graph.local_entry(), None);
    assert!(contracts::entry(&original, id, "pel_local_same", false).is_err());
    assert!(contracts::entry(&original, id, "pel_local_other", true).is_err());
    assert!(contracts::entry(&original, id, SAME, true).is_err());
    let page = contracts::entry(&original, id, "pel_local_same", true).unwrap();
    assert!(page.contains("fn pel_local_same(a: &[u8], b: &[u8]) -> bool"));
    assert!(page.contains("(a[n - 1] | 32) == b[n - 1]"));
    assert!(!contracts::entry(&edited, id, "pel_local_same", true)
        .unwrap()
        .contains("| 32"));

    let keep = [SAME.to_owned()];
    for linux in [false, true] {
        let mut options = arm64::Options {
            linux,
            ranges: true,
            abi: arm64::Abi::Mixed,
            entry: Some("main"),
            ..Default::default()
        };
        let mut cache = arm64::Cache::default();
        let ordinary = cache.emit(&original, &options).unwrap();
        assert!(ordinary.inlined.contains(SAME));
        assert!(!ordinary.direct.contains_key(SAME));
        options.keep_calls = &keep;
        let object = arm64::compile(&original, &options).unwrap();
        assert!(object.functions.iter().any(|f| f.name == SAME && !f.public));
        for plain in [false, true] {
            let mut retain = |module: &_| {
                let fresh = arm64::program(module, &options, plain).unwrap();
                let held = if plain {
                    cache.emit_without_search(module, &options)
                } else {
                    cache.emit(module, &options)
                }
                .unwrap();
                assert_eq!(held.object, fresh.object);
                assert_eq!(held.direct[SAME], 3);
                assert!(!held.inlined.contains(SAME));
                assert!(!held.entries.contains_key(SAME));
                assert!(held.reused < held.total);
                held.object
            };
            let first = retain(&original);
            assert_ne!(first, ordinary.object);
            assert_ne!(first, retain(&edited));
            assert_eq!(first, retain(&original));
        }
        options.keep_calls = &[];
        assert_eq!(
            cache.emit(&original, &options).unwrap().object,
            ordinary.object
        );
    }
}

#[test]
fn invalid_or_uncalled_predicates_cannot_satisfy_keep_call() {
    let keep = [SAME.to_owned()];
    let options = arm64::Options {
        entry: Some("main"),
        keep_calls: &keep,
        ..Default::default()
    };
    for helper in [
        "fn same()->bool with io {return true;}",
        "fn same()->(bool,error) {return (false,0);}",
        "fn same()->u8 with io {return 1;}",
    ] {
        let module = build(&format!("{helper}\nfn main()->error {{return 0;}}")).unwrap();
        assert!(module.graphs.iter().all(|g| g.retained_entry().is_none()));
        assert!(arm64::emit(&module, &options).is_err());
    }
    for valid in [
        "fn same()->bool {return true;}",
        "fn same()->u8 {return 1;}",
    ] {
        let dead = build(&format!("{valid} fn main()->error {{return 0;}}")).unwrap();
        assert!(dead
            .graphs
            .iter()
            .any(|g| g.retained_entry().as_deref() == Some("pel_local_same")));
        let error = arm64::emit(&dead, &options).unwrap_err();
        assert!(error.contains("needs a direct branch"), "{error}");
    }
}

#[test]
fn exact_declarations_do_not_change_whether_calls_were_inlined() {
    let dir = env::temp_dir().join(format!(
        "pel-predicate-{}-{:?}",
        process::id(),
        thread::current().id()
    ));
    fs::create_dir(&dir).unwrap();
    let source = dir.join("main.pel");
    let frame = dir.join("build");
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../lib");
    fs::write(
        &source,
        r#"use tokens: classify;
        fn number(n:usize)->usize ensures result==n {return n;}
        fn valid(n:usize)->bool {return n==2;}
        fn main()->error {
            if valid(number(classify("Save"))) {return 0;}
            return 1;
        }"#,
    )
    .unwrap();
    fs::write(dir.join("tokens.pel"), TOKENS).unwrap();
    for keep in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_pel-compiler"));
        command
            .arg("watch-build")
            .arg(&source)
            .arg(&library)
            .arg("macos")
            .arg(&frame);
        if keep {
            command.args(["--keep-call", "tokens.same"]);
        }
        let mut child = command
            .args([
                "--claim-result",
                "tokens.same",
                "--claim",
                "main.number",
                "--claim",
                "tokens.same",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"?").unwrap();
        let output = child.wait_with_output().unwrap();
        let listing = String::from_utf8(output.stdout).unwrap();
        assert!(
            output.status.success() && listing.starts_with("built "),
            "{listing}"
        );
        assert!(listing.contains("local\tpel_local.same\ttokens.same\tpel_local_same\n"));
        let count = if keep { 3 } else { 0 };
        assert!(listing.contains(&format!("branches\tpel_local.same\t{count}\n")));
        assert_eq!(listing.contains("inline\tpel_local.same\n"), !keep);
        assert!(listing.contains("\tmain.valid\t"));
        assert!(fs::read_to_string(frame.join("claim-1.peli"))
            .unwrap()
            .contains("fn pel_local_number("));
        assert!(!frame.join("claim-2.peli").exists());
        let error = fs::read_to_string(frame.join("claim-2.error")).unwrap();
        assert!(error.contains("tokens.same"), "{error}");
        assert!(!frame.join("claim-0.error").exists());
        assert!(error.contains("no independent declaration"), "{error}");
        let exact = fs::read_to_string(frame.join("claim-0.peli")).unwrap();
        assert!(exact.contains("fn pel_local_same(a: &[u8], b: &[u8]) -> bool"));
        fs::remove_dir_all(&frame).unwrap();
    }
    fs::remove_dir_all(&dir).unwrap();
}
