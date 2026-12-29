use pel_core::parse::{module, Launch};

struct Session<'a> {
    index: module::Imports<'a>,
    launch: Launch,
}

impl<'a> Session<'a> {
    fn new(files: &[&'a str]) -> Self {
        Self {
            index: module::Imports::new(files),
            launch: Launch::default(),
        }
    }

    fn compare(&mut self, src: &str, name: &str, used: &[&str]) -> Result<String, String> {
        let selected = self.launch.select(&self.index, src, name, used);
        assert_eq!(selected, module::select(src, name, used), "{name} {src}");
        selected
    }
}

#[test]
fn edits_follow_transitive_imports_and_qualified_names() {
    let root = "use left; use right;
        pub fn run(n: usize) -> usize {
            let a = one(n);
            let b = two(n);
            return a + b + 11;
        }";
    let left = "use shared;
        const KEY: usize = 2;
        fn one(n: usize) -> usize { return add(n, KEY) + 23; }";
    let right = "use shared;
        const KEY: usize = 3;
        fn two(n: usize) -> usize { return add(n, KEY) + 23; }";
    let shared = "fn add(n: usize, x: usize) -> usize { return n + x + 23; }";
    let base = [left, shared, right];
    let mut session = Session::new(&base);
    let original = session.compare(root, "run", &base).unwrap();
    for (word, other) in [("0", "45"), ("65536", "3"), ("0xFFFF", "124_321")] {
        let a = left.replace("23", word);
        let b = right.replace("23", other);
        let c = shared.replace("+ x + 23", "+   x + 8");
        let changed = root.replace("11", "1");
        let text = session.compare(&changed, "run", &[&a, &c, &b]).unwrap();
        assert!(text.contains(&format!("KEY_in_left) + {word}")));
        assert!(text.contains(&format!("KEY_in_right) + {other}")));
        assert!(text.contains("n +   x + 8"));
        assert!(text.contains("a + b + 1;"));
        assert_eq!(session.compare(root, "run", &base).unwrap(), original);
    }
}

#[test]
fn readability_includes_unused_code_after_success_and_failure() {
    let source = "fn word() -> usize { return b\"data\"; }
        pub fn run() -> usize { return word(); }
        fn spare() -> usize { return b\"idle\"; }";
    let mut session = Session::new(&[]);
    let original = session.compare(source, "run", &[]).unwrap();
    for old in ["data", "idle"] {
        for wrong in ["123456789", "", "\\xZZ", "bad\\z", "\\"] {
            let edit = source.replace(old, wrong);
            session.compare(&edit, "run", &[]).unwrap_err();
            assert_eq!(session.compare(source, "run", &[]).unwrap(), original);
        }
    }
    let idle = source.replace("idle", "unused");
    assert_eq!(session.compare(&idle, "run", &[]).unwrap(), original);
    let next = idle.replace("data", "hello");
    assert!(session
        .compare(&next, "run", &[])
        .unwrap()
        .contains("hello"));
    session.compare(&next, "spare", &[]).unwrap();
    session.compare(&next, "absent", &[]).unwrap_err();
    assert_eq!(session.compare(source, "run", &[]).unwrap(), original);
}

#[test]
fn changed_imports_and_shadowing_rebuild_the_projection() {
    let parts = [
        "fn part() -> usize { return 18; }",
        "fn part() -> usize { return 34; }",
    ];
    let mut session = Session::new(&parts);
    let src = "use red; use blue: part;
        pub fn run(n: usize) -> usize { let n = n + 1; return part() + n; }";
    let first = session.compare(src, "run", &parts).unwrap();
    assert!(first.contains("return 34;"));
    let flip = src.replace("red; use blue: part", "red: part; use blue");
    let next = session.compare(&flip, "run", &parts).unwrap();
    assert!(next.contains("return 18;"));
    let extra = format!("{flip}\nfn idle(n_2: usize) -> usize {{ return n_2; }}");
    session.compare(&extra, "run", &parts).unwrap();
    for invalid in [
        src.replace("blue: part", "blue"),
        src.replace("blue: part", "blue: absent"),
        src.replace("let n = n + 1;", "let n = n + ;"),
        src.replace("n + 1", "n + 18446744073709551616"),
        format!("{src}\nfn broken() -> usize {{ return ; }}"),
    ] {
        session.compare(&invalid, "run", &parts).unwrap_err();
    }
    session.compare(src, "run", &parts[..1]).unwrap_err();
    session
        .compare(src, "run", &["fn oops(", parts[1]])
        .unwrap_err();
    assert_eq!(session.compare(src, "run", &parts).unwrap(), first);
}

#[test]
fn generic_expansion_keeps_current_instances_and_line_origins() {
    let lib = "fn id[T](x: T) -> T { return x; }
        fn tag(s: &[u8]) -> usize { if s == b\"go\" { return 1; } return 0; }";
    let src = "use values;
        pub fn run(s: &[u8]) -> usize {
            let n = tag(s);
            return id[usize](n) + 11;
        }";
    let mut session = Session::new(&[lib]);
    let start = session.compare(src, "run", &[lib]).unwrap();
    assert!(start.contains("fn id_usize("));
    let changed = lib.replace("go", "longer");
    let text = session.compare(src, "run", &[&changed]).unwrap();
    assert!(text.contains("longer"));
    let moved = format!("\n\n{changed}");
    session
        .compare(&src.replace("11", "42"), "run", &[&moved])
        .unwrap();
    session
        .compare(&src.replace("id[usize]", "id[unknown]"), "run", &[lib])
        .unwrap_err();
    session
        .compare(src, "run", &[&moved.replace("return 1;", "return ;")])
        .unwrap_err();
    assert_eq!(session.compare(src, "run", &[lib]).unwrap(), start);
}
