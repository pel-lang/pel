use pel_compiler::workspace::{server, Analyzer, Workspace};

const LIB: &str =
    "fn lesser(x:usize,y:usize)->usize ensures result<=y { if x<y{return x;}return y;}";
const ROOT:&str="use numbers: lesser;\npub fn root(a:usize,b:usize)->usize ensures result<=b {return lesser(a,b);}";

#[test]
fn proves_nothing_about_a_later_snapshot() {
    let mut store = Workspace::default();
    store.set(0, "main", ROOT).unwrap();
    store.set(1, "numbers", LIB).unwrap();
    let before = store.snapshot("main", "root").unwrap();
    assert_eq!(before.revision(), 2);
    let request = before.clone();
    let worker = std::thread::spawn(move || Analyzer::new(2).check(request));
    let at = LIB.find("return y").unwrap() + 7;
    assert!(store.edit(1, "numbers", at..at + 1, "0").is_err());
    assert!(store.current(&before));
    let count = store.edit(2, "numbers", at..at + 1, "true").unwrap();
    assert_eq!(count.reindexed, 1);
    let old = worker.join().unwrap();
    assert!(old.result.is_ok());
    assert!(!store.current(&old.request));
    let mut checker = Analyzer::new(2);
    let bad = checker.check(store.snapshot("main", "root").unwrap());
    assert!(bad.result.is_err());
    store.set(3, "numbers", LIB).unwrap();
    let live = store.snapshot("main", "root").unwrap();
    assert!(before.same_inputs(&live));
    assert!(!store.current(&before));
    assert!(store.current(&live));
    assert!(checker.check(live).result.is_ok());
    assert!(!Workspace::default().current(&before));
}

#[test]
fn cached_units_require_the_actual_declarations() {
    let mut store = Workspace::default();
    let mut analyzer = Analyzer::new(2);
    store.set(0, "numbers", LIB).unwrap();
    store.set(1, "entry", ROOT).unwrap();
    let one = store.snapshot("entry", "root").unwrap();
    let first = analyzer.check(one.clone());
    assert!(first.result.is_ok() && !first.reused);
    let unused = "fn unused()->usize{return true;}\n";
    let wider = format!("{unused}{LIB}");
    store.set(2, "numbers", &wider).unwrap();
    let two = store.snapshot("entry", "root").unwrap();
    assert_eq!(two.declarations()[0].offset, unused.len());
    assert!(one.same_inputs(&two));
    assert!(analyzer.check(two).reused);
    let contract = wider.replace("result<=y", "result<=x");
    store.set(3, "numbers", &contract).unwrap();
    let updated = store.snapshot("entry", "root").unwrap();
    assert!(!one.same_inputs(&updated));
    assert!(!analyzer.check(updated).reused);
    let changed = contract.replace("return y", "return 0");
    store.set(4, "numbers", &changed).unwrap();
    assert!(
        !analyzer
            .check(store.snapshot("entry", "root").unwrap())
            .reused
    );
    assert!(!analyzer.check(one).reused);
    store.set(5, "numbers", unused).unwrap();
    assert!(store.snapshot("entry", "root").is_err());
    store.remove(6, "numbers").unwrap();
    assert!(store.snapshot("entry", "root").is_err());
    store.set(7, "numbers", "fn lesser(){").unwrap();
    assert!(store.snapshot("entry", "root").is_err());
    store.set(8, "numbers", LIB).unwrap();
    assert!(analyzer
        .check(store.snapshot("entry", "root").unwrap())
        .result
        .is_ok());
}

#[test]
fn resolve_again_even_if_the_byte_sequence_is_identical() {
    let mut store = Workspace::default();
    store.set(0, "entry", ROOT).unwrap();
    store.set(1, "numbers", LIB).unwrap();
    store.set(2, "other", LIB).unwrap();
    let a = store.snapshot("entry", "root").unwrap();
    store
        .set(3, "entry", &ROOT.replace("numbers", "other"))
        .unwrap();
    let b = store.snapshot("entry", "root").unwrap();
    assert_eq!(a.source(), b.source());
    assert!(!a.same_inputs(&b));
    store
        .set(4, "entry", &format!("use other;\n{ROOT}"))
        .unwrap();
    assert!(store
        .snapshot("entry", "root")
        .unwrap_err()
        .contains("ambiguous"));
}

#[test]
fn a_layout_or_generic_body_edit_reaches_each_user() {
    let vecs = include_str!("../programs/vector.pel");
    let seq = include_str!("../programs/sequence.pel");
    let groups = include_str!("../programs/groups.pel");
    let sort = concat!(
        include_str!("../programs/stable.pel"),
        "\n",
        include_str!("../programs/bytes.pel"),
        "\n",
        include_str!("../programs/sort.pel")
    );
    let mut store = Workspace::default();
    let mut engine = Analyzer::new(8);
    store.set(0, "storage", vecs).unwrap();
    store
        .set(1, "seq", &format!("use storage;\n{seq}"))
        .unwrap();
    store
        .set(2, "tables", &format!("use storage;\nuse seq;\n{groups}"))
        .unwrap();
    store
        .set(3, "order", &format!("use storage;\n{sort}"))
        .unwrap();
    let users = [
        ("tables", "groups"),
        ("order", "sort_all"),
        ("order", "sort_unique"),
    ];
    for (module, symbol) in users {
        let query = store.snapshot(module, symbol).unwrap();
        let checked = engine.check(query.clone());
        checked.result.as_ref().as_ref().unwrap();
        assert!(query
            .declarations()
            .iter()
            .any(|b| b.record && b.name == "Vector"));
        assert!(engine.check(query).reused);
    }
    let layout = vecs.replacen("count: usize", "count: bool", 1);
    assert_ne!(vecs, layout);
    store.set(4, "storage", &layout).unwrap();
    for (module, symbol) in users {
        let reply = engine.check(store.snapshot(module, symbol).unwrap());
        assert!(!reply.reused && reply.result.is_err());
    }
    let grow = vecs.replace("allocate[T](0)", "allocate[T](1)");
    store.set(5, "storage", &grow).unwrap();
    for (module, symbol) in users {
        let reply = engine.check(store.snapshot(module, symbol).unwrap());
        assert!(!reply.reused && reply.result.is_ok());
    }
}

#[test]
fn selection_uses_an_iterative_walk_for_deep_and_cyclic_imports() {
    let mut world = Workspace::default();
    let n = 2048;
    for at in 0..n {
        let next = (at + 1) % n;
        let body = format!("use f{next}; fn g{at}()->usize{{return g{next}();}}");
        world.set(at, &format!("f{at}"), &body).unwrap();
    }
    let s = world.snapshot("f0", "g0").unwrap();
    assert_eq!(s.declarations().len(), n as usize);
    assert_eq!(s.entry().name, "g0");
}

#[test]
fn confirmation_is_one_shot_and_bound_to_the_latest_request() {
    let a = "pub fn a()->usize{return 13;}";
    let b = "pub fn b()->usize{return 76;}";
    let mut input = format!("set 0 lib {}\n{a}{b}", a.len() + b.len());
    input.push_str("check 1 lib a\ncheck 1 lib b\nconfirm 1\nconfirm 2\nconfirm 2\n");
    input.push_str("check 1 lib a\norigins 3\n");
    let start = a.find("13").unwrap();
    let end = start + 2;
    input.push_str(&format!(
        "edit 1 lib {start} {end} 2\n18confirm 3\ncheck 2 lib a\n"
    ));
    input.push_str(&format!("edit 1 lib {start} {end} 2\n78confirm 4\n"));
    input.push_str("select 2 lib a\nselect 2 lib absent\nconfirm 5\nquit\n");
    let mut output = Vec::new();
    server::serve(input.as_bytes(), &mut output).unwrap();
    let lines = String::from_utf8(output).unwrap();
    assert!(lines.contains("stale 1\ncurrent 1 2\nstale 1\n"));
    assert!(lines.contains("ready 1 3 reused"));
    assert!(lines.contains("origins 1 1\nfunction lib a 0"));
    assert!(lines.contains("stale 2\nready 2 4 checked"));
    assert!(lines.contains("return 18;"));
    assert!(lines.contains("stale base revisioncurrent 2 4\n"));
    assert!(lines.ends_with("stale 2\n"));
}
