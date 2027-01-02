pub mod support;

use pel_compiler::{
    arm64::{self, Options},
    build,
    tree::Effects,
    workspace::{Session, Workspace},
};

fn reject(source: &str, reason: &str) {
    let error = build(source).expect_err(source);
    assert!(error.contains(reason), "{error}, expected {reason}");
}

#[test]
fn nested_and_forwarded_operations_use_the_selected_declaration() {
    let source = "
        fn quiet() -> error { return 0; }
        fn reserve() -> error with alloc { return 0; }
        fn send() -> error with io { return 0; }
        fn relay[f: fn() -> error with io]() -> error with f { return f(); }
        fn apply[g: fn() -> error with io]() -> error with g {
            return relay[fn relay[fn g]]();
        }
        fn pure() -> error { return apply[fn quiet](); }
        fn allocate_only() -> error with alloc { return apply[fn reserve](); }
        fn output() -> error with io { return apply[fn send](); }";
    let module = build(source).unwrap();
    for (name, expected) in [
        ("quiet", Effects::Pure),
        ("reserve", Effects::Alloc),
        ("send", Effects::Io),
    ] {
        for callee in ["relay", "relay.fn.relay", "apply"] {
            let target = format!("pel_local.{callee}.fn.{name}");
            let graph = module.graphs.iter().find(|g| g.symbol() == target).unwrap();
            assert_eq!(graph.sig.effects, expected, "{target}");
        }
    }
    reject(
        &source.replace("apply[fn quiet]", "apply[fn send]"),
        "needs Io effects",
    );
    reject(
        &source.replace("apply[fn quiet]", "apply[fn reserve]"),
        "needs Alloc effects",
    );
    reject(
        &source.replace("apply[fn reserve]", "apply[fn send]"),
        "needs Io effects",
    );
}

#[test]
fn joins_include_fixed_effects_and_check_every_recursive_call() {
    let source = "
        fn quiet() -> error { return 0; }
        fn send() -> error with io { return 0; }
        fn buffered[step: fn() -> error with io]() -> error with alloc + step {
            let data = allocate[u8](1)?;
            return step();
        }
        fn cycle[a: fn() -> error with io, b: fn() -> error with io](n: usize)
            -> error with a + b {
            if n == 0 { return a(); }
            return cycle[fn b, fn a](n - 1);
        }
        fn run() -> error with alloc { return buffered[fn quiet](); }
        fn output() -> error with io { return cycle[fn quiet, fn buffered[fn send]](1); }";
    build(source).unwrap();
    build(&source.replace("with alloc + step", "with step + alloc")).unwrap();
    reject(
        &source.replace("with alloc + step", "with step"),
        "needs Alloc effects",
    );
    reject(&source.replace("with a + b", "with a"), "needs Io effects");
    reject(
        &source.replace("with alloc { return buffered", "{ return buffered"),
        "needs Alloc effects",
    );
    reject(
        &source.replace("return step();", "let n = write(1, data)?; return step();"),
        "needs Io effects",
    );
}

#[test]
fn parallel_workers_keep_the_effect_of_their_selected_operations() {
    let source = "
        fn quiet(n: usize) -> error { return 0; }
        fn send(n: usize) -> error with io { return 0; }
        fn work[step: fn(usize) -> error with io](n: usize) -> error with step {
            return step(n);
        }
        fn both[step: fn(usize) -> error with io]() -> error with alloc + step {
            return parallel(work[fn step](1), work[fn step](2));
        }
        fn run() -> error with alloc { return both[fn quiet](); }
        fn output() -> error with io { return both[fn send](); }";
    let module = build(source).unwrap();
    let mut pairs: Vec<_> = module
        .graphs
        .iter()
        .filter(|g| g.parallel_workers().is_some())
        .map(|g| g.parallel_io())
        .collect();
    pairs.sort_unstable();
    assert_eq!(pairs, [false, true]);
    reject(
        &source.replace("with alloc + step", "with step"),
        "needs Alloc effects",
    );
    reject(
        &source.replace("with alloc + step", "with alloc"),
        "needs Io effects",
    );
}

#[test]
fn only_named_parameters_propagate_and_all_bounds_still_apply() {
    let source = "
        fn quiet() -> error { return 0; }
        fn send() -> error with io { return 0; }
        fn relay[op: fn() -> error with io]() -> error with op { return op(); }
        fn first[a: fn() -> error with io, b: fn() -> error with io]()
            -> error with a { return a(); }
        fn run() -> error { return first[fn quiet, fn relay[fn send]](); }";
    build(source).unwrap();
    reject(
        &source.replace("with a {", "with a + b {"),
        "needs Io effects",
    );
    reject(
        &source.replace("return a();", "return b();"),
        "needs Io effects",
    );
    reject(
        &source.replace("b: fn() -> error with io", "b: fn() -> error with alloc"),
        "incompatible effects",
    );
    reject(
        &source.replace("op: fn() -> error with io", "op: fn() -> error"),
        "incompatible effects",
    );
}

#[test]
fn cleanup_must_fit_the_specialized_acquisition_and_its_caller() {
    let source = "
        affine struct Guard { id: usize }
        fn close(g: &mut Guard) -> error { return 0; }
        fn finish[release: fn(&mut Guard) -> error with io](g: &mut Guard)
            -> error with release { return release(g); }
        fn enter[stop: fn(&mut Guard) -> error with io]()
            -> (Guard, error) with stop finally finish[fn stop] {
            return (Guard { id: 1 }, 0);
        }
        fn run() -> error { using g = enter[fn close]()?; return 0; }";
    build(source).unwrap();
    let io = source.replace("-> error { return 0; }", "-> error with io { return 0; }");
    reject(&io, "needs Io effects");
    let allowed = io.replace("run() -> error", "run() -> error with io");
    build(&allowed).unwrap();
    reject(
        &allowed.replace("with stop finally", "finally"),
        "compatible finalizer",
    );
}

#[test]
fn effect_names_are_checked_when_the_header_is_parsed() {
    for (source, reason) in [
        (
            "fn unused[f: fn()]() with missing {}",
            "static operation parameter",
        ),
        (
            "fn unused[f: fn()]() with f + {}",
            "static operation parameter",
        ),
        (
            "fn unused[f: fn()](x: fn()) with x {}",
            "static operation parameter",
        ),
        ("fn unused[f: fn(), g: fn() with f]() {}", "fixed effect"),
        ("fn unused[f: fn()](x: fn() with f) {}", "fixed effect"),
        (
            "fn unused[f: fn() with io + alloc]() {}",
            "single fixed effect",
        ),
        (
            "fn unused[alloc: fn()]() {}",
            "cannot name an operation parameter",
        ),
        (
            "fn unused[io: fn()]() {}",
            "cannot name an operation parameter",
        ),
    ] {
        reject(source, reason);
    }
}

#[test]
fn collection_visitors_require_only_their_callbacks_effects() {
    let source = include_str!("visit_effects.pel");
    let compile = |client: &str| {
        let mut workspace = Workspace::default();
        for (module, text) in [
            ("option", include_str!("../../lib/option.pel")),
            ("byte_map", include_str!("../../lib/byte_map.pel")),
            ("result", include_str!("../../lib/result.pel")),
            ("hash_map", include_str!("../../lib/hash_map.pel")),
            ("sequence", include_str!("../../lib/sequence.pel")),
            ("client", client),
        ] {
            workspace.set(workspace.revision(), module, text).unwrap();
        }
        workspace.snapshot("client", "main").unwrap().compile(true)
    };
    let module = compile(source).unwrap();
    let options = Options {
        entry: Some("main"),
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for make in [arm64::compile, arm64::compile_without_search] {
        support::run(&make(&module, &options).unwrap(), "");
    }
    for name in ["count", "copy", "add"] {
        let start = source.find(&format!("fn {name}(")).unwrap();
        let mut modified = source.to_owned();
        let end = start + source[start..].find(" {").unwrap();
        let result = start + source[start..].find("-> error").unwrap();
        modified.replace_range(result..end, "-> error with io");
        let error = compile(&modified).expect_err(name);
        assert!(error.contains("needs Io effects"), "{name}: {error}");
    }
}

#[test]
fn aliases_and_edits_preserve_each_instances_effects() {
    let library = "
        use actions: each as check;
        fn apply[each: fn(usize) -> error with io](n: usize) -> error with each {
            check(n)?;
            return each(n + 1);
        }";
    let app = "
        use library: apply;
        fn quiet(n: usize) -> error { return 0; }
        fn output(n: usize) -> error with io { return 0; }
        fn sum() -> error { return apply[fn quiet](1); }
        fn main() -> error with io { sum()?; return apply[fn output](2); }";
    let mut workspace = Workspace::default();
    for (name, text) in [
        ("actions", "pub fn each(n: usize) -> error { return 0; }"),
        ("library", library),
        ("app", app),
    ] {
        workspace.set(workspace.revision(), name, text).unwrap();
    }
    let mut session = Session::default();
    let snapshot = workspace.snapshot("app", "main").unwrap();
    assert!(snapshot.source().contains("with each_"));
    session.analyze(&mut workspace, "app", "main").unwrap();
    let at = library.find("n + 1").unwrap();
    workspace
        .edit(workspace.revision(), "library", at..at + 5, "n + 2")
        .unwrap();
    let update = session.analyze(&mut workspace, "app", "main").unwrap();
    assert!(!update.rebuilt);
    assert_eq!(update.changed.len(), 2);
    let active = session.program(&workspace, "app", "main").unwrap();
    let fresh = workspace
        .snapshot("app", "main")
        .unwrap()
        .compile(false)
        .unwrap();
    assert_eq!(
        arm64::emit(active, &Options::default()),
        arm64::emit(&fresh, &Options::default())
    );
    for changed in [
        app.replace(
            "quiet(n: usize) -> error",
            "quiet(n: usize) -> error with io",
        ),
        app.to_owned(),
    ] {
        workspace
            .set(workspace.revision(), "app", &changed)
            .unwrap();
        let updated = session.analyze(&mut workspace, "app", "main");
        let current = workspace.snapshot("app", "main").unwrap().compile(false);
        if changed == app {
            updated.unwrap();
            current.unwrap();
        } else {
            let error = updated.unwrap_err();
            assert!(error.contains("needs Io effects"));
            assert_eq!(error, current.unwrap_err());
            assert!(session.program(&workspace, "app", "main").is_none());
        }
    }
}
