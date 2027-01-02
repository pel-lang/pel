pub mod support;

use pel_compiler::{
    arm64::{self, Options},
    build,
    workspace::{Session, Workspace},
};

const PROGRAM: &str = include_str!("composition.pel");

fn reject(source: &str, reason: &str) {
    let error = build(source).expect_err(source);
    assert!(error.contains(reason), "{error}, expected {reason}");
}

#[test]
fn nested_and_forwarded_targets_keep_their_order_and_share_instances() {
    let module = build(PROGRAM).unwrap();
    let mut repeats: Vec<_> = module
        .graphs
        .iter()
        .filter_map(|g| {
            g.symbol()
                .strip_prefix("pel_local.repeat.64.fn.pipe.64.fn.")
        })
        .collect();
    repeats.sort_unstable();
    assert_eq!(
        repeats,
        [
            "double.fn.increment",
            "double.fn.pipe.64.fn.increment.fn.double",
            "increment.fn.double",
        ]
    );
    let options = Options {
        entry: Some("main"),
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for make in [arm64::compile, arm64::compile_without_search] {
        support::run(&make(&module, &options).unwrap(), "");
    }
}

#[test]
fn each_nested_selection_has_its_own_inference_variables() {
    let source = "
        fn id[T](x: T) -> T { return x; }
        fn apply[T, op: fn(T) -> T](x: T) -> T { return op(x); }
        fn pair[A, B, f: fn(A) -> A, g: fn(B) -> B](x: A, y: B) -> usize {
            return f(x) + g(y);
        }
        pub fn run(x: u8, y: u32) -> usize {
            return pair[fn apply[fn id], fn apply[fn id]](x, y);
        }";
    let explicit = source.replace(
        "pair[fn apply[fn id], fn apply[fn id]]",
        "pair[u8, u32, fn apply[u8, fn id[u8]], fn apply[u32, fn id[u32]]]",
    );
    let inferred = build(source).unwrap();
    assert_eq!(inferred.info(), build(&explicit).unwrap().info());
    reject(
        &source.replace("fn id[T]", "fn id[T, U]"),
        "cannot infer type argument 2 of 'id'",
    );
    reject(
        &source.replace("fn id], fn apply", "fn id[u32]], fn apply"),
        "conflicting types",
    );
}

#[test]
fn unused_nested_targets_still_require_concrete_compatible_signatures() {
    let base = "
        fn unused[T, op: fn(T) -> T](x: T) -> T { return x; }
        fn skip[op: fn(u8) -> u8]() {}
        fn main() { skip[fn unused[u8, fn leaf]](); }";
    for (leaf, reason) in [
        (
            "fn leaf(x: u16) -> u8 { return 0; }",
            "incompatible input types",
        ),
        (
            "fn leaf(x: u8) -> u16 { return 0; }",
            "incompatible result type",
        ),
        (
            "fn leaf(x: u8) -> (u8, error) { return (x, 0); }",
            "incompatible result type",
        ),
        (
            "fn leaf(x: u8) -> u8 with io { return x; }",
            "incompatible effects",
        ),
        (
            "seal { private fn leaf(x: u8) -> u8 { return x; } }",
            "private to its seal",
        ),
        ("", "unknown operation 'leaf'"),
    ] {
        reject(&format!("{leaf}{base}"), reason);
    }
    let source = format!("fn leaf(x: u8) -> u8 {{ return x; }}{base}");
    build(&source).unwrap();
    for (inner, reason) in [
        ("unused[u8]", "expects 1 operation argument, got 0"),
        (
            "unused[u8, fn leaf, fn leaf]",
            "expects 1 operation argument, got 2",
        ),
        ("unused[fn leaf, u8]", "expected a function argument"),
        (
            "unused[u8, fn leaf[fn leaf]]",
            "expects 0 operation arguments, got 1",
        ),
    ] {
        reject(&source.replace("unused[u8, fn leaf]", inner), reason);
    }
    reject(
        &PROGRAM.replace("fn start, fn finish", "fn start[fn finish], fn finish"),
        "already specialized",
    );
    reject(
        &format!("{source} fn bad() {{ let value = fn unused[u8, fn leaf]; }}"),
        "only type arguments",
    );
}

#[test]
fn recursion_can_reuse_a_closed_selection_but_cannot_keep_wrapping_a_slot() {
    let source = "
        fn zero() -> usize { return 0; }
        fn wrap[f: fn() -> usize]() -> usize { return f(); }
        fn left[f: fn() -> usize](n: usize) -> usize {
            if n == 0 { return f(); }
            return right[fn wrap[fn zero]](n - 1);
        }
        fn right[g: fn() -> usize](n: usize) -> usize {
            return left[fn g](n);
        }
        pub fn run() -> usize { return left[fn zero](2); }";
    build(source).unwrap();
    let growing = source.replace("wrap[fn zero]", "wrap[fn f]");
    reject(&growing, "operation arguments grow on a recursive path");
    reject(
        &growing.replace("right[fn wrap[fn f]]", "left[fn wrap[fn wrap[fn f]]]"),
        "operation arguments grow on a recursive path",
    );
    let nested = |depth| format!("{}zero{}", "wrap[fn ".repeat(depth), "]".repeat(depth));
    build(&source.replace("wrap[fn zero]", &nested(80))).unwrap();
    reject(
        &source.replace("wrap[fn zero]", &nested(100)),
        "arguments too deep",
    );
}

#[test]
fn nested_arguments_cannot_carry_a_local_brand_back_to_its_creator() {
    let source = "
        seal {
            struct Token[B] { value: usize }
            generative fn issue[B]() -> Token[B] { return Token[B] { value: 0 }; }
        }
        fn zero[T]() -> usize { return 0; }
        fn call[f: fn() -> usize]() -> usize { return f(); }
        fn again[f: fn() -> usize]() -> usize {
            let token = brand B in issue();
            return again[fn call[fn zero[B]]]();
        }
        pub fn start() -> usize { return again[fn zero[u8]](); }";
    reject(source, "cannot pass a local brand back into 'again'");
    build(&source.replace("zero[B]", "zero[u8]")).unwrap();
    reject(
        &source.replace("zero[B]", "issue[B]"),
        "expected a concrete operation",
    );
}

#[test]
fn scoped_cleanup_uses_the_selected_operation() {
    let source = "
        affine struct Guard { id: usize }
        fn close(g: &mut Guard) -> error { return 0; }
        fn finish[release: fn(&mut Guard) -> error](g: &mut Guard) -> error {
            return release(g);
        }
        fn enter() -> (Guard, error) finally finish[fn finish[fn close]] {
            return (Guard { id: 1 }, 0);
        }
        fn main() -> error { using guard = enter()?; return 0; }";
    build(source).unwrap();
    reject(
        &source.replace("error { return 0; }", "error with io { return 0; }"),
        "incompatible effects",
    );
}

#[test]
fn private_names_are_checked_in_the_scope_that_selects_them() {
    let source = "
        fn call[f: fn() -> usize]() -> usize { return f(); }
        seal {
            private fn hidden() -> usize { return 7; }
            fn start() -> usize { return call[fn call[fn hidden]](); }
        }
        pub fn run() -> usize { return start(); }";
    build(source).unwrap();
    reject(
        &source.replace("return start();", "return call[fn call[fn hidden]]();"),
        "private to its seal",
    );
}

#[test]
fn edits_to_nested_aliases_reselect_the_leaf_and_all_callers() {
    let mut workspace = Workspace::default();
    let client = "
        use ops: apply as run;
        use one: step as next;
        use two: step as other;
        pub fn entry(n: usize) -> usize {
            return run[fn run[fn next]](n) * 10 + run[fn run[fn other]](n);
        }";
    for (module, text) in [
        (
            "ops",
            "fn apply[T, f: fn(T) -> T](x: T) -> T { return f(x); }",
        ),
        ("one", "fn step(x: usize) -> usize { return x + 1; }"),
        ("two", "fn step(x: usize) -> usize { return x + 2; }"),
        ("app", client),
    ] {
        workspace.set(workspace.revision(), module, text).unwrap();
    }
    let mut session = Session::default();
    let mut emit = |workspace: &mut Workspace| {
        session.analyze(workspace, "app", "entry").unwrap();
        let live = session.program(workspace, "app", "entry").unwrap();
        let fresh = workspace
            .snapshot("app", "entry")
            .unwrap()
            .compile(false)
            .unwrap();
        let generated = arm64::emit(live, &Options::default());
        assert_eq!(generated, arm64::emit(&fresh, &Options::default()));
        generated
    };
    let original = emit(&mut workspace);
    let before = "next]](n) * 10 + run[fn run[fn other";
    let after = "other]](n) * 10 + run[fn run[fn next";
    let i = client.find(before).unwrap();
    workspace
        .edit(workspace.revision(), "app", i..i + before.len(), after)
        .unwrap();
    assert_ne!(original, emit(&mut workspace));
}
