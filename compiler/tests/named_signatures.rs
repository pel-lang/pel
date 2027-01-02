pub mod support;

use pel_compiler::{
    arm64::{self, Options},
    build, parse,
    workspace::{Session, Workspace},
};

fn reject(source: &str, reason: &str) {
    let error = build(source).expect_err(source);
    assert!(error.contains(reason), "{error}, expected {reason}");
}

#[test]
fn static_and_stored_callbacks_match_inline_signatures() {
    let named = include_str!("named_signatures.pel");
    let inline = &named[named.find("struct Total").unwrap()..];
    let inline = inline
        .replace("Convert[u8, usize]", "fn(u8) -> usize")
        .replace("Step[S, E]", "fn(&mut S, E) -> error with io")
        .replace("Step[Total, u8]", "fn(&mut Total, u8) -> error with io");
    let module = build(named).unwrap();
    let expanded = build(&inline).unwrap();
    let options = Options {
        entry: Some("main"),
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for make in [arm64::compile, arm64::compile_without_search] {
        let actual = make(&module, &options).unwrap();
        let expected = make(&expanded, &options).unwrap();
        assert_eq!(actual.encode(options.linux), expected.encode(options.linux));
        support::run(&actual, "");
    }
}

#[test]
fn operation_bounds_and_selected_effects_stay_distinct() {
    let source = "
        type Write[D] = fn(&mut D, &[u8]) -> (usize, error) with io;
        fn put[S, writer: Write[S]](sink: &mut S) -> error with writer {
            let n = writer(sink, \"data\")?;
            return 0;
        }
        fn send(n: &mut usize, data: &[u8]) -> (usize, error) {
            n = n + data.len();
            return (data.len(), 0);
        }
        fn main() -> error { let mut n = 0; return put[fn send](n); }";
    build(source).unwrap();
    let io = source.replace("error) {", "error) with io {");
    reject(&io, "needs Io effects");
    let allowed = io.replace("main() -> error", "main() -> error with io");
    build(&allowed).unwrap();
    reject(
        &allowed.replace("with io;", "with alloc;"),
        "incompatible effects",
    );
    reject(&source.replace("&mut D", "&D"), "input types");
    reject(
        &source.replace("(usize, error) with io;", "error with io;"),
        "result type",
    );
}

#[test]
fn names_are_checked_even_when_the_operation_is_unused() {
    for (source, reason) in [
        ("type A = fn(); type A = fn();", "repeated signature"),
        ("type A = fn(); struct A { n: usize }", "repeated signature"),
        ("type A = fn(); fn A() {}", "conflicting signature"),
        (
            "type A = fn(); const A: usize = 1;",
            "conflicting signature",
        ),
        ("type A = fn(A);", "recursive function signature"),
        ("type A = A;", "recursive function signature"),
        (
            "type A[X] = B[X]; type B[X] = A[X];",
            "recursive function signature",
        ),
        ("type A = usize;", "named function signature"),
        (
            "type A = fn() -> B; type B = fn(A);",
            "recursive function signature",
        ),
        (
            "type A[X] = fn(A[Buffer[X]]);",
            "recursive function signature",
        ),
        ("type A[X, X] = fn(X);", "distinct type parameter"),
        (
            "type A[X] = fn(X); fn f[g: A]() {}",
            "expects 1 type argument",
        ),
        (
            "type A = fn(); fn f(x: A[u8]) {}",
            "expects 0 type arguments",
        ),
        ("type A = fn() with task;", "fixed effect"),
        ("type A = fn() with io + alloc;", "single fixed effect"),
        ("seal { type A = fn(); }", "module scope"),
        ("fn f[action: Missing]() {}", "named function signature"),
        ("type A = fn(X); fn f[X, op: A]() {}", "element type"),
    ] {
        reject(source, reason);
    }
    parse::complete_file("type A[X] = fn(&mut X);").unwrap();
    assert!(parse::complete_file("type A = fn()").is_err());
    let chain = (0..130)
        .map(|i| format!("type Item{i} = Item{};", i + 1))
        .collect::<String>();
    reject(
        &format!("{chain} type Item130 = fn();"),
        "signature is too large",
    );
    let nested = (0..24).fold("usize".to_owned(), |ty, _| format!("Pair[{ty}]"));
    reject(
        &format!("type Pair[X] = fn(X, X); fn use_pair(p: {nested}) {{}}"),
        "signature is too large",
    );
}

#[test]
fn function_values_keep_exact_effects_and_loan_origins() {
    let source = "
        type Pick[T] = fn(&[T], &[T]) -> &[T];
        fn first(x: &[u8], y: &[u8]) -> &[u8] { return x; }
        fn choose() -> Pick[u8] { return fn first; }
        fn keep(x: &mut [u8], y: &mut [u8]) -> u8 {
            let op: Pick[u8] = choose();
            let view = op(x, y);
            y[0] = 9;
            return view[0];
        }";
    build(source).unwrap();
    reject(&source.replace("return x;", "return y;"), "conflict");
    reject(
        &source.replace("-> &[T];", "-> &[T] with io;"),
        "no function value has the requested signature",
    );
    reject(
        "type Task = fn() with io; fn pure() {} fn run() { let action: Task = fn pure; }",
        "incompatible record",
    );
    reject(
        "type Do = fn(); pub fn main_task(action: Do) {}",
        "public ABI",
    );
}

#[test]
fn shared_signatures_follow_imports_and_edits() {
    let api = "
        use payloads: Event;
        type Action[S, T] = fn(&mut S, T) -> error with io;
        type Receive[S] = Action[S, Event];";
    let client = "
        use api: Receive as Handler;
        use payloads: Event as Item;
        fn apply[S, act: Handler[S]](s: &mut S, item: Item) -> error with act {
            return act(s, item);
        }
        fn save(n: &mut usize, item: Item) -> error with io { n = item.value; return 0; }
        fn main() -> error with io {
            let mut n = 0;
            return apply[fn save](n, Item { value: 3 });
        }";
    let mut workspace = Workspace::default();
    for (name, text) in [
        ("payloads", "struct Event { value: usize }"),
        ("api", api),
        ("client", client),
    ] {
        workspace.set(workspace.revision(), name, text).unwrap();
    }
    let snapshot = workspace.snapshot("client", "main").unwrap();
    let names: Vec<_> = snapshot
        .declarations()
        .iter()
        .filter(|d| d.signature)
        .map(|d| d.name.as_str())
        .collect();
    assert_eq!(names, ["Action", "Receive"]);
    let mut session = Session::default();
    session.analyze(&mut workspace, "client", "main").unwrap();
    let at = api.find("io;").unwrap();
    workspace
        .edit(workspace.revision(), "api", at..at + 2, "alloc")
        .unwrap();
    let issue = session
        .analyze(&mut workspace, "client", "main")
        .unwrap_err();
    assert!(issue.contains("incompatible effects"), "{issue}");
    assert!(session.program(&workspace, "client", "main").is_none());
    workspace
        .edit(workspace.revision(), "api", at..at + 5, "io")
        .unwrap();
    session.analyze(&mut workspace, "client", "main").unwrap();
    let active = session.program(&workspace, "client", "main").unwrap();
    let original = snapshot.compile(false).unwrap();
    assert_eq!(
        arm64::emit(active, &Options::default()),
        arm64::emit(&original, &Options::default())
    );
}

#[test]
fn imported_signatures_use_their_defining_module() {
    let mut workspace = Workspace::default();
    for (name, text) in [
        (
            "left",
            "struct Item { n: usize } type Op = fn(Item) -> usize;",
        ),
        (
            "right",
            "struct Item { n: usize } type Op = fn(Item) -> usize;",
        ),
        (
            "client",
            "
            use left: Item as A, Op as Left;
            use right: Item as B, Op as Right;
            fn a(x: A) -> usize { return x.n; }
            fn b(x: B) -> usize { return x.n; }
            fn check[f: Left, g: Right]() {}
            fn main() { check[fn a, fn b](); }",
        ),
    ] {
        workspace.set(workspace.revision(), name, text).unwrap();
    }
    let request = workspace.snapshot("client", "main").unwrap();
    request.compile(false).unwrap();
    reject(
        &request.source().replace("fn a, fn b", "fn b, fn a"),
        "input types",
    );
    workspace
        .set(
            workspace.revision(),
            "client",
            "
        use left: Op;
        use right: Op;
        fn main() { let action: Op = 0; }",
        )
        .unwrap();
    let reason = workspace.snapshot("client", "main").unwrap_err();
    assert!(reason.contains("ambiguous 'Op'"), "{reason}");
}

#[test]
fn scopes_and_generic_borrows_use_the_same_rules_as_inline_types() {
    let source = "
        type Acquire[R] = fn() -> (R, error);
        affine struct Guard { n: usize }
        fn close(g: &mut Guard) -> error { return 0; }
        fn start() -> (Guard, error) finally close { return (Guard { n: 5 }, 0); }
        fn run[enter: scoped Acquire[Guard]]() -> error {
            using g = enter()?;
            return 0;
        }
        fn main() -> error { return run[fn start](); }";
    build(source).unwrap();
    reject(
        &source.replace("scoped ", ""),
        "incompatible scoped lifetime",
    );
    let source = "
        type Inspect[D] = fn(&D) -> usize;
        fn length(data: &[u8]) -> usize { return data.len(); }
        fn measure[get: Inspect[Buffer[u8]]](data: &[u8]) -> usize { return get(data); }
        fn run() -> usize { return measure[fn length](\"abc\"); }";
    build(source).unwrap();
    reject(
        &source.replace("Inspect[Buffer[u8]]", "Inspect[&[u8]]"),
        "borrowed type parameter",
    );
}

#[test]
fn returning_a_function_keeps_the_two_effects_separate() {
    let source = "
        fn select() -> Handler with alloc { return fn send; }
        fn copy() -> (Handler) with alloc { return select(); }
        fn send() -> error with io { return 0; }
        type Handler = fn() -> error with io;
        fn main() -> error with io { let op = copy(); return op(); }";
    build(source).unwrap();
    reject(
        &source.replace("main() -> error with io", "main() -> error with alloc"),
        "needs Io effects",
    );
    reject(
        &source.replace("(Handler) with alloc", "(Handler)"),
        "needs Alloc effects",
    );
}
