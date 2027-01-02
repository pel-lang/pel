pub mod support;

use pel_compiler::{
    arm64::{self, Options},
    build,
    workspace::{Session, Workspace},
};

#[test]
fn contextual_and_explicit_constructors_produce_the_same_instructions() {
    let short = include_str!("constructors.pel");
    let long = short
        .replace("Sample::missing", "Sample[&T]::missing")
        .replace("Sample::some(xs", "Sample[&T]::some(xs")
        .replace("Sample::some(b", "Sample[usize]::some(b")
        .replace("Box { value: n", "Box[T] { value: n")
        .replace("Box { value: v", "Box[usize] { value: v");
    let options = Options {
        entry: Some("main"),
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let inferred = build(short).unwrap();
    let spelled = build(&long).unwrap();
    for make in [arm64::compile, arm64::compile_without_search] {
        let actual = make(&inferred, &options).unwrap();
        let expected = make(&spelled, &options).unwrap();
        assert_eq!(
            actual.encode(options.linux).unwrap(),
            expected.encode(options.linux).unwrap()
        );
        support::run(&actual, "");
    }
}

#[test]
fn the_context_must_name_the_same_generic_declaration() {
    let types = "enum A[T] { none, some(T) } enum B[T] { none, some(T) }";
    for body in [
        "fn f() -> B[u8] { return A::none; }",
        "fn f() { let x = A::some(1); }",
        "fn f() { let x: B[usize] = A::some(1); }",
        "fn f() -> A[A[u8]] { return A::some(A::none); }",
        "fn f() -> A[usize] { return A::some(1); } fn g() { let x=A::none; }",
    ] {
        let error = build(&format!("{types} {body}")).expect_err(body);
        assert!(error.contains("specify type arguments for 'A'"), "{error}");
    }
    for body in [
        "fn f() -> A[u8] { return A[usize]::none; }",
        "fn f() -> A[bool] { return A::some(1); }",
        "fn f(a:&[usize]) -> A[&mut usize] { return A::some(a[0]); }",
        "fn f() -> (A[&usize],error) with alloc {let a=allocate[usize](1)?; return (A::some(a[0]),0);}",
    ] {
        build(&format!("{types} {body}")).expect_err(body);
    }
}

#[test]
fn imported_names_follow_the_result_type_across_edits() {
    let initial = "use data: Outcome as Reply;
        fn item(a: &[usize]) -> Reply[&usize] { return Reply::found(a[0]); }
        fn main() -> error with alloc {
            let a = allocate[usize](1)?;
            let found(n) = item(a) else { return 1; };
            return n;
        }";
    let mut workspace = Workspace::default();
    workspace
        .set(0, "data", "enum Outcome[T] { empty, found(T) }")
        .unwrap();
    workspace
        .set(workspace.revision(), "client", initial)
        .unwrap();
    let mut session = Session::default();
    session.analyze(&mut workspace, "client", "main").unwrap();
    let at = initial.find("Reply[&usize]").unwrap() + "Reply[&".len();
    workspace
        .edit(workspace.revision(), "client", at..at + 5, "u8")
        .unwrap();
    let error = session
        .analyze(&mut workspace, "client", "main")
        .unwrap_err();
    assert!(error.contains("expected u8, found usize"), "{error}");
    assert!(session.program(&workspace, "client", "main").is_none());
    workspace
        .edit(workspace.revision(), "client", at..at + 2, "usize")
        .unwrap();
    session.analyze(&mut workspace, "client", "main").unwrap();
    let fresh = workspace
        .snapshot("client", "main")
        .unwrap()
        .compile(false)
        .unwrap();
    let active = session.program(&workspace, "client", "main").unwrap();
    assert_eq!(
        arm64::emit(active, &Options::default()).unwrap(),
        arm64::emit(&fresh, &Options::default()).unwrap()
    );
}
