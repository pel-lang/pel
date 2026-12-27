use pel_compiler::{build, build_with, contracts, llvm, workspace::Workspace};

const HOST: &str = "extern fn send(data: &[u8]) -> (usize, error) with io;";
const CALLER: &str = "fn main() -> error with io { let n = send(\"ok\")?; return n - 2; }";

#[test]
fn host_imports_have_a_distinct_abi_and_no_machine_claim() {
    let mut project = Workspace::default();
    project.set(0, "transport", HOST).unwrap();
    project
        .set(
            project.revision(),
            "app",
            &format!(
                "use transport: send as submit; {}",
                CALLER.replace("send", "submit")
            ),
        )
        .unwrap();
    let graph = project
        .snapshot("app", "main")
        .unwrap()
        .compile(true)
        .unwrap();
    let imports = graph.host_functions().collect::<Vec<_>>();
    assert_eq!(imports.len(), 1);
    let (binding, symbol) = imports[0];
    assert_eq!(symbol, "pel_host_send");
    assert!(contracts::page(binding, 0).is_err());
    assert!(graph.obligations().contains("open host pel_host_send"));
    assert!(!graph.obligations().contains("open binding"));
    let ir = llvm::emit(
        &graph,
        &llvm::Options {
            entry: Some("main"),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(ir.contains("declare %Result @pel_host_send(ptr, i64)"));
    assert!(ir.contains("define i64 @pel_entry()"));
    assert!(build_with(CALLER, &[HOST]).is_err());
}

#[test]
fn native_calls_cannot_be_pure_or_return_borrows() {
    for bad in [
        "extern fn send(data: &[u8]) -> usize;",
        "extern fn send() -> error with alloc;",
        "extern fn send() -> usize with io ensures result == 7;",
        "extern fn send(data: &[u8]) -> &[u8] with io;",
        "extern fn send(data: &[u32]) -> usize with io;",
        "extern fn send() -> Buffer[u8] with io;",
        "extern fn send(data: bool) -> error with io;",
        "extern fn send[T](data: &[T]) -> error with io;",
        "extern fn main() -> error with io;",
        "extern pub fn send() -> error with io;",
    ] {
        assert!(build(bad).is_err(), "{bad}");
    }
    for body in [
        "pub fn f(bytes: &[u8]) -> (usize, error) { return (send(bytes)?, 0); }",
        "fn f(bytes: &[u8]) -> (usize, error) with alloc { return (send(bytes)?, 0); }",
    ] {
        assert!(build(&format!("{HOST}{body}")).is_err(), "{body}");
    }
}

#[test]
fn host_calls_obey_mutable_loans() {
    let source = "
        extern fn fill(from: &[u8], into: &mut [u8]) -> error with io;
        fn run(a: &mut [u8], b: &[u8]) -> error with io { fill(b, a)?; return 0; }
    ";
    build(source).unwrap();
    assert!(build(&source.replace("fill(b, a)", "fill(a, a)")).is_err());
}
