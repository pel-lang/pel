use pel_compiler::workspace::Workspace;

fn check(source: &str) -> Result<(), String> {
    let mut project = Workspace::default();
    project.set(
        project.revision(),
        "vector",
        include_str!("../../lib/vector.pel"),
    )?;
    project.set(project.revision(), "client", source)?;
    project.snapshot("client", "example")?.compile(false)?;
    Ok(())
}

#[test]
fn stored_records_can_own_buffers() {
    check(
        "use vector: Vector, vector, append, items;

        struct Row { bytes: Buffer[u8] }

        fn size(rows: &Vector[Row]) -> usize {
            return items(rows)[0].bytes.len();
        }

        pub fn example(n: usize) -> (usize, error) with alloc {
            let mut rows = vector[Row]()?;
            let row = Row { bytes: allocate[u8](n)? };
            append(rows, move(row))?;
            return (size(rows), 0);
        }",
    )
    .unwrap();
}

#[test]
fn callers_must_respect_the_seal_loans_and_transfers() {
    for (body, reason) in [
        ("v.length = 18;", "is sealed"),
        (
            "let bad = Vector[usize] { storage: allocate[usize](0)?, length: 1 };",
            "is sealed",
        ),
        (
            "let mut a = items(v); a[0] = 7;",
            "write through shared slice",
        ),
        (
            "let a = items(v); reserve(v, 12)?; let n = a.len();",
            "live view",
        ),
        (
            "let a = items_mut(v); let x = pop(v)?; let n = a.len();",
            "live view",
        ),
        (
            "let mut rows = vector[Vector[usize]]()?;
             match try append(rows, move(v)) {
                 ok {}
                 error(code) { return (items(v).len(), code); }
             }",
            "moved or released",
        ),
    ] {
        let source = format!(
            "use vector: Vector, vector, append, reserve, items, items_mut, pop;
             pub fn example() -> (usize, error) with alloc {{
                 let mut v = vector[usize]()?;
                 append(v, 1)?;
                 {body}
                 return (0, 0);
             }}"
        );
        let error = check(&source).unwrap_err();
        assert!(error.contains(reason), "{body} {error}");
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
fn run_native(module: &str, entry: &str) {
    use std::process::{self, Command};

    fn run(command: &mut Command) {
        let status = command.status().unwrap();
        assert!(status.success(), "{command:?} exited with {status}");
    }

    let dir = std::env::temp_dir().join(format!("pel-{module}-{}", process::id()));
    std::fs::create_dir(&dir).unwrap();
    let object = dir.join("vector.o");
    let executable = dir.join("vector");
    for ordinary in [false, true] {
        let mut compiler = Command::new(env!("CARGO_BIN_EXE_pel-compiler"));
        compiler.arg("object");
        if ordinary {
            compiler.arg("--without-search");
        }
        run(compiler
            .args([
                "--select",
                module,
                entry,
                "--hooks",
                "--ranges",
                "../lib/vector.pel",
            ])
            .arg(format!("tests/{module}.pel"))
            .arg("-o")
            .arg(&object));
        run(Command::new("cc")
            .arg("-std=c11")
            .arg(format!("tests/{module}.c"))
            .arg(&object)
            .arg("-o")
            .arg(&executable));
        run(&mut Command::new(&executable));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn nested_vectors_survive_growth_removal_and_failed_allocations() {
    run_native("standard_vector", "reverse_rows");
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn owned_buffers_survive_transfers_and_recursive_tree_cleanup() {
    run_native("owned_elements", "owned_elements");
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn reuse_releases_owned_elements_and_keeps_capacity() {
    run_native("reuse", "exercise");
}
