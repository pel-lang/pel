use std::path::Path;
use std::process::Command;

fn run(workers: &str, args: &[&Path]) {
    let out = Command::new(env!("CARGO_BIN_EXE_pel-core"))
        .args(args)
        .env("PEL_WORKERS", workers)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn candidate(root: &Path, image: &Path, source: &Path, workers: &str) -> Vec<u8> {
    let out = root.join(format!("with-{workers}"));
    run(workers, &[Path::new("prove"), image, source, &out]);
    std::fs::read(out.join("candidate.thy")).unwrap()
}

#[test]
fn a_proof_does_not_depend_on_the_number_of_workers() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/json.pel");
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("workers");
    run("1", &[Path::new("compile"), &source, &root]);
    let image = root.join("body.bin");
    let alone = candidate(&root, &image, &source, "1");
    let shared = candidate(&root, &image, &source, "7");
    assert!(alone == shared);
}
