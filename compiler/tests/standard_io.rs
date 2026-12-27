use pel_compiler::workspace::Workspace;

const IO: &str = include_str!("../../lib/io.pel");

fn client(source: &str) -> Workspace {
    let mut workspace = Workspace::default();
    workspace.set(0, "io", IO).unwrap();
    workspace.set(1, "client", source).unwrap();
    workspace
}

#[test]
fn imported_io_requires_the_callers_io_effect() {
    for (name, body) in [
        ("read_all", "let bytes = read_all(0)?;"),
        ("read_limit", "let bytes = read_limit(0, 8)?;"),
        ("write_all", r#"write_all(1, "hello")?;"#),
    ] {
        let source =
            format!("use io: {name}; pub fn run() -> error with io {{ {body} return 0; }}");
        client(&source)
            .snapshot("client", "run")
            .unwrap()
            .compile(false)
            .unwrap();
        let weaker = source.replace("with io", "with alloc");
        let error = client(&weaker)
            .snapshot("client", "run")
            .unwrap()
            .compile(false)
            .unwrap_err();
        assert!(error.contains("Io effects"), "{name}: {error}");
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn binary_streams_limits_and_failures() {
    use pel_compiler::llvm;
    use std::{env, fs, process};

    let source = r#"
use io: read_all, read_limit, write_all;

fn receive(fd: usize, limited: bool, limit: usize) -> (Buffer[u8], error) with io {
    if limited { return (read_limit(fd, limit)?, 0); }
    return (read_all(fd)?, 0);
}

pub fn relay(input: usize, output: usize, limited: usize, limit: usize) -> error with io {
    let data = receive(input, limited != 0, limit)?;
    write_all(output, data)?;
    return 0;
}
"#;
    let module = client(source)
        .snapshot("client", "relay")
        .unwrap()
        .compile(false)
        .unwrap();
    let ir = llvm::emit(
        &module,
        &llvm::Options {
            hooks: true,
            ranges: true,
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        },
    )
    .unwrap();

    let harness = r#"
#include "host.h"

extern uint64_t relay(uint64_t, uint64_t, uint64_t, uint64_t);

static void stream(size_t length, size_t failure, int mode) {
    reset(failure);
    end = length;
    read_size = 17;
    write_size = 11;
    io_mode = mode;
}

static void round_trip(size_t n, int limited, size_t limit) {
    stream(n, 0, 1);
    require(relay(0, 1, limited, limit) == 0);
    require(pos == n && written == n && !memcmp(from, to, n));
    if (!n) require(!writes);
    clean();
}

int main(void) {
    for (size_t i = 0; i < sizeof from; ++i) from[i] = (uint8_t)(i * 37);
    size_t lengths[] = {0, 1, 256, 65535, 65536, 65537, 150003};
    for (size_t i = 0; i < sizeof lengths / sizeof *lengths; ++i) {
        size_t n = lengths[i];
        round_trip(n, 0, 0);
        round_trip(n, 1, n);
        round_trip(n, 1, n + 1);
        stream(n + 7, 0, 0);
        require(relay(0, 1, 1, n) == EFBIG);
        require(pos == n + 1 && !writes);
        clean();
    }
    round_trip(150003, 1, UINT64_MAX);
    round_trip(150003, 0, 0);
    size_t count = attempts;
    require(count > 0);
    for (size_t i = 1; i <= count; ++i) {
        stream(150003, i, 0);
        require(relay(0, 1, 0, 0) == ENOMEM);
        require(attempts == i && !writes);
        clean();
    }
    stream(17, 0, 2);
    require(relay(0, 1, 1, 17) == EIO && !writes);
    clean();
    int errors[] = {0, 0, EIO, EIO, EPIPE, EIO, EIO};
    for (int mode = 2; mode <= 6; ++mode) {
        stream(256, 0, mode);
        require(relay(0, 1, 0, 0) == (uint64_t)errors[mode]);
        require(written == (mode == 4 ? write_size : 0));
        clean();
    }
    stream(1, 0, 0);
    require(relay(UINT64_MAX, 1, 0, 0) == EBADF && !reads && !writes);
    clean();
    stream(1, 0, 0);
    require(relay(0, UINT64_MAX, 0, 0) == EBADF && !writes);
    clean();
    return 0;
}
"#;
    let dir = env::temp_dir().join(format!("pel-standard-io-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let program = dir.join("relay");
    let code = dir.join("relay.ll");
    let driver = dir.join("test.c");
    fs::write(&code, ir).unwrap();
    fs::write(&driver, harness).unwrap();
    let built = process::Command::new("clang")
        .args(["-O2", "-Wno-override-module", "-Itests"])
        .arg(&code)
        .arg(&driver)
        .arg("-o")
        .arg(&program)
        .status()
        .unwrap();
    assert!(built.success());
    let status = process::Command::new(&program).status().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}
