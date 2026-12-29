use pel_compiler::object::{Kind, Object};
use std::{env, fs, process, thread};

pub fn function(image: &Object, name: &str, traps: bool, calls: &[&str]) {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    let span = f.offset..f.offset + f.size;
    let (code, rest) = image.text[span.clone()].as_chunks::<4>();
    assert!(rest.is_empty());
    assert_eq!(
        code.contains(&0xd4200000u32.to_le_bytes()),
        traps,
        "traps in {name}"
    );
    let targets = image
        .relocations
        .iter()
        .filter(|r| r.kind == Kind::Branch26 && span.contains(&r.offset))
        .map(|r| r.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(targets, calls, "calls in {name}");
}

pub fn run(image: &Object, driver: &str) {
    let object = image.encode(cfg!(target_os = "linux")).unwrap();
    if !cfg!(all(
        target_arch = "aarch64",
        any(target_os = "macos", target_os = "linux")
    )) {
        return;
    }
    let dir = env::temp_dir().join(format!(
        "pel-arm64-{}-{:?}",
        process::id(),
        thread::current().id()
    ));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("code.o"), object).unwrap();
    let header = r#"
#ifdef __linux__
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdint.h>
#include <stdlib.h>
#include <signal.h>
typedef uint64_t W;
void trapped(int sig) { _Exit(sig == SIGTRAP ? 0 : 1); }
"#;
    fs::write(dir.join("driver.c"), format!("{header}{driver}")).unwrap();
    let linked = process::Command::new("cc")
        .current_dir(&dir)
        .args([
            "-std=c11", "-Wall", "-Werror", "driver.c", "code.o", "-o", "driver",
        ])
        .status()
        .unwrap();
    assert!(linked.success(), "{linked}");
    let ran = process::Command::new(dir.join("driver")).status().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(ran.success(), "{ran}");
}
