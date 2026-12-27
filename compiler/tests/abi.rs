use pel_compiler::{
    arm64::{self, Abi, Options},
    build,
};

#[test]
fn physical_types_do_not_change_the_external_interface() {
    let module = build(include_str!("boundary.pel")).unwrap();
    for abi in [Abi::Fields, Abi::Indirect, Abi::Mixed] {
        let image = arm64::compile(
            &module,
            &Options {
                abi,
                ..Default::default()
            },
        )
        .unwrap();
        let mut names = image
            .functions
            .iter()
            .filter(|f| f.public)
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>();
        names.sort_unstable();
        assert_eq!(names, ["evaluation", "project_entry", "trigger"]);
        let bytes = image.encode(cfg!(target_os = "linux")).unwrap();
        assert!(!bytes.is_empty());
        #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
        run(&bytes);
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
fn run(bytes: &[u8]) {
    use std::{env, fs, process};
    let dir = env::temp_dir().join(format!("pel-abi-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let program = dir.join("boundary");
    let code = dir.join("boundary.o");
    fs::write(&code, bytes).unwrap();
    assert!(process::Command::new("cc")
        .arg("tests/boundary.c")
        .arg(code)
        .arg("-o")
        .arg(&program)
        .status()
        .unwrap()
        .success());
    let ran = process::Command::new(program).status().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(ran.success());
}
