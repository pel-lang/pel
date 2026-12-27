use pel_compiler::{
    arm64, build, contracts,
    object::{Kind, Object},
    proposal,
};

fn image(program: &str) -> Object {
    compile(&build(program).unwrap())
}

fn compile(module: &pel_compiler::ir::Module) -> Object {
    arm64::compile(
        module,
        &arm64::Options {
            hooks: true,
            ..Default::default()
        },
    )
    .unwrap()
}

fn calls<'a>(image: &'a Object, name: &str) -> Vec<&'a str> {
    let function = image.functions.iter().find(|f| f.name == name).unwrap();
    assert!(!function.public);
    let range = function.offset..function.offset + function.size;
    image
        .relocations
        .iter()
        .filter(|r| r.kind == Kind::Branch26 && range.contains(&r.offset))
        .map(|r| r.name.as_str())
        .collect()
}

fn check_walk(image: &Object) {
    assert_eq!(calls(image, "pel.release"), ["pel_free"]);
    let walk = calls(image, "pel.trim");
    assert!(!walk.is_empty());
    assert!(walk.iter().all(|&target| target == "pel.release"));
    for f in &image.functions {
        if f.name.starts_with("pel.release.") {
            assert_eq!(calls(image, &f.name), ["pel.trim"]);
        }
    }
    image.encode(true).unwrap();
}

const ROOT: &str = "pub fn run(n:usize)->error with alloc {let v=allocate[Root](n)?;return 0;}";

#[test]
fn one_stackless_walk_serves_multiple_recursive_components() {
    let sources = [
        "struct Root { stem: Buffer[Branch], notes: Buffer[Name] }",
        "struct Name { text: Buffer[u8] }",
        "struct Branch { left: Buffer[Branch], right: Buffer[Row], index: Buffer[Index] }",
        "struct Row { a: Buffer[Name], entries:Buffer[Branch] }",
        "struct Index { next:Buffer[Index] }",
    ];
    let code = image(&(sources.join("\n") + ROOT));
    let reversed = image(&(sources.into_iter().rev().collect::<Vec<_>>().join("\n") + ROOT));
    assert_eq!(code.encode(false).unwrap(), reversed.encode(false).unwrap());
    assert_eq!(calls(&code, "pel.release.Root"), ["pel.trim"]);
    check_walk(&code);
}

#[test]
fn generic_recursive_and_bounded_rows() {
    let recursive = image(
        "
        struct Node[T] { label:T, children:Buffer[Node[T]] }
        pub fn both(n:usize)->error with alloc {
            let first=allocate[Node[u8]](n)?;
            let second=allocate[Node[u64]](n)?;
            return 0;
        }",
    );
    for root in ["pel.release.Node.8", "pel.release.Node.64"] {
        assert_eq!(calls(&recursive, root), ["pel.trim"]);
    }
    check_walk(&recursive);
    let direct = image(&format!(
        "struct Root {{ rows:Buffer[Row] }} struct Row {{ bytes:Buffer[u8] }}{ROOT}"
    ));
    assert_eq!(calls(&direct, "pel.release.Root"), ["pel.trim"]);
    check_walk(&direct);
}

#[test]
fn stored_owners_need_independent_machine_support() {
    let source = format!(
        "{}{}{}",
        include_str!("../programs/prefix.pel"),
        include_str!("spine.pel"),
        include_str!("grove.pel")
    );
    let module = build(&source).unwrap();
    let code = compile(&module);
    check_walk(&code);
    for name in ["prefix", "spine", "grove", "woven"] {
        let f = &module.graphs[module.find(name).unwrap()];
        assert!(contracts::page(f, 4096).is_err());
        assert!(proposal::synthesize(f).is_err());
    }
    #[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
    check_deep(&code);
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
fn check_deep(code: &Object) {
    use std::{env, fs, process};
    let dir = env::temp_dir().join(format!("pel-destruction-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let linux = cfg!(target_os = "linux");
    let object = dir.join("trees.o");
    let library = dir.join("check.so");
    fs::write(&object, code.encode(linux).unwrap()).unwrap();
    let shared = if linux { "-shared" } else { "-dynamiclib" };
    let built = process::Command::new("cc")
        .args(["-std=c11", "-fPIC", shared, "tests/destruction.c"])
        .arg(object)
        .arg("-o")
        .arg(&library)
        .status()
        .unwrap();
    assert!(built.success());
    let ran = process::Command::new("python3")
        .args(["-IB", "tests/destruction.py"])
        .arg(library)
        .arg("--deep")
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(ran.success());
}

#[test]
fn emit_only_reachable_storage_shapes() {
    let plain = image(
        "struct Unused { inner:Buffer[Unused] }
        pub fn length(a:&[u8])->usize {return a.len();}",
    );
    assert_eq!(plain.functions.len(), 1);
    assert_eq!(plain.functions[0].name, "length");
    let tree = format!(
        "struct Tree {{ children:Buffer[Tree] }} struct Root {{ child:Buffer[Tree] }}{ROOT}"
    );
    let selected = image(&tree);
    let extra = image(&format!(
        "struct Sibling {{ children:Buffer[Sibling] }}{tree}"
    ));
    assert_eq!(selected.encode(true).unwrap(), extra.encode(true).unwrap());
    let leaf = image(&tree.replace("children:Buffer[Tree]", "children:Buffer[u8]"));
    assert_ne!(selected.text, leaf.text);
    check_walk(&selected);
}
