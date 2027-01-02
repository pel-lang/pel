pub mod support;

use pel_compiler::{arm64, build, object::Object};

const SOURCE: &str = r#"
pub fn mismatch(n: usize) -> usize { return n; }

fn follow(src: &[u8], links: &mut [u32], at: usize) -> usize {
    if src.len() != links.len() { return mismatch(300); }
    if at >= src.len() { return 301; }
    let i = links[at];
    if i >= src.len() { return 302; }
    return src[i];
}

pub fn pick(src: &[u8], at: usize) -> (usize, error) with alloc {
    let mut links = allocate[u32](src.len())?;
    return (follow(src, links, at), 0);
}

fn main() -> error with alloc {
    if pick("abc", 0)? != 97 { return 1; }
    return 0;
}
"#;

fn options(linux: bool, hooks: bool) -> arm64::Options<'static> {
    arm64::Options {
        entry: Some("main"),
        abi: arm64::Abi::Mixed,
        ranges: true,
        hooks,
        linux,
        ..Default::default()
    }
}

fn branches(image: &Object, name: &str) -> usize {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|&b| u32::from_le_bytes(b))
        .filter(|w| w & 0xff00_0010 == 0x5400_0000 || w & 0x7e00_0000 == 0x3400_0000)
        .count()
}

fn run_driver(mut image: Object, driver: &str) {
    image
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .name = "program".into();
    support::run(&image, driver);
}

#[test]
fn fresh_links_need_only_the_initial_bounds_check() {
    let module = build(SOURCE).unwrap();
    for linux in [false, true] {
        for hooks in [false, true] {
            let o = options(linux, hooks);
            let fast = arm64::compile(&module, &o).unwrap();
            let plain = arm64::compile_without_search(&module, &o).unwrap();
            assert_eq!(branches(&fast, "pel_local.follow"), 1);
            assert!(branches(&plain, "pel_local.follow") >= 3);
            if linux != cfg!(target_os = "linux") {
                continue;
            }
            for image in [fast, plain] {
                if !hooks {
                    support::run(&image, "");
                    continue;
                }
                run_driver(
                    image,
                    concat!(
                        include_str!("host.h"),
                        r#"
typedef struct { W value, error; } Result;
extern Result pick(const uint8_t *, W, W);
extern W program(void);
int main(void) {
    const uint8_t src[] = {213, 40, 39};
    reset(0);
    require(program() == 0);
    for (W i = 0; i <= 3; ++i) {
        Result r = pick(src, 3, i);
        require(r.error == 0 && r.value == (i == 3 ? 301 : 213));
    }
    require(pick(src, 0, 0).value == 301);
    clean();
    reset(1);
    require(pick(src, 3, 1).error == ENOMEM);
    clean();
    return 0;
}
"#
                    ),
                );
            }
        }
    }
}

#[test]
fn an_intervening_call_cannot_hide_a_bounds_trap() {
    let change = r#"
pub fn replace(links: &mut [u32], at: usize) -> usize {
    links[at] = 512;
    return at;
}
"#;
    let source = format!("{SOURCE}{change}")
        .replace(
            "let i = links[at];",
            "let j = replace(links, at); let i = links[j];",
        )
        .replace("if i >= src.len() { return 302; }", "");
    let module = build(&source).unwrap();
    let o = options(cfg!(target_os = "linux"), false);
    for image in [
        arm64::compile(&module, &o).unwrap(),
        arm64::compile_without_search(&module, &o).unwrap(),
    ] {
        run_driver(
            image,
            r#"
extern W program(void);
int main(void) {
    signal(SIGTRAP, trapped);
    program();
    return 2;
}
"#,
        );
    }
}

#[test]
fn changing_any_call_or_store_invalidates_the_facts() {
    let o = options(cfg!(target_os = "linux"), false);
    let mut cache = arm64::Cache::default();
    let second = r#"
pub fn other(src: &[u8], links: &mut [u32]) -> usize {
    return follow(src, links, 0);
}
"#;
    let variants = [
        SOURCE
            .replace("return (follow", "links[0] = 512; return (follow")
            .replace("!= 97", "!= 302"),
        SOURCE
            .replace("let i = ", "links[at] = 512; let i = ")
            .replace("!= 97", "!= 302"),
        SOURCE
            .replace("allocate[u32](src.len())", "allocate[u32](src.len() + 1)")
            .replace("!= 97", "!= 300"),
        format!("{SOURCE}{second}").replace(
            "if pick(",
            "let mut part = allocate[u32](1)?; if other(\"abc\", part) != 300 { return 2; } if pick(",
        ),
    ];
    for changed in variants {
        for src in [SOURCE, changed.as_str()] {
            let module = build(src).unwrap();
            let image = arm64::compile(&module, &o).unwrap();
            assert_eq!(branches(&image, "pel_local.follow") == 1, src == SOURCE);
            assert_eq!(
                cache.emit(&module, &o).unwrap().object,
                image.encode(o.linux).unwrap()
            );
            if src != SOURCE {
                support::run(&image, "");
            }
        }
    }
}

#[test]
fn stores_to_disjoint_tables_preserve_only_valid_indices() {
    let source = r#"
pub fn mismatch(n: usize) -> usize { return n; }

fn walk(src: &[u8], links: &mut [usize], marks: &mut [u8], at: usize) -> usize {
    if src.len() != links.len() || marks.len() != links.len() { return mismatch(300); }
    if at >= src.len() { return 301; }
    for i in 0..src.len() {
        let child = links[at];
        if child >= src.len() { return 302; }
        marks[child] = 255;
        links[at] = i;
    }
    let last = links[at];
    if last >= src.len() { return 303; }
    return src[last] + marks[0];
}

pub fn pick(src: &[u8], at: usize) -> (usize, error) with alloc {
    let mut links = allocate[usize](src.len())?;
    let mut marks = allocate[u8](src.len())?;
    return (walk(src, links, marks, at), 0);
}

fn main() -> error with alloc {
    if pick("abc", 1)? != 354 { return 1; }
    return 0;
}
"#;
    let bad = source
        .replace("links[at] = i;", "links[at] = src.len();")
        .replace("!= 354", "!= 302");
    let o = options(cfg!(target_os = "linux"), false);
    let valid = arm64::compile(&build(source).unwrap(), &o).unwrap();
    let invalid = arm64::compile(&build(&bad).unwrap(), &o).unwrap();
    assert!(branches(&valid, "pel_local.walk") < branches(&invalid, "pel_local.walk"));
    support::run(&valid, "");
    support::run(&invalid, "");
}
