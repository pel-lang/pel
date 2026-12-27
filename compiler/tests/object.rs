use pel_compiler::object::{Kind, Object, Relocation, Symbol};

fn symbol(name: &str, offset: usize, size: usize, public: bool) -> Symbol {
    Symbol {
        name: name.into(),
        offset,
        size,
        public,
    }
}

fn relocation(offset: usize, kind: Kind, name: &str) -> Relocation {
    Relocation {
        offset,
        kind,
        name: name.into(),
    }
}

fn words(code: &[u32]) -> Vec<u8> {
    code.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn caller() -> Object {
    let mut data = vec![1; 4099];
    data.push(9);
    Object {
        text: words(&[
            0xa9bf7bfd, 0x910003fd, 0x90000009, 0x91000129, 0x39400120, 0x94000000, 0x94000000,
            0x94000000, 0x94000000, 0xa8c17bfd, 0x14000000, 0x91000800, 0xd65f03c0, 0x91000c00,
            0xd65f03c0,
        ]),
        data,
        functions: vec![
            symbol("entry", 0, 44, true),
            symbol("plus_two", 44, 8, true),
            symbol("helper", 52, 8, false),
        ],
        constants: vec![
            symbol("prefix", 0, 4099, false),
            symbol("byte", 4099, 1, false),
        ],
        relocations: vec![
            relocation(8, Kind::Page21, "byte"),
            relocation(12, Kind::PageOff12, "byte"),
            relocation(20, Kind::Branch26, "helper"),
            relocation(24, Kind::Branch26, "plus_two"),
            relocation(28, Kind::Branch26, "other"),
            relocation(32, Kind::Branch26, "host"),
            relocation(40, Kind::Branch26, "host"),
        ],
    }
}

#[test]
fn function_and_relocation_order_is_independent_of_discovery() {
    let mut reordered = caller();
    reordered.functions.reverse();
    reordered.relocations.reverse();
    for linux in [false, true] {
        assert_eq!(
            caller().encode(linux).unwrap(),
            reordered.encode(linux).unwrap()
        );
    }
}

#[test]
fn invalid_symbols_and_relocations_are_refused() {
    fn reject(reason: &str, change: impl FnOnce(&mut Object)) {
        let mut object = caller();
        change(&mut object);
        for linux in [false, true] {
            let error = object.encode(linux).unwrap_err();
            assert!(error.contains(reason), "{error}");
        }
    }

    reject("extent", |o| o.functions[1].size = 4);
    reject("cover", |o| o.text.extend([0; 4]));
    reject("constant", |o| o.constants[1].size = usize::MAX);
    reject("duplicate", |o| o.constants[0].name = "helper".into());
    reject("symbol name", |o| o.functions[0].name.push('\0'));
    reject("target", |o| o.relocations[0].name = "missing".into());
    reject("target", |o| o.relocations[0].name = "entry".into());
    reject("target", |o| o.relocations[2].name = "byte".into());
    reject("zero-addend", |o| o.text[20] = 1);
    reject("zero-addend", |o| o.relocations[0].kind = Kind::PageOff12);
    for offset in [9, 24, 60, usize::MAX] {
        reject("relocation offset", |o| o.relocations[2].offset = offset);
    }
}

#[cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]
#[test]
fn calls_and_constants_link_across_objects() {
    use std::{env, fs, process};

    let other = Object {
        text: words(&[0x14000000, 0x91001c00, 0xd65f03c0]),
        functions: vec![symbol("other", 0, 4, true), symbol("helper", 4, 8, false)],
        relocations: vec![relocation(0, Kind::Branch26, "helper")],
        ..Object::default()
    };
    let dir = env::temp_dir().join(format!("pel-object-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    let linux = cfg!(target_os = "linux");
    fs::write(dir.join("caller.o"), caller().encode(linux).unwrap()).unwrap();
    fs::write(dir.join("other.o"), other.encode(linux).unwrap()).unwrap();
    fs::write(
        dir.join("driver.c"),
        r#"
#include <stdint.h>
uint64_t entry(void);
uint64_t plus_two(uint64_t);
uint64_t host(uint64_t n) { return n * 2 + 1; }
int main(void) { return entry() != 87 || plus_two(40) != 42; }
"#,
    )
    .unwrap();
    let linked = process::Command::new("cc")
        .current_dir(&dir)
        .args(["driver.c", "caller.o", "other.o", "-o", "program"])
        .status()
        .unwrap();
    assert!(linked.success());
    let ran = process::Command::new(dir.join("program")).status().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(ran.success());
}
