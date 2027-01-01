use super::*;
use crate::arm64::{compile, compile_without_search, Abi, Cache, Options};
use crate::build;

const MATCH: &str = r#"
fn same(a: &[u8], b: &[u8]) -> bool {
    if b.len() != a.len() { return false; }
    for i in 0..a.len() {
        if (a[i] & 223) != (b[i] & 223) { return false; }
    }
    return true;
}
"#;

const CLASS: &str = r#"
pub fn classify(data: &[u8]) -> usize {
    if same(data, "One") { return 11; }
    if same("one", data) { return 66; }
    if same(data, "two") { return 42; }
    if same("x", data) { return 9; }
    return 7;
}
"#;

fn program(text: &str) -> Module {
    build(&format!("{MATCH}{text}")).unwrap()
}

fn plan(m: &Module, keep: &[String]) -> Option<Dispatch> {
    let g = &m.graphs[m.find("classify")?];
    Literals::default().dispatch(m, g, keep)
}

#[test]
fn only_exact_bit_constraints_are_usable() {
    use super::super::Lane;
    for mask in 0u8..=255 {
        for value in 0u8..=255 {
            if value & mask != value {
                continue;
            }
            let table = std::array::from_fn(|x| x as u8 & mask == value);
            assert_eq!(Lane::exact(table), Some(Lane { mask, value }));
        }
    }
    assert_eq!(Lane::exact([false; 256]), None);
    assert_eq!(Lane::exact(std::array::from_fn(|x| x < 7)), None);
    assert_eq!(
        Lane::exact(std::array::from_fn(|x| [0, 1, 2, 7].contains(&x))),
        None
    );
}

#[test]
fn lengths_form_disjoint_groups_and_first_matches_win() {
    let m = program(CLASS);
    let p = plan(&m, &[]).unwrap();
    assert_eq!(p.otherwise, 7);
    let [long, short] = &p.groups[..] else {
        panic!()
    };
    assert_eq!(long.key.width, 3);
    assert_eq!(long.key.mask, 0xdfdfdf);
    assert_eq!(
        long.answers,
        BTreeMap::from([(0x454e4f, 11), (0x4f5754, 42)])
    );
    assert_eq!(short.answers, BTreeMap::from([(b'X' as u64, 9)]));
    assert!(plan(&m, &p.expanded.into_iter().collect::<Vec<_>>()).is_none());
}

#[test]
fn unsupported_or_observable_paths_use_the_original_control_flow() {
    for variant in [
        CLASS.replace("return 42;", "return data[2];"),
        CLASS.replace("return 7;", "return data.len();"),
        CLASS.replace("same(\"one\", data)", "same(\"one\", data) && data[0] == 0"),
        CLASS.replace("\"two\"", "\"oversized\""),
        CLASS.replace("if same(data, \"two\")", "if data.len() == 0"),
    ] {
        assert!(plan(&program(&variant), &[]).is_none(), "{variant}");
    }
}

fn lookup(table: &Table, x: u64, other: u64) -> u64 {
    let slot = table.index.position(x);
    let (key, result) = if table.narrow {
        let word =
            |i: usize| u64::from(u32::from_le_bytes(table.data[i..i + 4].try_into().unwrap()));
        (word(slot * 8), word(slot * 8 + 4))
    } else {
        let word = |i: usize| u64::from_le_bytes(table.data[i..i + 8].try_into().unwrap());
        (word(slot * 16), word(slot * 16 + 8))
    };
    if x == key {
        result
    } else {
        other
    }
}

#[test]
fn both_table_layouts_guard_every_candidate_including_empty_slots() {
    for (width, extra, other) in [(2, 0, 43), (8, 0, 1 << 41), (8, 1u64 << 50, u64::MAX)] {
        let keys = [1, 12, 13, 27, 36, 71, 92, 122];
        let entries = keys.map(|x| (extra + x, extra + 2 * x));
        let table = Table::new(&entries, width, other).unwrap();
        assert_eq!(table.narrow, width == 2);
        for i in 0..=65535 {
            let x = i + extra;
            assert_eq!(
                lookup(&table, x, other),
                if keys.contains(&i) {
                    extra + 2 * i
                } else {
                    other
                }
            );
        }
    }
    assert!(Table::new(&[(42, 1); 10], 2, 77).is_none());
}

fn palette(last: u64) -> String {
    let mut s = String::from("pub fn classify(data: &[u8]) -> usize {");
    for (i, x) in ["ax", "bx", "cx", "dx", "ex", "fx", "gx", "hx"]
        .iter()
        .enumerate()
    {
        s.push_str(&format!(
            "if same(data,\"{x}\") {{ return {}; }}",
            i as u64 + last
        ));
    }
    s.push_str("return 19; }");
    s
}

#[test]
fn edited_data_survives_fragment_reuse_and_a_change_of_search_policy() {
    let original = program(&palette(13));
    let changed = program(&palette(14));
    for linux in [true, false] {
        let options = Options {
            ranges: true,
            abi: Abi::Mixed,
            linux,
            ..Default::default()
        };
        let mut cache = Cache::default();
        let old = cache.emit(&original, &options).unwrap();
        let warm = cache.emit(&changed, &options).unwrap();
        let clean = compile(&changed, &options).unwrap();
        let simple = compile_without_search(&changed, &options).unwrap();
        assert!(clean.data.len() > simple.data.len());
        assert_ne!(old.object, warm.object);
        assert_eq!(warm.object, clean.encode(linux).unwrap());
        assert!(warm.reused > 0);
        assert_eq!(
            cache
                .emit_without_search(&changed, &options)
                .unwrap()
                .object,
            simple.encode(linux).unwrap()
        );
        assert_eq!(cache.emit(&original, &options).unwrap().object, old.object);
    }
}
