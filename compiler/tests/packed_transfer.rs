mod support;

use pel_compiler::{arm64, build, range};

#[test]
fn only_contiguous_bit_preserving_transfers_are_candidates() {
    for action in [
        "a[i] = b[4 * i: be u32];",
        "b[4 * i: be u32] = a[i];",
        "b[4 * i: be u32] = b[4 * i: le u32];",
        "b[4 * i: be u32] = 1;",
        "a[i] = b[2 * i: le u16];",
        "a[i] = b[i: le u32];",
        "a[i] = b[8 * i: le u32];",
        "a[i] = b[n * i: le u32];",
        "a[i] = b[2 << i: le u32];",
        "a[i] = b[4 * i: le u32] + 1;",
        "a[i] = b[4 * i: le u32]; b[i] = 1;",
        "if i > 8 { break; } a[i] = b[4 * i: le u32];",
        "b[2 * i: le u16] = n;",
    ] {
        let m = build(&format!(
            "pub fn f(a:&mut [u32], b:&mut [u8], n:usize)->error {{
                for i in 0..n {{ {action} }}
                return 0;
            }}"
        ))
        .unwrap_or_else(|err| panic!("{action}: {err}"));
        let graph = &m.graphs[0];
        assert!(
            !range::plan(graph).report(graph).contains("guarded"),
            "{action}"
        );
    }
}

#[test]
fn packed_transfers_preserve_failures_prefixes_and_forward_aliases() {
    let source = r#"
        pub fn encode(out:&mut [u8], samples:&[u32], prefix:usize, lo:usize, end:usize)->error {
            for i in lo..end { out[prefix + i * 4: le u32] = samples[i + 1]; }
            return 0;
        }
        pub fn decode(out:&mut [u32], data:&[u8], prefix:usize, lo:usize, end:usize)->error {
            for i in lo..end { out[i + 1] = data[4 * i + prefix: le u32]; }
            return 0;
        }
        pub fn paint(out:&mut [u8], n:usize, value:u16)->error {
            for i in 0..n { out[i << 1: le u16] = value; }
            return 0;
        }
        pub fn shift(out:&mut [u8], from:usize, to:usize, lo:usize, end:usize)->error {
            for i in lo..end { out[to + i * 8: be u64] = out[from + i * 8: be u64]; }
            return 0;
        }
    "#;
    let m = build(source).unwrap();
    for (name, action) in [
        ("encode", "copy of 4"),
        ("decode", "copy of 4"),
        ("paint", "fill of 2"),
        ("shift", "copy of 8"),
    ] {
        let g = &m.graphs[m.find(name).unwrap()];
        assert!(
            range::plan(g)
                .report(g)
                .contains(&format!("guarded {action}-byte elements")),
            "{name}"
        );
    }
    for linux in [false, true] {
        let opts = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        let direct = arm64::compile_without_search(&m, &opts).unwrap();
        let selected = arm64::compile(&m, &opts).unwrap();
        for f in &selected.functions {
            let plain = direct.functions.iter().find(|p| p.name == f.name).unwrap();
            assert_ne!(
                selected.text[f.offset..f.offset + f.size],
                direct.text[plain.offset..plain.offset + plain.size],
                "{}",
                f.name
            );
        }
        if linux == cfg!(target_os = "linux") {
            for obj in [&direct, &selected] {
                support::function(obj, "decode", false, &[]);
                support::run(obj, include_str!("packed_transfer.c"));
            }
        }
    }
}
