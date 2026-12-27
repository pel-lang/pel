mod support;

use pel_compiler::{arm64, build, range};

#[test]
fn counted_transfers_preserve_partial_effects() {
    let source = r#"
        pub fn within(out:&mut [u8], from:usize, to:usize, low:usize, high:usize) -> error {
            for i in low..high { out[to+i] = out[from+i]; }
            return 0;
        }
        pub fn write_half(dst:&mut [u16], n:usize, value:u16) -> error {
            for i in 0..n { dst[i] = value; }
            return 0;
        }
        pub fn clear_words(dst:&mut [usize], begin:usize, n:usize) -> error {
            for i in begin..n { dst[i] = 0; }
            return 0;
        }
        pub fn extract(src:&[u32], dst:&mut [u32], start:usize, n:usize) -> error {
            for i in 0..n { dst[i] = src[i+start]; }
            return 0;
        }
        pub fn adjust(dst:&mut [u8], n:usize) -> error {
            for i in 0..n { dst[i] = dst[i] + 1; }
            return 0;
        }
    "#;
    let m = build(source).unwrap();
    for (name, action) in [
        ("within", "copy"),
        ("clear_words", "fill"),
        ("write_half", "fill"),
        ("extract", "copy"),
    ] {
        let g = &m.graphs[m.find(name).unwrap()];
        assert!(range::plan(g)
            .report(g)
            .contains(&format!("guarded {action}")));
    }
    let adjust = &m.graphs[m.find("adjust").unwrap()];
    assert!(!range::plan(adjust).report(adjust).contains("guarded"));
    for ranges in [false, true] {
        let obj = arm64::compile(
            &m,
            &arm64::Options {
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        support::function(&obj, "within", false, &[]);
        support::run(&obj, include_str!("contiguous.c"));
    }
}
