mod support;

use pel_compiler::{arm64, build, object::Object, range};

const SOURCE: &str = r#"
    pub fn toggle(a:&mut [u8], n:usize)->usize
        requires n <= a.len()
    {
        for i in 0..n { a[i] = a[i] ^ 0x5a; }
        return n;
    }

    pub fn clear_bits(a:&mut [u8], lo:usize, end:usize, mask:usize)->error {
        for i in lo..end { a[i] = mask & a[i]; }
        return 0;
    }

    pub fn apply_bits(a:&mut [u16], end:usize, mask:usize)->error {
        for i in 0..end { a[i] = a[i] | mask; }
        return 0;
    }

    pub fn toggle_bits(a:&mut [u32], end:usize, mask:u32)->error {
        for i in 0..end { a[i] = mask ^ a[i]; }
        return 0;
    }

    pub fn filter_words(a:&mut [usize], x:&[usize], end:usize)->error {
        for i in 0..end { a[i] = x[i] & 0x87f900ff031f40c5; }
        return 0;
    }

    pub fn copy_flags(a:&mut [u8], x:&[u8], end:usize, mask:usize)->error {
        for i in 0..end { a[i] = x[i] | mask; }
        return 0;
    }

    pub fn move_bits(a:&mut [u8], from:usize, to:usize, lo:usize, end:usize, mask:usize)->error {
        for i in lo..end { a[to+i] = a[from+i] ^ mask; }
        return 0;
    }
"#;

fn body<'a>(image: &'a Object, name: &str) -> &'a [u8] {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    &image.text[f.offset..f.offset + f.size]
}

#[test]
fn maps_use_word_logic_only_with_search() {
    let module = build(SOURCE).unwrap();
    for graph in &module.graphs {
        assert_eq!(
            range::plan(graph).report(graph).contains("guarded map"),
            graph.symbol() != "filter_words",
            "{}",
            graph.symbol()
        );
    }
    for linux in [true, false] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        let ordinary = arm64::compile_without_search(&module, &options).unwrap();
        let selected = arm64::compile(&module, &options).unwrap();
        for graph in &module.graphs {
            let name = graph.symbol();
            if name != "filter_words" {
                assert_ne!(body(&selected, name), body(&ordinary, name), "{name}");
            }
        }
        let eors = |image: &Object| {
            body(image, "toggle")
                .as_chunks::<4>()
                .0
                .iter()
                .map(|w| u32::from_le_bytes(*w))
                .filter(|w| matches!(w & 0xff800000, 0xca000000 | 0xd2000000))
                .count()
        };
        assert_eq!(eors(&ordinary), 1);
        assert!(eors(&selected) >= 5);
        if linux == cfg!(target_os = "linux") {
            for image in [&ordinary, &selected] {
                support::function(image, "move_bits", false, &[]);
                support::run(image, include_str!("wordmap.c"));
            }
        }
    }
}

#[test]
fn reject_nonuniform_masks_mixed_widths_or_extra_effects() {
    for action in [
        "a[i] = a[i] ^ i;",
        "a[i] = a[i] ^ a[0];",
        "a[i] = a[i] ^ x[i];",
        "a[i] = a[i] | 256;",
        "a[i] = 256 ^ a[i];",
        "a[i] = b[i] & 0xff;",
        "a[i] = (a[i] + 1) & 0x7f;",
        "a[i] = a[i] << 1;",
        "a[2*i:be u16] = a[2*i:be u16] ^ 1;",
        "if i == 7 { break; } a[i] = a[i] ^ 128;",
        "a[i] = x[i] & 0x7f; a[0] = 0;",
        "a[i] = a[i] ^ 17; if i == 33 { return 5; }",
    ] {
        let module = build(&format!(
            "pub fn f(a:&mut [u8], x:&[u8], b:&[u16], n:usize)->error {{
                for i in 0..n {{ {action} }}
                return 0;
            }}"
        ))
        .unwrap_or_else(|e| panic!("{action}: {e}"));
        let graph = &module.graphs[0];
        assert!(
            !range::plan(graph).report(graph).contains("guarded map"),
            "{action}"
        );
    }
}
