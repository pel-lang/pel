pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn repeated_literals_in_packed_and_scalar_operations() {
    let module = build(
        r#"
        pub fn toggle(a:&mut [u8], n:usize)->usize requires n <= a.len() {
            for i in 0..n { a[i] = a[i] ^ 0x6d; }
            return n;
        }
        pub fn buckets(a:&mut [usize])->usize requires 3 <= a.len() {
            a[0] = a[0] / 17;
            a[1] = a[1] / 17;
            a[2] = a[2] / 17;
            return a.len();
        }
        "#,
    )
    .unwrap();
    let driver = r#"
W toggle(uint8_t *, W, W);
W buckets(W *, W);
int main(void) {
    for (W n = 0; n <= 100; ++n) {
        uint8_t out[100];
        for (W i = 0; i < 100; ++i) out[i] = i;
        if (toggle(out, 100, n) != n) return 1;
        for (W i = 0; i < 100; ++i)
            if (out[i] != (i < n ? i ^ 0x6d : i)) return 2;
        W nums[] = {n, n * 37, UINT64_MAX - n, 97};
        if (buckets(nums, 4) != 4 || nums[0] != n / 17 || nums[1] != n * 37 / 17 ||
            nums[2] != (UINT64_MAX - n) / 17 || nums[3] != 97) return 3;
    }
    return 0;
}
"#;
    for linux in [false, true] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        let ordinary = arm64::compile_without_search(&module, &options).unwrap();
        let selected = arm64::compile(&module, &options).unwrap();
        for (image, packed, divisors) in [(&ordinary, 0, 3), (&selected, 4, 1)] {
            let moves = |name: &str, lane: u32| {
                let f = image.functions.iter().find(|f| f.name == name).unwrap();
                image.text[f.offset..f.offset + f.size]
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|w| u32::from_le_bytes(*w))
                    .filter(|w| w & 0x1f800000 == 0x12800000 && w >> 5 & 0xffff == lane)
                    .count()
            };
            assert_eq!(moves("toggle", 0x6d6d), packed);
            assert_eq!(moves("buckets", 17), divisors);
            if linux == cfg!(target_os = "linux") {
                support::run(image, driver);
            }
        }
    }
}

#[test]
fn rotate_repeat_and_fallback_masks() {
    let module = build(
        r#"
        pub fn clear_bit(x:usize)->usize {return x & 0xffffffffffffffdf;}
        pub fn mark_bytes(x:usize)->usize {return 0x2020202020202020 | x;}
        pub fn toggle_signs(x:usize)->usize {return x ^ 0x8000800080008000;}
        pub fn wrap(x:usize)->usize {return x & 0xf00000000000000f;}
        pub fn irregular(x:usize)->usize {return 0x1234123412341234 ^ x;}
        pub fn holes(x:usize)->usize {return x | 5;}
        pub fn invert(x:usize)->usize {return x ^ 0xffffffffffffffff;}
        pub fn clear(x:usize)->usize {return x & 0;}
        "#,
    )
    .unwrap();
    let driver = r#"
W clear_bit(W),mark_bytes(W),toggle_signs(W),wrap(W),irregular(W),holes(W),invert(W),clear(W);
int main(void) {
    W ns[]={0,1,31,32,33,127,128,UINT32_MAX,INT64_MAX,UINT64_MAX,0xabcdef0123456789};
    for (W i=0;i<sizeof(ns)/sizeof(*ns);i++) {
        W x=ns[i];
        if (clear_bit(x)!=(x & ~UINT64_C(32))) return 1;
        if (mark_bytes(x)!=(x | 0x2020202020202020)) return 2;
        if (toggle_signs(x)!=(x ^ 0x8000800080008000)) return 3;
        if (wrap(x)!=(x & 0xf00000000000000f)) return 4;
        if (irregular(x)!=(x ^ 0x1234123412341234)) return 5;
        if (holes(x)!=(x | 5)) return 6;
        if (invert(x)!=~x || clear(x)!=0) return 7;
    }
    return 0;
}
"#;
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges,
                linux: cfg!(target_os = "linux"),
                ..Default::default()
            },
        )
        .unwrap();
        for f in &image.functions {
            let immediate = matches!(
                f.name.as_str(),
                "clear_bit" | "mark_bytes" | "toggle_signs" | "wrap"
            );
            let words = image.text[f.offset..f.offset + f.size].as_chunks::<4>().0;
            let has_mask = words
                .iter()
                .any(|w| u32::from_le_bytes(*w) & 0x1f800000 == 0x12000000);
            assert_eq!(has_mask, immediate, "{}", f.name);
            if immediate {
                assert_eq!(f.size, 8, "{}", f.name);
            }
        }
        support::run(&image, driver);
    }
}
