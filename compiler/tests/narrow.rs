pub mod support;

use pel_compiler::{arm64, build};

#[test]
fn public_inputs_use_the_low_bits_before_guards_and_scans() {
    let module = build(
        r#"
        pub fn fields(a:u8, b:u16, c:u32, flag:bool, tag:usize)->usize
            requires a < 100
        {
            if flag {return tag;}
            return a + b + c;
        }
        pub fn first(s:&[u8], value:u8)->usize {
            for i in 0..s.len() {
                if s[i] == value {return i;}
            }
            return s.len();
        }
        "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    for image in [
        arm64::compile(&module, &options).unwrap(),
        arm64::compile_without_search(&module, &options).unwrap(),
    ] {
        let first = image.functions.iter().find(|f| f.name == "first").unwrap();
        assert_eq!(
            image.text[first.offset..first.offset + 4],
            0xd3401c42u32.to_le_bytes()
        );
        support::run(
            &image,
            r#"
            W fields(W,W,W,W,W);
            W first(const uint8_t*,W,W);
            int main(void) {
                const W high = UINT64_C(1) << 32;
                const W all = UINT64_MAX;
                if (fields(high+65,all,all,256,all) != 65+UINT16_MAX+(W)UINT32_MAX) return 1;
                if (fields(256,0,0,high+1,all) != all) return 2;
                uint8_t data[97] = {0};
                data[67] = 255;
                if (first(data,1,256) != 0 || first(data,1,high) != 0) return 3;
                if (first(data,97,all) != 67 || first(data,97,high+1) != 97) return 4;
                return 0;
            }
            "#,
        );
    }
}

#[test]
fn changing_the_input_width_invalidates_reused_code() {
    let mut cache = arm64::Cache::default();
    let options = arm64::Options::default();
    for ty in ["usize", "u8", "u16", "u32", "usize"] {
        let source = format!("pub fn widen(x:{ty})->usize {{return x;}}");
        let module = build(&source).unwrap();
        let cached = cache.emit(&module, &options).unwrap();
        assert_eq!(cached.reused, 0);
        assert_eq!(cached.object, arm64::emit(&module, &options).unwrap());
        assert_eq!(cache.emit(&module, &options).unwrap().reused, cached.total);
    }
}
