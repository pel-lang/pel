mod support;

use pel_compiler::{arm64, build, object::Object};

fn loads(image: &Object, name: &str) -> usize {
    let f = image.functions.iter().find(|f| f.name == name).unwrap();
    image.text[f.offset..f.offset + f.size]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|bytes| u32::from_le_bytes(*bytes))
        .filter(|word| {
            word & 0x3e40_0000 == 0x3840_0000
                || matches!(word & 0xfec0_0000, 0x3880_0000 | 0x7880_0000 | 0xb880_0000)
        })
        .count()
}

#[test]
fn repeated_fields_and_loop_readbacks_observe_the_latest_write() {
    let module = build(
        r#"
        struct Row { stamp:u32, tag:u32, value:u32 }

        pub fn mark(rows:&mut[Row], i:usize, stamp:u32)->usize {
            let saved = rows[i].value;
            rows[i].stamp = stamp;
            return saved.wrapping_add(rows[i].value) ^ rows[i].stamp;
        }

        pub fn accumulate(data:&mut[usize], n:usize)->(usize,error) {
            let mut sum = 0;
            for i in 0..n {
                data[i] = data[i].wrapping_add(data[i]);
                sum = sum.wrapping_add(data[i]);
            }
            return (sum,0);
        }

        pub fn negative(data:&[i16], i:usize)->i64 {
            if data[i] < 0 { return data[i]; }
            return 0;
        }

        pub fn put(data:&mut[usize], i:usize, value:usize)->usize {
            data[i] = value;
            return data[i];
        }

        pub fn guarded(data:&[u8], i:usize)->usize {
            return data[i] | data[i];
        }
        "#,
    )
    .unwrap();
    let options = arm64::Options {
        ranges: true,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let plain = arm64::compile_without_search(&module, &options).unwrap();
    let selected = arm64::compile(&module, &options).unwrap();
    for (name, count) in [
        ("mark", 3),
        ("accumulate", 3),
        ("negative", 2),
        ("guarded", 2),
    ] {
        assert_eq!(loads(&plain, name), count, "{name}");
        assert_eq!(loads(&selected, name), 1, "{name}");
    }
    assert_eq!(loads(&plain, "put"), 1);
    assert_eq!(loads(&selected, "put"), 0);
    for image in [plain, selected] {
        support::function(&image, "guarded", true, &[]);
        support::run(
            &image,
            r#"
typedef struct { W value, code; } Pair;
typedef struct { uint32_t stamp, tag, value; } Row;
W mark(Row *, W, W, W), guarded(const uint8_t *, W, W);
Pair accumulate(W *, W, W);
W put(W *, W, W, W);
int64_t negative(const int16_t *, W, W);
int main(void) {
    Row rows[2] = {{0,3,5}, {1,7,11}};
    if (mark(rows,2,1,UINT64_MAX) != (22 ^ UINT32_MAX) || rows[1].stamp != UINT32_MAX ||
        rows[1].tag != 7 || rows[1].value != 11 || rows[0].stamp) return 1;
    int16_t signed_data[] = {0, -1, INT16_MIN, INT16_MAX};
    for (W i = 0; i < 4; i++) {
        if (negative(signed_data,4,i) != (signed_data[i]<0 ? signed_data[i] : 0)) return 2;
    }
    for (W n=0; n<=4; n++) {
        W data[] = {3, UINT64_MAX, 7}, expected = 0;
        Pair result = accumulate(data,3,n);
        for (W i=0; i<3; i++) {
            W v = i == 0 ? 3 : i == 1 ? UINT64_MAX : 7;
            if (i<n) { v += v; expected += v; }
            if (data[i] != v) return 3;
        }
        if (result.code != (n>3 ? 34 : 0) || result.value != (n>3 ? 0 : expected)) return 4;
    }
    if (guarded((uint8_t[]){211},1,0) != 211) return 5;
    W slot[] = {7,0,12};
    if (put(slot,3,1,99)!=99 || slot[0]!=7 || slot[1]!=99 || slot[2]!=12) return 6;
    signal(SIGTRAP, trapped);
    guarded(NULL,0,0);
    return 7;
}
"#,
        );
    }
}

#[test]
fn a_checked_prefix_needs_a_positive_step_for_a_safe_index() {
    let module = build(
        r#"
        pub fn previous(data:&[u8], end:usize, step:usize)->usize {
            if end > data.len() { return 300; }
            if step == 0 { return 301; }
            if step > end { return 302; }
            return data[end.wrapping_sub(step)];
        }

        pub fn from_end(data:&[u8], step:usize)->usize {
            if step > data.len() { return 300; }
            return data[data.len().wrapping_sub(step)];
        }
        "#,
    )
    .unwrap();
    for linux in [false, true] {
        let options = arm64::Options {
            ranges: true,
            linux,
            ..Default::default()
        };
        let plain = arm64::compile_without_search(&module, &options).unwrap();
        let selected = arm64::compile(&module, &options).unwrap();
        support::function(&plain, "previous", true, &[]);
        support::function(&selected, "previous", false, &[]);
        for image in [plain, selected] {
            support::function(&image, "from_end", true, &[]);
            if linux == cfg!(target_os = "linux") {
                support::run(
                    &image,
                    r#"
W previous(const uint8_t *, W, W, W), from_end(const uint8_t *, W, W);
int main(void) {
    uint8_t bytes[] = {3, 5, 255};
    for (W end=0; end<=4; ++end) for (W step=0; step<=4; ++step) {
        W want = end>3 ? 300 : step==0 ? 301 : step>end ? 302 : bytes[end-step];
        if (previous(bytes,3,end,step) != want) return 1;
    }
    if (from_end(bytes,3,3) != 3 || from_end(bytes,3,UINT64_MAX) != 300) return 2;
    signal(SIGTRAP, trapped);
    from_end(bytes,3,0);
    return 3;
}
"#,
                );
            }
        }
    }
}

#[test]
fn writes_calls_and_checks_remain_ordered() {
    let module = build(
        r#"
        pub fn replace(data:&mut[u8], j:usize, value:usize)->error {
            data[j] = value;
            return 0;
        }
        pub fn edit(data:&mut[u8], i:usize, j:usize, value:usize, mode:usize)->(usize,error) {
            let before = data[i:le u16];
            if mode == 1 { data[j] = value; }
            if mode == 2 { replace(data,j,value)?; }
            return (before ^ data[i:le u16],0);
        }
        pub fn convert(data:&mut[u8], i:usize, value:i64, d:usize)->(usize,error) {
            data[i:be i16] = value;
            return (data[i:le u16] / d,0);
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
        arm64::compile_without_search(&module, &options).unwrap(),
        arm64::compile(&module, &options).unwrap(),
    ] {
        support::function(&image, "edit", false, &["replace"]);
        support::run(
            &image,
            r#"
typedef struct { W value,code; } Pair;
Pair edit(uint8_t *, W, W, W, W, W);
Pair convert(uint8_t *, W, W, int64_t, W);
int main(void) {
    for (W i=0; i<4; i++) for (W j=0; j<=4; j++)
    for (W m=0; m<=2; m++) for (W x=255; x<=256; x++) {
        uint8_t data[] = {5,9,17,33}, expected[] = {5,9,17,33};
        Pair p = edit(data,4,i,j,x,m);
        W fail = i>2 || (m && (j==4 || x>255));
        W result = 0;
        if (!fail && m) {
            if (j>=i && j-i<2) result = (x ^ expected[j]) << (8*(j-i));
            expected[j] = x;
        }
        if (p.code != (fail ? 34 : 0) || p.value != result) return 1;
        for (W k=0; k<4; k++) if (data[k]!=expected[k]) return 2;
    }
    for (W d=0; d<4; d++) {
        uint8_t data[] = {1,2,3};
        Pair p = convert(data,3,1,-32769,d);
        if (p.code!=34 || p.value || data[0]!=1 || data[1]!=2 || data[2]!=3) return 3;
        p = convert(data,3,1,-32767,d);
        if (p.code!=(d ? 0 : 33) || p.value!=(d ? 384/d : 0) ||
            data[0]!=1 || data[1]!=128 || data[2]!=1) return 4;
    }
    return 0;
}
"#,
        );
    }
}
