mod support;

use pel_compiler::{arm64, build, object::Object};

fn size(image: &Object, name: &str) -> usize {
    image
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .size
}

#[test]
fn widths_and_proven_limits_remove_only_redundant_guards() {
    let module = build(
        r#"
        pub fn assign(out: &mut [u32], input: &[u32], at: usize) -> usize {
            let v: usize = input[at];
            out[at] = v;
            return v;
        }

        pub fn widened(data: &[i16], at: usize) -> i64 {
            let v: i64 = data[at];
            return v as i16;
        }

        pub fn pick(data: &[u8], a: usize, b: usize, direct: bool) -> usize {
            let mut at = a;
            if direct {
                if a >= data.len() { return 91; }
            } else {
                at = b;
            }
            return data[at];
        }

        pub fn running(data: &mut [u8], value: usize, steps: usize) -> (usize,error) {
            let mut v = value;
            for i in 0..steps {
                data[i] = v;
                v = v.wrapping_add(1);
            }
            return (v,0);
        }

        pub fn checked(out: &mut [i16], x: i64, allow: bool) -> (i64,error) {
            out[0] = 7;
            if allow && (x < -32768 || x > 32767) { return (-3,0); }
            out[1] = x;
            return (out[1],0);
        }

        pub fn combined(n: usize, shift: usize) -> (usize,error) {
            let a = n * 2;
            return (a << shift,0);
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
    for name in ["assign", "widened"] {
        assert!(size(&selected, name) < size(&plain, name), "{name}");
    }
    for image in [plain, selected] {
        support::function(&image, "pick", true, &[]);
        support::function(&image, "assign", true, &[]);
        support::run(
            &image,
            r#"
typedef struct { W value, code; } Pair;
W assign(uint32_t*, W, const uint32_t*, W, W);
int64_t widened(const int16_t*, W, W);
W pick(const uint8_t*, W, W, W, W);
Pair running(uint8_t*, W, W, W);
Pair checked(int16_t*, W, int64_t, W);
Pair combined(W, W);
int main(void) {
    uint32_t out[2] = {37,3}, input[2] = {0, UINT32_MAX};
    if (assign(out,2,input,2,1)!=UINT32_MAX || out[1]!=UINT32_MAX || out[0]!=37) return 1;
    const int16_t words[] = {INT16_MIN,-1,0,1,INT16_MAX};
    for (W i=0; i<5; i++) if (widened(words,5,i)!=words[i]) return 2;
    const int64_t edges[] = {INT64_MIN,-32769,-32768,-1,0,32767,32768,INT64_MAX};
    for (W i=0; i<8; i++) for (W allow=0; allow<2; allow++) {
        int16_t data[] = {-8,-9};
        int64_t x = edges[i];
        Pair p = checked(data,2,x,allow);
        W fits = x >= INT16_MIN && x <= INT16_MAX;
        if (p.code != (!fits && !allow ? 34 : 0)) return 3;
        if ((int64_t)p.value != (fits ? x : allow ? -3 : 0)) return 4;
        if (data[0]!=7 || data[1]!=(fits ? x : -9)) return 5;
    }
    uint8_t data[] = {9,7,3};
    Pair p = running(data,3,254,3);
    if (p.code!=34 || p.value || data[0]!=254 || data[1]!=255 || data[2]!=3) return 6;
    if (pick(data,3,2,8,1)!=3 || pick(data,3,8,2,0)!=3 || pick(data,3,8,2,1)!=91) return 7;
    if (combined(UINT64_MAX,64).code!=75 || combined(1,64).code!=75 || combined(2,1).value!=8) return 8;
    signal(SIGTRAP, trapped);
    pick(data,3,2,3,0);
    return 9;
}
"#,
        );
        support::run(
            &image,
            r#"
W assign(uint32_t*, W, const uint32_t*, W, W);
int main(void) {
    uint32_t in[] = {UINT32_MAX};
    signal(SIGTRAP, trapped);
    assign(NULL,0,in,1,0);
    return 1;
}
"#,
        );
    }
}
