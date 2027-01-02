mod support;

use pel_compiler::{arm64, build};

fn list(n: usize, f: impl Fn(usize) -> String) -> String {
    (0..n).map(f).collect::<Vec<_>>().join(", ")
}

#[test]
fn shuffled_arguments_survive_foreign_calls() {
    for n in [9, 16, 49] {
        let mut names = (0..n).map(|i| format!("v{i}")).collect::<Vec<_>>();
        let forward = names.join(", ");
        let backward = list(n, |i| names[n - 1 - i].clone());
        names[..8].rotate_left(1);
        names[8..].reverse();
        let shuffle = names.join(", ");
        let params = list(n, |i| format!("v{i}: usize"));
        let source = format!(
            r#"
extern fn capture({params}) -> (usize, error) with io;
fn rotate({params}) -> (usize, error) with io {{
    return (capture({shuffle})?, 0);
}}
pub fn pressure({params}) -> (usize, error) with io {{
    let saved = v0 ^ v8;
    let first = rotate({forward})?;
    let second = rotate({backward})?;
    return (saved ^ first ^ (second >> 1), 0);
}}
"#
        );
        let module = build(&source).unwrap();
        let image = arm64::compile(&module, &Default::default()).unwrap();
        support::function(
            &image,
            "pressure",
            false,
            &["pel_local.rotate", "pel_local.rotate"],
        );
        let inputs = list(n, |i| format!("input[{i}]"));
        let params = list(n, |i| format!("W v{i}"));
        let driver = format!(
            r#"
#include <stdio.h>
enum {{ N = {n} }};
typedef struct {{ W value, error; }} Result;
Result pressure({params});
static W input[N], fail, calls;
static const W fault = UINT64_C(0x12345678abcdef01);
Result pel_host_capture({params}) {{
    W actual[] = {{{forward}}};
    ++calls;
    for (W i = 0; i < N; ++i) {{
        W j = i < 8 ? (i + 1) % 8 : N + 7 - i;
        if (calls == 2) j = N - 1 - j;
        if (actual[i] != input[j]) {{
            fprintf(stderr, "%d arguments, call %u, wrong word %u\n", N, (unsigned)calls, (unsigned)i);
            _Exit(1);
        }}
    }}
    return (Result){{actual[0], calls == fail ? fault : 0}};
}}
int main(void) {{
    for (W seed = 0; seed < N; ++seed) {{
        for (W i = 0; i < N; ++i) input[i] = (seed * N + i) * UINT64_C(0x9e3779b97f4a7c15);
        input[seed] = UINT64_MAX;
        W expected = input[0] ^ input[8] ^ input[1] ^ (input[N-2] >> 1);
        for (fail = 0; fail <= 2; ++fail) {{
            calls = 0;
            Result result = pressure({inputs});
            if (calls != (fail == 1 ? 1 : 2)) return 2;
            if (result.error != (fail ? fault : 0)) return 3;
            if (!fail && result.value != expected) return 4;
        }}
    }}
    return 0;
}}
"#
        );
        support::run(&image, &driver);
        let options = arm64::Options {
            ranges: true,
            ..Default::default()
        };
        support::run(&arm64::compile(&module, &options).unwrap(), &driver);
    }
}
#[test]
fn optional_calls_preserve_live_words_through_success_and_failure() {
    let module = build(
        r#"
extern fn inspect(a:usize,b:usize,c:usize,d:usize,e:usize,f:usize,g:usize,h:usize) -> (usize,error) with io;

fn choose_path(a:usize,b:usize,c:usize,d:usize,e:usize,f:usize,g:usize,h:usize) -> (usize,error) with io {
    if a == 0 { return (b, 0); }
    let checked = inspect(h, g, f, e, d, c, b, a)?;
    return (checked ^ a ^ b ^ c ^ d ^ e ^ f ^ g ^ h, 0);
}

pub fn exercise(a:usize,b:usize,c:usize,d:usize,e:usize,f:usize,g:usize,h:usize) -> (usize,error) with io {
    return choose_path(a,b,c,d,e,f,g,h);
}
"#,
    ).unwrap();
    let driver = r#"
typedef struct { W value, error; } Result;
Result exercise(W,W,W,W,W,W,W,W);
static W calls;
Result pel_host_inspect(W h,W g,W f,W e,W d,W c,W b,W a) {
    ++calls;
    if (h!=47 || g!=31 || f!=22 || e!=16 || d!=5 || c!=4 || b!=3) _Exit(8);
    return (Result){a + h, a == 5 ? 71 : 0};
}
int main(void) {
    for (W i=0; i<50; ++i) {
        calls=0;
        Result r=exercise(i,3,4,5,16,22,31,47);
        if (calls!=(i!=0)) return 1;
        if (r.error!=(i==5 ? 71 : 0)) return 2;
        W expected=i==0 ? 3 : ((i+47)^i^3^4^5^16^22^31^47);
        if (!r.error && r.value!=expected) return 3;
    }
    return 0;
}
"#;
    for ranges in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                ranges,
                ..Default::default()
            },
        )
        .unwrap();
        let s = image
            .functions
            .iter()
            .find(|f| f.name == "pel_local.choose_path")
            .unwrap();
        let code = &image.text[s.offset..s.offset + s.size];
        let save = code
            .as_chunks::<4>()
            .0
            .iter()
            .position(|w| u32::from_le_bytes(*w) & 0xffc0_03ff == 0xd100_03ff)
            .unwrap();
        assert_eq!(save > 0, ranges);
        support::run(&image, driver);
    }
}
