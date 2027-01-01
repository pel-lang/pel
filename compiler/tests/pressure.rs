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
