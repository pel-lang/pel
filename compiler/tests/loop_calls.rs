mod support;

use pel_compiler::{arm64, build, object::Object};

const SCORE: &str = r#"
fn distance(a: &[u8], b: &[u8], weights: &[u8], at: usize, total: usize, ceiling: usize) -> usize {
    if total >= ceiling { return ceiling; }
    if at >= a.len() || at >= b.len() || at >= weights.len() { return total; }
    let left = a[at];
    let right = b[at];
    if left == right { return total; }
    let mut delta = 0;
    if left > right { delta = left - right; }
    else { delta = right - left; }
    let extra = delta * weights[at];
    if extra > ceiling - total { return ceiling; }
    return total + extra;
}

fn accumulate(a: &[u8], b: &[u8], weights: &[u8], ceiling: usize) -> usize {
    let mut total = 0;
    let mut pos = 0;
    while pos < a.len() {
        total = distance(a, b, weights, pos, total, ceiling);
        total = distance(a, b, weights, pos + 1, total, ceiling);
        total = distance(a, b, weights, pos + 2, total, ceiling);
        total = distance(a, b, weights, pos + 3, total, ceiling);
        total = distance(a, b, weights, pos + 4, total, ceiling);
        total = distance(a, b, weights, pos + 5, total, ceiling);
        total = distance(a, b, weights, pos + 6, total, ceiling);
        total = distance(a, b, weights, pos + 7, total, ceiling);
        pos = pos + 8;
    }
    return total;
}

pub fn score(a: &[u8], b: &[u8], weights: &[u8], ceiling: usize) -> usize {
    return accumulate(a, b, weights, ceiling);
}

fn main() -> error {
    return score("", "", "", 0);
}
"#;

const HOST: &str = r#"
#include <stdint.h>
#include <assert.h>
typedef uint64_t W;
W score(uint8_t*, W, uint8_t*, W, uint8_t*, W, W);

int main(void) {
    uint8_t a[83], b[83], weights[83];
    for (unsigned i=0; i<83; i++) {
        a[i]=(i*211)^57;
        b[i]=(i%5==0)?a[i]:(uint8_t)(7*i+86);
        weights[i]=i*73;
    }
    for (unsigned n=0; n<=83; n++) {
        for (unsigned k=0; k<=83; k++) {
            W e=0;
            for (unsigned i=0; i<n && i<k && i<81; i++) {
                unsigned d=a[i]>b[i]?a[i]-b[i]:b[i]-a[i];
                e+=d*weights[i];
            }
            W limits[]={0, 1, 65537, e, e + 1, UINT64_MAX};
            for (unsigned i=0; i<6; i++) {
                W c=limits[i];
                assert(score(a,n,b,k,weights,81,c)==(c<e?c:e));
            }
        }
    }
    return 0;
}
"#;

fn run(mut image: Object) {
    image
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .name = "program".into();
    support::run(&image, HOST);
}

#[test]
fn inlining_every_remaining_loop_call_can_reduce_the_stack() {
    let m = build(SCORE).unwrap();
    let options = arm64::Options {
        entry: Some("main"),
        ranges: true,
        abi: arm64::Abi::Mixed,
        linux: cfg!(target_os = "linux"),
        ..Default::default()
    };
    let hold = ["pel_local.distance".to_owned()];
    let kept = arm64::Options {
        keep_calls: &hold,
        ..options
    };
    let fast = arm64::program(&m, &options, false).unwrap();
    let plain = arm64::program(&m, &options, true).unwrap();
    let retained = arm64::program(&m, &kept, false).unwrap();
    let name = "pel_local.distance";
    assert!(fast.inlined.contains(name));
    assert!(!fast.direct.contains_key(name));
    assert!(plain.direct.contains_key(name));
    assert_eq!(retained.direct[name], 8);
    assert!(!retained.inlined.contains(name));
    let straight = build(&SCORE.replace("while pos < a.len()", "if pos < a.len()")).unwrap();
    assert!(arm64::program(&straight, &options, false)
        .unwrap()
        .direct
        .contains_key(name));
    let edited = build(&SCORE.replace("left == right", "left <= right")).unwrap();
    let mut cache = arm64::Cache::default();
    for (source, config) in [
        (&m, &options),
        (&m, &kept),
        (&edited, &options),
        (&m, &options),
    ] {
        let fresh = arm64::program(source, config, false).unwrap();
        let warm = cache.emit(source, config).unwrap();
        assert_eq!(warm.inlined, fresh.inlined);
        assert_eq!(warm.direct, fresh.direct);
        assert_eq!(warm.object, fresh.object);
    }
    let selected = arm64::compile(&m, &options).unwrap();
    support::function(&selected, "pel_local.accumulate", true, &[]);
    for image in [
        selected,
        arm64::compile_without_search(&m, &options).unwrap(),
        arm64::compile(&m, &kept).unwrap(),
    ] {
        run(image)
    }
}
