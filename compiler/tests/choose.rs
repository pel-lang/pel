pub mod support;
use pel_compiler::{arm64, build};

const PROGRAM: &str = r#"
    pub fn reserve(start: usize, count: usize, end: usize) -> usize
        requires start <= end, count <= end - start
        ensures start <= result, result + count <= end
    { choose; }

    pub fn choose(start: usize, count: usize, end: usize) -> usize
        requires start <= end, count <= end - start
        ensures start <= result, result + count <= end
    { return end - count; }

    pub fn remaining(used: usize, size: usize) -> usize
        requires used <= size
        ensures used + result == size
    { choose; }

    pub fn fit(x: usize, lo: usize, hi: usize) -> usize
        requires lo <= hi
        ensures lo <= result, result <= hi, x < lo ==> result == lo,
            x >= lo && x <= hi ==> result == x, x > hi ==> result == hi
    { choose; }

    pub fn distance(a: usize, b: usize) -> usize
        ensures a <= b ==> a + result == b, a > b ==> b + result == a
    { choose; }

    pub fn prefix(data: &[u16], cap: usize) -> usize
        ensures result <= data.len(), result <= cap, result == data.len() || result == cap
    { choose; }

    pub fn flooring(a: usize, b: usize) -> usize
        ensures result == (a - b) + b
    { choose; }

    pub fn saturated(a: usize, b: usize) -> usize
        ensures result == a - (a - b)
    { choose; }

    pub fn ordered(a: usize, b: usize) -> usize
        ensures a - b == 0 ==> result == 10, a - b != 0 ==> result == 20
    { choose; }

    pub fn rounded() -> usize
        ensures result * 3 >= 10, result * 2 < 9
    { choose; }
"#;

#[test]
fn explicit_choices_rank_distinct_native_implementations() {
    let m = build(PROGRAM).unwrap();
    let get = |name: &str| m.graphs.iter().find(|g| g.symbol() == name).unwrap();
    let costs = &get("reserve").alternatives;
    assert!(costs.len() >= 2);
    assert!(costs.windows(2).all(|w| w[0].0 <= w[1].0));
    assert_eq!(costs[0].1, "return start;");
    assert!(costs
        .iter()
        .any(|(bytes, c)| *bytes > costs[0].0 && c == "return end - count;"));
    assert!(get("choose").alternatives.is_empty());
    let code = arm64::compile(
        &m,
        &arm64::Options {
            ranges: true,
            ..Default::default()
        },
    )
    .unwrap();
    let f = code.functions.iter().find(|f| f.name == "reserve").unwrap();
    assert_eq!(f.size, costs[0].0);
}

#[test]
fn relations_hold_at_word_boundaries_and_preserve_input_checks() {
    let m = build(PROGRAM).unwrap();
    for (ranges, assume_inputs) in [(false, false), (true, false), (true, true)] {
        let image = arm64::compile(
            &m,
            &arm64::Options {
                linux: cfg!(target_os = "linux"),
                ranges,
                assume_inputs,
                ..Default::default()
            },
        )
        .unwrap();
        let driver = r#"
#include <assert.h>
extern W reserve(W,W,W), choose(W,W,W), remaining(W,W), fit(W,W,W);
extern W ordered(W,W), flooring(W,W), saturated(W,W), distance(W,W), prefix(const uint16_t*,W,W), rounded(void);
int main(void) {
    W v[] = {0,1,2,3,511,1ull<<63,UINT64_MAX-1,UINT64_MAX};
    uint16_t data[8] = {0};
    assert(rounded() == 4);
    for (unsigned i=0; i<8; i++) {
        W a=v[i];
        for (unsigned j=0; j<8; j++) {
            W b=v[j];
            assert(ordered(a,b) == (a <= b ? 10 : 20));
            assert(flooring(a,b) == (a > b ? a : b));
            assert(saturated(a,b) == (a < b ? a : b));
            assert(distance(a,b) == (a <= b ? b-a : a-b));
            assert(prefix(data,i,b) == (i <= b ? i : b));
            if (a>b) continue;
            assert(remaining(a,b) == b-a);
            for (unsigned k=0; k<8; k++) {
                W x=v[k];
                assert(fit(x,a,b) == (x<a ? a : x>b ? b : x));
                if (x>b-a) continue;
                W p=reserve(a,x,b);
                assert(a<=p && p<=b-x);
                assert(choose(a,x,b) == b-x);
            }
        }
    }
    return 0;
}
"#;
        support::run(&image, driver);
        if !assume_inputs {
            support::run(
                &image,
                r#"
extern W reserve(W,W,W);
int main(void) {
    signal(SIGTRAP,trapped);
    reserve(1,UINT64_MAX,5);
    return 1;
}
"#,
            );
        }
    }
}

#[test]
fn incomplete_search_never_silently_supplies_a_value() {
    for (suffix, reason) in [
        ("{ choose; }", "postcondition"),
        ("ensures x <= 5 { choose; }", "postcondition"),
        ("ensures result > x { choose; }", "no implementation"),
        ("ensures result < x { choose; }", "no implementation"),
        (
            "ensures result >= x, result != x { choose; }",
            "no implementation",
        ),
        ("ensures result == x % 2 { choose; }", "affine"),
        (
            "ensures result == 1 { if x == 0 { choose; } return 1; }",
            "entire",
        ),
        ("ensures result == x { let y = x; choose; }", "entire"),
        ("with io ensures result == 1 { choose; }", "pure"),
    ] {
        let err = build(&format!("pub fn f(x: usize) -> usize {suffix}")).unwrap_err();
        assert!(err.contains(reason), "{suffix}: {err}");
    }
    for contract in [
        "ensures result - b + b == a",
        "requires a - b == 0 ensures result == a, result == b",
    ] {
        let err = build(&format!(
            "pub fn f(a: usize, b: usize) -> usize {contract} {{ choose; }}"
        ))
        .unwrap_err();
        assert!(err.contains("no implementation"), "{err}");
    }
    let err =
        build("pub fn f(x: &mut [u8]) -> usize ensures result == x.len() { choose; }").unwrap_err();
    assert!(err.contains("read-only"), "{err}");
}
