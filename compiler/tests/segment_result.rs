use pel_compiler::{build, contracts, proposal};

fn project(src: &str) -> Result<String, String> {
    let m = build(src).unwrap();
    contracts::exact_result(&m.graphs[m.find("paint").unwrap()], 0)
}

const FILL: &str = "pub fn paint(pixels: &mut [u16], left: usize, right: usize, j: u16) -> error
    requires left <= right, right <= pixels.len()
{
    for p in left..right { pixels[p] = j; }
    return 0;
}";

#[test]
fn status_and_both_unchanged_regions_follow_the_source() {
    let page = project(FILL).unwrap();
    assert_eq!(
        page,
        "fn paint(pixels: &mut [u16], left: usize, right: usize, j: u16) -> error
    stack 0
    requires left <= right, right <= pixels.len()
    ensures result == 0,
        forall jj in 0..left: pixels[jj] == old(pixels[jj]),
        forall jj in left..right: pixels[jj] == j,
        forall jj in right..pixels.len(): pixels[jj] == old(pixels[jj]);
"
    );
    for (statement, code) in [
        ("return 0", "0"),
        ("return 27", "27"),
        ("return left", "left"),
        ("return pixels.len()", "pixels.len()"),
        ("fail 19", "19"),
    ] {
        let source = FILL.replace("return 0", statement);
        let inferred = project(&source).unwrap();
        assert_eq!(
            inferred,
            page.replace("result == 0", &format!("result == {code}"))
        );
        let guide = proposal::from_policy(&inferred).unwrap();
        for text in [
            "-> error",
            "for i in left..right",
            "invariant left <= i",
            "forall j_ in 0..left: pixels[j_] == old(pixels[j_])",
            "forall j_ in left..i: pixels[j_] == j",
            "forall j_ in i..pixels.len(): pixels[j_] == old(pixels[j_])",
            "pixels[i] = j;",
            &format!("return {code};"),
        ] {
            assert!(guide.contains(text), "{guide}");
        }
    }
    for (from, to) in [
        ("0..left", "0..right"),
        ("left..right", "left..pixels.len()"),
        ("right..pixels.len()", "left..pixels.len()"),
        ("old(pixels[jj])", "pixels[0]"),
        ("result == 0", "result <= 0"),
    ] {
        assert!(
            proposal::from_policy(&page.replace(from, to)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn ordered_intervals_support_literals_and_input_reads() {
    for condition in [
        "left < right, right <= pixels.len()",
        "right >= left, pixels.len() >= right",
        "left <= right && right <= pixels.len()",
        "right == left, right <= pixels.len()",
    ] {
        let source = FILL.replace("left <= right, right <= pixels.len()", condition);
        let text = project(&source).unwrap();
        assert!(text.contains("forall jj in left..right"), "{text}");
    }
    let fixed = FILL
        .replace("left <= right, right", "9")
        .replace("left..right", "3..9");
    assert!(project(&fixed).unwrap().contains("forall jj in 3..9:"));
    let source = "pub fn paint(a: &[u64], b: &mut [u64], i: usize, n: usize) -> usize
        requires i <= n, n <= a.len(), n <= b.len()
        { for k in i..n { b[k] = a[k] ^ b[k]; } return n; }";
    let text = project(source).unwrap();
    assert!(text.contains("ensures result == n,"));
    assert!(text.contains("forall j in i..n: b[j] == a[j] ^ old(b[j])"));
    let guide = proposal::from_policy(&text).unwrap();
    assert!(guide.contains("b[i_] = a[i_] ^ b[i_];"));
    assert!(project(&source.replace("n <= a.len(), ", "")).is_err());
}

#[test]
fn missing_bounds_traps_and_other_effects_are_refused() {
    for (from, to) in [
        ("left <= right, ", ""),
        ("left <= right", "right <= left"),
        ("left <= right", "left <= right || left == 7"),
        ("right <= pixels.len()", "left <= pixels.len()"),
        ("pixels[p] = j", "pixels[left] = j"),
        ("pixels[p] = j", "pixels[p] = j; pixels[p] = 7"),
        ("pixels[p] = j", "if p == 0 { return 8; } pixels[p] = j"),
        ("j: u16", "j: u32"),
        ("return 0", "return right + 1"),
        ("return 0", "fail 0"),
        ("return 0", "pixels[0] = j; return 0"),
    ] {
        let source = FILL.replace(from, to);
        assert!(project(&source).is_err(), "{source}");
    }
    let pair = FILL
        .replace("-> error", "-> (usize, error)")
        .replace("return 0", "return (right, 0)");
    assert!(project(&pair).is_err());
}
