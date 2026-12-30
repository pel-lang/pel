use pel_core::flow::{behavior, compile, Goal};

fn check(src: &str) -> String {
    let chosen = behavior(src).unwrap();
    let unit = compile(src, Goal::Execution).unwrap();
    assert_eq!(chosen.reference, unit.reference);
    assert_eq!(chosen.demands, unit.demands);
    assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
    assert!(unit.candidate.contains("follow_rule1"));
    assert!(unit.reference.contains("inductive follow [rules]:"));
    assert!(unit.demands.contains("follow r h"));
    chosen.reference
}

#[test]
fn source_execution_distinguishes_results_without_an_ensures_clause() {
    let first = check("fn value(x: usize) -> usize { return x; }");
    let second = check("fn value(x: usize) -> usize { return 0; }");
    assert_ne!(first, second);
    assert!(first.contains("follow r h 1 (r 0) h"));
    assert!(second.contains("follow r h 1 0 h"));
}

#[test]
fn branch_and_checked_evaluation() {
    let src = "fn distance(x: usize, y: usize) -> usize {
        if x < y { return y - x; }
        return x - y;
    }";
    let rules = check(src);
    assert!(rules.contains("(r 0) < (r 1)"));
    assert!(rules.contains("(r 1) <= (r 0)"));
    let small = "fn bump(x: usize) -> usize requires x < 9 { return x + 1; }";
    let checked = check(small);
    let wrapping = behavior(&small.replace("x + 1", "x.wrapping_add(1)")).unwrap();
    assert_ne!(checked, wrapping.reference);
    assert!(checked.contains("((r 0) + 1) <= 18446744073709551615"));
}

#[test]
fn two_writes_observe_the_original_first_value() {
    let src = "fn exchange(s: &mut [u8]) -> usize requires s.len() >= 2 {
        let x = s[0];
        s[0] = s[1];
        s[1] = x;
        return x;
    }";
    let rules = check(src);
    assert!(rules.contains("put (put h"));
    assert_ne!(
        rules,
        behavior(&src.replace("s[1] = x;", "")).unwrap().reference
    );
}

#[test]
fn loop_reaches_the_return_with_both_evaluation_and_progress_conditions() {
    let src = "fn count(s: &[u8]) -> usize {
        let mut n = 0;
        for i in 0..s.len() { n = n.wrapping_add(s[i]); }
        return n;
    }";
    let rules = check(src);
    assert!(rules.contains("MOD"));
    assert!(rules.contains("< (r 1)"));
    assert!(rules.contains("(h ((r 0) +"));
}

#[test]
fn a_block_copy_obligation_is_chosen_before_acceleration() {
    let src = "fn zero(s: &mut [u8], k: usize) -> usize requires k <= s.len() {
        for i in 0..k { s[i] = 0; }
        return k;
    }";
    let chosen = behavior(src).unwrap();
    assert_eq!(chosen.reference.matches("(put ").count(), 1);
    if let Ok(unit) = compile(src, Goal::Execution) {
        assert_eq!(chosen.reference, unit.reference);
        assert_eq!(chosen.demands, unit.demands);
    }
}

#[test]
fn evidence_cannot_remove_an_evaluation_condition() {
    for (arguments, requires, condition, expression) in [
        (
            "x: usize, d: usize",
            "",
            "0 < d",
            "let lost = x / d; return x;",
        ),
        (
            "x: usize, d: usize",
            "",
            "d <= x",
            "let lost = x - d; return x;",
        ),
        ("x: usize, d: usize", "", "d <= 63", "return x >> d;"),
        (
            "s: &[u8], i: usize",
            "",
            "i < s.len()",
            "let lost = s[i]; return 7;",
        ),
        ("s: &[u8], i: usize", "", "i < s.len()", "return s[i];"),
        (
            "s: &mut [u8], i: usize",
            "",
            "i < s.len()",
            "s[i] = 3; return 17;",
        ),
        (
            "s: &mut [u8], c: usize",
            "requires s.len() > 0",
            "c <= 255",
            "s[0] = c; return c;",
        ),
    ] {
        let make = |prefix: &str| {
            format!("fn eval({arguments}) -> usize {requires} {{ {prefix} {expression} }}")
        };
        let ordinary = behavior(&make("")).unwrap();
        let marked = behavior(&make(&format!("assert {condition};"))).unwrap();
        assert_eq!(ordinary.reference, marked.reference, "{expression}");
        assert_eq!(ordinary.demands, marked.demands);
    }
    let src = "fn read(x:usize, d:usize) -> usize { return x; }";
    let eager = src.replace("return", "assert 0 < d; let lost = x / d; return");
    let plain = behavior(src).unwrap();
    let guarded = behavior(&eager).unwrap();
    assert_ne!(plain.reference, guarded.reference);
    assert!(guarded.reference.contains("(0 < (r 1))"));
}

#[test]
fn vector_search_justifies_the_scalar_path() {
    let source = r"spec fn rank(a: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else if a[n - 1] == 0 { rank(a, n - 1) + 1 } else { rank(a, n - 1) }
}

fn word_end(a: &[u8], from: usize, k: usize) -> usize
    requires from <= a.len(), rank(a, from) == k
    ensures from <= result, result <= a.len(), rank(a, result) == k, result < a.len() ==> a[result] == 0
{
    let mut at = from;
    while at < a.len()
        invariant from <= at, at <= a.len(), rank(a, at) == k
    {
        if a[at] == 0 { return at; }
        at = at + 1;
    }
    return at;
}";
    let original = behavior(source).unwrap();
    let unit = compile(source, Goal::Execution).unwrap();
    assert_eq!(unit.reference, original.reference);
    assert_eq!(unit.demands, original.demands);
    assert_eq!(unit.image, compile(source, Goal::Image).unwrap().image);
    assert!(unit.candidate.contains("theorem climb"));
    assert!(!unit.reference.contains("theorem climb"));
    assert_ne!(
        unit.reference,
        behavior(&source.replace("a[at] == 0", "a[at] == 1"))
            .unwrap()
            .reference
    );
}

#[test]
fn a_chunk_replays_the_guard_on_each_skipped_index() {
    let src = "fn delimiter(data: &[u8], from: usize) -> usize
    requires from <= data.len()
    ensures from <= result, result <= data.len()
{
    let mut i = from;
    while i < data.len()
        invariant from <= i, i <= data.len()
    {
        if data[i] == 10 || data[i] == 13 { return i; }
        i = i + 1;
    }
    return i;
}";
    let unit = compile(src, Goal::Execution).unwrap();
    assert!(unit.candidate.contains("theorem span"));
    assert_eq!(unit.reference, behavior(src).unwrap().reference);
    assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
    let changed = behavior(&src.replace("== 13", "== 32")).unwrap();
    assert_ne!(unit.reference, changed.reference);
}

#[test]
fn scalar_accumulation_is_the_only_reference_for_the_vector_sum() {
    let src = include_str!("../examples/checksum.pel");
    let unit = compile(src, Goal::Execution).unwrap();
    assert!(unit.candidate.contains("theorem span"));
    assert!(unit.candidate.contains("lane_sum"));
    assert!(!unit.reference.contains("lane_sum"));
    assert_eq!(unit.reference, behavior(src).unwrap().reference);
    assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
}

#[test]
fn vector_writes_cover_the_interval_and_preserve_the_frame() {
    let template = r"fn move_region(a: &mut [u8], d: usize, b: &[u8], f: usize, n: usize) -> usize
    requires d + n <= a.len(), f + n <= b.len()
{
    let mut i = 0;
    while i < n
        invariant i <= n
    {
        a[d + i] = b[f + i];
        i = i + 1;
    }
    return i;
}";
    for size in ["u8", "u16", "u32"] {
        let src = template.replace("u8", size);
        let unit = compile(&src, Goal::Execution).unwrap();
        let chosen = behavior(&src).unwrap();
        assert_eq!(unit.image, compile(&src, Goal::Image).unwrap().image);
        assert_eq!(unit.reference, chosen.reference);
        assert_eq!(unit.demands, chosen.demands);
        assert!(unit.candidate.contains("theorem span"));
        assert!(unit.candidate.contains("have across"));
        assert!(!unit.reference.contains("have across"));
        assert!(!unit.reference.contains("prefix_store"));
        let other = behavior(&src.replace("[d + i]", "[i]")).unwrap();
        assert_ne!(chosen.reference, other.reference);
    }
}

#[test]
fn sparse_dispatch_keeps_ordered_tests_and_each_return() {
    let source = r"fn decode(x: usize, other: usize) -> usize {
    if x == 15 { return other; }
    if x == 29 { return 5; }
    if x == 92 || x == 67 { return 3; }
    if x == 27 { return 11; }
    if x == 13 { return x; }
    return 100;
}";
    let rules = check(source);
    let first = rules.find("(r 0) = 15").unwrap();
    let last = rules.find("(r 0) = 13").unwrap();
    assert!(first < last);
    for (from, to) in [("== 92", "== 90"), ("return other", "return x")] {
        assert_ne!(rules, check(&source.replace(from, to)));
    }
    let defaults = source
        .replace("return other;", "return 100;")
        .replace("return x;", "return 100;")
        .replace("return 5;", "return 100;")
        .replace("return 3;", "return 100;")
        .replace("return 11;", "return 100;");
    let rules = check(&defaults);
    assert_eq!(rules.matches(" 100 h)").count(), 6);
}

#[test]
fn paired_word_writes_use_the_scalar_loop_for_full_groups_and_the_tail() {
    let source = r"fn window(dst: &mut [u64], start: usize, stop: usize, value: usize) -> usize
    requires start <= stop, stop <= dst.len()
{
    for i in start..stop {
        dst[i] = value;
    }
    return stop - start;
}";
    let selected = check(source);
    let unit = compile(source, Goal::Execution).unwrap();
    assert_eq!(selected.matches("(store 8 ").count(), 1);
    assert!(unit.listing.contains("Ext (Ldp 2 0 "));
    assert!(unit.listing.contains("Strq "));
    assert!(unit.candidate.contains("theorem span_path"));
    assert!(!selected.contains("span_path"));
    for (a, b) in [("start..stop", "0..stop"), ("= value;", "= 0;")] {
        assert_ne!(selected, behavior(&source.replace(a, b)).unwrap().reference);
    }
}

#[test]
fn packed_store_helpers_have_distinct_span_lemmas() {
    let src = r"fn fill(a: &mut [u64], value: usize) -> usize {
    for i in 0..a.len() { a[i] = value; }
    return a.len();
}
fn clear(a: &mut [u64]) -> usize {
    for i in 0..a.len() { a[i] = 0; }
    return a.len();
}
fn initialize(left: &mut [u64], right: &mut [u64], value: usize) -> usize {
    let n = fill(left, value);
    let m = clear(right);
    return n.wrapping_add(m);
}";
    let proof = compile(src, Goal::Execution).unwrap().candidate;
    for stem in ["span_path", "prefix_store"] {
        let mut names = std::collections::BTreeSet::new();
        for line in proof.lines().filter_map(|l| l.strip_prefix("theorem ")) {
            if line.starts_with(stem) {
                let (name, _) = line.split_once(':').unwrap();
                assert!(names.insert(name), "duplicate {name}");
                assert!(proof.contains(&format!("apply {name} ")));
            }
        }
        assert_eq!(names.len(), 2);
    }
}
