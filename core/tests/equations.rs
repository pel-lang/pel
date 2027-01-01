use pel_core::parse::{definition_example, equations};

#[test]
fn independent_results_keep_only_their_own_comparisons() {
    let source = include_str!("../../examples/location/reference/steps.pel");
    let page = equations(source).unwrap();
    let (inputs, outputs) = page.split_once("ensures ").unwrap();
    assert!(inputs.contains("left[a] <= x ==> a + d < right.len()"));
    assert!(inputs.contains("left[b] > y ==> b < right.len()"));
    assert!(inputs.contains("left[a] > x && right[a] <= x ==> a + e <= 18446744073709551615"));
    assert!(inputs
        .contains("left[b] <= y && right[b + d] <= y ==> (b + d) + e <= 18446744073709551615"));
    for (field, query, other) in [("result.0", 'x', 'y'), ("result.1", 'y', 'x')] {
        let clauses: Vec<_> = outputs
            .lines()
            .filter(|line| line.contains(field))
            .collect();
        assert_eq!(clauses.len(), 4);
        for clause in clauses {
            assert_eq!(clause.matches(query).count(), 2, "{clause}");
            assert!(!clause.contains(other), "{clause}");
        }
    }
    let sample = definition_example(
        source,
        "example\nleft=[5,8]\nright=[8,7,6,10,9]\na=0\nb=1\nx=5\ny=7\nd=3\ne=1",
    )
    .unwrap();
    assert!(sample.contains("defined, value (3, 2)"), "{sample}");
}

#[test]
fn a_shared_branch_stays_when_both_results_depend_on_it() {
    let source = "fn offer(a: usize, b: usize) -> (usize, usize) {
        if a > b { return (a, b); }
        if a == 0 { return (a, 1); }
        return (b, a);
    }";
    let page = equations(source).unwrap();
    for goal in [
        "a > b ==> result.0 == a",
        "a > b ==> result.1 == b",
        "a <= b && a == 0 ==> result.1 == 1",
        "a <= b && a != 0 ==> result.0 == b",
    ] {
        assert!(page.contains(goal), "{page}");
    }
}

#[test]
fn original_contract_and_obligations_for_unused_work_survive() {
    let page = equations(
        "fn price(x: usize, d: usize) -> usize
        requires x <= 99
        ensures result < 200
    {
        let unused = x / d;
        return x + 1;
    }",
    )
    .unwrap();
    for goal in [
        "requires x <= 99",
        "d != 0",
        "ensures result < 200",
        "result == x + 1",
    ] {
        assert!(page.contains(goal), "{page}");
    }
    let wrapped = equations("fn inc(x: usize) -> usize { return x.wrapping_add(1); }").unwrap();
    assert!(wrapped.contains("result == x.wrapping_add(1)"));
    assert!(!wrapped.contains("requires"));
}

#[test]
fn helper_requirements_use_the_callers_inputs() {
    let page = equations(
        "fn one(data: &[u8], n: usize) -> usize
        requires n < 300 { return data[n]; }
    fn read(bytes: &[u8], index: usize) -> usize {
        if index == 0 { return 0; }
        return one(bytes, index);
    }",
    )
    .unwrap();
    for goal in [
        "index != 0 ==> index < 300",
        "index != 0 ==> index < bytes.len()",
        "index == 0 ==> result == 0",
        "index != 0 ==> result == bytes[index]",
    ] {
        assert!(page.contains(goal), "{page}");
    }
}

#[test]
fn unsupported_effects_and_missing_results_leave_the_question_open() {
    for source in [
        "fn fail(x: usize) -> usize { return x / 0; }",
        "fn write(a: &mut [u8]) -> usize { a[0] = 1; return 0; }",
        "fn many() -> (usize, usize, usize) { return (1, 2, 3); }",
        "fn saved(x: usize) -> usize stack 32 { return x; }",
    ] {
        assert!(equations(source).is_err(), "{source}");
    }
}

#[test]
fn merge_checks_before_removing_implied_guards() {
    let page = equations(
        "fn shifted(a: &[u8], b: &[u8], i: usize) -> usize {
        if i < a.len() { return b[a[i]] + 1; }
        return b[a[i]] + 2;
    }",
    )
    .unwrap();
    assert!(
        page.contains("requires i < a.len(),\n        a[i] < b.len()\n"),
        "{page}"
    );
    let page = equations(
        "fn at(a: &[u8], i: usize) -> usize {
        if i >= a.len() { return 0; }
        return a[i];
    }",
    )
    .unwrap();
    assert!(!page.contains("requires"), "{page}");
    let page = equations(
        "fn sample(a: &[u8], i: usize, d: usize) -> usize {
        if d > 0 { return a[i / d]; }
        return a[i / d];
    }",
    )
    .unwrap();
    assert!(
        page.contains("requires d != 0,\n        i / d < a.len()"),
        "{page}"
    );
}
