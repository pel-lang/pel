use pel_core::flow::{behavior, compile, Goal};

fn source(guard: &str) -> String {
    format!(
        "fn scan(s: &[u8], x: usize, n: usize) -> usize {{
            let mut i = 0;
            while {guard} {{ i = i + 1; }}
            return i;
        }}"
    )
}

#[test]
fn a_later_progress_test_cannot_skip_evaluation() {
    for first in [
        "s[0] == 1",
        "s[i] == 1",
        "!(s[0] == 1)",
        "(s[0] == 1 || s[1] == 2)",
        "x + 1 == 3",
        "x - 1 == 3",
        "9 / x == 3",
    ] {
        let before = source(&format!("{first} && i < n"));
        let after = source(&format!("i < n && {first}"));
        let before = behavior(&before).unwrap().reference;
        let after = behavior(&after).unwrap().reference;
        assert_ne!(before, after, "{first}");
        let bound = "v0 < (r 3)";
        let check = if first.contains("s[") {
            "(r 0)"
        } else {
            "(r 2)"
        };
        assert!(
            before.find(check).unwrap() < before.find(bound).unwrap(),
            "{before}"
        );
        assert!(
            after.find(bound).unwrap() < after.find(check).unwrap(),
            "{after}"
        );
    }
}

#[test]
fn safe_loops_prove_the_source_order_on_ordinary_bytes() {
    for (guard, contract) in [
        ("s[i] == 0 && i < n", "requires n < s.len()"),
        ("x + 1 == 3 && i < n", "requires x <= 100"),
        ("i < n && x + 1 == 3", "requires n == 0"),
    ] {
        let src = source(guard).replace("-> usize", &format!("-> usize {contract}"));
        let checked = compile(&src, Goal::Execution).unwrap();
        assert_eq!(checked.reference, behavior(&src).unwrap().reference);
        assert_eq!(checked.image, compile(&src, Goal::Image).unwrap().image);
        assert!(checked.whole(), "{}", checked.reasons);
    }
}
