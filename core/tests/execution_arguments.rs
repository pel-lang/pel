use pel_core::{behavior, flow, route, Goal, Route};

fn inputs(n: usize) -> String {
    (0..n)
        .map(|i| format!("a{i}: usize"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn checked(src: &str) -> flow::Unit {
    let selected = behavior(src).unwrap();
    let Route::Graph(ordinary) = route(src, Goal::Image).unwrap() else {
        panic!("expected ordinary graph code")
    };
    let Route::Graph(unit) = route(src, Goal::Execution).unwrap() else {
        panic!("missing execution proof")
    };
    assert_eq!(unit.image, ordinary.image);
    assert_eq!(unit.reference, selected.reference);
    assert_eq!(unit.demands, selected.demands);
    assert!(unit.candidate.contains("exact_image"));
    *unit
}

#[test]
fn incoming_words_come_from_the_entry_stack_pointer() {
    for words in [9, 12, 13, 20] {
        let last = words - 1;
        let src = format!(
            "fn pick({}) -> (usize, usize) {{ return (a7, a{last}); }}",
            inputs(words)
        );
        let unit = checked(&src);
        let bytes = 8 * (words - 8);
        let expected =
            format!("MOD (r 31) 16 = 0 /\\ ordinary (r 31) {bytes} h /\\ permits R (r 31) {bytes}");
        assert!(unit.reference.contains(&expected));
        for i in 8..words {
            let value = format!("(load 8 h (r 31 + {}))", 8 * (i - 8));
            assert!(unit.reference.contains(&value));
        }
        assert!(unit.reference.contains("expected_low (lowered r h) h t"));
        assert!(unit
            .demands
            .contains("laws_low (lowered r h) h answer after"));
        assert!(unit.candidate.contains("apply front_steps"));
        assert_ne!(
            unit.reference,
            behavior(&src.replace(&format!("a{last});"), "a6);"))
                .unwrap()
                .reference
        );
    }
}

#[test]
fn only_writable_ranges_must_avoid_incoming_words() {
    let split = format!("fn split({}, x: &mut [u64]) -> usize requires 1 <= x.len() {{ x[0] = a2; return x.len(); }}", inputs(7));
    let rules = checked(&split).reference;
    assert!(rules.contains("separate ((lowered r h) 7) ((lowered r h) 8 * 8) (r 31) 8"));
    let far = format!("fn fill({}, x: &mut [u64], last: usize) -> usize requires 1 <= x.len() {{ x[0] = last; return x.len(); }}", inputs(12));
    let rules = checked(&far).reference;
    assert!(rules.contains("separate (dget (lowered r h) 0) (dget (lowered r h) 1 * 8) (r 31) 56"));
    let read = far
        .replace("&mut ", "&")
        .replace("x[0] = last; return x.len()", "return x[0]");
    assert!(!checked(&read).reference.contains("separate "));
}

#[test]
fn internal_words_are_bound_in_the_same_lanes_before_and_after_inlining() {
    let args = (0..20)
        .rev()
        .map(|i| format!("a{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        "fn pick({0}) -> usize {{ return a19 ^ a18; }}
        fn run({0}) -> usize {{ let x = pick({args}); return x ^ a1; }}",
        inputs(20)
    );
    let inline = checked(&format!("inline {src}"));
    assert!(inline.candidate.contains("have child"));
    assert!(inline.reference.contains("(dget sent 7 = (r 0))"));
    assert!(!inline.reference.contains("sent 19 ="));
    let kept = src.replace(
        "return a19 ^ a18;",
        "if a19 != 0 { return a19; } return a18;",
    );
    let unit = checked(&kept);
    assert!(unit.reference.contains("(dget sent 7 = (r 0))"));
    assert!(unit.reference.contains("(sent 0 = (dget r 7))"));
    assert!(unit.listing.contains("Bl "));
}

#[test]
fn unsupported_public_signatures_do_not_get_execution_rules() {
    for args in [inputs(21), inputs(9).replace("a0: usize", "a0: u8")] {
        let src = format!("fn pick({args}) -> usize {{ return a1; }}");
        assert!(behavior(&src).is_err());
        assert!(route(&src, Goal::Execution).is_err());
    }
}
