use pel_core::flow::{behavior, compile, Goal};
use pel_core::parse::module::{project, select};

const SOURCE: &str = include_str!("execution_loans.pel");

fn checked(source: &str, name: &str) -> (String, Vec<u8>) {
    let text = select(source, name, &[]).unwrap();
    let chosen = behavior(&text).unwrap();
    let unit = compile(&text, Goal::Execution).unwrap();
    assert_eq!(unit.image, compile(&text, Goal::Image).unwrap().image);
    assert_eq!(unit.reference, chosen.reference);
    assert_eq!(unit.demands, chosen.demands);
    (chosen.reference, unit.image)
}

#[test]
fn identical_offsets_still_depend_on_the_declared_lender() {
    let (b, image) = checked(SOURCE, "length");
    let changed = SOURCE
        .replace("from b", "from a")
        .replace("b[..n]", "a[..n]");
    let (a, other) = checked(&changed, "length");
    assert_eq!(image, other);
    assert_ne!(b, a);
    assert!(b.contains("(((r 4) <= (r 3))) ==> follow_1 r h 1 0 (r 4) h"));
    assert!(a.contains("(((r 4) <= (r 1))) ==> follow_1 r h 1 0 (r 4) h"));
    assert!(b.contains("((v1 <= (r 3))) ==> follow r h"));
    assert!(a.contains("((v1 <= (r 1))) ==> follow r h"));
}

#[test]
fn each_return_is_bounded_in_elements_of_the_actual_window() {
    let (word, _) = checked(SOURCE, "fetch_word");
    assert!(word.contains("(sent 2 = ((r 2) + ((r 4) * 2)))"));
    assert!(word.contains("(sent 3 = (DIFF (r 3) (r 4)))"));
    assert!(word.contains("load 2 h ((r 2) + (((r 4) + v0) * 2))"));
    let (nested, _) = checked(SOURCE, "sample");
    assert!(nested.contains("((r 3) <= (DIFF (r 1) (r 2)))"));
    assert!(
        nested.contains("((((r 2) + (r 3)) <= (r 1))) ==> follow_1 r h 1 (r 2) ((r 2) + (r 3)) h")
    );
}

#[test]
fn separated_writable_results_share_the_returned_memory() {
    let (text, _) = checked(SOURCE, "stamp");
    assert!(text.contains("((r 2) <= (r 3)))) ==> follow_1 r h 1 0 (r 2) (r 3) (r 1) h"));
    assert!(text.contains("(follow_1 sent h 1 v0 v1 v2 v3 v4)"));
    assert!(text.contains("((v1 <= v2))"));
    assert!(text.contains("(put (put v4 ((r 0) + (v0 + (DIFF (r 2) 1))) 31) ((r 0) + v2) 73)"));
}

#[test]
fn forwarding_preserves_the_error_and_the_successful_view() {
    let (text, _) = checked(SOURCE, "prefix_size");
    assert!(text.contains("follow_1 r h 3 0 0 1 h"));
    assert!(text.contains("follow_2 r h 4 0 0 v2 h"));
    assert!(text.contains("follow_2 r h 4 v0 v1 0 h"));
    assert!(text.contains("follow_2 sent h 4 v0 v1 v2 returned"));
}

#[test]
fn either_short_circuit_path_can_return_the_same_value() {
    for name in ["whole_size", "empty_mark"] {
        let (text, _) = checked(SOURCE, name);
        assert_eq!(text.matches("==> follow_1 r h 1 0 h").count(), 2);
        assert!(text.contains("((r 2) < (r 1))"));
        assert!(text.contains("follow_1 r h 4 1 h"));
        let (changed, _) = checked(&SOURCE.replace("s[at] == 0", "s[at] == 7"), name);
        assert_ne!(text, changed);
    }
}

#[test]
fn selection_refuses_escaping_or_conflicting_loans() {
    let direct = project(SOURCE, "choose", &[]).and_then(|text| behavior(&text));
    let error = direct.err().expect("exposed a private slice result");
    assert!(error.contains("choose a concrete caller"), "{error}");
    for (name, source, reason) in [
        (
            "length",
            SOURCE.replace("return b[..n];", "return a[..n];"),
            "declared input",
        ),
        (
            "length",
            SOURCE.replace("return b[..n];", "let mut tmp: [u16; 4]; return tmp[..];"),
            "declared input",
        ),
        (
            "fetch_word",
            SOURCE.replace("return part[0];", "part[0] = 3; return part[0];"),
            "not a writable range",
        ),
        (
            "stamp",
            SOURCE.replace("s[last..]", "s[..first]").replace(
                "requires first <= last, last <= s.len()",
                "requires first <= last, last <= s.len(), first > 0",
            ),
            "overlap",
        ),
    ] {
        let result = select(&source, name, &[]).and_then(|text| behavior(&text));
        let error = result
            .err()
            .unwrap_or_else(|| panic!("selected {name}, expected {reason}"));
        assert!(error.contains(reason), "expected {reason}, got {error}");
    }
}
