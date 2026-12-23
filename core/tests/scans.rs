use pel_core::{route, Goal, Route};

fn listing(src: &str, goal: Goal) -> String {
    match route(src, goal).unwrap() {
        Route::Graph(unit) => unit.listing,
        Route::Tree(_) => String::new(),
    }
}

#[test]
fn common_bytes_are_scanned_in_lanes() {
    let sources = [
        include_str!("../examples/line_end.pel"),
        include_str!("../examples/json.pel"),
        include_str!("../examples/tape.pel"),
    ];
    for src in sources {
        assert!(listing(src, Goal::Image).contains("Vldr 16"));
    }
}

#[test]
fn rare_bytes_are_scanned_one_at_a_time() {
    let digits = "fn digits(s: &[u8]) -> usize
    ensures result <= s.len()
{
    let mut i = 0;
    while i < s.len() && s[i] >= b'0' && s[i] <= b'9' {
        i = i + 1;
    }
    return i;
}
";
    assert!(!listing(digits, Goal::Image).contains("Vldr"));
    let others = digits.replace("s[i] >= b'0' && s[i] <= b'9'", "s[i] >= b'0'");
    assert!(listing(&others, Goal::Image).contains("Vldr 16"));
}

#[test]
fn a_short_function_can_stay_scalar() {
    let src = include_str!("../examples/line_end.pel");
    assert!(matches!(route(src, Goal::Scalar).unwrap(), Route::Tree(_)));
}

#[test]
fn a_scan_has_a_proof() {
    let src = include_str!("../examples/line_end.pel");
    let Route::Graph(unit) = route(src, Goal::Proof).unwrap() else {
        panic!("expected a control graph");
    };
    assert!(unit.candidate.contains("theorem sift"));
}

#[test]
fn tests_of_one_value_are_joined() {
    let json = listing(include_str!("../examples/json.pel"), Goal::Image);
    assert!(json.contains("Ccmp 1 1 1"));
    assert!(json.contains("Subi"));
}
