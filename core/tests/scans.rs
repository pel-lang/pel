use pel_core::{route, Goal, Route};

fn listing(src: &str, goal: Goal) -> String {
    match route(src, goal).unwrap() {
        Route::Graph(unit) => unit.listing,
        Route::Tree(_) => String::new(),
    }
}

fn blocks(listing: &str) -> bool {
    listing.contains("Vldr 16") || listing.contains("Wide (Wq")
}

#[test]
fn common_bytes_are_scanned_in_lanes() {
    let sources = [
        include_str!("../examples/line_end.pel"),
        include_str!("../examples/json.pel"),
        include_str!("../examples/tape.pel"),
    ];
    for src in sources {
        assert!(blocks(&listing(src, Goal::Image)));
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
    assert!(!blocks(&listing(digits, Goal::Image)));
    let others = digits.replace("s[i] >= b'0' && s[i] <= b'9'", "s[i] >= b'0'");
    assert!(blocks(&listing(&others, Goal::Image)));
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
    assert!(["theorem sift", "lane_first"].iter().any(|rule| unit.candidate.contains(rule)));
}

#[test]
fn tests_of_one_value_are_joined() {
    let json = listing(include_str!("../examples/json.pel"), Goal::Image);
    assert!(json.contains("Ccmp 1 1 1"));
    assert!(json.contains("Subi"));
}

#[test]
fn a_scan_may_end_before_the_slice() {
    let line = "fn line(s: &[u8], from: usize, end: usize) -> usize
    requires from <= end && end <= s.len()
    ensures from <= result, result <= end
{
    let mut i = from;
    while i < end
        invariant from <= i, i <= end
    {
        if s[i] == 10 { return i; }
        i = i + 1;
    }
    return end;
}
";
    let Route::Graph(unit) = route(line, Goal::Image).unwrap() else {
        panic!("expected a control graph");
    };
    assert!(blocks(&unit.listing));
    assert_eq!(
        unit.facts,
        "6\treadable\tend <= s.len()\n6\torder\ti <= end\n"
    );
    let open = line.replace(" && end <= s.len()", "");
    assert!(!blocks(&listing(&open, Goal::Image)));
}
