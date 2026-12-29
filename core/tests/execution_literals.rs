use pel_core::flow::{behavior, compile, events, prefixes, Goal};

fn execution(src: &str) -> String {
    let rules = behavior(src).unwrap();
    let proof = compile(src, Goal::Execution).unwrap();
    assert_eq!(rules.reference, proof.reference);
    assert_eq!(rules.demands, proof.demands);
    assert_eq!(proof.image, compile(src, Goal::Image).unwrap().image);
    rules.reference
}

#[test]
fn ordered_bytes_and_short_circuit_conditions() {
    let src = r#"fn pick(s: &[u8], pos: usize) -> usize {
        if pos < s.len() && s.matches_at(pos + 1, b"\x01\x02\x03\x04\x05\x06\x07\x08abcdefgh\x00") { return pos; }
        return s.len();
    }"#;
    let rules = execution(src);
    let comparison = rules.find("(r 2) < (r 1)").unwrap();
    let checked = rules.find("((r 2) + 1) <= 18446744073709551615").unwrap();
    let first = rules.find("578437695752307201").unwrap();
    let next = rules.find("7523094288207667809").unwrap();
    assert!(comparison < checked && checked < first && first < next);
    assert_ne!(rules, execution(&src.replace("abcdefgh", "abcdefgi")));
    let journal = include_str!("../examples/journal.pel");
    let rules = execution(journal);
    assert_ne!(rules, execution(&journal.replace("DATA", "DATE")));
}

#[test]
fn a_hit_and_every_earlier_miss_are_proved_against_the_byte_contract() {
    let src = include_str!("../examples/find_block.pel");
    let proof = compile(src, Goal::Proof).unwrap();
    assert!(proof.whole(), "{}", proof.reasons);
    assert_eq!(proof.image, compile(src, Goal::Image).unwrap().image);
    assert!(proof.reference.contains("!j."));
    assert!(proof.reference.contains("(h ((r 0) + (j + 6))) = 10"));
    assert!(proof.candidate.contains("apply match_more"));
    assert!(proof.candidate.contains("apply flag_clear"));
    let skipped = src.replace("if s.matches_at", "if i != start && s.matches_at");
    let denied = compile(&skipped, Goal::Execution).unwrap();
    assert!(!denied.whole());
    assert!(denied.reasons.contains("forall j in start.."));
}

#[test]
fn a_loop_tests_the_offset_before_its_later_bound() {
    let src = r#"fn scan(s: &[u8], pos: usize, n: usize) -> usize {
        let mut i = 0;
        while s.matches_at(pos + 1, b"x") && i < n { i = i + 1; }
        return i;
    }"#;
    let before = behavior(src).unwrap().reference;
    let other = src
        .replace("while s.", "while i < n && s.")
        .replace(" && i < n {", " {");
    let after = behavior(&other).unwrap().reference;
    let checked = "((r 2) + 1) <= 18446744073709551615";
    let bound = "v0 < (r 3)";
    assert!(before.find(checked).unwrap() < before.find(bound).unwrap());
    assert!(after.find(bound).unwrap() < after.find(checked).unwrap());
}

#[test]
fn pattern_bindings_preserve_mutability_and_the_empty_offset_check() {
    let src = r#"fn seen(s: &[u8], pos: usize) -> bool {
        let mut yes = s.starts_with(b"x");
        yes = s.matches_at(pos, b"");
        return yes;
    }"#;
    assert!(execution(src).contains("(r 2) <= (r 1)"));
    let invalid = src.replace("let mut yes", "let yes");
    assert!(behavior(&invalid).is_err());
    assert!(compile(&invalid, Goal::Image).is_err());
}

#[test]
fn event_rules_match_only_bytes_returned_by_the_read() {
    let src = r#"system fn read(file: usize, room: &mut [u8]) -> (usize, error) with io
    ensures result.0 <= room.len(), result.1 != 0 ==> result.0 == 0
    = linux 63(file, room, room.len());

fn accepted(s: &[u8]) -> bool { return s.starts_with(b"PEL:"); }

fn route(room: &mut [u8]) -> usize with io {
    let (n, error) = read(0, room);
    if error != 0 { return 2; }
    if accepted(room[0..n]) { return 1; }
    return 0;
}"#;
    for (goal, rules) in [
        (Goal::Events, events(src)),
        (Goal::Prefixes(None), prefixes(src, None)),
    ] {
        let rules = rules.unwrap();
        let proof = compile(src, goal).unwrap();
        assert_eq!(rules.reference, proof.reference);
        assert_eq!(rules.demands, proof.demands);
        assert_eq!(proof.image, compile(src, Goal::Image).unwrap().image);
        assert!(rules.reference.contains("load 4"));
    }
    let before = events(src).unwrap().reference;
    for changed in [
        src.replace("PEL:", "PLE:"),
        src.replace("room[0..n]", "room[0..room.len()]"),
    ] {
        assert_ne!(before, events(&changed).unwrap().reference);
    }
}
