use pel_prover::script::Script;

fn script() -> Script {
    let mut s = Script::new().unwrap();
    for text in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
        include_str!("../theories/seq.thy"),
    ] {
        s.load(text).unwrap();
    }
    s
}

fn check(s: &mut Script, name: &str, facts: &str, goal: &str) -> Result<(), String> {
    prove(s, name, facts, goal, "shifted")
}

fn prove(s: &mut Script, name: &str, facts: &str, goal: &str, tactic: &str) -> Result<(), String> {
    s.load(&format!(
        "theorem {name}: !s a b c d n x. a <= b /\\ b <= sq_len s /\\ {facts} ==> ({goal})
proof intro; {tactic} qed"
    ))
    .map(|_| ())
    .map_err(|e| e.to_string())
}

#[test]
fn subrange_facts_reach_only_their_own_elements() {
    let s = &mut script();
    let free = "n <= DIFF b a /\\ (!i. i < n ==> ~(sq_at (sq_sub s a b) i = x))";
    check(s, "whole", free, "!j. a <= j /\\ j < a + n ==> ~(sq_at s j = x)").unwrap();
    check(s, "moved", &format!("c = a /\\ {free}"), "!j. c <= j /\\ j < c + n ==> ~(sq_at s j = x)").unwrap();
    let bound = "n <= DIFF b a /\\ (!i. i < n ==> sq_at (sq_sub s a b) i < x)";
    check(s, "order", bound, "!j. a <= j /\\ j < a + n ==> sq_at s j < x").unwrap();
    let nested = "c <= d /\\ d <= DIFF b a /\\ n <= DIFF d c /\\ (!i. i < n ==> sq_at (sq_sub (sq_sub s a b) c d) i = x)";
    check(s, "nested", nested, "!j. a + c <= j /\\ j < a + c + n ==> sq_at s j = x").unwrap();
    s.load("define clear s n x = (n <= sq_len s /\\ (!i. i < n ==> ~(sq_at s i = x)));").unwrap();
    let packed = "clear (sq_of (DIFF b a) (\\i. sq_at s (a + i))) n x";
    prove(s, "packed", packed, "!j. a <= j /\\ j < a + n ==> ~(sq_at s j = x)", "shifted [clear_def]").unwrap();
    assert!(prove(s, "packed_late", packed, "!j. a <= j /\\ j <= a + n ==> ~(sq_at s j = x)", "shifted [clear_def]").is_err());
    for (name, facts, goal) in [
        ("early", free, "!j. j < a + n ==> ~(sq_at s j = x)"),
        ("late", free, "!j. a <= j /\\ j <= a + n ==> ~(sq_at s j = x)"),
        ("long", "(!i. i < n ==> ~(sq_at (sq_sub s a b) i = x))", "!j. a <= j /\\ j < a + n ==> ~(sq_at s j = x)"),
        ("other", free, "!j. a <= j /\\ j < a + n ==> ~(sq_at s j = d)"),
    ] {
        assert!(check(s, name, facts, goal).is_err(), "{name}");
    }
}
