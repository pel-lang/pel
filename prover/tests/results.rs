use pel_prover::script::Script;

const CONTRACT: &str = "define found (n:num) (i:num) (v:num) =
  (i <= n ==> v = i /\\ v <= n) /\\ (n < i ==> v = n);";

fn script() -> Script {
    let mut s = Script::new().unwrap();
    for text in [
        include_str!("../theories/bool.thy"),
        include_str!("../theories/num.thy"),
        include_str!("../theories/tree.thy"),
        include_str!("../theories/arith.thy"),
    ] {
        s.load(text).unwrap();
    }
    s.load(CONTRACT).unwrap();
    s
}

fn check(s: &mut Script, name: &str, assume: &str, goal: &str) -> Result<(), String> {
    s.load(&format!(
        "theorem {name}: !n i (k:num -> num). {assume} /\\ found n i (k 0) ==> {goal}
proof
  intro
  have made \"found n i (k 0)\" {{ assumption }}
  results value made [found_def]
  rewrite [value]
qed"
    ))
    .map(|_| ())
    .map_err(|e| e.to_string())
}

#[test]
fn only_a_proved_guard_selects_the_result() {
    let s = &mut script();
    check(s, "case1", "i <= n", "k 0 = i").unwrap();
    check(s, "case2", "n < i", "k 0 = n").unwrap();
    check(s, "case3", "i + 1 <= n", "k 0 = i").unwrap();
    for (name, goal) in [("first", "k 0 = i"), ("last", "k 0 = n")] {
        let error = check(s, name, "0 <= i", goal).unwrap_err();
        assert!(error.contains("value"), "{error}");
    }
    assert!(check(s, "case5", "i <= n", "k 0 = n").is_err());
    assert!(check(s, "case6", "n < i", "k 0 = i").is_err());
}
