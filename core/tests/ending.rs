use pel_core::flow::{compile, Goal};

const SCAN: &str = "fn scan(s: &[u8], start: usize) -> usize
    ensures forall j in start..result:
        j + 3 <= s.len() && s[j] == 1 && s[j + 1] == 2 ==> s[j + 2] != 3
{
    for i in start..s.len() {
        if i <= s.len() && s.len() - i >= 3 &&
            s[i] == 1 && s[i + 1] == 2 && s[i + 2] == 3 { return i; }
    }
    return s.len();
}";

#[test]
fn last_index_substitution_follows_the_comparison() {
    let excluded = compile(SCAN, Goal::Execution).unwrap();
    assert!(excluded.whole());
    assert!(excluded.candidate.contains("unfold_at concluding [ending]"));
    let ordered = SCAN.replace("!= 3", ">= 3").replace("== 3", "< 3");
    let interval = compile(&ordered, Goal::Execution).unwrap();
    assert!(interval.whole());
    assert!(interval.candidate.contains("rewrite [ending]"));
    let wrong = SCAN.replace("!= 3", "!= 4");
    assert!(!compile(&wrong, Goal::Execution).unwrap().whole());
}
