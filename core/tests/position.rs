use pel_core::flow::Unit;
use pel_core::parse::define;
use pel_core::{route, Goal, Route};

const BAND: &str = "fn band(x: usize) -> usize {
    if x == 13003 || x == 17007 || x == 250011 || x == 300013 { return 13; }
    if x == 330017 || x == 370019 || x == 470023 || x == 510029 { return 17; }
    if x == 640031 || x == 700037 || x == 880039 || x == 970043 { return 19; }
    if x == 1270047 || x == 3000053 || x == 5450059 || x == 7600061 { return 23; }
    return 41;
}";

fn produce(source: &str) -> Box<Unit> {
    let exact = define(source).unwrap();
    let Route::Graph(proof) = route(&exact.source, Goal::Proof).unwrap() else {
        panic!("expected a graph");
    };
    assert!(proof.whole());
    proof
}

#[test]
fn moving_branch_destinations_keep_their_simulations() {
    let before = produce(BAND);
    let after = produce(&BAND.replace("7600061", "4295032849"));
    assert_ne!(before.image.len(), after.image.len());
    assert_ne!(before.reference, after.reference);
    for proof in [&before, &after] {
        let bytes = proof.image.len();
        assert!(proof
            .candidate
            .contains(&format!("define finish_offset = {bytes};")));
        assert!(proof.candidate.contains("define merge"));
        assert!(proof.candidate.contains("apply join"));
        assert!(proof.candidate.contains("unfold_at h1 [finish_offset_def]"));
    }
    let mut total = 0;
    let mut shared = 0;
    for part in before.candidate.split("\ntheorem go").skip(1) {
        let Some(first) = part.chars().next() else {
            continue;
        };
        if !first.is_ascii_digit() {
            continue;
        }
        let (script, _) = part.split_once("qed").unwrap();
        total += 1;
        if after
            .candidate
            .contains(&format!("\ntheorem go{script}qed"))
        {
            shared += 1;
        }
    }
    assert!(shared > total / 2 && shared < total, "{shared} of {total}");
}

#[test]
fn unrelated_small_bodies_keep_their_literal_pcs() {
    let proof = produce("fn bump(x: usize) -> usize { if x == 1 { return 4; } return 9; }");
    assert!(!proof.candidate.contains("finish_offset"));
    assert!(proof.candidate.contains("p + "));
}
