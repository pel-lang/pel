use pel_core::flow::{behavior, compile, Goal};
use std::collections::BTreeSet;

const CHAIN: &str = "fn nibble(x: usize) -> usize { return x & 15; }
fn pair(a: usize, b: usize) -> usize {
    let x = nibble(a);
    let y = nibble(b);
    return x | y << 4;
}
fn mix(a: usize, b: usize, c: usize) -> usize {
    let v = pair(a, b);
    return v ^ c;
}";

fn chosen(source: &str) -> String {
    let claim = behavior(source).unwrap();
    let proof = compile(source, Goal::Execution).unwrap();
    assert_eq!(proof.image, compile(source, Goal::Image).unwrap().image);
    assert_eq!(proof.reference, claim.reference);
    assert_eq!(proof.demands, claim.demands);
    proof.candidate
}

fn saved(proof: &str, helper: usize) -> BTreeSet<usize> {
    let start = format!("define done{helper} ");
    let result = proof.lines().find(|s| s.starts_with(&start)).unwrap();
    assert!(result.contains("16 <= j ==> ~scratch j ==> u j = r j"));
    (0..16)
        .filter(|r| result.contains(&format!("u {r} = r {r} ")))
        .collect()
}

#[test]
fn nested_calls_carry_outer_registers_through_both_inner_sites() {
    let proof = chosen(CHAIN);
    let leaf = saved(&proof, 1);
    let pair = saved(&proof, 2);
    assert_eq!(pair.len(), 3);
    assert_eq!(leaf.len(), 5);
    assert!(pair.is_subset(&leaf));
    assert_eq!(proof.matches("theorem cross2_").count(), 2);
    assert!(leaf
        .iter()
        .all(|r| proof.contains(&format!("u {r} = q {r}"))));
}

#[test]
fn a_stack_entry_keeps_the_full_helper_contract() {
    let source = CHAIN.replace("c: usize) -> usize {", "c: usize) -> usize stack 128 {");
    let framed = saved(&chosen(&source), 1);
    assert_eq!(framed.len(), 15);
    assert!(saved(&chosen(CHAIN), 1).is_subset(&framed));
}
