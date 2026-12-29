use pel_core::{arm, behavior, flow, module::Program, route, Goal, Route};

fn body(src: &str) -> Vec<u8> {
    assert!(matches!(route(src, Goal::Image).unwrap(), Route::Tree(_)));
    arm::bytes(&Program::parse(src, &[]).unwrap().compile().unwrap())
}

fn check(src: &str) -> Box<flow::Unit> {
    let claim = behavior(src).unwrap();
    let Route::Graph(unit) = route(src, Goal::Execution).unwrap() else {
        panic!("missing execution proof");
    };
    assert_eq!(unit.image, body(src));
    assert_eq!(unit.reference, claim.reference);
    assert_eq!(unit.demands, claim.demands);
    assert!(unit.candidate.contains("follow_rule1"));
    assert!(!unit.reference.contains("path_result"));
    unit
}

#[test]
fn the_ordinary_conditional_preserves_every_checked_evaluation() {
    let src = "fn remaining(total: usize, used: usize) -> usize {
        if used > total { return 0; }
        return total - used;
    }";
    let unit = check(src);
    assert!(unit.reference.contains("(r 1) <= (r 0)"));
    assert!(unit.reference.contains("DIFF (r 0) (r 1)"));
    let eager = src.replace("if used", "let unused = total + used; if used");
    assert_eq!(body(&eager), unit.image);
    let changed = behavior(&eager).unwrap();
    assert_ne!(changed.reference, unit.reference);
    assert!(changed
        .reference
        .contains("((r 0) + (r 1)) <= 18446744073709551615"));
}

#[test]
fn a_short_circuit_and_an_affine_return_share_the_ordinary_image() {
    let src = "fn size(n: usize) -> usize
        ensures n == 0 || n > 40 ==> result == 0
    {
        if n == 0 || n > 40 { return 0; }
        return 5 * n + 1;
    }";
    let unit = check(src);
    assert!(unit.reference.contains("follow r h"));
    let lowered = check(&src.replace("n: usize", "n: u16"));
    assert!(lowered.candidate.contains("exact_image_low"));
    assert!(lowered.reference.contains("lowered r"));
}

#[test]
fn boolean_short_circuits_can_take_the_other_edge_first() {
    let unit = check(
        "fn valid(n: usize, cap: usize) -> bool {
        return n != 0 && n <= cap;
    }",
    );
    assert!(unit.reference.contains("~((r 0) = 0)"));
}

#[test]
fn a_store_and_the_old_read_are_part_of_one_observation() {
    let unit = check(include_str!("../examples/transfer.pel"));
    assert!(unit.reference.contains("(put h"));
    assert!(unit.reference.contains("framed"));
}

#[test]
fn an_unmatched_loop_cannot_substitute_another_body() {
    let src = include_str!("../examples/decimal.pel");
    let ordinary = body(src);
    let selected = behavior(src).unwrap();
    match route(src, Goal::Execution) {
        Ok(Route::Graph(unit)) => {
            assert_eq!(unit.image, ordinary);
            assert_eq!(unit.reference, selected.reference);
            assert_eq!(unit.demands, selected.demands);
        }
        Err(gap) => assert!(gap.contains("a separate proof")),
        _ => panic!("missing execution statement"),
    }
}
