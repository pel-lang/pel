use pel_core::arm::{bytes, Gate, Insn::*};
use pel_core::flow::adopt;
use pel_core::{route, Goal, Route};

#[test]
fn repeated_mask_requires_a_bound_before_dropping_high_bits() {
    let image = bytes(&[Masked(Gate::And, 0, 0, 0xfefefefefefefefe), Ret]);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let src = "fn test(x: usize) -> usize
        requires x < 4096
        ensures result == (x & 0xefe)
    { return 0; }";
    let proves = |src: &str| matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole());
    assert!(proves(src));
    assert!(!proves(&src.replace("< 4096", "<= 4096")));
    assert!(!proves(&src.replace("0xefe", "0xefc")));
}
