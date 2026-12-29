use pel_core::arm::{bytes, Insn::*};
use pel_core::flow::adopt;
use pel_core::{route, Goal, Route};

#[test]
fn the_shift_before_a_high_product_limits_its_domain() {
    let image = bytes(&[
        Field(0, 0, 1, 63),
        Movz(1, 0xf7cf),
        Movk(1, 1, 0xe353),
        Movk(1, 2, 0x9ba5),
        Movk(1, 3, 0x20c4),
        High(0, 1, 0),
        Field(0, 0, 6, 63),
        Ret,
    ]);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let source = "fn steps(x: usize) -> usize
        ensures result == x / 1000
    { return 0; }";
    let proposed = |s: &str| matches!(route(s, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole());
    assert!(proposed(source));
    assert!(!proposed(&source.replace("1000", "999")));
}
