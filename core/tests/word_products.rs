use pel_core::arm::{bytes, Insn::*};
use pel_core::flow::adopt;
use pel_core::{route, Goal, Route};

#[test]
fn multiplication_can_cancel_through_word_overflow() {
    let image = bytes(&[
        Movz(1, 3),
        Mul(0, 0, 1),
        Movz(1, 0xaaab),
        Movk(1, 1, 0xaaaa),
        Movk(1, 2, 0xaaaa),
        Movk(1, 3, 0xaaaa),
        Mul(0, 0, 1),
        Ret,
    ]);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let source = "fn recover(x: usize) -> usize ensures result == x { return 0; }";
    let proves = |s: &str| matches!(route(s, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole());
    assert!(proves(source));
    assert!(!proves(&source.replace("== x", "== 0")));
}
