use pel_core::arm::{bytes, Insn::*};
use pel_core::flow::adopt;
use pel_core::{route, Goal, Route};

#[test]
fn rounded_fields_pack_without_carries() {
    let image = bytes(&[
        Field(1, 0, 0, 4),
        Field(0, 0, 5, 63),
        Movz(2, 527),
        Mul(1, 1, 2),
        Addi(1, 1, 23),
        Field(1, 1, 6, 63),
        Movz(2, 259),
        Mul(0, 0, 2),
        Addi(0, 0, 33),
        Field(0, 0, 6, 63),
        Field(0, 0, 56, 55),
        Or(0, 1, 0),
        Ret,
    ]);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let source = "fn channels(x: usize) -> usize
        requires x < 2048
        ensures result == ((x / 32 * 255 + 31) / 63) * 256 + (x % 32 * 255 + 15) / 31
    { return 0; }";
    let proposed = |source: &str| matches!(route(source, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole());
    assert!(proposed(source));
    assert!(!proposed(&source.replace("15", "14")));
    assert!(!proposed(&source.replace("256", "255")));
}
