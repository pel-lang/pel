use pel_core::arm::{bytes, Insn::*};
use pel_core::flow::adopt;
use pel_core::{route, Goal, Route};

#[test]
fn a_wrapping_numerator_can_guard_the_remainder() {
    let image = bytes(&[
        Field(1, 1, 63, 62),
        Add(0, 0, 1),
        Subi(1, 0, 7),
        Movz(2, 74),
        Mul(1, 1, 2),
        Addi(1, 1, 518),
        Field(1, 1, 9, 63),
        Movz(2, 7),
        Mul(3, 1, 2),
        High(4, 2, 1),
        Filled(4, 36),
        Sub(1, 0, 3),
        Cmp(0, 3),
        Blo(24),
        Cmpi(1, 2),
        Select(2, 31, 31, 2, true),
        Select(0, 31, 31, 1, true),
        Add(0, 2, 0),
        Ret,
        Word(0xd4200000),
    ]);
    adopt::give(image.clone());
    let source = "fn early(x: usize, y: usize) -> usize
        requires x <= 29, y <= 30
        ensures (x + y * 2) % 7 <= 2 ==> result == 1, (x + y * 2) % 7 > 2 ==> result == 0
    { return 0; }";
    let propose = |s: &str| {
        adopt::SHAPES.into_iter().find_map(|shape| {
            adopt::turn(shape);
            match route(s, Goal::Proof) {
                Ok(Route::Graph(unit)) if unit.whole() && unit.image == image => Some(unit),
                _ => None,
            }
        })
    };
    let unit = propose(source).expect("the quotient is exact through 89");
    for instruction in ["CsetEq", "CsetLo"] {
        assert!(unit
            .candidate
            .contains(&format!("apply enter \"{instruction}")));
    }
    assert!(propose(&source.replace("29", "30")).is_none());
    assert!(propose(&source.replace("result == 1", "result == 0")).is_none());
}
