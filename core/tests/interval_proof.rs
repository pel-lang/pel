use pel_core::{arm, flow::adopt, parse, reference, route, Goal, Route};

#[test]
fn recover_the_input_bounds_of_a_range_checked_by_one_compare() {
    let source = "fn length(tag: usize) -> usize
        ensures result <= 29
    {
        if tag >= 203 || tag < 174 {return 0;}
        return 203 - tag;
    }";
    let code = arm::compile(&reference(source).unwrap()).unwrap();
    assert!(code.iter().any(|op| matches!(op, arm::Insn::Select(..))));
    let image = arm::bytes(&code);
    adopt::give(image.clone());
    adopt::turn(adopt::SHAPES[0]);
    let proved = |text: &str| {
        let definition = parse::define(text).unwrap();
        matches!(route(&definition.source, Goal::Proof), Ok(Route::Graph(unit)) if unit.image == image && unit.whole())
    };
    assert!(proved(source));
    assert!(!proved(&source.replace("<= 29", "<= 28")));
    assert!(!proved(&source.replace("< 174", "< 175")));
}
