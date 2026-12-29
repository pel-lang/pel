use pel_core::{arm, behavior, flow, module::Program, route, Goal, Route};

fn ordinary(src: &str) -> Vec<u8> {
    match route(src, Goal::Image).unwrap() {
        Route::Graph(unit) => unit.image,
        Route::Tree(_) => arm::bytes(&Program::parse(src, &[]).unwrap().compile().unwrap()),
    }
}

fn checked(src: &str, widths: &[(arm::Reg, u8)]) -> flow::Behavior {
    let selected = behavior(src).unwrap();
    let Route::Graph(unit) = route(src, Goal::Execution).unwrap() else {
        panic!("missing execution proof");
    };
    assert_eq!(unit.reference, selected.reference);
    assert_eq!(unit.demands, selected.demands);
    assert_eq!(unit.image, ordinary(src));
    let code = widths
        .iter()
        .map(|&(r, size)| arm::Insn::Field(r, r, 0, size - 1))
        .collect::<Vec<_>>();
    let mask = arm::bytes(&code);
    let inside = flow::compile(src, Goal::Execution).unwrap();
    assert_eq!(
        unit.image.strip_prefix(&mask[..]),
        Some(inside.image.as_slice())
    );
    assert!(selected
        .reference
        .contains("admitted_low R W (lowered r) h"));
    assert!(selected.reference.contains("expected_low (lowered r) h t"));
    assert!(selected
        .demands
        .contains("laws_low (lowered r) h answer after"));
    assert!(selected.reference.contains("inductive follow [rules]:"));
    assert!(unit.candidate.contains("exact_image_low"));
    for &(r, size) in widths {
        let reduction = format!("MOD (r {r}) {}", 1u64 << size);
        assert!(selected.reference.contains(&reduction));
    }
    selected
}

#[test]
fn each_argument_width_matches_its_entry_instruction() {
    let sum = "fn add(x: u8, y: u16, z: u32) -> usize { return x + y + z; }";
    checked(sum, &[(0, 8), (1, 16), (2, 32)]);
    let plain = sum
        .replace("u8", "usize")
        .replace("u16", "usize")
        .replace("u32", "usize");
    let raw = flow::behavior(&plain).unwrap();
    let outer = behavior(&plain).unwrap();
    assert_eq!(outer.reference, raw.reference);
    assert_eq!(outer.demands, raw.demands);
}

#[test]
fn a_loop_still_depends_on_the_selected_body_after_masking() {
    let src = "fn tally(data: &[u8], seed: u16) -> usize {
        let mut n = seed;
        for i in 0..data.len() { n = n.wrapping_add(data[i]); }
        return n;
    }";
    let tally = checked(src, &[(2, 16)]);
    let altered = behavior(&src.replace("wrapping_add(data[i])", "wrapping_add(i)")).unwrap();
    assert_ne!(tally.reference, altered.reference);
}

#[test]
fn the_discriminant_limit_survives_the_shared_byte_abi() {
    let src = "enum Signal { Closed, Ready, Busy }
        fn signal(x: Signal) -> Signal { return x; }";
    let changed = src.replace("Ready, Busy", "Ready");
    let three = checked(src, &[(0, 8)]);
    let two = checked(&changed, &[(0, 8)]);
    assert_eq!(ordinary(src), ordinary(&changed));
    assert_ne!(three.reference, two.reference);
    assert!(three.reference.contains("r 0 < 3"));
    assert!(two.reference.contains("r 0 < 2"));
    checked("fn flag(x: bool) -> bool { return x; }", &[(0, 8)]);
}

#[test]
fn an_unused_checked_expression_still_contributes_an_execution_condition() {
    let src = "fn take(x: u8, d: usize) -> usize { return x; }";
    let eager = src.replace("return x;", "let lost = x / d; return x;");
    let plain = checked(src, &[(0, 8)]);
    let guarded = behavior(&eager).unwrap();
    assert_eq!(ordinary(src), ordinary(&eager));
    assert_ne!(plain.reference, guarded.reference);
    assert!(guarded.reference.contains("0 < (r 1)"));
}
