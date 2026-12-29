use pel_core::{parse::define, route, Goal, Route};

fn function(head: &str, keys: &[u16], low: u16, miss: u16) -> String {
    let mut text = head.to_string();
    for &k in keys {
        let value = low + (7 * k + 3) % 29;
        text.push_str(&format!("if {k} == x {{ return {value}; }}\n"));
    }
    text.push_str(&format!("return {miss}; }}"));
    text
}

fn checked(src: &str) -> (Vec<u8>, String) {
    let exact = define(src).unwrap();
    let Route::Graph(original) = route(src, Goal::Image).unwrap() else {
        panic!("expected the control graph");
    };
    let Route::Graph(unit) = route(&exact.source, Goal::Proof).unwrap() else {
        panic!("expected a definition over a control graph");
    };
    assert!(unit.whole());
    assert_eq!(unit.image, original.image);
    (unit.image, unit.listing)
}

#[test]
fn the_ordinary_image_shares_its_return_with_the_exact_definition() {
    let keys = (0..41).map(|i| (13 * i + 4) % 41).collect::<Vec<_>>();
    let text = function("fn translate(x: usize) -> usize {", &keys, 50000, 0);
    let (image, listing) = checked(&text);
    assert!(image.len() < 160);
    assert!(listing.contains("Dp2 1 11"));
    assert_eq!(listing.matches("Csel ").count(), 3);
    assert_eq!(listing.matches("Ret").count(), 2);
    assert!(!listing.contains("Breg "));
    let exact = define(&text).unwrap();
    let changed = exact.source.replace("return 50002;", "return 50001;");
    assert_ne!(changed, exact.source);
    assert!(!matches!(route(&changed, Goal::Proof), Ok(Route::Graph(unit)) if unit.whole()));
}

#[test]
fn holes_and_shared_exits_preserve_the_read_and_the_stack_boundary() {
    let keys = [11, 8, 5, 2, 17, 1, 10, 4, 14, 15, 16, 13];
    let text = function(
        "fn classify(s: &[u8], i: usize) -> usize stack 16 requires i < s.len() { let x = s[i]; ",
        &keys,
        0,
        4,
    )
    .replace("11 == x", "11 == x || x == 3");
    let (_, listing) = checked(&text);
    assert!(listing.contains("Dp2 1 11"));
    assert_eq!(listing.matches("Ret").count(), 1);
    assert_eq!(listing.matches("Bhs ").count(), 1);
    assert!(listing.contains("Ldrb "));
}

#[test]
fn a_store_in_one_case_prevents_replacing_the_exits() {
    let text = function(
        "fn select(x: usize, a: &mut [u8]) -> usize requires 0 < a.len() {",
        &(0..16).collect::<Vec<_>>(),
        0,
        3,
    )
    .replace("if 9 == x {", "if 9 == x { a[0] = 42;");
    let Route::Tree(model) = route(&text, Goal::Image).unwrap() else {
        panic!("an effectful exit should retain the ordinary tree");
    };
    let code = pel_core::arm::compile(&model).unwrap();
    assert!(code
        .iter()
        .any(|op| matches!(op, pel_core::arm::Insn::Store(..))));
}
