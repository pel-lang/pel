use pel_core::parse::{declaration, define, parse};
use pel_core::{flow, Goal};

fn proved(source: &str) -> bool {
    flow::compile(source, Goal::Proof).is_ok_and(|unit| unit.whole())
}

const TRANSFER: &str =
    "fn transfer(stock: &mut [u64], src: usize, dst: usize, amount: usize) -> usize {
    if src >= stock.len() || dst >= stock.len() { return 0; }
    if stock[src] < amount || stock[dst] > 18446744073709551615 - amount { return 0; }
    stock[src] = stock[src] - amount;
    stock[dst] = stock[dst] + amount;
    return stock[dst];
}";

const STAMP: &str = "fn stamp(ids: &mut [u32], marks: &mut [u8], i: usize, x: usize) -> usize {
    if i >= ids.len() || i >= marks.len() || x > 4294967295 { return 0; }
    ids[i] = x;
    marks[i] = 1;
    return ids[i];
}";

#[test]
fn an_unchanged_borrow_still_has_a_frame() {
    let src = "fn f(xs: &mut [u8]) -> usize { return xs.len(); }";
    let exact = define(src).unwrap();
    let page = declaration(&exact.interface).unwrap();
    assert_eq!(page.ensures.len(), 3);
    assert!(page.ensures[2].1.range.is_some());
    assert!(proved(&exact.source));
    let bad = exact.source.replace(
        "return xs.len();",
        "if xs.len() > 0 { xs[0] = 1; } return xs.len();",
    );
    assert!(!proved(&bad));
}

#[test]
fn a_store_needs_an_element_even_if_it_returns_zero() {
    let src = "fn f(x: &mut [u8]) -> usize { x[0] = 0; return 0; }";
    let exact = define(src).unwrap();
    assert!(exact.executable.contains("ok: false"));
    assert!(!proved(&exact.source));
    let guarded = src.replace("x[0] = 0;", "if x.len() > 0 { x[0] = 0; }");
    let valid = define(&guarded).unwrap();
    assert!(proved(&valid.source));
    assert_ne!(exact.interface, valid.interface);
}

#[test]
fn the_destination_may_be_the_source_of_a_transfer() {
    let exact = define(TRANSFER).unwrap();
    let entry = parse(TRANSFER).unwrap();
    let page = declaration(&exact.interface).unwrap();
    let candidate = parse(&exact.source).unwrap();
    assert_eq!(page.signature, entry.signature);
    assert_eq!(page.ensures, candidate.ensures);
    assert_eq!(page.specs, candidate.specs);
    assert!(proved(&exact.source));
    let image = |s| flow::compile(s, Goal::Image).unwrap().image;
    assert_eq!(image(TRANSFER), image(&exact.source));
    assert!(!image(&exact.executable).is_empty());
    let stale = exact
        .source
        .replace(
            "stock[src] = stock[src] - amount;",
            "let stale = stock[dst]; stock[src] = stock[src] - amount;",
        )
        .replace(
            "stock[dst] = stock[dst] + amount;",
            "stock[dst] = stale + amount;",
        );
    assert!(!proved(&stale));
}

#[test]
fn each_writable_region_has_its_own_quantified_observation() {
    let exact = define(STAMP).unwrap();
    let header = declaration(&exact.interface).unwrap();
    assert_eq!(header.ensures.len(), 4);
    assert!(header.ensures[2..]
        .iter()
        .all(|(_, claim)| claim.range.is_some() && claim.guards.is_empty()));
    assert!(proved(&exact.source));
    for edit in ["marks[i] = 2;", "marks[i] = 1; marks[0] = 1;", ""] {
        let altered = STAMP.replace("marks[i] = 1;", edit);
        assert_ne!(exact.interface, define(&altered).unwrap().interface);
        assert!(!proved(&exact.source.replace("marks[i] = 1;", edit)));
    }
}

#[test]
fn superseded_stores_keep_their_checks_and_intervening_reads() {
    let src = "fn restore(items: &mut [u64], i: usize, j: usize, x: usize) -> usize {
        if i >= items.len() || j >= items.len() { return 0; }
        let v = items[i];
        items[i] = x;
        let answer = items[j];
        items[i] = v;
        return answer;
    }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    assert!(!proved(&exact.source.replace("items[i] = x;", "")));
    let dead = "fn set(xs: &mut [u8], value: usize) -> usize {
        if xs.len() == 0 { return 0; }
        xs[0] = value;
        xs[0] = 0;
        return 0;
    }";
    let bad = define(dead).unwrap();
    let good = define(&dead.replace("xs[0] = value;", "")).unwrap();
    assert_ne!(bad.interface, good.interface);
    assert!(bad.executable.contains("value <= 255"));
    assert!(!proved(&bad.source));
    assert!(proved(&good.source));
}

#[test]
fn unsupported_writes_and_unavailable_inputs_are_refused() {
    for src in [
        "fn f(xs: &[u8]) -> usize { xs[0] = 1; return 0; }",
        "fn f(xs: &mut [i16]) -> usize { return xs.len(); }",
        "fn f(xs: &mut [u64; 2]) -> usize { xs[1] = 0; return 0; }",
        "fn f(xs: &mut [u16]) -> usize { xs.write_u32_le(0, 1); return 0; }",
        "fn f(xs: &mut [u16]) -> usize { xs[0] = 1; return xs.read_u16_le(0); }",
        "fn h(d: &mut [u8]) -> usize { d[0] = 1; return 1; }
         fn f(xs: &[u8]) -> usize { return h(xs); }",
        "fn h(d: &mut [u8], src: &[u8]) -> usize { d[0] = src[0]; return d[0]; }
         fn f(xs: &mut [u8]) -> usize { xs[0] = 1; return h(xs, xs); }",
        "fn f(xs: &mut [u8], path_word_index: usize) -> usize { return xs.len(); }",
    ] {
        assert!(define(src).is_err(), "{src}");
    }
}

#[test]
fn a_shared_continuation_keeps_the_query_and_its_selected_destination() {
    let src = "fn revise(xs: &mut [u16], i: usize, j: usize) -> usize {
        let mut at = i;
        if i > j { at = j; }
        if at >= xs.len() { return 0; }
        let prior = xs[at];
        xs[at] = 7;
        if xs[at] == 7 && prior == 0 {
            let prior = xs[at];
            xs[at] = prior + 1;
        }
        return xs[at];
    }";
    let exact = define(src).unwrap();
    assert!(exact.executable.contains("fn path_step_"));
    assert!(proved(&exact.source));
    assert!(!proved(
        &exact.source.replace("let mut at = i;", "let mut at = j;")
    ));
    assert!(!proved(
        &exact.source.replace("xs[at] = prior + 1;", "xs[at] = 1;")
    ));
}

#[test]
fn discarded_partial_arithmetic_changes_the_contract_even_with_identical_bytes() {
    let changed = TRANSFER.replace("if src >=", "let unused = src + 1; if src >=");
    let image = |s| flow::compile(s, Goal::Image).unwrap().image;
    let bad = define(&changed).unwrap();
    assert_eq!(image(TRANSFER), image(&changed));
    assert_ne!(define(TRANSFER).unwrap().interface, bad.interface);
    assert!(!proved(&bad.source));
}
