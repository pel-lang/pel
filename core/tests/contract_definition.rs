use pel_core::parse::{declaration, define, module::project, parse};
use pel_core::{flow, Goal};

fn proved(src: &str) -> bool {
    flow::compile(src, Goal::Proof).is_ok_and(|unit| unit.whole())
}

fn image(src: &str) -> Vec<u8> {
    flow::compile(src, Goal::Image).unwrap().image
}

#[test]
fn a_private_reader_keeps_its_specs_and_proves_its_lemmas() {
    let terms = include_str!("../examples/terms.pel");
    let selected = project(terms, "lowest", &[]).unwrap();
    let exact = define(&selected).unwrap();
    let page = declaration(&exact.interface).unwrap();
    let checked = parse(&exact.source).unwrap();
    assert_eq!(page.signature, checked.signature);
    assert!(page.lemmas.is_empty());
    assert_eq!(checked.lemmas[0].name, "below_by");
    assert_eq!(exact.source.matches("below_by(").count(), 3);
    assert!(exact.interface.contains("spec fn field("));
    assert!(exact.interface.contains("spec fn below("));
    assert!(exact.interface.contains("const NIL: usize = 8;"));
    assert!(exact.interface.contains("below(a, result, z) == true"));
    assert!(!exact.interface.contains("below_by"));
    assert_eq!(image(&selected), image(&exact.source));
    assert!(proved(&exact.source));
    let wrong = selected.replace("ensures field(a, z, 0)", "ensures u < u, field(a, z, 0)");
    let invalid = define(&wrong).unwrap();
    assert_eq!(invalid.executable, exact.executable);
    assert!(!proved(&invalid.source));
}

#[test]
fn a_precondition_applies_to_the_actual_argument_only_on_a_call() {
    let src = "fn bounded(k: usize) -> usize requires k < 10 { return k; }
        fn select(n: usize) -> usize {
            if n == 0 || n > 10 { return 0; }
            return bounded(n - 1);
        }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    assert!(declaration(&exact.interface).unwrap().requires.is_empty());
    for altered in [
        src.replace("k < 10", "k < 9"),
        src.replace("bounded(n - 1)", "bounded(n)"),
    ] {
        let invalid = define(&altered).unwrap();
        assert_ne!(exact.interface, invalid.interface);
        assert!(invalid.executable.contains("ok: false"));
        assert!(!proved(&invalid.source));
    }
    let lost = "fn f(x: usize) -> usize requires x != 0 { return 1 / x; }
        fn g(x: usize) -> usize { return f(x); }";
    let undefined = define(lost).unwrap();
    assert!(undefined.executable.contains("ok: false"));
    assert!(!proved(&undefined.source));
}

#[test]
fn a_guard_is_evaluated_before_its_read_even_when_cnf_would_reorder_it() {
    let src = "fn keep(xs: &[u8], i: usize) -> usize
        requires (i < xs.len() && xs[i] != 0) || i >= xs.len()
        { return i; }
        fn use_it(xs: &[u8], i: usize) -> usize {
            if i < xs.len() && xs[i] == 0 { return 0; }
            return keep(xs, i);
        }";
    let exact = define(src).unwrap();
    let test = exact.executable.find("if i < xs.len()").unwrap();
    let read = exact.executable.find("= xs[i];").unwrap();
    assert!(test < read);
    let distributed = src.replace(
        "(i < xs.len() && xs[i] != 0) || i >= xs.len()",
        "(i < xs.len() || i >= xs.len()) && (xs[i] != 0 || i >= xs.len())",
    );
    let eager = define(&distributed).unwrap();
    assert_eq!(
        parse(src).unwrap().helpers[0].requires,
        parse(&distributed).unwrap().helpers[0].requires
    );
    assert_ne!(exact.interface, eager.interface);
    assert_ne!(exact.executable, eager.executable);
    assert!(proved(&exact.source));
    assert!(!proved(&eager.source));
}

#[test]
fn proof_statements_are_checked_without_running_in_the_model() {
    let src = "fn keep(n: usize) -> usize { assert n <= n; return n; }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    assert!(!exact.executable.contains("assert"));
    let invalid = define(&src.replace("n <= n", "n < n")).unwrap();
    assert_eq!(exact.executable, invalid.executable);
    assert!(!proved(&invalid.source));
}

#[test]
fn quantified_helper_requirements_are_never_erased() {
    let src = "fn head(xs: &[u8]) -> usize
        requires forall i in 0..xs.len(): xs[i] != 0
        { return xs.len(); }
        fn size(xs: &[u8]) -> usize { return head(xs); }";
    parse(src).unwrap();
    assert!(define(src).err().unwrap().contains("preconditions"));
}

#[test]
fn a_short_circuited_call_and_a_discarded_call_have_different_obligations() {
    let src = "const LIMIT: usize = 10;
        spec fn quotient(n: usize, d: usize) -> usize { n / d }
        fn div(n: usize, d: usize) -> usize
            requires d != 0
            ensures result == quotient(n, d)
        { return n / d; }
        const HIGH: usize = 1;
        spec fn capped(n: usize, d: usize) -> usize {
            if d == 0 { 0 } else { if quotient(n, d) < LIMIT { 0 } else { HIGH } }
        }
        fn classify(x: usize, y: usize) -> usize
            ensures result == capped(x, y)
        {
            if y == 0 || div(x, y) < LIMIT { return 0; }
            return HIGH;
        }";
    let valid = define(src).unwrap();
    assert!(proved(&valid.source));
    assert!(valid.interface.contains("spec fn quotient("));
    assert!(valid.interface.contains("spec fn capped("));
    assert!(!valid.interface.contains("fn div("));
    assert!(valid.source.contains("result == quotient(n, d)"));
    let eager = src.replace("if y == 0", "let discarded = div(x, y); if y == 0");
    let wrong = define(&eager).unwrap();
    assert_ne!(valid.interface, wrong.interface);
    assert!(!proved(&wrong.source));
}

#[test]
fn successive_requirements_and_implications_keep_their_order() {
    let src = "fn read(xs: &[u8], i: usize) -> usize
            requires i < xs.len(), xs[i] != 0 ==> i < 4 ==> xs[i] < 8
        { return xs[i]; }
        fn copy(xs: &[u8], k: usize) -> usize
            requires k < xs.len(), xs[k] < 8
        { return read(xs, k); }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    let invalid = define(&src.replace("xs[i] < 8", "xs[i] < 7")).unwrap();
    assert_ne!(exact.interface, invalid.interface);
    assert!(!proved(&invalid.source));
}
