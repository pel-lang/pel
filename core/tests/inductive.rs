use pel_core::parse::{declaration, define, definition_example, parse};
use pel_core::{arm, route, Goal, Route};

const LINE: &str = include_str!("../examples/line_end.pel");
const COMMON: &str = include_str!("../examples/common.pel");
const PATTERN: &str = include_str!("../examples/find_block.pel");
const DIGITS: &str = include_str!("../examples/decimal.pel");
const PAIR: &str = "fn different(d: &[u32], q: &[u32], at: usize, end: usize) -> u64
    requires end <= d.len(), end <= q.len()
{
    for n in at..end {
        if d[n] > q[n] { return n; }
        if d[n] < q[n] { return n; }
    }
    return end;
}";

fn image(src: &str) -> Vec<u8> {
    match route(src, Goal::Image).unwrap() {
        Route::Tree(tree) => arm::bytes(&arm::compile(&tree).unwrap()),
        Route::Graph(unit) => unit.image,
    }
}

fn proved(src: &str) -> bool {
    matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.whole())
}

fn shows(src: &str, args: &str, expected: &str) {
    let report = definition_example(src, &format!("example\n{args}")).unwrap();
    assert!(report.contains(expected), "{report}");
}

#[test]
fn exact_contracts_leave_the_body_and_both_compilation_paths_unchanged() {
    for src in [
        LINE,
        COMMON,
        PATTERN,
        DIGITS,
        PAIR,
        include_str!("../examples/find_byte.pel"),
        include_str!("../examples/find_from.pel"),
    ] {
        let exact = define(src).unwrap();
        let original = parse(src).unwrap();
        let candidate = parse(&exact.source).unwrap();
        let header = declaration(&exact.interface).unwrap();
        assert_eq!(original.body, candidate.body);
        assert_eq!(original.signature, candidate.signature);
        assert_eq!(original.requires, candidate.requires);
        assert!(candidate.ensures.ends_with(&original.ensures));
        assert_eq!(candidate.ensures, header.ensures);
        assert!(header.ensures.iter().any(|(_, c)| c.range.is_some()));
        assert_eq!(image(src), image(&exact.source));
        assert!(!image(&exact.executable).is_empty());
    }
}

#[test]
fn the_prefix_distinguishes_two_searches_with_the_same_bound() {
    let change = |s: &str| s.replace("text[i] == 13", "text[i] == 12");
    let other = change(LINE);
    let exact = define(LINE).unwrap();
    assert!(proved(LINE) && proved(&other));
    assert_ne!(image(LINE), image(&other));
    assert_ne!(exact.interface, define(&other).unwrap().interface);
    assert!(proved(&exact.source));
    assert!(!proved(&change(&exact.source)));
    let late = exact
        .source
        .replace("if text[i]", "if i > start && text[i]");
    assert!(!proved(&late));
    let wrong = LINE.replace("result <= text.len()", "result == text.len()");
    assert!(!proved(&define(&wrong).unwrap().source));
}

#[test]
fn the_first_hit_is_derived_without_any_authored_facts() {
    let src = LINE.replace("ensures result <= text.len()", "");
    let exact = define(&src).unwrap();
    let page = declaration(&exact.interface).unwrap();
    assert!(page.requires.is_empty());
    assert_eq!(
        page.ensures
            .iter()
            .filter(|(_, c)| c.range.is_some())
            .count(),
        2
    );
    assert!(proved(&exact.source));
    for (args, expected) in [
        ("text=[]\nstart=0", 0),
        ("text=[10,13,10]\nstart=1", 1),
        ("text=[10,70,13,10]\nstart=1", 2),
        ("text=[1,2]\nstart=2", 2),
        ("text=[10]\nstart=18446744073709551615", 1),
    ] {
        shows(&src, args, &format!("defined, value {expected}\n"));
    }
}

#[test]
fn induction_uses_the_requested_range_and_requires_both_reads() {
    let exact = define(PAIR).unwrap();
    let Route::Graph(unit) = route(&exact.source, Goal::Proof).unwrap() else {
        panic!("expected a control graph");
    };
    assert!(unit.whole());
    assert!(unit.found.contains("forall") && unit.found.contains("in at..n"));
    let unchecked = PAIR.replace(", end <= q.len()", "");
    assert!(!proved(&define(&unchecked).unwrap().source));
    shows(PAIR, "d=[2,3]\nq=[1,3]\nat=1\nend=2", "defined, value 2");
    shows(PAIR, "d=[2,3]\nq=[2]\nat=0\nend=2", "outside requires");
    shows(
        &unchecked,
        "d=[2,3]\nq=[2]\nat=0\nend=2",
        "undefined at line 5",
    );
    shows(
        &unchecked,
        "d=[2,3]\nq=[1]\nat=0\nend=2",
        "defined, value 0",
    );
}

#[test]
fn lazy_guards_reads_and_patterns_use_the_same_iteration_model() {
    shows(COMMON, "left=[4,5]\nright=[]", "defined, value 0");
    shows(COMMON, "left=[4,5]\nright=[4]", "defined, value 1");
    shows(COMMON, "left=[4]\nright=[4,5]", "defined, value 1");
    shows(DIGITS, "s=[48,57,58,47]", "defined, value 2");
    shows(
        PATTERN,
        "s=[10,98,101,103,105,110,10]\nstart=0",
        "defined, value 0",
    );
    shows(
        PATTERN,
        "s=[10,98,101,103,105,110]\nstart=0",
        "defined, value 6",
    );
    shows(
        LINE,
        "text=[0;1000000000000]\nstart=0",
        "evaluation limit reached",
    );
}

#[test]
fn a_different_iteration_or_exit_has_no_such_definition() {
    for altered in [
        LINE.replace("return i;", "return i + 1;"),
        LINE.replace("return text.len();", "return start;"),
        LINE.replace("return i;", "break;"),
        LINE.replace("&[u8]", "&mut [u8]"),
        LINE.replace("if text[i]", "let mut x = i; if text[x]"),
        LINE.replace("if text[i]", "if i == 0 { continue; } if text[i]"),
        LINE.replace("if text[i]", "let path_word_index = i; if text[i]"),
    ] {
        assert!(define(&altered).is_err(), "{altered}");
    }
}

#[test]
fn a_library_scan_keeps_its_narrow_argument_and_existing_invariant() {
    let src =
        pel_core::parse::module::project(include_str!("../lib/bytes.pel"), "find", &[]).unwrap();
    let exact = define(&src).unwrap();
    assert_eq!(
        parse(&src).unwrap().body,
        parse(&exact.source).unwrap().body
    );
    assert!(exact.executable.contains("value: u8"));
    assert_eq!(image(&src), image(&exact.source));
    assert!(proved(&exact.source));
    shows(&src, "s=[0,255,255]\nvalue=255", "defined, value 1");
    assert!(definition_example(&src, "example\ns=[]\nvalue=256").is_err());
    let narrow_return = src.replace("-> usize", "-> u8");
    assert!(define(&narrow_return).is_err());
}

#[test]
fn reading_before_the_test_must_be_safe_even_when_the_test_short_circuits() {
    let guarded = "fn pick(s: &[u8], n: usize) -> usize {
        for i in 0..n {
            if i >= s.len() || s[i] == 7 { return i; }
        }
        return n;
    }";
    let eager = guarded.replace(
        "if i >= s.len() || s[i]",
        "let prior = s[i]; if i >= s.len() || prior",
    );
    let lazy = define(guarded).unwrap();
    let exact = define(&eager).unwrap();
    assert_ne!(lazy.interface, exact.interface);
    assert!(exact.interface.contains("result < n ==> result < s.len()"));
    assert!(exact
        .interface
        .contains("in 0..result: path_word_index < s.len()"));
    assert_eq!(image(&eager), image(&exact.source));
    assert!(proved(&lazy.source));
    assert!(!proved(&exact.source));
    let safe = eager.replace("-> usize", "-> usize requires n <= s.len()");
    assert!(proved(&define(&safe).unwrap().source));
    shows(guarded, "s=[]\nn=1", "defined, value 0");
    shows(&eager, "s=[]\nn=1", "undefined at line 3");
    shows(&eager, "s=[1]\nn=2", "undefined at line 3");
    shows(&eager, "s=[7]\nn=2", "defined, value 0");
    shows(&eager, "s=[]\nn=0", "defined, value 0");
}

#[test]
fn each_eager_read_is_required_on_the_visited_prefix_even_if_unused() {
    let src = "fn pick(a: &[u8], b: &[u32], lo: usize, hi: usize, go: bool) -> usize {
        for i in lo..hi {
            let first = a[i];
            let unused = b[i];
            if go && first == 5 { return i; }
        }
        return hi;
    }";
    let exact = define(src).unwrap();
    for s in ["a", "b"] {
        assert!(exact
            .interface
            .contains(&format!("result < hi ==> result < {s}.len()")));
        assert!(exact
            .interface
            .contains(&format!("in lo..result: path_word_index < {s}.len()")));
    }
    assert_ne!(
        exact.interface,
        define(&src.replace("let unused = b[i];", ""))
            .unwrap()
            .interface
    );
    shows(src, "a=[]\nb=[]\nlo=3\nhi=2\ngo=true", "defined, value 2");
    shows(
        src,
        "a=[]\nb=[]\nlo=0\nhi=1\ngo=true",
        "undefined at line 3",
    );
    shows(
        src,
        "a=[5]\nb=[]\nlo=0\nhi=1\ngo=true",
        "undefined at line 4",
    );
    shows(
        src,
        "a=[5,5]\nb=[1]\nlo=0\nhi=2\ngo=false",
        "undefined at line 4",
    );
    shows(
        src,
        "a=[5,5]\nb=[1]\nlo=0\nhi=2\ngo=true",
        "defined, value 0",
    );
}

#[test]
fn a_later_test_preserves_the_guard_on_an_earlier_read() {
    let source = "fn pick(s: &[u8], n: usize) -> usize {
        for i in 0..n {
            if i < s.len() && s[i] == 7 { return i; }
            if i >= s.len() { return i; }
        }
        return n;
    }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    shows(source, "s=[]\nn=1", "defined, value 0");
    shows(source, "s=[4,5]\nn=3", "defined, value 2");
    shows(source, "s=[4,7]\nn=3", "defined, value 1");
    let unsafe_read = source.replace("i < s.len() && s[i] == 7", "s[i] == 7 && i < s.len()");
    assert!(!proved(&define(&unsafe_read).unwrap().source));
    shows(&unsafe_read, "s=[]\nn=1", "undefined at line 3");
}

#[test]
fn the_skipped_prefix_can_short_circuit_part_of_the_test() {
    let source = "fn pick(s: &[u8], n: usize) -> usize {
        for i in 0..n {
            if (i >= s.len() || s[i] == 7) && i < s.len() { return i; }
        }
        return n;
    }";
    let exact = define(source).unwrap();
    assert!(proved(&exact.source));
    shows(source, "s=[]\nn=1", "defined, value 1");
    shows(source, "s=[4,5]\nn=3", "defined, value 3");
    shows(source, "s=[4,7]\nn=3", "defined, value 1");
}
