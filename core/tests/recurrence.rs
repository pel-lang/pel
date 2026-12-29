use pel_core::parse::{declaration, define, definition_example, module, parse};
use pel_core::{route, Goal, Route};

const COUNT: &str = include_str!("../examples/count.pel");
const SUM: &str = "fn sum(a: &[u64]) -> u64 {
    let mut all = 0;
    for i in 0..a.len() {
        all = all.wrapping_add(a[i]);
    }
    return all;
}";
const MIX: &str = "fn transform(s: &[u16], seed: usize) -> usize {
    let mut z = seed;
    for i in 0..s.len() {
        let t = s[i];
        if t == 0 { z = z.wrapping_add(1); } else { z = z.wrapping_mul(t); }
        z = z ^ i;
    }
    return z;
}";

fn proved(src: &str) -> bool {
    matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.whole())
}

fn shows(src: &str, args: &str, expected: &str) {
    let text = definition_example(src, &format!("example\n{args}")).unwrap();
    assert!(text.contains(expected), "{text}");
}

#[test]
fn the_claim_is_a_total_transition_on_each_completed_turn() {
    let exact = define(COUNT).unwrap();
    let header = declaration(&exact.interface).unwrap();
    let body = parse(&exact.source).unwrap();
    assert_eq!(header.ensures, body.ensures);
    assert_eq!(header.specs, body.specs);
    assert!(header.requires.is_empty());
    assert_eq!(header.ensures.len(), 3);
    assert!(exact.interface.contains("path_word_valid"));
    assert!(exact.interface.contains("path_word_turn"));
    assert!(exact.interface.contains("path_word_fold"));
    assert!(proved(&exact.source));
    let change = |s: &str| s.replace("if bytes[i] == target", "if bytes[i] != target");
    assert_ne!(exact.interface, define(&change(COUNT)).unwrap().interface);
    shows(
        &change(COUNT),
        "bytes=[9,1,9,9]\ntarget=9",
        "defined, value 1\n",
    );
    shows(COUNT, "bytes=[]\ntarget=0", "defined, value 0\n");
    shows(COUNT, "bytes=[9,1,9,9]\ntarget=9", "defined, value 3\n");
}

#[test]
fn wrapping_and_checked_updates_have_distinct_safety_obligations() {
    let checked = SUM.replace("all.wrapping_add(a[i])", "all + a[i]");
    let safe = define(SUM).unwrap();
    let unsafe_sum = define(&checked).unwrap();
    assert_ne!(safe.interface, unsafe_sum.interface);
    assert!(proved(&safe.source));
    let stale = safe
        .source
        .replace("all.wrapping_add(a[i])", "all.wrapping_sub(a[i])");
    assert!(!proved(&stale));
    assert!(!proved(&unsafe_sum.source));
    let args = "a=[18446744073709551615,1,4]";
    shows(SUM, args, "defined, value 4\n");
    shows(&checked, args, "undefined at line 4");
    shows(SUM, "a=[]", "defined, value 0\n");
}

#[test]
fn a_counted_while_with_a_nonzero_seed_keeps_original_requirements() {
    let src = module::project(include_str!("../examples/log.pel"), "log_blend", &[]).unwrap();
    let exact = define(&src).unwrap();
    let header = declaration(&exact.interface).unwrap();
    let requested = parse(&exact.source).unwrap();
    let original = parse(&src).unwrap();
    assert_eq!(original.requires.len(), 1);
    for actual in [header.requires, requested.requires] {
        assert_eq!(actual.len(), 1);
        assert_eq!(actual[0].1, original.requires[0].1);
    }
    assert_eq!(header.ensures.len(), 3);
    assert!(proved(&exact.source));
    assert!(exact.executable.contains("read_u64_le"));
    shows(&src, "s=[]\nh=7\nn=0", "defined, value 7\n");
    shows(&src, "s=[7,0,0,0,0,0,0,0]\nh=7\nn=1", "defined, value 0\n");
    shows(&src, "s=[0;7]\nh=7\nn=1", "outside requires");
    let partial = src.replace("requires 8 * n <= s.len()", "");
    shows(&partial, "s=[0;7]\nh=7\nn=1", "undefined");
    assert!(!proved(&define(&partial).unwrap().source));
    let stride = src.replace("i = i + 1", "i = i + 2");
    assert!(define(&stride).is_err());
}

#[test]
fn each_turn_can_branch_bind_and_read_the_previous_update() {
    let exact = define(MIX).unwrap();
    assert!(proved(&exact.source));
    shows(MIX, "s=[]\nseed=9", "defined, value 9\n");
    shows(MIX, "s=[0,3,2]\nseed=1", "defined, value 12\n");
    let modified = exact.source.replace("z = z ^ i;", "z = z ^ 1;");
    assert!(!proved(&modified));
}

#[test]
fn ordinary_wrapping_operators_keep_the_machine_word_width() {
    let src = "fn calc(x: usize, y: usize) -> usize {
        return x.wrapping_sub(y).wrapping_mul(3).wrapping_add(1);
    }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    shows(src, "x=0\ny=1", "defined, value 18446744073709551614\n");
    let checked = src.replace("x.wrapping_sub(y)", "(x - y)");
    assert!(!proved(&define(&checked).unwrap().source));
    let guarded = src.replace("-> usize", "-> usize requires x.wrapping_add(1) == 0");
    shows(&guarded, "x=18446744073709551615\ny=0", "defined, value");
    shows(&guarded, "x=0\ny=1", "outside requires");
}

#[test]
fn unmodeled_exits_and_resets_have_no_recurrence() {
    for other in [
        SUM.replace("return all;", "return all + 1;"),
        SUM.replace("all = all.", "if i == 1 { return all; } all = all."),
        SUM.replace("all = all.", "if i == 1 { break; } all = all."),
        SUM.replace("all = all.", "if i == 1 { continue; } all = all."),
        SUM.replace("0..a.len()", "1..a.len()"),
        SUM.replace("&[u64]", "&mut [u64]"),
        SUM.replace("let mut all = 0;", "let mut all: u8 = 0;"),
    ] {
        assert!(define(&other).is_err(), "{other}");
    }
}

#[test]
fn a_pure_call_can_advance_the_state() {
    let src =
        "fn advance(x: usize, ch: u8) -> usize { return x.wrapping_mul(257).wrapping_add(ch); }
    fn measure(s: &[u8], start: usize) -> usize {
        let mut state = start;
        for i in 0..s.len() {
            state = advance(state, s[i]);
        }
        return state;
    }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    shows(src, "s=[3,4]\nstart=2", "defined, value 132873\n");
    let wrong = exact.source.replace(
        "state = advance(state, s[i])",
        "state = advance(start, s[i])",
    );
    assert!(!proved(&wrong));
}

#[test]
fn a_caller_can_use_both_the_safe_prefix_and_its_value() {
    let mut source = define(SUM).unwrap().source;
    source.push_str(
        "
    fn caller(a: &[u64]) -> usize
        ensures path_word_valid(a, a.len()), result == path_word_fold(a, a.len())
    {
        return sum(a);
    }",
    );
    assert!(proved(&source));
    assert!(!proved(&source.replace("return sum(a);", "return 0;")));
}

#[test]
fn earlier_checks_in_the_actual_turn_take_precedence() {
    let src = "fn advance(x: usize, n: u8) -> usize
        requires n != 0
    { return x / n; }
    fn reduce(s: &[u8], n: usize) -> usize {
        let mut x = 64;
        for i in 0..n {
            let y = s[i];
            x = advance(x, y);
        }
        return x;
    }";
    shows(src, "s=[]\nn=0", "defined, value 64\n");
    shows(src, "s=[2,4]\nn=2", "defined, value 8\n");
    shows(src, "s=[2,0]\nn=3", "helper requires failed");
    shows(src, "s=[2,4]\nn=3", "undefined at line 7");
    let eager = src.replace("advance(x, y)", "advance(x, 2)");
    shows(&eager, "s=[]\nn=1", "undefined at line 7");
}

#[test]
fn the_step_can_consume_each_field_of_a_read_only_helper_result() {
    let src = "fn split(x: u8) -> (usize, bool) {
        return (x / 2, x != 0);
    }
    fn collect(data: &[u8], seed: usize) -> usize {
        let mut state = seed;
        for i in 0..data.len() {
            let (half, keep) = split(data[i]);
            if keep { state = state.wrapping_add(half); }
            else { state = state.wrapping_mul(2); }
        }
        return state;
    }";
    let exact = define(src).unwrap();
    shows(src, "data=[]\nseed=7", "defined, value 7\n");
    shows(src, "data=[3,0,7]\nseed=7", "defined, value 19\n");
    assert!(proved(&exact.source));
    let wrong = exact
        .source
        .replace("return (x / 2, x != 0)", "return (x / 2, x == 0)");
    assert!(!proved(&wrong));
}

#[test]
fn a_record_is_not_an_implicit_word_state() {
    let src = "struct Boxed { value: usize }
    fn collect(data: &[u8], start: Boxed) -> usize {
        let mut state = start.value;
        for i in 0..data.len() { state = state.wrapping_add(data[i]); }
        return state;
    }";
    assert!(parse(src).is_ok());
    assert!(define(src).is_err());
}
