use pel_core::flow::{behavior, compile, Goal};

fn check(src: &str) -> String {
    let source = behavior(src).unwrap();
    let unit = compile(src, Goal::Execution).unwrap();
    assert_eq!(unit.image, compile(src, Goal::Image).unwrap().image);
    assert_eq!(unit.reference, source.reference);
    assert_eq!(unit.demands, source.demands);
    assert!(unit.candidate.contains("follow_1_rule"));
    unit.reference
}

#[test]
fn earlier_calls_supply_inputs_and_obligations_for_later_calls() {
    let src = r"fn next(x: usize) -> usize
    requires x <= 254
    ensures result == x + 1
{ return x + 1; }

fn add_twice(x: usize) -> usize
    requires x <= 253
    ensures result == x + 2
{
    let y = next(x);
    let z = next(y);
    return z;
}";
    let chosen = check(src);
    assert_eq!(chosen.matches("inductive follow").count(), 2);
    assert_eq!(chosen.matches("follow_1 sent").count(), 2);
    assert!(chosen.contains("(sent 0 = v0)"));
    assert!(chosen.contains("(v0 <= 254)"));
    for altered in [
        src.replace("next(y)", "next(x)"),
        src.replace("x <= 254", "x < 254"),
        src.replace("result == x + 1", "result == 0"),
        src.replace("return x + 1;", "return x;"),
    ] {
        assert_ne!(chosen, behavior(&altered).unwrap().reference);
    }
}

#[test]
fn a_written_heap_crosses_two_private_boundaries() {
    let src = r"fn put(dst: &mut [u8], i: usize, n: u8) -> usize
    requires i < dst.len()
{ dst[i] = n; return 1; }
fn get(src: &[u8], i: usize) -> usize
    requires i < src.len()
{ return src[i]; }
fn update(dst: &mut [u8], i: usize, n: u8) -> usize stack 128
    requires i < dst.len()
{
    let ok = put(dst, i, n);
    let x = get(dst, i);
    return x.wrapping_add(ok);
}";
    let chosen = check(src);
    assert!(chosen.contains("(follow_1 sent h 1 v0 v1)"));
    assert!(chosen.contains("(follow_2 sent v1 1 v2 returned)"));
    assert!(chosen.contains("(returned = v1)"));
    assert_ne!(
        chosen,
        behavior(&src.replace("dst[i] = n;", "dst[i] = 0;"))
            .unwrap()
            .reference
    );
}

#[test]
fn nested_calls_share_the_leaf_relation() {
    let src = r"fn half(n: usize) -> usize { return n / 2; }
fn small(n: usize) -> usize {
    let x = half(n);
    let y = half(x);
    return y;
}
fn together(n: usize) -> usize stack 128 {
    let x = small(n);
    let y = half(x);
    return y;
}";
    let chosen = check(src);
    assert_eq!(chosen.matches("inductive follow").count(), 3);
    assert_eq!(chosen.matches("follow_1 sent").count(), 3);
    assert_eq!(chosen.matches("follow_2 sent").count(), 1);
}

#[test]
fn a_conditional_move_proves_the_original_pair_of_returns() {
    let src = r"fn clip(n: usize) -> usize {
    if n > 40 { return 40; }
    return n;
}
fn combine(n: usize) -> usize stack 64 {
    let x = clip(n);
    let y = clip(x.wrapping_add(1));
    return x.wrapping_add(y);
}";
    let chosen = check(src);
    assert!(chosen.contains("follow_1 r h 3 40 h"));
    assert!(chosen.contains("follow_1 r h 3 (r 0) h"));
}

#[test]
fn every_returned_word_reaches_the_caller() {
    let src = r"fn pair(n: usize) -> (usize, usize) { return (n / 2,n % 2); }
fn odd(n: usize) -> usize stack 64 {
    let (x, y) = pair(n);
    return x ^ y;
}";
    let chosen = check(src);
    assert!(chosen.contains("follow_1 sent h 1 v0 v1 returned"));
    assert_ne!(
        chosen,
        behavior(&src.replace("(n / 2,n % 2)", "(n % 2,n / 2)"))
            .unwrap()
            .reference
    );
}

#[test]
fn the_typed_call_survives_expansion_into_a_loop() {
    let src = r"fn read(a: &[u8], i: usize) -> usize
    requires i < a.len()
{ return a[i]; }
fn sum(a: &[u8]) -> usize stack 128 {
    let mut total = 0;
    for i in 0..a.len() {
        let x = read(a, i);
        total = total.wrapping_add(x);
    }
    return total;
}";
    let selected = check(src);
    assert!(selected.contains("follow_1 sent"));
    let candidate = compile(src, Goal::Execution).unwrap();
    assert!(candidate.candidate.contains("have child"));
    let direct = src.replace("read(a, i)", "a[i]");
    assert_ne!(selected, behavior(&direct).unwrap().reference);
}

#[test]
fn inlining_two_conditional_helpers_keeps_both_source_relations() {
    let src = r"inline fn smaller(a: usize, b: usize) -> usize {
    if a < b { return a; }
    return b;
}
inline fn larger(a: usize, b: usize) -> usize {
    if a < b { return b; }
    return a;
}
fn clamp(lo: usize, hi: usize, n: usize) -> usize {
    return smaller(hi, larger(lo, n));
}";
    let selected = check(src);
    assert!(selected.contains("follow_1 sent"));
    assert!(selected.contains("follow_2 sent"));
    assert_eq!(selected.matches("inductive follow").count(), 3);
    for altered in [
        src.replace("larger(lo, n)", "smaller(lo, n)"),
        src.replace("a < b", "a > b"),
    ] {
        assert_ne!(selected, behavior(&altered).unwrap().reference);
    }
}

#[test]
fn private_guarantees_include_their_specification_dependencies() {
    let src = r"spec fn twice(x: usize) -> usize { x + x }
spec fn four(x: usize) -> usize { twice(twice(x)) }
spec fn five(x: usize) -> usize { four(x) + x }
fn scale(n: usize) -> usize
    requires n <= 100
    ensures result == four(n)
{ return 4 * n; }
fn scaled(n: usize) -> usize
    requires n <= 100
{ return scale(n); }";
    let rules = check(src);
    let pos = |s: &str| rules.find(s).unwrap();
    assert!(pos("define spec_twice ") < pos("define spec_four "));
    assert!(pos("define spec_four ") < pos("inductive follow_1 "));
    assert!(!rules.contains("define spec_five "));
    assert_ne!(
        rules,
        behavior(&src.replace("x + x", "x + 1")).unwrap().reference
    );
}

#[test]
fn the_same_helper_can_be_expanded_inside_a_loop_and_called_at_both_ends() {
    let src = r"fn half(x: usize) -> usize { return x / 2; }
fn outer(src: &[u8], dst: &mut [u8], seed: usize) -> usize stack 128
    requires dst.len() >= src.len()
{
    let mut total = half(seed);
    for i in 0..src.len() {
        let byte = half(src[i]);
        dst[i] = byte;
        total = total.wrapping_add(byte);
    }
    return half(total);
}";
    let selected = check(src);
    let unit = compile(src, Goal::Execution).unwrap();
    assert_eq!(selected.matches("follow_1 sent").count(), 3);
    assert_eq!(unit.listing.matches("Ext (Bl ").count(), 2);
    assert!(unit.candidate.contains("have child"));
    assert!(selected.contains("(put "));
    for (a, b) in [
        ("half(seed)", "half(0)"),
        ("half(src[i])", "half(0)"),
        ("dst[i] = byte", "dst[i] = 0"),
        ("half(total)", "half(seed)"),
    ] {
        assert_ne!(selected, behavior(&src.replace(a, b)).unwrap().reference);
    }
}

#[test]
fn an_expanded_argument_keeps_the_next_callees_declaration_number() {
    let src = r"inline fn low(v: usize) -> usize { return v & 255; }
fn save(room: &mut [u8], x: usize) -> usize
    requires room.len() >= 1, x < 256
{
    let prior = room[0];
    room[0] = x;
    return prior;
}
fn rounded(room: &mut [u8], v: usize) -> usize stack 128
    requires room.len() >= 1
{
    let byte = low(v);
    return save(room, byte);
}";
    let selected = check(src);
    assert!(selected.contains("follow_1 sent h 1 v0 returned"));
    assert!(selected.contains("follow_2 sent h 1 v1 v2"));
    let altered = src.replace("save(room, byte)", "save(room, 0)");
    assert_ne!(selected, behavior(&altered).unwrap().reference);
}

#[test]
fn short_circuit_returns_keep_the_order_of_the_guards() {
    let src = r"inline fn choose(x: usize, v: usize) -> usize {
    if v > 8 { return 1; }
    if x == 4 && v == 3 { return 7; }
    return x;
}

fn run(data: &[u8], flag: usize) -> usize {
    let mut sum = 0;
    for i in 0..data.len() {
        let x = data[i];
        let y = choose(x, flag);
        sum = sum ^ y;
    }
    return sum;
}";
    let selected = check(src);
    for guard in ["x == 4 || v == 3", "x == 4 && v == 3 && x > 1"] {
        let changed = src.replace("x == 4 && v == 3", guard);
        assert_ne!(selected, check(&changed));
    }
    for changed in [
        src.replace("return 1;", "return 2;"),
        src.replace("return x;", "return 0;"),
        src.replace("x == 4 && v == 3", "v == 3 && x == 4"),
    ] {
        assert_ne!(selected, behavior(&changed).unwrap().reference);
    }
}
