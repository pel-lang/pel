use pel_core::parse::{declaration, define, definition_example, parse};
use pel_core::{flow, Goal};

fn proved(src: &str) -> bool {
    flow::compile(src, Goal::Proof).is_ok_and(|unit| unit.whole())
}

fn example(src: &str, inputs: &str, expected: &str) {
    let report = definition_example(src, &format!("example\n{inputs}")).unwrap();
    assert!(report.contains(expected), "expected {expected} in {report}");
}

fn same_image(src: &str, defined: &str) {
    let image = |s| flow::compile(s, Goal::Image).unwrap().image;
    assert_eq!(image(src), image(defined));
}

#[test]
fn a_mutating_tail_and_a_read_after_a_store_keep_all_checks() {
    let writes = "fn h(d: &mut [u8]) -> usize { d[0] = 1; return 1; }
        fn f(xs: &mut [u8]) -> usize { return h(xs); }";
    let reads = "fn h(d: &[u8]) -> usize { return d[0]; }
        fn f(xs: &mut [u8]) -> usize { xs[0] = 1; return h(xs); }";
    for src in [writes, reads] {
        let exact = define(src).unwrap();
        same_image(src, &exact.source);
        example(src, "xs=[0,2]", "value 1, xs[0]=1");
        example(src, "xs=[]", "undefined at");
        assert!(!proved(&exact.source));
    }
}

#[test]
fn each_mutable_helper_contributes_its_own_claim_and_frame() {
    let src = "fn mark(s: &mut [u8], x: usize) -> usize
        requires s.len() > 0, x <= 255
    {
        s[0] = x;
        return x;
    }
    fn f(data: &mut [u8], n: usize) -> usize
        requires data.len() > 0, n <= 255
    {
        return mark(data, n);
    }";
    let exact = define(src).unwrap();
    let generated = parse(&exact.source).unwrap();
    let header = declaration(&exact.interface).unwrap();
    assert_eq!(generated.helpers[0].ensures.len(), 3);
    assert!(generated.helpers[0].ensures[2].1.range.is_some());
    assert!(generated
        .ensures
        .iter()
        .map(|v| &v.1)
        .eq(header.ensures.iter().map(|v| &v.1)));
    assert_eq!(generated.specs, header.specs);
    assert_eq!(generated.signature, parse(src).unwrap().signature);
    same_image(src, &exact.source);
    assert!(proved(&exact.source));
    for replacement in ["s[0] = 1;", "s[0] = x; if s.len() > 1 { s[1] = x; }", ""] {
        let edit = |text: &str| text.replace("s[0] = x;", replacement);
        assert_ne!(exact.interface, define(&edit(src)).unwrap().interface);
        assert!(!proved(&edit(&exact.source)));
    }
}

#[test]
fn the_helper_sees_current_state_and_start_values_of_scalar_arguments() {
    let src = "fn read(s: &[u8]) -> usize
        requires s.len() > 0, s[0] != 0
    {
        return s[0];
    }
    fn write(s: &mut [u8], old_value: usize) -> usize
        requires s.len() > 0, s[0] == 3
    {
        s[0] = 9;
        return old_value;
    }
    fn f(s: &mut [u8]) -> usize {
        s[0] = 3;
        let answer = write(s, s[0]);
        let x = read(s);
        return answer * 10 + x;
    }";
    example(src, "s=[1,2]", "value 39, s[0]=9");
    let bad = src.replace("s[0] = 3;", "s[0] = 2;");
    example(&bad, "s=[3,2]", "helper requires failed");
    let bad = src.replace("s[0] = 9;", "s[0] = 0;");
    example(&bad, "s=[3,2]", "helper requires failed");
    let bad = src
        .replace("write(s, s[0])", "write(s, s[1])")
        .replace("s[0] = 3;", "s[0] = 2;");
    example(&bad, "s=[2]", "undefined at line 14");
}

#[test]
fn nested_calls_resume_the_caller_at_each_early_return() {
    let src = "fn change(xs: &mut [u8], n: usize) -> usize {
        if n == 0 { return 5; }
        xs[0] = n;
        return 8;
    }
    fn twice(other: &mut [u8], n: usize) -> usize {
        let k = change(other, n);
        if k == 8 { return change(other, 3); }
        return k;
    }
    fn f(xs: &mut [u8], x: usize) -> usize {
        let mut y = 1;
        if x < 9 {
            let x = twice(xs, x);
            y = x + 1;
        }
        return xs[0] * 10 + y;
    }";
    same_image(src, &define(src).unwrap().source);
    example(src, "xs=[4]\nx=0", "value 46");
    example(src, "xs=[4]\nx=2", "value 39, xs[0]=3");
    example(src, "xs=[4]\nx=9", "value 41");
    example(src, "xs=[]\nx=2", "undefined at line 3");
}

#[test]
fn packed_changes_overlap_in_program_order_across_calls() {
    let src = "fn pack(dst: &mut [u8], i: usize, x: usize) -> usize {
        dst.write_u32_le(i, x);
        return 0;
    }
    fn edit(b: &mut [u8], p: usize, q: usize, v: usize) -> usize {
        pack(b, p, v);
        b.write_u16_le(q, b.read_u16_le(p + 1));
        return b.read_u32_le(p);
    }";
    same_image(src, &define(src).unwrap().source);
    example(
        src,
        "b=[0;5]\np=0\nq=2\nv=67305985",
        "value 50463233, b[0]=1, b[1]=2, b[2]=2, b[3]=3",
    );
    example(src, "b=[0;5]\np=0\nq=4\nv=67305985", "undefined at line 7");
    example(src, "b=[0;5]\np=2\nq=0\nv=67305985", "undefined at line 2");
}

#[test]
fn disjoint_arguments_follow_formals_and_other_borrows_keep_their_frames() {
    let src = "fn set(right: &mut [u8], left: &mut [u16]) -> usize {
        left[1] = right[0];
        right[0] = 7;
        return left[1];
    }
    fn f(a: &mut [u16], b: &mut [u8], c: &mut [u32]) -> usize {
        return set(b, a);
    }";
    let exact = define(src).unwrap();
    assert_eq!(declaration(&exact.interface).unwrap().ensures.len(), 5);
    same_image(src, &exact.source);
    example(src, "a=[1,2]\nb=[4]\nc=[21]", "value 4, b[0]=7, a[1]=4");
    example(src, "a=[1]\nb=[4]\nc=[]", "undefined at line 2");
}

#[test]
fn a_stated_helper_promise_never_supplies_missing_effects_or_erases_failure() {
    let src = "fn set(x: &mut [u8], n: usize) -> usize
        ensures result == 55
    {
        x[0] = n;
        x[0] = 7;
        return 5;
    }
    fn f(a: &mut [u8], v: usize) -> usize {
        return set(a, v);
    }";
    let exact = define(src).unwrap();
    assert!(!proved(&exact.source));
    example(src, "a=[3]\nv=4", "value 5, a[0]=7");
    example(src, "a=[3]\nv=256", "required 256 <= 255");
    example(src, "a=[]\nv=4", "undefined at line 4");
}

#[test]
fn a_write_needs_a_disjoint_writable_actual_of_the_right_width() {
    for src in [
        "fn h(a: &mut [u8], b: &mut [u8]) -> usize { a[0] = b[0]; return 0; }
        fn f(x: &mut [u8]) -> usize { return h(x, x); }",
        "fn h(a: &mut [u8]) -> usize { a[0] = 2; return 0; }
        fn f(x: &mut [u16]) -> usize { return h(x); }",
        "fn h(a: &mut [u8]) -> usize { a[0] = 2; return 0; }
        fn f(x: &mut [u8]) -> usize { return h(x[1..]); }",
    ] {
        assert!(define(src).is_err(), "{src}");
    }
}

#[test]
fn a_short_circuit_guard_reads_the_callers_current_state_only_when_taken() {
    let src = "fn at(x: &[u8], i: usize) -> usize
        requires i < x.len()
    {
        return x[i];
    }
    fn set(x: &mut [u8], at: usize) -> usize {
        x[at] = 7;
        return 0;
    }
    fn f(a: &mut [u8], i: usize, n: usize) -> usize {
        set(a, 0);
        if n != 0 && at(a, i) == 7 { return 1; }
        return 2;
    }";
    same_image(src, &define(src).unwrap().source);
    example(src, "a=[4]\ni=0\nn=1", "value 1, a[0]=7");
    example(src, "a=[4]\ni=2\nn=0", "value 2, a[0]=7");
    example(src, "a=[4]\ni=2\nn=1", "helper requires failed");
}

#[test]
fn a_tail_with_the_same_outputs_can_share_the_helpers_cell_query() {
    let src = "fn write(x: &mut [u16], i: usize) -> usize {
        x[i] = 1234;
        return i;
    }
    fn f(data: &mut [u16], n: usize) -> usize {
        return write(data, n);
    }";
    let exact = define(src).unwrap();
    assert!(exact
        .executable
        .contains("return path_step_0(data, n, path_word_index);"));
    example(src, "data=[5,6]\nn=1", "value 1, data[1]=1234");
    example(src, "data=[5,6]\nn=2", "undefined at line 2");
}

#[test]
fn composition_is_bounded_even_for_repeated_nested_mutable_calls() {
    let mut src = String::from("fn f0(a: &mut [u8]) -> usize { a[0] = 1; return 0; }\n");
    for i in 1..16 {
        let previous = i - 1;
        src.push_str(&format!(
            "fn f{i}(a: &mut [u8]) -> usize {{ f{previous}(a); return f{previous}(a); }}\n"
        ));
    }
    assert!(define(&src).err().unwrap().contains("too many paths"));
}

#[test]
fn earlier_reads_are_saved_before_a_later_argument_writes() {
    let src = "fn put(x: &mut [u8]) -> usize { x[0] = 9; return 2; }
    fn combine(a: usize, b: usize, c: usize) -> usize { return 100 * a + 10 * b + c; }
    fn f(x: &mut [u8]) -> usize { return combine(x[0], put(x), x[0]); }";
    same_image(src, &define(src).unwrap().source);
    example(src, "x=[5]", "value 529, x[0]=9");
    example(src, "x=[]", "undefined at line 3");
}

#[test]
fn a_short_circuited_writer_checks_its_narrow_inputs_only_on_entry() {
    let src = "fn put(page: &mut [u8], on: bool, value: u8) -> bool {
        if !on || page.len() == 0 { return false; }
        page[0] = value;
        return true;
    }
    fn f(xs: &mut [u8], active: bool, n: usize) -> usize {
        if active && put(xs, true, n) { return xs[0]; }
        return 0;
    }";
    let exact = define(src).unwrap();
    same_image(src, &exact.source);
    example(src, "xs=[0]\nactive=true\nn=255", "value 255, xs[0]=255");
    example(src, "xs=[]\nactive=true\nn=1", "value 0, no changes");
    example(src, "xs=[0]\nactive=false\nn=256", "value 0, no changes");
    example(src, "xs=[0]\nactive=true\nn=256", "required 256 <= 255");
    assert!(!proved(&exact.source));
}

#[test]
fn each_checked_result_uses_its_own_declared_width_and_location() {
    let helper = "fn update(s: &mut [u8], x: usize) -> u8 {
        s[0] = 3;
        return x;
    }
    fn f(a: &mut [u8], n: usize) -> usize {
        let ignored = update(a, n);
        return a[0];
    }";
    example(helper, "a=[0]\nn=255", "value 3, a[0]=3");
    example(helper, "a=[0]\nn=256", "undefined at line 3");
    let caller = "fn update(s: &mut [u8], x: usize) -> usize {
        s[0] = 3;
        return x;
    }
    fn f(a: &mut [u8], n: usize) -> u8 {
        return update(a, n);
    }";
    example(caller, "a=[0]\nn=255", "value 255, a[0]=3");
    example(caller, "a=[0]\nn=256", "undefined at line 6");
    let mismatch = caller.replace("-> u8", "-> bool");
    assert!(define(&mismatch).is_err());
}

#[test]
fn a_boolean_tail_keeps_the_callers_frame_and_the_helper_proof() {
    let src = "fn put(page: &mut [u8], value: u8) -> bool {
        if page.len() == 0 { return false; }
        snapshot initial = page;
        page[0] = value;
        assert page[0] == value;
        return true;
    }
    fn f(xs: &mut [u8], n: u8) -> bool {
        return put(xs, n);
    }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    same_image(src, &exact.source);
    example(src, "xs=[9]\nn=7", "value true, xs[0]=7");
    example(src, "xs=[]\nn=0", "value false, no changes");
    assert!(!proved(&exact.source.replace(
        "assert page[0] == value;",
        "assert page[0] != value;"
    )));
    let nested = src.replace(
        "return put(xs, n);",
        "let answer = put(xs, n); return answer;",
    );
    example(&nested, "xs=[1]\nn=4", "value true, xs[0]=4");
}

#[test]
fn a_narrow_helper_result_does_not_narrow_an_unannotated_local() {
    let src = "fn set(x: &mut [u8]) -> u8 {
        if x.len() > 0 { x[0] = 7; }
        return 1;
    }
    fn f(a: &mut [u8], n: usize) -> usize {
        let mut answer = set(a);
        answer = n;
        return answer;
    }";
    let exact = define(src).unwrap();
    same_image(src, &exact.source);
    example(src, "a=[0]\nn=256", "value 256, a[0]=7");
    assert!(proved(&exact.source));
    let narrowed = src.replace("mut answer =", "mut answer: u8 =");
    example(&narrowed, "a=[0]\nn=256", "required 256 <= 255");
}

#[test]
fn branches_on_literal_answers_keep_the_preceding_writes_and_failures() {
    let src = "fn mark(dst: &mut [u8], i: usize, value: usize) -> bool {
        if i >= dst.len() { return false; }
        dst[i] = value;
        return true;
    }
    fn f(a: &mut [u8], x: usize, y: usize, n: usize) -> bool {
        let first = mark(a, x, n);
        if first == false { return false; }
        return mark(a, y, 1);
    }";
    for (test, yes, no) in [
        ("first == false", "true == false", "false == false"),
        ("first != true", "true != true", "false != true"),
    ] {
        let source = src.replace("first == false", test);
        let exact = define(&source).unwrap();
        same_image(&source, &exact.source);
        for comparison in [yes, no] {
            assert!(!exact.executable.contains(comparison));
            assert!(!exact.interface.contains(comparison));
        }
        example(&source, "a=[0]\nx=0\ny=0\nn=3", "value true, a[0]=1");
        example(&source, "a=[0]\nx=0\ny=1\nn=3", "value false, a[0]=3");
        example(&source, "a=[0]\nx=1\ny=0\nn=256", "value false, no changes");
        example(&source, "a=[0]\nx=0\ny=0\nn=256", "required 256 <= 255");
        assert!(!proved(&exact.source));
    }
}
