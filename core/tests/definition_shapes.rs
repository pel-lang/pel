use pel_core::parse::{declaration, define, definition_example, module::project, parse};
use pel_core::{route, Goal, Route};

fn proved(src: &str) -> bool {
    matches!(route(src, Goal::Proof), Ok(Route::Graph(unit)) if unit.whole())
}

fn shows(src: &str, args: &str, expected: &str) {
    let report = definition_example(src, &format!("example\n{args}")).unwrap();
    assert!(report.contains(expected), "expected {expected} in {report}");
}

#[test]
fn a_byte_predicate_keeps_the_original_signature_and_contract() {
    let src = include_str!("../examples/space.pel");
    let selected = project(src, "is_space", &[]).unwrap();
    let exact = define(&selected).unwrap();
    let original = parse(&selected).unwrap();
    let page = declaration(&exact.interface).unwrap();
    assert_eq!(original.signature, page.signature);
    assert_eq!(original.result, page.result);
    assert!(exact.interface.contains("result == space(c)"));
    assert!(exact.interface.contains("path_result(c: u8)"));
    assert!(exact.executable.contains("ok: bool, value: bool"));
    assert!(proved(&exact.source));
    shows(&selected, "c=32", "defined, value true");
    shows(&selected, "c=255", "defined, value false");
    assert!(definition_example(&selected, "example\nc=256").is_err());
    assert!(!proved(
        &exact.source.replace("return false;", "return true;")
    ));
}

#[test]
fn boolean_calls_are_checked_only_when_the_guard_reaches_them() {
    let src = "fn nonzero(data: &[u8], i: usize) -> bool
        requires i < data.len()
        { return data[i] != 0; }
        fn test(data: &[u8], i: usize) -> bool {
            return i < data.len() && nonzero(data, i);
        }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    shows(src, "data=[]\ni=0", "defined, value false");
    shows(src, "data=[1]\ni=0", "defined, value true");
    let eager = src.replace(
        "i < data.len() && nonzero(data, i)",
        "nonzero(data, i) && i < data.len()",
    );
    let bad = define(&eager).unwrap();
    assert_ne!(bad.interface, exact.interface);
    assert!(!proved(&bad.source));
    shows(&eager, "data=[]\ni=0", "helper requires failed");
}

#[test]
fn boolean_slots_and_numeric_helpers_share_a_continuation() {
    let src = "fn known(x: usize) -> bool { return x < 3; }
        fn score(b: bool) -> usize { if b { return 7; } return 9; }
        fn choose_score(x: usize, on: bool) -> usize {
            let mut ready = on;
            if x != 0 { ready = known(x); }
            let n = score(ready);
            return n + 1;
        }";
    let exact = define(src).unwrap();
    assert!(exact.interface.contains("path_word_slot_"));
    assert!(exact.interface.contains("value: bool"));
    assert!(exact.interface.contains("value: usize"));
    assert!(proved(&exact.source));
    shows(src, "x=0\non=true", "defined, value 8");
    shows(src, "x=0\non=false", "defined, value 10");
    shows(src, "x=2\non=false", "defined, value 8");
    shows(src, "x=4\non=true", "defined, value 10");
    assert!(definition_example(src, "example\nx=4\non=2").is_err());
}

#[test]
fn typed_inputs_and_samples_respect_the_declared_domain() {
    let identity = "fn f(x: u8) -> usize { return x; }";
    assert!(proved(&define(identity).unwrap().source));
    for (ty, limit) in [("u8", 255u64), ("u16", 65535), ("u32", 4294967295)] {
        let source = format!("fn id(x: {ty}) -> {ty} {{ return x; }}");
        let exact = define(&source).unwrap();
        assert!(proved(&exact.source), "{ty}");
        shows(
            &source,
            &format!("x={limit}"),
            &format!("defined, value {limit}"),
        );
        let rejected = format!("example\nx={}", limit + 1);
        assert!(definition_example(&source, &rejected).is_err());
        let bump = source.replace("return x;", "return x + 1;");
        let report = definition_example(&bump, "sample\n8").unwrap();
        assert!(
            report.contains(&format!("x={limit}\n  undefined")),
            "{report}"
        );
        assert!(!proved(&define(&bump).unwrap().source));
    }
    let src = "fn flip(flag: bool) -> bool { return !flag; }";
    let tried = definition_example(src, "sample\n8").unwrap();
    assert!(tried.contains("tried 2 of 8, 2 defined"), "{tried}");
    shows(src, "flag=false", "flag=false\n  defined, value true");
    shows(src, "flag=true", "flag=true\n  defined, value false");
}

#[test]
fn narrowing_is_checked_at_assignments_arguments_and_returns() {
    for src in [
        "fn f(x: usize) -> usize { let a: u8 = x; return a; }",
        "fn f(x: usize) -> usize { let mut a: u8 = 0; a = x; return a; }",
        "fn f(x: u8) -> usize { return x; }
            fn g(x: usize) -> usize { return f(x); }",
        "fn f(x: usize) -> usize { return x; }
            fn g(x: usize) -> u8 { return f(x); }",
        "fn f(x: usize) -> u8 { return x; }",
        "fn keep(x: u8) -> usize { return x; }
            fn g(x: usize) -> usize { let discarded = keep(x); return 0; }",
    ] {
        let invalid = define(src).unwrap();
        assert!(!proved(&invalid.source), "{src}");
        shows(src, "x=256", "required 256 <= 255");
        let mut guarded = src.to_string();
        let at = guarded.rfind('{').unwrap();
        guarded.insert_str(at, " requires x <= 255 ");
        let valid = define(&guarded).unwrap();
        assert!(proved(&valid.source), "{guarded}");
        shows(&guarded, "x=255", "defined, value");
        shows(&guarded, "x=256", "outside requires");
    }
}

#[test]
fn a_narrow_return_still_protects_the_complete_old_and_new_slices() {
    let src = include_str!("../examples/transfer.pel");
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    assert!(exact.interface.contains("result == old(dst[at])"));
    assert!(exact.interface.contains("forall"));
    shows(
        src,
        "dst=[3,7]\nat=1\nsrc=[42]\nfrom=0",
        "value 7, dst[1]=42",
    );
    let stale = exact.source.replace("return previous;", "return dst[at];");
    assert!(!proved(&stale));
}

#[test]
fn incompatible_tags_and_unsupported_shapes_stay_out() {
    for source in [
        "fn f(x: bool) -> usize { return x; }",
        "fn f(x: usize) -> bool { return x; }",
        "fn f(x: bool) -> bool { return x < true; }",
        "fn f(x: bool) -> usize { return x + 1; }",
        "fn f(x: bool, s: &[u8]) -> usize { return s[x]; }",
        "fn f(x: bool, s: &mut [u8]) -> usize { s[0] = x; return 0; }",
        "fn f(x: usize) -> usize { let mut b = false; b = x; return x; }",
        "fn f(x: bool) -> bool { return x; } fn g(x: usize) -> bool { return f(x); }",
        "fn f(x: i8) -> usize { return 0; }",
        "fn f(x: u8) -> i8 { return 0; }",
        "fn f(x: u8) -> (u8, bool) { return (x, 0); }",
        "fn f(x: bool) -> (u8, bool) { return (x, false); }",
        "fn f() -> (usize, usize, usize) { return (0, 0, 0); }",
        "struct Pair { first: i8, next: u8 } fn f(x: Pair) -> usize { return x.next; }",
    ] {
        assert!(define(source).is_err(), "{source}");
    }
}

#[test]
fn typed_stores_keep_snapshots_in_the_source_proof() {
    let src = include_str!("../examples/stage.pel");
    let exact = define(src).unwrap();
    assert!(exact.source.contains("snapshot staged = page;"));
    assert!(!exact.executable.contains("snapshot"));
    assert!(proved(&exact.source));
    shows(
        src,
        "page=[2,3]\nkey=4\nvalue=5",
        "value 3, page[0]=4, page[1]=5",
    );
    let false_assertion = exact.source.replace("staged[1] == key", "staged[1] != key");
    assert!(!proved(&false_assertion));
}

#[test]
fn a_boolean_result_keeps_each_observed_memory_cell_numeric() {
    let src = "fn set(page: &mut [u8], active: bool, next: u8) -> bool {
        if !active || page.len() == 0 { return false; }
        page[0] = next;
        return true;
    }";
    let exact = define(src).unwrap();
    assert!(exact.executable.contains("value: bool, after_0: usize"));
    assert!(proved(&exact.source));
    shows(
        src,
        "page=[3,4]\nactive=true\nnext=8",
        "value true, page[0]=8",
    );
    shows(
        src,
        "page=[]\nactive=true\nnext=8",
        "value false, no changes",
    );
    shows(
        src,
        "page=[3]\nactive=false\nnext=9",
        "value false, no changes",
    );
    let wrong = exact.source.replace("page[0] = next;", "page[0] = 0;");
    assert!(!proved(&wrong));
}

#[test]
fn narrow_input_checks_run_after_the_caller_guard() {
    let src = "fn byte_ok(x: u8) -> bool { return x != 0; }
        fn okay(x: usize) -> bool { return x <= 255 && byte_ok(x); }";
    let exact = define(src).unwrap();
    assert!(proved(&exact.source));
    shows(src, "x=256", "defined, value false");
    let eager = src.replace("x <= 255 && byte_ok(x)", "byte_ok(x) && x <= 255");
    assert!(!proved(&define(&eager).unwrap().source));
    shows(&eager, "x=256", "required 256 <= 255");
}

#[test]
fn both_results_are_checked_for_the_selected_function() {
    let src = "fn f(x: u8) -> (u8, bool) { return (x, false); }";
    let exact = define(src).unwrap();
    assert!(exact
        .interface
        .contains("result.0 == path_result(x).value, result.1 == path_result(x).value_1"));
    assert!(exact.executable.contains("value: usize, value_1: bool"));
    shows(src, "x=255", "defined, value (255, false)");
    assert!(proved(&exact.source));
    assert!(!proved(
        &exact
            .source
            .replace("return (x, false)", "return (x, true)")
    ));
    assert!(!proved(
        &exact
            .source
            .replace("return (x, false)", "return (0, false)")
    ));
}

#[test]
fn a_pool_handle_uses_the_original_descriptor_contract() {
    let source = include_str!("../lib/byte_pool.pel");
    let selected = project(source, "block_live", &[]).unwrap();
    let exact = define(&selected).unwrap();
    assert!(exact.interface.contains("result == issued(m, b)"));
    assert!(exact
        .interface
        .contains("path_result(m, b.pool, b.slot, b.stamp)"));
    assert_eq!(
        parse(&selected).unwrap().signature,
        declaration(&exact.interface).unwrap().signature
    );
    let args = "m=[0,0,0,0,7,15,0,0,0,0,0,0,0,0,31]\nb.pool=7\nb.slot=10\nb.stamp=31";
    shows(&selected, args, "defined, value true");
    shows(
        &selected,
        &args.replace("b.stamp=31", "b.stamp=30"),
        "defined, value false",
    );
    shows(
        &selected,
        &args.replace("b.slot=10", "b.slot=11"),
        "defined, value false",
    );
    shows(
        &selected,
        "m=[]\nb.pool=7\nb.slot=10\nb.stamp=31",
        "outside requires",
    );
}

#[test]
fn narrow_tuple_fields_are_checked_even_when_dropped_or_returned_directly() {
    let src = "fn first(x: usize) -> (bool, u8) { return (true, x); }
        fn use_it(x: usize) -> bool { let (flag, _) = first(x); return flag; }";
    let exact = define(src).unwrap();
    assert!(!proved(&exact.source));
    shows(src, "x=255", "defined, value true");
    shows(src, "x=256", "required 256 <= 255");
    let tail = "fn pair(x: usize) -> (bool, usize) { return (true, x); }
        fn forward(x: usize) -> (bool, u8) { return pair(x); }";
    assert!(!proved(&define(tail).unwrap().source));
    shows(tail, "x=256", "required 256 <= 255");
    let valid = tail.replace("{ return pair(x);", "requires x <= 255 { return pair(x);");
    assert!(proved(&define(&valid).unwrap().source));
    shows(&valid, "x=254", "defined, value (true, 254)");
    shows(&valid, "x=256", "outside requires");
}

#[test]
fn projections_stay_typed_through_a_shared_join() {
    let src = "fn split(x: u8) -> (usize, bool, u8) {
            return (x / 2, x != 0, x);
        }
        fn expose(x: u8, active: bool) -> (bool, usize) {
            let (half, mut visible, copy) = split(x);
            if !active { visible = false; }
            if visible { return (true, half); }
            return (false, copy);
        }";
    let exact = define(src).unwrap();
    assert!(exact.source.contains("result.2 == path_step_"));
    assert!(exact.executable.contains("path_word_slot_"));
    shows(src, "x=8\nactive=true", "defined, value (true, 4)");
    shows(src, "x=8\nactive=false", "defined, value (false, 8)");
    shows(src, "x=0\nactive=true", "defined, value (false, 0)");
    assert!(proved(&exact.source));
}

#[test]
fn by_value_records_retain_named_components_and_source_inputs() {
    let src = "struct Slot { index: u8, ready: bool }
        fn selected(a: Slot) -> Slot
            requires a.ready == true
        { return a; }
        fn get(a: Slot) -> Slot {
            if a.ready { return selected(a); }
            return Slot { index: 0, ready: false };
        }";
    let exact = define(src).unwrap();
    assert!(exact
        .interface
        .contains("result.index == path_result(a.index, a.ready).value"));
    assert!(exact
        .interface
        .contains("result.ready == path_result(a.index, a.ready).value_1"));
    assert!(exact
        .source
        .contains("result.index == path_step_0(a.index, a.ready).value"));
    shows(
        src,
        "a.ready=true\na.index=7",
        "a.index=7 a.ready=true\n  defined, value (7, true)",
    );
    shows(src, "a.ready=false\na.index=7", "defined, value (0, false)");
    assert!(definition_example(src, "example\na.index=256\na.ready=false").is_err());
    assert!(definition_example(src, "example\na.index=0\na.ready=1").is_err());
    assert!(proved(&exact.source));
    let report = definition_example(src, "sample\n16").unwrap();
    assert!(report.contains("16 defined"), "{report}");
    let eager = src.replace("if a.ready", "if !a.ready");
    shows(&eager, "a.ready=false\na.index=7", "helper requires failed");
    assert!(!proved(&define(&eager).unwrap().source));
}

#[test]
fn two_outputs_preserve_every_cell_of_a_mutable_argument() {
    let src = "fn replace(page: &mut [u8], x: u8) -> (bool, u8) {
        if page.len() == 0 { return (false, 0); }
        let prior = page[0];
        page[0] = x;
        return (true, prior);
    }";
    let exact = define(src).unwrap();
    assert!(exact.interface.contains("forall"));
    assert!(exact
        .executable
        .contains("value: bool, value_1: usize, after_0: usize"));
    shows(
        src,
        "page=[8,9]\nx=3",
        "defined, value (true, 8), page[0]=3",
    );
    shows(src, "page=[]\nx=4", "defined, value (false, 0), no changes");
    assert!(proved(&exact.source));
    let wrong = exact.source.replace("page[0] = x;", "page[0] = 0;");
    assert!(!proved(&wrong));
}

#[test]
fn nested_fields_and_plain_names_have_disjoint_bindings() {
    let src = "struct Flag { enabled: bool, id: u8 }
        struct Handle { tag: Flag, tag_id: usize }
        fn identify(h: Handle, h_tag_id: usize) -> (usize, bool)
            requires h.tag.id < 10
        {
            if h.tag.enabled { return (h.tag_id, true); }
            if h.tag.id != 0 { return (h.tag.id, false); }
            return (h_tag_id, false);
        }";
    let exact = define(src).unwrap();
    assert!(exact
        .interface
        .contains("path_result(h.tag.enabled, h.tag.id, h.tag_id, h_tag_id)"));
    let args = "h.tag.enabled=false\nh.tag.id=7\nh.tag_id=42\nh_tag_id=91";
    shows(src, args, "defined, value (7, false)");
    shows(
        src,
        &args.replace("false", "true"),
        "defined, value (42, true)",
    );
    shows(src, &args.replace("=7", "=0"), "defined, value (91, false)");
    shows(src, &args.replace("=7", "=10"), "outside requires");
    assert!(proved(&exact.source));
}

#[test]
fn predicate_evaluation_is_part_of_the_returned_pair() {
    let src = "fn valid(data: &[u8], i: usize) -> (usize, bool) {
        return (i, i < data.len() && data[i] != 0);
    }";
    assert!(proved(&define(src).unwrap().source));
    shows(src, "data=[]\ni=1", "defined, value (1, false)");
    let eager = src.replace(
        "i < data.len() && data[i] != 0",
        "data[i] != 0 && i < data.len()",
    );
    shows(&eager, "data=[]\ni=1", "required 1 < 0");
    assert!(!proved(&define(&eager).unwrap().source));
}

#[test]
fn mutable_callers_observe_all_results_and_all_written_cells() {
    let src = "fn replace(data: &mut [u8], next: u8) -> (bool, u8)
        requires data.len() > 0
    {
        let prior = data[0];
        data[0] = next;
        return (true, prior);
    }
    fn update(page: &mut [u8], x: u8) -> (u8, bool)
        requires page.len() > 0
    {
        let (seen, old_byte) = replace(page, x);
        return (old_byte, seen);
    }";
    let exact = define(src).unwrap();
    assert!(exact
        .source
        .contains("result.1 == path_step_0(old(data), next, 0).value_1"));
    assert!(exact
        .interface
        .contains("result.1 == path_result(old(page), x, 0).value_1"));
    assert!(exact.source.contains("data[path_word_index] == path_step_"));
    assert!(exact
        .interface
        .contains("page[path_word_index] == path_result"));
    shows(
        src,
        "page=[8,9]\nx=6",
        "defined, value (8, true), page[0]=6",
    );
    assert!(proved(&exact.source));
    for wrong in [
        exact
            .source
            .replace("return (true, prior);", "return (true, 0);"),
        exact
            .source
            .replace("return (true, prior);", "return (false, prior);"),
        exact.source.replace("data[0] = next;", "data[0] = 0;"),
    ] {
        assert!(!proved(&wrong));
    }
}

#[test]
fn unpacking_does_not_lose_writes_at_a_join() {
    let src = "fn update(page: &mut [u8]) -> (u8, bool) {
        let v = page[0];
        page[0] = 9;
        return (v, true);
    }
    fn read(after: &[u8]) -> (usize, bool) {
        return (after[0], after[0] == 9);
    }
    fn step(out: &mut [u8], flag: bool) -> (usize, bool) {
        let mut total = 0;
        if flag {
            let (prior, _) = update(out);
            total = prior;
        }
        let (n, changed) = read(out);
        return (total + n, changed);
    }";
    shows(
        src,
        "out=[2,4]\nflag=true",
        "defined, value (11, true), out[0]=9",
    );
    shows(
        src,
        "out=[2,4]\nflag=false",
        "defined, value (2, false), no changes",
    );
    shows(src, "out=[]\nflag=true", "undefined at line 2");
    assert!(route(&define(src).unwrap().executable, Goal::Image).is_ok());
}

#[test]
fn tail_calls_check_each_destination_width_and_all_borrows() {
    let src = "fn write(left: &mut [u8], right: &mut [u8], count: usize) -> (bool, usize) {
        left[0] = 4;
        right[0] = 9;
        return (true, count);
    }
    fn forward(a: &mut [u8], b: &mut [u8], x: usize) -> (bool, u8) {
        return write(b, a, x);
    }";
    shows(
        src,
        "a=[1]\nb=[2]\nx=255",
        "defined, value (true, 255), a[0]=9, b[0]=4",
    );
    shows(src, "a=[1]\nb=[2]\nx=256", "required 256 <= 255");
    let dropped = src.replace("-> (bool, usize)", "-> (bool, u8)").replace(
        "return write(b, a, x);",
        "let (yes, _) = write(b, a, x); return (yes, 0);",
    );
    shows(&dropped, "a=[1]\nb=[2]\nx=256", "required 256 <= 255");
    let alias = src.replace("write(b, a, x)", "write(a, a, x)");
    assert!(define(&alias).is_err());
    let tail = src
        .replace("write(b, a, x)", "write(a, b, x)")
        .replace("-> (bool, u8)", "-> (bool, usize)");
    shows(
        &tail,
        "a=[1]\nb=[2]\nx=256",
        "defined, value (true, 256), a[0]=4, b[0]=9",
    );
}

#[test]
fn counted_searches_require_scalar_arguments_and_a_word_result() {
    let base = "fn find(data: &[u8], key: u8) -> usize {
        for i in 0..data.len() { if data[i] == key { return i; } }
        return data.len();
    }";
    shows(base, "data=[7,2,3]\nkey=2", "defined, value 1");
    let record = format!(
        "struct Key {{ byte: u8 }} {}",
        base.replace("key: u8", "key: Key")
            .replace("== key", "== key.byte")
    );
    let result = format!(
        "struct Offset {{ pos: usize }} {}",
        base.replace("-> usize", "-> Offset")
            .replace("return i;", "return Offset { pos: i };")
            .replace("return data.len();", "return Offset { pos: data.len() };")
    );
    for source in [record, result, base.replace("-> usize", "-> u8")] {
        assert!(parse(&source).is_ok());
        assert!(define(&source).is_err());
    }
}
