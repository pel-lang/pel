use pel_core::parse::definition_example;

fn shows(src: &str, args: &str, text: &str) {
    let report = definition_example(src, &format!("example\n{args}")).unwrap();
    assert!(report.starts_with("advisory definition example\n"));
    assert!(report.contains(text), "expected {text} in {report}");
}

#[test]
fn entry_conditions_are_checked_before_any_body_operation() {
    let src = "fn get(xs: &[u8], i: usize) -> usize
        requires (i < xs.len() && xs[i] != 0) || i >= xs.len()
    {
        return xs[i];
    }";
    shows(src, "xs=[4]\ni=0", "defined, value 4");
    shows(src, "xs=[0]\ni=0", "outside requires at line 2");
    shows(src, "xs=[]\ni=0", "undefined at line 4");
    let strict = src.replace(
        "(i < xs.len() && xs[i] != 0) || i >= xs.len()",
        "i < xs.len(), xs[i] != 0",
    );
    shows(&strict, "i=0\nxs=[]", "outside requires");
    let uncertain = strict.replace("i < xs.len(), ", "");
    shows(&uncertain, "xs=[]\ni=0", "inconclusive");
    let quantified = strict.replace(
        "i < xs.len(), xs[i] != 0",
        "forall k in 0..xs.len(): xs[k] != 0",
    );
    shows(&quantified, "xs=[]\ni=0", "inconclusive");
}

#[test]
fn contract_numbers_and_checked_word_arithmetic_differ() {
    let src = "fn f(x: usize) -> usize
        requires x + 1 > x, x - 1 <= x
    {
        return x + 1;
    }";
    shows(src, "x=0", "defined, value 1");
    shows(src, "x=18446744073709551615", "undefined at line 4");
    let wider = src.replace("x + 1 > x", "x * x * x > x");
    shows(&wider, "x=18446744073709551615", "inconclusive");
}

#[test]
fn helper_calls_are_lazy_and_keep_the_original_locations() {
    let src = "fn div(n: usize, d: usize) -> usize
        requires d != 0
    {
        return n / d;
    }
    fn test(x: usize, y: usize) -> usize {
        if y != 0 && div(x, y) > 2 { return 9; }
        return 0;
    }";
    shows(src, "x=12\ny=0", "defined, value 0");
    shows(src, "x=12\ny=3", "defined, value 9");
    let unsafe_call = src.replace("y != 0 && ", "");
    shows(&unsafe_call, "x=12\ny=0", "helper requires failed");
    let unchecked = unsafe_call.replace("requires d != 0", "");
    shows(&unchecked, "x=12\ny=0", "undefined at line 4");
}

#[test]
fn joins_bind_current_values_and_unused_operations_still_fail() {
    let src = "fn f(x: usize, y: usize) -> usize {
        let mut z = x;
        if x > y { z = y; } else { let z = 0; }
        let unused = x / z;
        return z + 1;
    }";
    shows(src, "x=3\ny=2", "defined, value 3");
    shows(src, "x=3\ny=5", "defined, value 4");
    shows(src, "x=3\ny=0", "required 0 != 0");
    let dead = src.replace("x / z", "1 / 0");
    shows(&dead, "x=3\ny=2", "undefined at line 4");
}

#[test]
fn overwritten_and_overlapping_cells_observe_little_endian_bytes() {
    let src = "fn edit(b: &mut [u8], p: usize, q: usize, v: usize) -> usize {
        b.write_u32_le(p, v);
        b.write_u16_le(q, b.read_u16_le(p + 1));
        return b.read_u32_le(p);
    }";
    shows(
        src,
        "b=[0;4]\np=0\nq=2\nv=67305985",
        "value 50463233, b[0]=1, b[1]=2, b[2]=2, b[3]=3",
    );
    shows(src, "b=[0;4]\np=0\nq=3\nv=0", "undefined at line 3");
    shows(src, "b=[0;3]\np=0\nq=0\nv=0", "undefined at line 2");
    let erased = "fn f(a: &mut [u8], x: usize) -> usize {
        a[0] = x;
        a[0] = 0;
        return 0;
    }";
    shows(erased, "a=[8]\nx=256", "required 256 <= 255");
}

#[test]
fn shift_counts_and_high_bits_use_machine_words() {
    let src = "fn f(x: usize, n: usize) -> usize { return x << n; }";
    shows(src, "x=2\nn=63", "value 0");
    shows(src, "x=1\nn=4294967297", "required 4294967297 < 64");
    let mix = src.replace("x << n", "(x ^ n).rotate_left_u32(31)");
    shows(&mix, "x=4294967298\nn=3", "value 2147483648");
    let swap = src.replace("x << n", "x.swap_bytes() | n");
    shows(&swap, "x=1\nn=2", "value 72057594037927938");
}

#[test]
fn a_written_example_uses_input_slots_and_zero_fills_the_rest() {
    let src = "fn get(a: &[u16], i: usize, b: &[u8]) -> usize
        requires i < a.len()
        example a.len() == 2, i == 1, a[1] == 4660, b.len() == 2, b[0] == 1
    {
        return a[i] + b.read_u16_le(0);
    }";
    shows(src, "", "a=[0,4660] i=1 b=[1,0]\n  defined, value 4661");
    shows(src, "a=[]\ni=0\nb=[]", "outside requires");
}

#[test]
fn input_and_search_limits_are_checked_before_allocation() {
    let src = "fn f(b: &[u8], n: usize) -> usize { return b[n]; }";
    for request in [
        "example",
        "example\nb=[256]\nn=0",
        "example\nb=[]\nn=18446744073709551616",
        "example\nb=[0;18446744073709551615]\nn=0",
        "example\nb=[]\nn=0\nn=1",
        "example\nb=[]\nn=0\nunused=1",
        "example\nb=[1,]",
        "sample\n0",
        "sample\n257",
        "sample\n18446744073709551616",
    ] {
        assert!(definition_example(src, request).is_err(), "{request}");
    }
    let first = definition_example(src, "sample\n256").unwrap();
    assert_eq!(first, definition_example(src, "sample\n256").unwrap());
    assert!(first.contains("sample 1 of 256"));
    assert!(first.contains("undefined at"));
}

#[test]
fn repeated_inputs_use_sparse_cells_and_keep_the_language_limit() {
    let src = "fn last(xs: &[u32], i: usize) -> usize
        requires i >= 732431359, i + 1 <= xs.len()
    {
        return xs[i];
    }";
    shows(src, "xs=[123;732431360]\ni=732431359", "defined, value 123");
    let sampled = definition_example(src, "sample\n1").unwrap();
    assert!(sampled.contains("xs=[0;732431360] i=732431359"));
    assert!(sampled.contains("defined, value 0"));
    let too_long = "example\nxs=[0;2305843009213693952]\ni=0";
    assert!(definition_example(src, too_long)
        .unwrap_err()
        .contains("2^63 bytes"));
    let writable = src.replace("&[u32]", "&mut [u32]");
    shows(&writable, "xs=[0;732431360]\ni=732431359", "inconclusive");
}

#[test]
fn samples_skip_duplicates_and_an_exhausted_graph_stays_inconclusive() {
    let total = "fn total(n: usize) -> usize { return n; }";
    assert!(definition_example(total, "sample\n256")
        .unwrap()
        .contains("256 defined"));
    let mut src = String::from("fn f0(n: usize) -> usize { return n; }\n");
    for i in 1..22 {
        let prev = i - 1;
        src.push_str(&format!(
            "fn f{i}(n: usize) -> usize {{ let x = f{prev}(n); return f{prev}(x); }}\n"
        ));
    }
    shows(&src, "n=0", "inconclusive, evaluation limit reached");
    let sampled = definition_example(&src, "sample\n256").unwrap();
    assert!(sampled.contains("tried 1 of 256"));
    assert!(!sampled.contains("undefined at"));
}

#[test]
fn two_outputs_keep_their_own_lengths_and_the_order_of_a_call() {
    let src = "fn pick(t: &[u16], k: usize) -> usize { return t[k]; }
        fn patch(a: &mut [u16], b: &mut [u8], i: usize) -> usize {
            let x = pick(a, i);
            a[i] = 258;
            b[0] = x;
            return a[i] + b[0];
        }";
    shows(src, "a=[10,22]\nb=[4]\ni=1", "value 280, b[0]=22, a[1]=258");
    shows(src, "a=[10,22]\nb=[]\ni=2", "undefined at line 1");
    shows(src, "a=[10,262]\nb=[4]\ni=1", "required 262 <= 255");
}

#[test]
fn a_guarded_call_tests_the_input_before_the_first_partial_operation() {
    let src = "fn quotient(xs: &[u8], d: usize) -> usize
        requires d == 0 ==> xs.len() > 0
    {
        let x = 100 / d;
        return x + xs[0];
    }";
    shows(src, "xs=[]\nd=0", "outside requires at line 2");
    shows(src, "xs=[3]\nd=0", "undefined at line 4");
    shows(src, "xs=[]\nd=1", "undefined at line 5");
    shows(src, "xs=[3]\nd=4", "defined, value 28");
    let oversized = format!("sample\n{}", "9".repeat(65536));
    assert!(definition_example(src, &oversized)
        .unwrap_err()
        .contains("65536 bytes"));
}
