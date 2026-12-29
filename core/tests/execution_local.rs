use pel_core::flow::{behavior, compile, Goal};

fn checked(src: &str) -> String {
    let selected = behavior(src).unwrap();
    let produced = compile(src, Goal::Execution).unwrap();
    assert_eq!(produced.image, compile(src, Goal::Image).unwrap().image);
    assert_eq!(selected.reference, produced.reference);
    assert_eq!(selected.demands, produced.demands);
    selected.reference
}

#[test]
fn a_call_projects_only_its_arrays_and_binds_all_results() {
    let src = "fn put(s: &mut [u8], n: usize) -> (usize, usize) stack 48
        requires s.len() > 0
    {
        let mut a: [u64; 3];
        let mut b: [u8; 8];
        a[2] = n;
        b[1] = 19;
        s[0] = b[1];
        return (a[2], b[1]);
    }
    fn record(s: &mut [u8], n: usize) -> usize stack 128
        requires s.len() > 0
    {
        let (first, second) = put(s, n);
        return first ^ second ^ s[0];
    }";
    let reference = checked(src);
    for clause in [
        "r 31 <= (q 3) + 48",
        "separate (r 0) (r 1) (q 5) 8",
        "separate (q 3) 24 (q 5) 8",
        "~A x ==> e x = h x",
        "~A x ==> after x = m x",
        "A x ==> after x = h x",
        "follow_1 q e 1 answer answer1 m",
        "local_exit_1 sent h v0 v1 v2",
        "covered 16 admitted expected agreed 128 image",
    ] {
        assert!(reference.contains(clause), "{clause}");
    }
    for changed in [
        src.replace("n);", "0);"),
        src.replace("stack 48", "stack 64"),
        src.replace("s[0] = b[1];", ""),
        src.replace("a[2], b[1]", "a[2], 0"),
    ] {
        assert_ne!(reference, behavior(&changed).unwrap().reference);
    }
    assert!(compile(&src.replace("stack 48", "stack 16"), Goal::Execution).is_err());
}

#[test]
fn a_private_exit_can_use_an_earlier_private_exit() {
    let src = "fn twist(n: usize) -> usize {
        let mut t: [u64; 2];
        t[1] = n;
        return t[1] ^ 13;
    }
    fn mix(n: usize) -> usize {
        let mut a: [u64; 1];
        a[0] = n;
        let v = twist(n);
        return a[0] ^ v;
    }
    fn nesting(n: usize) -> usize stack 128 {
        let mut b: [u64; 2];
        b[0] = n;
        let x = mix(n);
        return x ^ b[0];
    }";
    let reference = checked(src);
    for tag in ["_1", "_2"] {
        assert!(reference.contains(&format!("local_exit{tag} sent (store 8 h (r 1) (r 0))")));
    }
    assert!(reference.contains("local_exit r h answer rest"));
    assert_eq!(reference.matches("A x ==> after x = h x").count(), 2);
    assert!(behavior(&src.replace(" stack 128", "")).is_err());
}

#[test]
fn uninitialized_reads_recursion_and_escaping_slices_are_refused() {
    for body in ["return a[1];", "let ignored = a[0]; return n;"] {
        let src = format!(
            "fn helper(n: usize) -> usize {{ let mut a: [u64; 2]; {body} }}
            fn caller(n: usize) -> usize stack 64 {{ return helper(n); }}"
        );
        assert!(behavior(&src).err().unwrap().contains("covering write"));
    }
    let recursive = "fn helper(n: usize) -> usize decreases n {
        let mut a: [u64; 2];
        a[0] = n;
        if n == 0 { return a[0]; }
        return helper(n - 1);
    }
    fn caller(n: usize) -> usize stack 64 { return helper(n); }";
    assert!(behavior(recursive).err().unwrap().contains("recursion"));
    let leak = "fn helper(s: &[u8]) -> &[u8] {
        let mut t: [u8; 8]; t[0] = 0; return t[0..1];
    }
    fn caller(s: &[u8]) -> usize stack 64 { let v = helper(s); return v.len(); }";
    assert!(behavior(leak).is_err());
}

#[test]
fn an_output_slice_does_not_establish_initialization() {
    let src = include_str!("execution_local.pel");
    let reference = checked(src);
    for clause in [
        "sent 2 = (r 3)",
        "sent 3 = 4",
        "follow_1 sent h 3 v0 v1",
        "local_exit_2 sent h v0 v1",
        "follow_1 r h 3 3 h",
        "put (store 4 h ((r 2) + 8) (r 4)) (r 0) (r 4)",
    ] {
        assert!(reference.contains(clause), "{clause}");
    }
    for change in [
        src.replace("out[2] = x;", "out[1] = x;"),
        src.replace("s[0] = x;", "s[0] = 8;"),
        src.replace("if x > 99", "if x > 90"),
    ] {
        assert_ne!(reference, behavior(&change).unwrap().reference);
    }
    for changed in [
        src.replace("if x > 99", "let lost = out[2]; if x > 99"),
        src.replace("return 3;", "return out[2];"),
        src.replace(
            "return make(s, w, x);",
            "let y = make(s, w, x); return w[2];",
        ),
        src.replace(
            "return make(s, w, x);",
            "let y = make(s, w, x); let lost = w[0]; return y;",
        ),
        src.replace("out.len() == 4", "out.len() == 4, out[0] == 0"),
        src.replace("out.len() == 4", "out.len() == 4 ensures address(out) == 0"),
        src.replace("make(s, w, x)", "make(s, w[1..4], x)"),
        src.replace("make(s, w, x)", "make(s, w[0..3], x)"),
        format!(
            "fn inspect(o: &[u32]) -> usize {{ return o.len(); }}\n{}",
            src.replace("return x;", "return inspect(out);")
        ),
    ] {
        assert!(behavior(&changed).is_err(), "{changed}");
    }
}
