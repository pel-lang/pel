use pel_core::flow::{behavior, compile, Goal};

fn checked(src: &str) -> String {
    let selected = behavior(src).unwrap();
    let proof = compile(src, Goal::Execution).unwrap();
    assert_eq!(proof.image, compile(src, Goal::Image).unwrap().image);
    assert_eq!(proof.reference, selected.reference);
    assert_eq!(proof.demands, selected.demands);
    assert!(selected.reference.contains("covered 16 admitted expected"));
    selected.reference
}

#[test]
fn stack_room_is_part_of_the_claim_even_when_no_bytes_are_used() {
    let src = "fn pick(x: usize) -> (usize, error) stack 64 { return (x, 0); }";
    let text = checked(src);
    for term in [
        "MOD (r 31) 16 = 0",
        "64 <= r 31",
        "permits R (DIFF (r 31) 64) 64",
        "permits W (DIFF (r 31) 64) 64",
        "ordinary (DIFF (r 31) 64) 64 h",
        "~byte_in (DIFF (r 31) 64) 64 x ==> after x = rest x",
        "second t also1",
        "follow r h 1 answer answer1 rest",
    ] {
        assert!(text.contains(term), "{term}");
    }
    let changed = src.replace("64", "80");
    assert_ne!(text, checked(&changed));
    assert_eq!(
        compile(src, Goal::Image).unwrap().image,
        compile(&changed, Goal::Image).unwrap().image
    );
}

#[test]
fn private_arrays_and_caller_writes_share_the_same_exit() {
    let src = "fn save(s: &mut [u8], x: usize) -> (usize, usize) stack 32
        requires s.len() > 0
    {
        let mut a: [u64; 2];
        let mut b: [u8; 8];
        a[1] = x;
        b[3] = 17;
        s[0] = b[3];
        return (a[1], b[3]);
    }";
    let text = checked(src);
    for term in [
        "separate (r 0) (r 1) (DIFF (r 31) 32) 32",
        "r 31 <= (q 3) + 32",
        "(q 3) + 16 <= r 31",
        "separate (q 3) 16 (q 5) 8",
        "separate (r 0) (r 1) (q 5) 8",
        "~A x ==> e x = h x",
        "~A x ==> after x = m x",
        "follow q e 1 answer answer1 m",
        "local_exit r h answer answer1 rest",
    ] {
        assert!(text.contains(term), "{term}");
    }
    for change in [
        src.replace("s[0] = b[3];", ""),
        src.replace("a[1], b[3]", "a[1], 0"),
        src.replace("17", "9"),
    ] {
        assert_ne!(text, behavior(&change).unwrap().reference);
    }
    assert!(compile(&src.replace("stack 32", "stack 16"), Goal::Execution).is_err());
}

#[test]
fn an_arbitrary_initial_local_cannot_supply_a_return_or_a_discarded_read() {
    for body in [
        "return a[0];",
        "let v = a[0]; return 0;",
        "if i == 0 { a[0] = 1; } return a[0];",
        "a[i] = 17; return a[j];",
        "a[0] = 0; return a.read_u64_le(0);",
    ] {
        let src = format!(
            "fn read(i: usize, j: usize) -> usize stack 16 requires i < 8, j < 8
            {{ let mut a: [u8; 8]; {body} }}"
        );
        let error = behavior(&src).err().unwrap();
        assert!(error.contains("covering write"), "{error}");
    }
    let borrow = "fn leak(s: &[u8]) -> &[u8] stack 16 {
        let mut a: [u8; 8]; a[0] = 1; return a[0..1];
    }";
    assert!(behavior(borrow).is_err());
    let src = "fn saved(i: usize) -> usize stack 16 requires i < 8 {
        let mut a: [u8; 8]; a[i] = 17; return a[i];
    }";
    checked(src);
}
