use super::{parse, read, render, run, Ins};

const RANGE: &str = "Movz 11 3; Cmp 6 11; CsetLo 10; Movz 11 191; Cmp 11 6; CsetLo 11; Add 10 10 11; Movz 11 0; Cmp 10 11; Bne 16; Subi 11 6 3; Strb 11 2 5; Branch 8; Strb 6 2 5; Mov 0 1; Ret";

fn changed(text: &str) -> (Vec<Ins>, Vec<Ins>) {
    let input = parse(text);
    let mut after = input.clone();
    assert!(super::super::select(&mut after, 1 << 2, 0xff));
    assert!(after.len() < input.len());
    let output = read(&render(&after, false)).unwrap();
    assert_eq!(render(&output, false), render(&after, false));
    (input, output)
}

fn compare(input: &[Ins], output: &[Ins], x: u64, y: u64) {
    let mut r = [u64::MAX; 16];
    r[6] = x;
    r[1] = y;
    r[2] = 0x7000;
    r[5] = x & 255;
    assert_eq!(run(input, r, 0), run(output, r, 0), "{x} {y}");
}

#[test]
fn remove_interval_branches_across_unsigned_limits() {
    for (lo, hi) in [
        (0, 0),
        (0, 127),
        (2, 254),
        (50, 100),
        (200, 255),
        (253, 253),
        (0, 255),
        (255, 255),
        (256, 3456),
        (6021, 65535),
    ] {
        let text = RANGE
            .replace("Movz 11 3;", &format!("Movz 11 {lo};"))
            .replace("Movz 11 191;", &format!("Movz 11 {hi};"));
        for src in [
            text.clone(),
            text.replace("Subi 11 6 3", "Addi 11 6 7"),
            text.replace("Subi 11 6 3", "Movz 11 7"),
        ] {
            let (input, out) = changed(&src);
            assert_eq!(out.iter().filter(|op| op.op == "Csel").count(), 2);
            assert!(out.iter().all(|op| op.to.is_none() && op.op != "CsetLo"));
            for x in (0..=256).chain([lo, hi, hi + 1, u64::MAX - 2, u64::MAX]) {
                compare(&input, &out, x, 1);
            }
        }
    }
}

#[test]
fn store_predication_preserves_live_flags_and_registers() {
    for jump in ["Blo", "Bhs", "Bne", "Ext (Bcond 0"] {
        let closing = if jump.starts_with("Ext") { ")" } else { "" };
        for op in ["Movz 11 251", "Subi 11 6 3", "Eor 11 6 1", "Add 11 1 6"] {
            let text=format!("Cmp 6 1; {jump} 16{closing}; {op}; Strb 11 2 5; Branch 8; Strb 6 2 5; CsetLo 0; Ret");
            let (a, b) = changed(&text);
            for x in [0, 1, 16, 128, 255, u64::MAX - 1, u64::MAX] {
                for y in [x, x.wrapping_add(1), x.wrapping_sub(1), 128] {
                    compare(&a, &b, x, y);
                }
            }
        }
    }
    let text = "Cmp 6 1; Blo 12; Strb 1 2 5; Branch 8; Strb 6 2 5; Mov 0 10; Ret";
    let (a, b) = changed(text);
    for x in 0..300 {
        compare(&a, &b, x, 127);
    }
}

#[test]
fn decline_unsafe_merges() {
    for text in [
        RANGE.replace("Strb 6 2 5", "Strb 6 3 5"),
        RANGE.replace("Strb 6 2 5", "Strb 6 2 1"),
        RANGE.replace("Mov 0 1", "Mov 0 11"),
        RANGE.replace("Subi 11 6 3", "Ldrb 11 6 3"),
        RANGE.replace("Branch 8", "Branch 12"),
        RANGE
            .replace("Strb 11 2 5", "Strb 11 11 5")
            .replace("Strb 6 2 5", "Strb 6 11 5"),
        format!("Cbz 0 56; {RANGE}"),
    ] {
        let mut input = parse(&text);
        let old = render(&input, false);
        assert!(!super::super::select(&mut input, u16::MAX, 0xff), "{text}");
        assert_eq!(render(&input, false), old);
    }
    for (access, keep) in [(0, 0), (1, 0), (4, u16::MAX)] {
        assert!(!super::super::select(&mut parse(RANGE), access, keep));
    }
}

#[test]
fn leave_live_interval_comparisons_intact() {
    for text in [
        RANGE.replace("Mov 0 1", "CsetEq 0"),
        RANGE.replace("Mov 0 1", "Mov 0 10"),
        RANGE.replace("CsetLo 10", "CsetLo 6"),
        RANGE.replace("Movz 11 191", "Movz 10 190"),
        format!("Cbz 0 16; {RANGE}"),
        RANGE.replace("Cmp 11 6", "Cmp 11 1"),
    ] {
        let (a, b) = changed(&text);
        assert_eq!(b.iter().filter(|op| op.op == "Csel").count(), 1);
        for x in 0..300 {
            compare(&a, &b, x, 128);
        }
    }
}
