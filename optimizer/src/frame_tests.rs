use super::{frame, read, render, Ins};

fn sample(op: &str) -> Vec<Ins> {
    let text = format!(
        "Subsp 48; Strx 19 0; Strx 20 8; Strx 29 16; Strx 30 24; Adr 29 40; Mov 20 0; {op}; Mov 0 20; Ldrx 19 0; Ldrx 20 8; Ldrx 29 16; Ldrx 30 24; Addsp 48; Ret"
    );
    read(&text.split("; ").map(str::to_owned).collect::<Vec<_>>()).unwrap()
}

#[test]
fn immediates_and_floating_point_indices_are_not_integer_registers() {
    for n in 0..32 {
        for op in [
            format!("Movz 4 {n}"),
            format!("Addi 4 3 {n}"),
            format!("Subi 4 3 {n}"),
            format!("Lsli 4 3 {n}"),
            format!("Lsri 4 3 {n}"),
            format!("Ext (Movw 1 2 4 1 {n})"),
            format!("Fad {n} 3 4"),
            format!("Fmd {n} 4"),
            format!("Fmx 4 {n}"),
        ] {
            let mut code = sample(&op);
            assert!(frame(&mut code), "{op}");
            let expected = format!(
                "Subsp 48; Strx 20 0; Strx 29 8; Strx 30 16; Adr 29 36; Mov 20 0; {op}; Mov 0 20; Ldrx 20 0; Ldrx 29 8; Ldrx 30 16; Addsp 48; Ret"
            );
            for marked in [false, true] {
                assert_eq!(render(&code, marked).join("; "), expected);
            }
            assert!(!frame(&mut code));
        }
    }
}

#[test]
fn every_integer_operand_can_block_frame_compaction() {
    for n in 19..29 {
        for op in [
            format!("Movz {n} 0"),
            format!("Addi 3 {n} 0"),
            format!("Ldrb 0 1 {n}"),
            format!("Strb 0 {n} 2"),
            format!("Ext (Dp3 1 0 0 2 0 1 {n})"),
            format!("Ext (Csel 1 0 0 1 2 {n} 0)"),
            format!("Fmd 0 {n}"),
            format!("Fmx {n} 1"),
        ] {
            let mut code = sample(&op);
            frame(&mut code);
            let kept = render(&code, true).iter().any(|ins| ins.starts_with(&format!("Strx {n} ")));
            assert_eq!(kept, n == 19 || n == 20, "{op}");
        }
        for op in [format!("Spadd {n} 32"), format!("Strx {n} 40"), format!("Ldrx {n} 40")] {
            let mut code = sample(&op);
            let before = render(&code, true);
            assert!(!frame(&mut code), "{op}");
            assert_eq!(render(&code, true), before);
        }
    }
    for op in ["Mov 19 0", "Mov 0 19", "Cbz 4 12", "Branch 20", "Branch 18446744073709551596"] {
        let mut code = sample(op);
        assert!(!frame(&mut code), "{op}");
    }
    let mut target = sample("Cbz 4 8");
    assert!(frame(&mut target));
    assert_eq!(render(&target, true)[6], "Cbz 4 8");
}

fn wrapped_leaf(ops: &[&str]) -> Vec<Ins> {
    let header = format!("Subsp 96; Strx 29 0; Strx 30 8; Adr 29 {}", 4 * (ops.len() + 6));
    let footer = "Mov 0 3; Ldrx 29 0; Ldrx 30 8; Addsp 96; Ret";
    let list = header.split("; ").chain(ops.iter().copied()).chain(footer.split("; ")).map(str::to_owned).collect::<Vec<_>>();
    read(&list).unwrap()
}

#[test]
fn simple_leaf_keeps_control_flow_and_proof_markers() {
    let ops = ["Cbz 0 24", "Movz 10 64001", "Mov 9 10", "Ldrb 3 0 2", "Branch 8", "Movz 3 255"];
    let mut code = wrapped_leaf(&ops);
    assert!(super::frames::omit(&mut code));
    let marked: Vec<_> = ops.into_iter().chain(["Mov 0 3", "Ret"]).collect();
    assert_eq!(render(&code, true), marked);
    assert_eq!(render(&code, false), ["Cbz 0 16", "Ldrb 3 0 2", "Branch 8", "Movz 3 255", "Mov 0 3", "Ret"]);
    assert!(!super::frames::omit(&mut code));
}

#[test]
fn keep_frame_for_other_registers_or_unsafe_control_flow() {
    for op in [
        "Mov 3 29", "Mov 30 4", "Addi 3 31 8", "Ldrb 3 19 7", "Strq 18 0 1",
        "Subsp 16", "Addsp 16", "Spadd 3 96", "Strx 3 0", "Ldrx 3 0", "Blr 29",
        "Adr 3 4", "Fmx 3 1", "Ret", "Branch 0", "Cbz 0 8", "Bne 12", "Branch 20", "Bhs 18446744073709551612",
    ] {
        let mut code = wrapped_leaf(&[op]);
        let before = render(&code, true);
        assert!(!super::frames::omit(&mut code), "{op}");
        assert_eq!(render(&code, true), before);
    }
}

#[test]
fn require_matching_frame_and_return() {
    for (i, replacement) in [(0, "Subsp 112"), (1, "Strx 20 0"), (2, "Strx 30 16"), (3, "Adr 29 4"),
                             (5, "Mov 1 3"), (6, "Ldrx 29 8"), (7, "Ldrx 29 8"), (8, "Addsp 80"), (9, "Mov 1 1")] {
        let mut text = render(&wrapped_leaf(&["Movz 3 42"]), true);
        text[i] = replacement.into();
        let mut code = read(&text).unwrap();
        assert!(!super::frames::omit(&mut code), "{replacement}");
    }
}
