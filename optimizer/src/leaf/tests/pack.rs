use super::{draw, inputs, parse, read, render, run};
use crate::{optimize, Hints, Leaf, Level};

fn shared() -> Hints {
    Hints {
        shared_bytes: 1,
        leaf: Some(Leaf::default()),
        ..Hints::default()
    }
}

fn program(
    width: usize,
    big: bool,
    fixed: bool,
    offset: usize,
    mode: usize,
    order: &[usize],
) -> Vec<String> {
    let mut code = Vec::new();
    for (i, &pos) in order.iter().enumerate() {
        let at = offset + pos;
        if fixed {
            code.push(format!("Movz 12 {at}"));
        } else {
            code.push(format!("Addi 12 2 {at}"));
        }
        code.push("Ldrb 11 0 12".into());
        let lane = if big { width - pos - 1 } else { pos };
        let out = if i + 1 == width { 0 } else { 10 };
        if mode == 0 {
            code.push(format!("Lsli 11 11 {}", 8 * lane));
        } else if lane != 0 {
            if lane < 2 {
                code.push("Movz 13 256".into());
            } else {
                code.push(format!(
                    "Ext (Movw 1 2 13 {} {})",
                    lane / 2,
                    1 << (8 * (lane % 2))
                ));
            }
            if mode == 2 && i > 0 {
                code.push(format!("Ext (Dp3 1 0 0 {out} 11 13 10)"));
                continue;
            }
            code.push("Mul 11 13 11".into());
        }
        code.push(if i == 0 {
            "Mov 10 11".into()
        } else {
            format!("Add {out} 11 10")
        });
    }
    code.push("Ret".into());
    code
}

#[test]
fn compose_immutable_reads() {
    let mut seed = 0x9b82b527456u64;
    for width in [2usize, 4, 8] {
        for big in [true, false] {
            for fixed in [true, false] {
                for offset in [0, 7, 4087] {
                    for mode in 0..3 {
                        let mut order = (0..width).collect::<Vec<_>>();
                        for _ in 0..6 {
                            for k in 1..width {
                                order.swap(k, (draw(&mut seed) as usize) % (k + 1));
                            }
                            let input = program(width, big, fixed, offset, mode, &order);
                            let mut selected = read(&input).unwrap();
                            assert!(super::super::packed(&mut selected, 1, 0));
                            let compact = render(&selected, false);
                            let decoded = read(&compact).unwrap();
                            let before = read(&input).unwrap();
                            let size = 2 + usize::from(big) + usize::from(fixed || offset != 0);
                            assert_eq!(decoded.len(), size, "{input:?} -> {compact:?}");
                            for _ in 0..32 {
                                let reg = inputs(&mut seed);
                                let bits = draw(&mut seed);
                                let mut left = run(&before, reg, bits);
                                let mut right = run(&decoded, reg, bits);
                                left.visits.sort_unstable();
                                right.visits.sort_unstable();
                                assert_eq!(left, right);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn preserve_independent_reads_and_users() {
    let first =
        "Ldrb 10 0 2; Addi 11 2 1; Ldrb 11 0 11; Movz 12 256; Mul 11 11 12; Add 0 10 11; Ret";
    let mut yes = parse(first);
    assert!(super::super::packed(&mut yes, 1, 0));
    assert_eq!(render(&yes, false), ["Ext (Ldsr 1 1 0 0 2 3 0)", "Ret"]);
    for bad in [
        first.replace("11 2 1", "11 2 2"),
        first.replace("11 2 1", "11 2 0"),
        first.replace("11 2 1", "11 3 1"),
        first.replace("11 0 11", "11 1 11"),
        first.replace("256", "255"),
        first.replace("256", "0"),
        first.replace("Movz", "Strb 11 0 2; Movz"),
        first.replace("Movz", "Cmp 10 11; Movz"),
        first.replace("Movz", "Branch 4; Movz"),
        first.replace("Movz", "Ldrb 13 0 11; Movz"),
        first
            .replace("Movz", "Mov 5 11; Movz")
            .replace("Ret", "Add 0 0 5; Ret"),
        first.replace("Ret", "Add 0 0 11; Ret"),
        first.replace("Ret", "Add 0 0 10; Ret"),
        first.replace("Ret", "Add 0 0 12; Ret"),
        first.replace("Add 0 10 11", "Add 0 10 10"),
        format!("Cbz 1 12; {first}"),
        format!("Bne 16; {first}"),
    ] {
        let mut code = parse(&bad);
        assert!(!super::super::packed(&mut code, 3, 0), "{bad}");
    }
    for mask in [0, 2, 4] {
        assert!(!super::super::packed(&mut parse(first), mask, 0));
    }
    for bad in [
        "Ext (Ldsr 3 2 1 2 3 3 0)",
        "Ext (Ldsr 0 1 1 2 3 3 0)",
        "Ext (Ldsr 4 1 1 2 3 3 0)",
        "Ext (Ldsr 2 1 1 31 3 3 0)",
        "Ext (Ldsr 2 1 1 2 3 3 1)",
        "Ext (Dp1 1 2 1 2)",
        "Ext (Dp1 0 1 1 31)",
        "Packed 0 0 2 1",
        "Rev 0 1 2",
    ] {
        assert!(read(&[bad.into()]).is_none());
    }
}

#[test]
fn preserve_original_modes_and_skip_entry_to_the_middle() {
    let text = "Cmp 1 2; Blo 28; Ldrb 10 0 2; Addi 11 2 1; Ldrb 11 0 11; Movz 12 256; Mul 10 10 12; Add 0 10 11; Ret";
    let code = render(&parse(text), false);
    let hints = shared();
    let output = optimize(&code, &hints, Level::Packed, false).unwrap().0;
    assert_eq!(
        output,
        [
            "Cmp 1 2",
            "Blo 12",
            "Ext (Ldsr 1 1 0 0 2 3 0)",
            "Ext (Dp1 0 1 0 0)",
            "Ret",
        ]
    );
    for mode in [Level::Basic, Level::Flow, Level::Integer, Level::Loop] {
        let old = optimize(&code, &hints, mode, false).map_or_else(|| code.clone(), |pair| pair.0);
        assert!(!old
            .iter()
            .any(|op| op.contains("Ldsr") || op.contains("Dp1")));
    }
    for i in 1..=5 {
        let mut input = parse(&text.replace("Blo 28", &format!("Blo {}", 4 + i * 4)));
        assert!(!super::super::packed(&mut input, 1, 0));
    }
}
