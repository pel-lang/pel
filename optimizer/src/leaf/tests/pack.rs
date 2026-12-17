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
    let scaled = ["Ext (Ldsr 2 1 1 2 3 3 1)".to_string()];
    assert_eq!(render(&read(&scaled).unwrap(), false), scaled);
    for bad in [
        "ScaledLoad 1 2 3 2",
        "OffsetLoad 1 2 0 2",
        "Ext (Ldsr 3 2 1 2 3 3 0)",
        "Ext (Ldsr 0 1 1 2 3 3 0)",
        "Ext (Ldsr 4 1 1 2 3 3 0)",
        "Ext (Ldsr 2 1 1 31 3 3 0)",
        "Ext (Ldsr 2 1 1 2 3 3 2)",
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

#[test]
fn a_proved_span_is_bound_to_the_exact_byte_set_and_physical_arguments() {
    use crate::{Offset, ReadSpan};
    let mut seed = 0x34b6c2d771;
    for width in [2, 4, 8] {
        for big in [true, false] {
            for fixed in [true, false] {
                for offset in [0, 13, 4095] {
                    let mut order = (0..width).collect::<Vec<_>>();
                    for k in 1..width {
                        order.swap(k, draw(&mut seed) as usize % (k + 1));
                    }
                    let mut start = Offset {
                        constant: offset as u64,
                        ..Offset::default()
                    };
                    start.coefficients[2] = u64::from(!fixed);
                    let span = ReadSpan {
                        base: 0,
                        start,
                        bytes: width,
                    };
                    let input = program(width, big, fixed, offset, 0, &order);
                    let original = read(&input).unwrap();
                    let mut shifted = span;
                    shifted.start.constant += 1;
                    let mut scaled = span;
                    scaled.start.coefficients[2] += 1;
                    for bad in [
                        shifted,
                        scaled,
                        ReadSpan { base: 1, ..span },
                        ReadSpan {
                            bytes: width - 1,
                            ..span
                        },
                        ReadSpan {
                            bytes: width + 1,
                            ..span
                        },
                    ] {
                        let mut code = original.clone();
                        assert!(!super::super::read_span(&mut code, bad));
                        assert_eq!(render(&code, false), render(&original, false));
                    }
                    let mut code = original.clone();
                    assert!(super::super::read_span(&mut code, span), "{input:?}");
                    assert_eq!(code.iter().filter(|i| i.op == "Packed").count(), 1);
                    assert_eq!(
                        code.iter().filter(|i| i.op == "Rev").count(),
                        usize::from(big)
                    );
                    let decoded = read(&render(&code, false)).unwrap();
                    for _ in 0..64 {
                        let reg = inputs(&mut seed);
                        let bits = draw(&mut seed);
                        let mut a = run(&original, reg, bits);
                        let mut b = run(&decoded, reg, bits);
                        a.visits.sort_unstable();
                        b.visits.sort_unstable();
                        assert_eq!(a, b);
                    }
                }
            }
        }
    }
}

#[test]
fn only_the_original_affine_address_allows_a_window_read() {
    use crate::{Offset, ReadSpan};
    let start = Offset {
        constant: 10,
        coefficients: [0, 0, 1, 16, 2, 0, 0, 0],
    };
    let span = ReadSpan {
        base: 0,
        start,
        bytes: 2,
    };
    let mut input = "Movz 10 64000; Mov 9 10; Lsli 11 3 4; Add 10 2 11; Lsli 11 4 1; Add 10 10 11; Addi 10 10 10; Addi 11 10 1; Ldrb 11 0 11; Lsli 11 11 8; Ldrb 10 0 10; Add 5 11 10; Mov 0 5; Ret".split("; ").map(str::to_owned).collect::<Vec<_>>();
    let mut code = read(&input).unwrap();
    assert!(super::super::read_span(&mut code, span));
    assert_eq!(render(&code, true)[..2], input[..2]);
    for extra in [
        "Addi 0 0 1",
        "Mov 3 2",
        "Ldrb 2 0 3",
        "Lsli 4 4 63",
        "Mul 3 3 4",
        "Branch 4",
    ] {
        input.insert(2, extra.into());
        let mut code = read(&input).unwrap();
        assert!(!super::super::read_span(&mut code, span), "{extra}");
        input.remove(2);
    }
}

#[test]
fn rederived_addresses_require_exact_provenance_and_every_byte() {
    use crate::{Offset, ReadSpan};
    let start = Offset {
        constant: 6,
        coefficients: [0, 0, 1, 12, 2, 0, 0, 0],
    };
    let prefix = |d, t| {
        format!("Movz {t} 12; Mul {d} 3 {t}; Add {d} 2 {d}; Lsli {t} 4 1; Add {d} {d} {t}; Addi {d} {d} 6")
    };
    let mut seed = 513;
    for bytes in [2, 4, 8] {
        let span = ReadSpan {
            base: 0,
            start,
            bytes,
        };
        for big in [false, true] {
            let mut steps = vec![];
            for i in 0..bytes {
                let d = if i == 0 { 10 } else { 11 };
                let k = if big { i } else { bytes - i - 1 };
                steps.push(prefix(d, 12));
                if k != 0 {
                    steps.push(format!("Addi {d} {d} {k}"));
                }
                steps.push(format!("Ldrb {d} 0 {d}"));
                if i != 0 {
                    let op = if i == 3 && bytes == 4 { "Addw" } else { "Add" };
                    steps.push(format!("Lsli 10 10 8; {op} 10 10 11"));
                }
            }
            steps.push("Mov 0 10; Ret".into());
            let text = steps.join("; ");
            let before = parse(&text);
            let mut after = before.clone();
            assert!(super::super::read_span(&mut after, span));
            assert_eq!(after.iter().filter(|i| i.op == "Packed").count(), 1);
            assert_eq!(after.iter().any(|i| i.op == "Rev"), big);
            for _ in 0..512 {
                let reg = inputs(&mut seed);
                let bits = draw(&mut seed);
                let mut a = run(&before, reg, bits);
                let mut b = run(&after, reg, bits);
                a.visits.sort_unstable();
                b.visits.sort_unstable();
                assert_eq!(a, b);
            }
            for changed in [
                text.replacen("Ldrb 11 0", "Ldrb 11 1", 1),
                text.replacen("Movz 12 12", "Movz 12 13", 1),
                text.replacen("Add 11 2 11", "Add 11 3 11", 1),
                text.replacen("Lsli 12 4 1", "Lsli 12 4 2", 1),
                text.replacen("Lsli 10 10 8", "Lsli 10 10 7", 1),
                text.replacen("Ldrb 11", "Strb 10 0 2; Ldrb 11", 1),
                text.replacen("Ldrb 11", "Movz 10 64000; Mov 9 10; Ldrb 11", 1),
                text.replace("Mov 0 10", "Add 0 10 11"),
                text.replace("Addi 11 11 6", "Addi 11 11 7"),
            ] {
                let mut code = parse(&changed);
                assert!(!super::super::read_span(&mut code, span), "{changed}");
            }
        }
    }
}

#[test]
fn grouped_loads_keep_their_value_and_exact_set_of_addresses() {
    let mut seed = 0x435f21138a80;
    for width in [2usize, 4, 8] {
        for big in [false, true] {
            for offset in [0, 1, width, 4095 * width, 4096 * width] {
                for order in [false, true] {
                    let mut lanes: Vec<_> = (0..width).collect();
                    if order {
                        lanes.reverse();
                    }
                    let input = program(width, big, true, offset, 1, &lanes);
                    let before = read(&input).unwrap();
                    let mut code = before.clone();
                    assert!(super::super::grouped(&mut code, 1, 0));
                    let decoded = read(&render(&code, false)).unwrap();
                    let immediate = offset % width == 0 && offset / width < 4096;
                    assert_eq!(decoded.len(), 2 + usize::from(big) + usize::from(!immediate));
                    assert_eq!(decoded[0].op == "OffsetLoad", immediate);
                    for _ in 0..128 {
                        let regs = inputs(&mut seed);
                        let bits = draw(&mut seed);
                        let mut a = run(&before, regs, bits);
                        let mut b = run(&decoded, regs, bits);
                        a.visits.sort_unstable();
                        b.visits.sort_unstable();
                        assert_eq!(a, b);
                    }
                }
            }
        }
    }
}

#[test]
fn grouped_scaled_indices_require_a_matching_size_and_a_dead_temporary() {
    let mut seed = 45270;
    for size in 1..=3 {
        let load = format!("Ext (Ldsr {size} 1 0 0 10 3 0)");
        let shift = format!("Lsli 10 2 {size}");
        let before = parse(&format!("{shift}; {load}; Ret"));
        let mut code = before.clone();
        super::super::pack::addresses(&mut code, 0);
        assert_eq!(code.len(), 2);
        assert_eq!(code[0].op, "ScaledLoad");
        let after = read(&render(&code, false)).unwrap();
        for _ in 0..128 {
            let regs = inputs(&mut seed);
            let bits = draw(&mut seed);
            assert_eq!(run(&before, regs, bits), run(&after, regs, bits));
        }
        for text in [
            format!("{shift}; {load}; Add 0 0 10; Ret"),
            format!("Lsli 10 2 {}; {load}; Ret", size + 1),
            format!("Movz 10 1; {load}; Ret"),
            format!("Cbz 1 8; {shift}; {load}; Ret"),
            format!("{shift}; Ext (Ldsr {size} 1 0 10 10 3 0); Ret"),
        ] {
            let mut code = parse(&text);
            let saved = render(&code, false);
            super::super::pack::addresses(&mut code, 0);
            assert_eq!(render(&code, false), saved, "{text}");
        }
    }
}

#[test]
fn grouping_cannot_move_reads_before_the_guard_or_remove_assertions() {
    let body = program(2, true, true, 0, 0, &[0, 1]).join("; ");
    let before = parse(&format!("Cbz 1 8; Branch 12; Movz 0 0; Ret; {body}"));
    let mut code = before.clone();
    assert!(super::super::grouped(&mut code, 1, 0));
    let after = read(&render(&code, false)).unwrap();
    let mut seed = 22340;
    for len in [0, 2, 3, u64::MAX] {
        let mut regs = inputs(&mut seed);
        regs[1] = len;
        let mut original = run(&before, regs, seed);
        let mut compact = run(&after, regs, seed);
        assert_eq!(compact.visits.len(), if len == 0 { 0 } else { 2 });
        original.visits.sort_unstable();
        compact.visits.sort_unstable();
        assert_eq!(original, compact);
    }
    let prefix = "Movz 10 64000; Mov 9 10; Movz 10 64001; Mov 9 10";
    let mut marked = parse(&format!("{prefix}; {body}"));
    assert!(super::super::grouped(&mut marked, 1, 0));
    assert_eq!(render(&marked, true)[..4].join("; "), prefix);
    assert_eq!(render(&marked, false).len(), 3);
    for text in [
        body.replace("Movz 12 1", &format!("{prefix}; Movz 12 1")),
        format!("{prefix}; Cbz 1 8; {body}"),
        format!("Branch 0; {body}"),
    ] {
        let mut code = parse(&text);
        let saved = render(&code, true);
        assert!(!super::super::grouped(&mut code, 1, 0));
        assert_eq!(render(&code, true), saved);
    }
}
