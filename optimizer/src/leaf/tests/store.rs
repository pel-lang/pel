use super::{inputs, parse, read, render, run, Ins, Leaf};
use crate::{optimize, Hints, Level};

fn transform(code: &mut Vec<Ins>, writable: u16) -> bool {
    super::super::stores(code, writable, 0)
}

fn writes(n: usize, big: bool, constant: bool, off: usize, repeated: bool) -> Vec<String> {
    let mut list = Vec::new();
    for j in 0..n {
        let byte = if big { n - j - 1 } else { j };
        let pos = off + j;
        list.push(if constant {
            format!("Movz 10 {pos}")
        } else {
            format!("Addi 10 2 {pos}")
        });
        if byte == 0 {
            list.push("Low 11 3 8".into());
        } else if repeated {
            list.push("Lsr8 11 3".into());
            for _ in 1..byte {
                list.push("Lsr8 11 11".into());
            }
        } else {
            list.push(format!("Lsri 11 3 {}", 8 * byte));
        }
        list.push("Strb 11 0 10".into());
    }
    list.extend(["Addi 0 2 8".into(), "Ret".into()]);
    list
}

#[test]
fn combine_stores_in_either_byte_order() {
    let mut seed = 0x9b1db94dae132c0f;
    for width in [2, 4, 8] {
        for big in [false, true] {
            for fixed in [true, false] {
                for off in [0, 1, 7, 15, 511] {
                    for chain in [true, false] {
                        let list = writes(width, big, fixed, off, chain);
                        let original = read(&list).unwrap();
                        let mut selected = original.clone();
                        assert!(transform(&mut selected, 1));
                        let raw = render(&selected, false);
                        let restored = read(&raw).unwrap();
                        assert_eq!(raw, render(&restored, false));
                        assert_eq!(restored.iter().filter(|op| op.op == "Store").count(), 1);
                        assert!(!restored.iter().any(|op| op.op == "Strb"));
                        assert_eq!(restored.iter().any(|op| op.op == "Rev"), big);
                        for _ in 0..256 {
                            let reg = inputs(&mut seed);
                            assert_eq!(run(&original, reg, seed), run(&restored, reg, seed), "{raw:?}");
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn preserve_liveness_aliases_and_intervening_operations() {
    let code = "Strb 3 0 2; Addi 10 2 1; Lsr8 11 3; Strb 11 0 10; Ret";
    for mask in [0, 2, 4, 8] {
        assert!(!transform(&mut parse(code), mask));
    }
    for other in [
        code.replace("2 1;", "2 2;"),
        code.replace("2 1;", "2 0;"),
        code.replace("Addi 10 2", "Addi 10 4"),
        code.replace("11 0 10", "11 1 10"),
        code.replace("Lsr8 11 3", "Lsr8 11 4"),
        code.replace("Lsr8 11 3", "Lsri 11 3 7"),
        code.replace("Lsr8 11 3", "Lsri 11 3 16"),
        code.replace("Lsr8 11 3", "Low 11 3 15; Lsr8 11 11"),
        code.replace("Lsr8 11 3", "Low 11 3 7"),
        code.replace("Lsr8 11 3", "Movz 3 1; Lsr8 11 3"),
        code.replace("Ret", "Mov 0 11; Ret"),
        code.replace("Ret", "Mov 0 10; Ret"),
        code.replace("Addi", "Ldrb 4 0 2; Addi"),
        code.replace("Addi", "Strb 8 0 6; Addi"),
        code.replace("Addi", "Cmp 4 5; Addi"),
        code.replace("Addi", "Cbz 4 12; Addi"),
        code.replace("Addi", "Movz 10 64001; Mov 9 10; Addi"),
    ] {
        assert!(!transform(&mut parse(&other), 3), "{other}");
    }
    for off in [8, 12, 16] {
        let mut branched = parse(&format!("Cmp 1 2; Blo {off}; {code}"));
        assert!(!transform(&mut branched, 1));
    }
}

#[test]
fn encode_only_supported_stores_and_relocate_branches() {
    let scaled = ["Ext (Ldsr 2 0 1 2 3 3 1)".to_string()];
    assert_eq!(render(&read(&scaled).unwrap(), false), scaled);
    for bad in [
        "ScaledStore 1 2 3 2",
        "OffsetStore 1 2 0 2",
        "Store 1 2 3 1",
        "Ext (Ldsr 0 0 1 2 3 3 0)",
        "Ext (Ldsr 4 0 1 2 3 3 0)",
        "Ext (Ldsr 2 0 31 2 3 3 0)",
        "Ext (Ldsr 2 0 1 31 3 3 0)",
        "Ext (Ldsr 2 0 1 2 31 3 0)",
        "Ext (Ldsr 2 0 1 2 3 2 0)",
        "Ext (Ldsr 2 0 1 2 3 3 2)",
    ] {
        assert!(read(&[bad.into()]).is_none(), "{bad}");
    }
    let text = "Cmp 1 2; Blo 20; Strb 3 0 2; Addi 10 2 1; Lsr8 11 3; Strb 11 0 10; Ret";
    let original = parse(text);
    let list = render(&original, false);
    let hints = Hints {
        writable_bytes: 1,
        leaf: Some(Leaf::default()),
        ..Default::default()
    };
    let new = optimize(&list, &hints, Level::Stores, false).unwrap().0;
    assert_eq!(new, ["Cmp 1 2", "Blo 8", "Ext (Ldsr 1 0 3 0 2 3 0)", "Ret"]);
    let selected = read(&new).unwrap();
    let mut seed = 9375;
    for _ in 0..512 {
        let reg = inputs(&mut seed);
        assert_eq!(run(&original, reg, seed), run(&selected, reg, seed));
    }
    for level in [Level::Basic, Level::Flow, Level::Integer, Level::Loop, Level::Packed] {
        let out = optimize(&list, &hints, level, false).map_or_else(|| list.clone(), |pair| pair.0);
        assert!(!out.iter().any(|line| line.contains("Ldsr")));
    }
}

#[test]
fn writes_retain_the_proved_base_and_do_not_cross_exits() {
    for width in [2, 4, 8] {
        for big in [false, true] {
            let mut list = writes(width, big, false, 5, false);
            list.insert(0, "Mov 9 10".into());
            list.insert(0, "Movz 10 64000".into());
            let mut merged = read(&list).unwrap();
            assert!(super::super::write_region(&mut merged, 0));
            assert_eq!(render(&merged, true)[..2], list[..2]);
            for base in [1, 2, 7, 8, 16, usize::MAX] {
                let mut code = read(&list).unwrap();
                assert!(!super::super::write_region(&mut code, base));
                assert_eq!(render(&code, true), list);
            }
            for extra in ["Mov 0 4", "Addi 0 0 1", "Ldrb 0 4 2", "Branch 4"] {
                list.insert(2, extra.into());
                let mut code = read(&list).unwrap();
                assert!(!super::super::write_region(&mut code, 0), "{extra}");
                list.remove(2);
            }
        }
    }
}

#[test]
fn proved_access_may_start_on_a_nonzero_register() {
    let mut seed = 0x5fa752cb319e6dda;
    for base in [1, 4, 5, 6] {
        for width in [2, 4, 8] {
            for big in [false, true] {
                let input = writes(width, big, false, 31, false)
                    .iter()
                    .map(|x| x.replace("Strb 11 0", &format!("Strb 11 {base}")))
                    .collect::<Vec<_>>();
                let original = read(&input).unwrap();
                let mut code = original.clone();
                assert!(super::super::write_region(&mut code, base));
                assert_eq!(code.iter().filter(|ins| ins.op == "Store").count(), 1);
                for _ in 0..128 {
                    let regs = inputs(&mut seed);
                    assert_eq!(run(&original, regs, seed), run(&code, regs, seed));
                }
            }
        }
    }
}
