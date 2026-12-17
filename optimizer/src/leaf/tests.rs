use super::super::{read, render, Ins, Leaf};

mod bulk;
mod lanes;
mod maps;
mod narrow;
mod select;
mod pack;
mod paths;
mod store;
mod values;

#[derive(Debug, PartialEq, Eq)]
struct Trace {
    ret: u64,
    visits: Vec<(u64, Option<u64>)>,
}

fn run(code: &[Ins], reg: [u64; 16], bits: u64) -> Trace {
    run_memory(code, reg, bits, |addr| (addr ^ bits) as u8)
}

fn run_memory(code: &[Ins], mut reg: [u64; 16], bits: u64, load: impl Fn(u64) -> u8) -> Trace {
    let mut vector = [[0u8; 16]; 8];
    let mut pc = 0usize;
    let mut visits = vec![];
    let mut equal = bits & 1 != 0;
    let mut lower = bits & 2 != 0;
    let mut signed = bits & 4 != 0;
    for _ in 0..8192 {
        let ins = &code[pc];
        let a = &ins.a;
        let op = ins.op.as_str();
        let get = |index: usize| reg[a[index] as usize];
        let dest = a.first().copied().unwrap_or_default() as usize;
        pc += 1;
        match op {
            "Ret" => {
                return Trace {
                    ret: reg[0],
                    visits,
                }
            }
            "Movz" => reg[dest] = a[1] as u64,
            "ByteOnes" => reg[dest] = 0x0101010101010101,
            "Movwide" => reg[dest] = (a[2] as u64) << (16 * a[1]),
            "Movnot" => {
                let bits = 32u32 << (a[1] as u32);
                reg[dest] = ((1u128 << bits) - 1 - (a[3] << (16 * a[2]))) as u64;
            }
            "Madd" => reg[dest] = get(1).wrapping_mul(get(2)).wrapping_add(get(3)),
            "Mov" => reg[dest] = get(1),
            "Add" => reg[dest] = get(1).wrapping_add(get(2)),
            "Addw" => reg[dest] = get(1).wrapping_add(get(2)) & u32::MAX as u64,
            "Addiw" => reg[dest] = get(1).wrapping_add(a[2] as u64) & u32::MAX as u64,
            "Subiw" => reg[dest] = get(1).wrapping_sub(a[2] as u64) & u32::MAX as u64,
            "Sxt" => reg[dest] = match a[2] {
                8 => get(1) as i8 as u32 as u64,
                16 => get(1) as i16 as u32 as u64,
                _ => unreachable!(),
            },
            "Sub" => reg[dest] = get(1).wrapping_sub(get(2)),
            "Mul" => reg[dest] = get(1).wrapping_mul(get(2)),
            "Andx" => reg[dest] = get(1) & get(2),
            "Orr" => reg[dest] = get(1) | get(2),
            "Eor" => reg[dest] = get(1) ^ get(2),
            "Udiv" => reg[dest] = get(1).checked_div(get(2)).unwrap_or(0),
            "Addi" => reg[dest] = get(1).wrapping_add(a[2] as u64),
            "Subi" => reg[dest] = get(1).wrapping_sub(a[2] as u64),
            "Cmp" => {
                equal = get(0) == get(1);
                lower = get(0) < get(1);
                signed = get(0) as i64 >= get(1) as i64;
            }
            "Csel" | "Csinc" => {
                let select = match a[3] {
                    0 => equal,
                    1 => !equal,
                    2 => !lower,
                    3 => lower,
                    10 => signed,
                    _ => unreachable!(),
                };
                let arg = if select { 1 } else { 2 };
                let v = if a[arg] == 31 { 0 } else { get(arg) };
                reg[dest] = v.wrapping_add(u64::from(op == "Csinc" && !select));
            }
            "CsetEq" => reg[dest] = u64::from(equal),
            "CsetLo" => reg[dest] = u64::from(lower),
            "Lsli" => reg[dest] = get(1) << a[2],
            "Low" => reg[dest] = get(1) & ((1 << a[2]) - 1),
            "Lsr8" => reg[dest] = get(1) >> 8,
            "Lsri" => reg[dest] = get(1) >> a[2],
            "Store" => {
                let start = get(1).wrapping_add(get(2));
                for (i, v) in get(0).to_le_bytes().into_iter().take(1 << a[3]).enumerate() {
                    visits.push((start.wrapping_add(i as u64), Some(u64::from(v))));
                }
            }
            "Packed" | "SignedLoad" | "ScaledLoad" | "OffsetLoad" => {
                let index = match op {
                    "ScaledLoad" => get(2) << a[3],
                    "OffsetLoad" => a[2] as u64,
                    _ => get(2),
                };
                let start = get(1).wrapping_add(index);
                let mut bytes = [0u8; 8];
                for (i, byte) in bytes.iter_mut().take(1 << a[3]).enumerate() {
                    let address = start.wrapping_add(i as u64);
                    let value = visits
                        .iter()
                        .rev()
                        .find_map(|&(at, v)| if address == at { v } else { None });
                    *byte = value.map_or_else(|| load(address), |v| v as u8);
                    visits.push((address, None));
                }
                reg[dest] = match (op, a[3]) {
                    ("SignedLoad", 0) => bytes[0] as i8 as u32 as u64,
                    ("SignedLoad", 1) => i16::from_le_bytes([bytes[0], bytes[1]]) as u32 as u64,
                    ("SignedLoad", _) => unreachable!(),
                    _ => u64::from_le_bytes(bytes),
                };
            }
            "Rev" => {
                reg[dest] = match a[2] {
                    1 => u64::from((get(1) as u32).swap_bytes().rotate_left(16)),
                    2 => u64::from((get(1) as u32).swap_bytes()),
                    3 => get(1).swap_bytes(),
                    _ => unreachable!(),
                }
            }
            "Ldrq" | "Pair" => {
                let first = if op == "Pair" { get(2) } else { get(1).wrapping_add(get(2).wrapping_mul(8)) };
                let count = if op == "Pair" { 2 } else { 1 };
                for k in 0..count {
                    let start = first.wrapping_add(8 * k);
                    let mut bytes = [0u8; 8];
                    for (i, byte) in bytes.iter_mut().enumerate() {
                        let address = start.wrapping_add(i as u64);
                        let value = visits
                            .iter()
                            .rev()
                            .find_map(|&(at, v)| if address == at { v } else { None });
                        *byte = value.map_or_else(|| load(address), |v| v as u8);
                        visits.push((address, None));
                    }
                    reg[a[k as usize] as usize] = u64::from_le_bytes(bytes);
                }
            }
            "Strq" | "Pairs" => {
                let first = if op == "Pairs" { get(2) } else { get(1).wrapping_add(get(2).wrapping_mul(8)) };
                let count = if op == "Pairs" { 2 } else { 1 };
                for k in 0..count {
                    let start = first.wrapping_add(8 * k);
                    for (i, v) in reg[a[k as usize] as usize].to_le_bytes().into_iter().enumerate() {
                        visits.push((start.wrapping_add(i as u64), Some(u64::from(v))));
                    }
                }
            }
            "Elem" => reg[dest] = get(1).wrapping_add(get(2).wrapping_mul(8)),
            "Vldr" => {
                assert!(matches!(a[0], 8 | 16));
                vector[a[1] as usize] = [0; 16];
                let base = get(2).wrapping_add(get(3));
                for (i, v) in vector[a[1] as usize].iter_mut().take(a[0] as usize).enumerate() {
                    let addr = base.wrapping_add(i as u64);
                    *v = load(addr);
                    visits.push((addr, None));
                }
            }
            "Vdup8" => vector[dest] = [get(1) as u8; 16],
            "Vimm8" => vector[dest] = [(a[1] + 32 * a[2]) as u8; 16],
            "Vstore" => {
                let base = get(2).wrapping_add(get(3));
                for (i, v) in vector[a[1] as usize].iter().take(a[0] as usize).enumerate() {
                    visits.push((base.wrapping_add(i as u64), Some(u64::from(*v))));
                }
            }
            "Vge8" => {
                let [x, y] = [vector[a[1] as usize], vector[a[2] as usize]];
                vector[dest] = std::array::from_fn(|j| if x[j] >= y[j] { 255 } else { 0 });
            }
            "Vadd8" => {
                let [x, y] = [vector[a[1] as usize], vector[a[2] as usize]];
                vector[dest] = std::array::from_fn(|j| x[j].wrapping_add(y[j]));
            }
            "Vceq" => {
                let [x, y] = [vector[a[1] as usize], vector[a[2] as usize]];
                vector[dest] = std::array::from_fn(|j| if x[j] == y[j] { 255 } else { 0 });
            }
            "Vmin" => {
                let [x, y] = [vector[a[1] as usize], vector[a[2] as usize]];
                vector[dest] = std::array::from_fn(|j| x[j].min(y[j]));
            }
            "Vminv" => {
                let min = *vector[a[1] as usize].iter().min().unwrap();
                vector[dest] = [0; 16];
                vector[dest][0] = min;
            }
            "Vmov" => reg[dest] = u64::from(vector[a[1] as usize][0]),
            "Ldrb" => {
                let addr = get(1).wrapping_add(get(2));
                let value = visits
                    .iter()
                    .rev()
                    .find_map(|&(at, v)| if addr == at { v } else { None });
                reg[dest] = value.unwrap_or_else(|| u64::from(load(addr)));
                visits.push((addr, None));
            }
            "Strb" => visits.push((get(1).wrapping_add(get(2)), Some(get(0) & 255))),
            "Branch" => pc = ins.to.unwrap(),
            "Cbz" if get(0) == 0 => pc = ins.to.unwrap(),
            "Beq" if equal => pc = ins.to.unwrap(),
            "Bne" if !equal => pc = ins.to.unwrap(),
            "Blo" if lower => pc = ins.to.unwrap(),
            "Bhs" if !lower => pc = ins.to.unwrap(),
            "Beq" | "Bne" | "Blo" | "Bhs" | "Cbz" => {}
            _ => panic!("unhandled instruction {op}"),
        }
    }
    panic!("execution did not terminate")
}

fn parse(text: &str) -> Vec<Ins> {
    let input: Vec<_> = text.split(';').map(|s| s.trim().to_owned()).collect();
    read(&input).unwrap()
}

fn draw(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn inputs(seed: &mut u64) -> [u64; 16] {
    std::array::from_fn(|_| {
        let v = draw(seed);
        match v % 11 {
            0..=3 => 0,
            4 => 1,
            5 => u64::MAX,
            6 => 1 << 63,
            7 => 255,
            _ => v,
        }
    })
}

fn compare(text: &str, leaf: Leaf, shorter: bool) -> Vec<String> {
    let original = parse(text);
    let mut code = original.clone();
    let changed = super::simplify(&mut code, &leaf, true);
    assert_eq!(changed, code.len() < original.len());
    assert!(!shorter || changed, "{text}");
    let out = render(&code, true);
    let result = read(&out).unwrap();
    let mut seed = 0x60d1_720a_6c19_5251;
    for _ in 0..192 {
        let reg = inputs(&mut seed);
        assert_eq!(
            run(&original, reg, seed),
            run(&result, reg, seed),
            "{text} -> {out:?}"
        );
    }
    out
}

#[test]
fn preserve_side_effects_and_live_flags() {
    let facts = Leaf::default();
    for text in [
        "Movz 5 9; Ldrb 4 1 2; Ldrb 4 1 3; Mov 0 4; Ret",
        "Movz 8 9; Cmp 1 2; CsetLo 3; Movz 4 0; Cmp 3 4; Bne 8; Mov 0 2; CsetEq 0; Ret",
        "Movz 9 55; Cmp 1 0; CsetEq 5; Movz 6 0; Cmp 5 6; Bne 8; Mov 0 4; Strb 5 2 3; Ret",
        "Movz 9 7; Cmp 1 2; Bne 12; Add 3 0 4; Branch 8; Sub 3 4 0; Mov 0 3; Ret",
        "Movz 9 5; Cmp 1 2; Bhs 12; Mov 6 3; Branch 12; Mov 6 3; Mov 6 3; Mov 0 6; Ret",
        "Movz 7 0; Cmp 0 2; Bne 8; CsetLo 5; Movz 6 0; Cmp 5 6; Bne 8; Mov 0 1; Ret",
    ] {
        compare(text, facts.clone(), true);
    }
}

#[test]
fn predicates_require_independent_pure_inputs() {
    for op in ["CsetEq", "CsetLo"] {
        for last in ["CsetEq", "CsetLo"] {
            for middle in [
                "Movz 5 19",
                "Mov 5 3",
                "Ldrb 5 2 1",
                "Strb 5 6 7",
                "CsetEq 5",
            ] {
                let text = format!("Cmp 0 1; {op} 3; {middle}; Cmp 1 5; {last} 4; Add 3 3 4; Movz 4 2; Cmp 3 4; Bne 8; Mov 0 2; Ret");
                let independent = middle == "Movz 5 19";
                let out = compare(&text, Leaf::default(), independent);
                assert_eq!(
                    out.iter().filter(|s| s.starts_with("Add ")).count(),
                    usize::from(!independent)
                );
            }
        }
    }
}

#[test]
fn loop_state_is_a_proof_input() {
    let text = "Movz 4 3; Movz 3 0; Movz 2 6; Cmp 3 2; Bhs 12; Addi 3 3 1; Branch 18446744073709551604; Mov 0 3; Ret";
    let kept = compare(
        text,
        Leaf {
            keep: 1 << 4,
            exits: 0,
        },
        false,
    );
    assert_eq!(kept[0], "Movz 4 3");
    let free = compare(text, Leaf::default(), true);
    assert_eq!(free[0], "Movz 3 0");
}

#[test]
fn synthetic_exit_is_distinct_from_a_local() {
    let text = "Movz 4 0; Movz 3 0; Movz 5 19; Movz 6 0; Cmp 4 6; Bne 36; Cmp 3 5; Bhs 28; Cmp 3 2; Bne 12; Movz 4 1; Branch 8; Addi 3 3 1; Branch 18446744073709551576; Mov 0 3; Ret";
    let plain = compare(text, Leaf::default(), false);
    assert!(plain.contains(&String::from("Movz 4 1")));
    let fast = compare(
        text,
        Leaf {
            keep: 1 << 3,
            exits: 1 << 4,
        },
        true,
    );
    assert!(fast.iter().all(|ins| !ins.starts_with("Movz 4 ")));
    let retained = compare(
        text,
        Leaf {
            keep: 1 << 4,
            exits: 1 << 4,
        },
        false,
    );
    assert_eq!(retained, plain);
}

#[test]
fn skip_fixed_unknown_and_outside_targets() {
    for text in [
        "Movz 9 0; Movz 10 64001; Mov 9 10; Ret",
        "Movz 9 0; Subsp 32; Addsp 32; Ret",
        "Movz 9 0; Branch 8; Ret",
        "Movz 9 0; Mov 30 0; Ret",
    ] {
        let mut code = parse(text);
        assert!(!super::simplify(&mut code, &Leaf::default(), true));
    }
    assert!(read(&["Unknown 0".to_string()]).is_none());
}

#[test]
fn compare_branch_programs() {
    let mut seed = 0x7162_48ec_64b4_0b83;
    let mut changed = 0;
    for _ in 0..1400 {
        let n = 8 + draw(&mut seed) as usize % 26;
        let mut ops = vec![];
        for i in 0..n {
            let a = draw(&mut seed) % 7;
            let b = draw(&mut seed) % 7;
            let c = draw(&mut seed) % 7;
            let k = draw(&mut seed) % 4;
            let f = 4 * (1 + draw(&mut seed) as usize % (n - i));
            let op = match draw(&mut seed) % 27 {
                0..=2 => format!("Movz {a} {k}"),
                3..=5 => format!("Mov {a} {b}"),
                6 => format!("Add {a} {b} {c}"),
                7 => format!("Sub {a} {b} {c}"),
                8 => format!("Mul {a} {b} {c}"),
                9 => format!("Addi {a} {b} {k}"),
                10 => format!("Andx {a} {b} {c}"),
                11 => format!("Udiv {a} {b} {c}"),
                12 => format!("Ldrb {a} {b} {c}"),
                13..=14 => format!("Strb {a} {b} {c}"),
                15..=17 => format!("Cmp {a} {b}"),
                18 => format!("CsetEq {a}"),
                19 => format!("CsetLo {a}"),
                20 => format!("Cbz {a} {f}"),
                21 => format!("Bhs {f}"),
                22 => format!("Blo {f}"),
                23..=24 => format!("Bne {f}"),
                _ => format!("Branch {f}"),
            };
            ops.push(op);
        }
        ops.push("Ret".into());
        let original = read(&ops).unwrap();
        let mut shortened = original.clone();
        let facts = Leaf {
            keep: 0,
            exits: (draw(&mut seed) & 127) as u16,
        };
        if super::simplify(&mut shortened, &facts, true) {
            changed += 1;
            let printed = render(&shortened, true);
            let result = read(&printed).unwrap();
            for _ in 0..24 {
                let reg = inputs(&mut seed);
                assert_eq!(
                    run(&original, reg, seed),
                    run(&result, reg, seed),
                    "{ops:?} -> {printed:?}"
                );
            }
        }
    }
    assert!(changed > 1200);
}

#[test]
fn constants_join_paths_and_forget_backedges() {
    for text in [
        "Movz 7 3; Cmp 1 2; Bne 12; Movz 4 1; Branch 8; Movz 4 2; Addi 0 4 5; Ret",
        "Movz 7 3; Cmp 1 2; Bne 12; Movz 4 1; Branch 8; Movz 4 1; Addi 0 4 5; Ret",
        "Movz 7 3; Movz 4 1; Cmp 1 2; Blo 8; Ldrb 4 1 2; Addi 0 4 5; Ret",
        "Movz 7 3; Movz 3 7; Movz 4 2; Strb 3 0 4; Movz 3 0; Addi 3 3 7; Strb 3 0 4; Ret",
        "Movz 7 3; Movz 4 0; Subi 4 4 1; Addi 4 4 2; Addi 0 4 5; Ret",
        "Movz 7 3; Movz 4 0; Movz 2 7; Strb 4 1 4; Addi 4 4 1; Cmp 4 2; Blo 18446744073709551604; Mov 0 4; Ret",
    ] {
        compare(text, Leaf::default(), true);
    }
}

#[test]
fn reject_malformed_offsets_and_frames() {
    for item in [
        "Branch 18446744073709551616",
        "Bne 18446744073709551620",
        "Blo 18446744073709551608",
        "Bhs 3",
        "Adr 4",
        "Subsp",
        "Addsp 0 0",
        "Blr",
        "Ldrx 0",
        "Strx 0 8 4",
        "Spadd 1",
    ] {
        assert!(read(&[item.to_owned(), "Ret".into()]).is_none(), "{item}");
    }
}

fn random_body(ops: &mut Vec<String>, seed: &mut u64, n: u64) {
    for i in 0..n {
        let d = draw(seed) % 7;
        let a = draw(seed) % 10;
        let b = draw(seed) % 10;
        let f = 4 * (1 + draw(seed) % (n - i));
        ops.push(match draw(seed) % 15 {
            0 => format!("Movz {d} {a}"),
            1 => format!("Mov {d} {b}"),
            2 => format!("Add {d} {a} {b}"),
            3 => format!("Sub {d} {b} {d}"),
            4 => format!("Mul {d} {a} {b}"),
            5 => format!("Ldrb {d} {a} {b}"),
            6 => format!("Strb {d} {a} {b}"),
            7..=8 => format!("Cmp {a} {b}"),
            9 => format!("CsetEq {d}"),
            10 => format!("CsetLo {d}"),
            11 => format!("Blo {f}"),
            12 => format!("Cbz {d} {f}"),
            13 => format!("Bne {f}"),
            _ => format!("Branch {f}"),
        });
    }
}

#[test]
fn compare_bounded_loops() {
    let mut seed = 0x968d_6220_9907_8365;
    for _ in 0..360 {
        let steps = 1 + draw(&mut seed) % 12;
        let n = 3 + draw(&mut seed) % 17;
        let mut ops = vec![
            "Movz 7 4".to_owned(),
            "Movz 8 0".to_owned(),
            format!("Movz 9 {steps}"),
        ];
        random_body(&mut ops, &mut seed, n);
        ops.extend([
            "Addi 8 8 1".to_owned(),
            "Cmp 8 9".to_owned(),
            format!("Blo {}", 0u64.wrapping_sub(4 * (n + 2))),
            "Ret".to_owned(),
        ]);
        compare(
            &ops.join("; "),
            Leaf {
                keep: 1 << 8,
                exits: 0,
            },
            false,
        );
    }
}

#[test]
fn process_disjoint_rewrites_together() {
    let batch = [
        ("Cmp 0 1; CsetLo 6; Movz 5 19; Cmp 2 5; CsetEq 7; Add 6 6 7; Movz 7 2; Cmp 6 7; Bne 8; Strb 0 2 3", true),
        ("Cmp 0 1; Blo 12; Addi 4 4 1; Branch 8; Addi 4 4 1; Strb 4 2 3", false),
    ];
    for (block, conditions) in batch {
        let text = vec![block; 128].join("; ") + "; Ret";
        let mut code = parse(&text);
        let rewrite = |code: &mut Vec<Ins>| {
            if conditions {
                super::predicates(code, 0)
            } else {
                super::tails(code)
            }
        };
        assert!(rewrite(&mut code));
        assert!(!rewrite(&mut code));
        let result = compare(&text, Leaf::default(), true);
        assert_eq!(
            result.iter().filter(|s| s.starts_with("Strb ")).count(),
            128
        );
    }
}

#[test]
fn preserve_shared_suffix_entries() {
    for body in [
        "Cmp 1 2; Blo 12; Mov 5 2; Branch 20; Add 4 0 3; Mov 5 2; Branch 20; Mov 5 2; Strb 5 1 2; Branch 12; Add 4 0 3; Mov 5 2; Mov 0 5; Ret",
        "Cmp 5 4; Blo 12; Mov 3 5; Branch 16; Mov 3 5; Branch 8; Mov 3 5; Addi 0 3 7; Ret",
        "Cmp 4 3; Bne 12; Add 3 3 0; Branch 16; Mov 1 4; Add 3 3 0; Branch 12; Mov 1 4; Add 3 3 0; Mov 0 3; Ret",
    ] {
        compare(body, Leaf::default(), false);
    }
}

#[test]
fn fused_accumulation_handles_aliases_and_cross_edges() {
    for (body, expected) in [
        ("Mul 2 0 1; Add 0 2 0; Ret", "Ext (Dp3 1 0 0 0 0 1 0)"),
        ("Mul 0 0 3; Add 0 4 0; Ret", "Ext (Dp3 1 0 0 0 0 3 4)"),
        (
            "Mul 2 4 4; Add 2 2 3; Strb 2 1 0; Ret",
            "Ext (Dp3 1 0 0 2 4 4 3)",
        ),
        (
            "Mul 3 2 3; Add 0 3 1; CsetEq 5; Strb 5 0 1; Ret",
            "Ext (Dp3 1 0 0 0 2 3 1)",
        ),
    ] {
        let out = compare(body, Leaf::default(), true);
        assert_eq!(out[0], expected);
    }
    for body in [
        "Mul 4 1 2; Add 0 4 4; Ret",
        "Mul 4 1 2; Add 0 4 3; Strb 4 1 0; Ret",
        "Cbz 3 8; Mul 4 1 2; Add 0 4 3; Ret",
        "Mul 2 0 1; Add 0 1 3; Strb 2 1 4; Ret",
        "Mul 4 1 2; Strb 1 0 0; Add 0 4 3; Ret",
        "Mul 2 1 3; Add 0 2 4; Cbz 1 8; Mov 0 2; Ret",
    ] {
        let out = compare(body, Leaf::default(), false);
        assert!(!out.iter().any(|op| op.starts_with("Ext (Dp3 ")));
    }
}

#[test]
fn selects_one_halfword_after_constant_propagation() {
    for shift in 1..4 {
        for literal in [1, 7, 32768, 65535] {
            let prefix = format!("Movz 3 {literal}; Movz 4 256; ");
            let body = prefix + &"Mul 3 3 4; ".repeat(2 * shift) + "Mov 0 3; Ret";
            let out = compare(&body, Leaf::default(), true);
            assert_eq!(
                out,
                [
                    format!("Ext (Movw 1 2 0 {shift} {literal})"),
                    "Ret".to_string()
                ]
            );
        }
    }
    let body = "Movz 3 65535; Movz 4 256; Mul 3 3 4; Mul 3 3 4; Addi 0 3 1; Ret";
    let out = compare(body, Leaf::default(), true);
    assert!(out.iter().any(|ins| ins.starts_with("Addi 0 ")));
    for malformed in [
        "Madd 0 1 2 3",
        "Movwide 0 1 2",
        "Ext (Movw 1 2 0 4 2)",
        "Ext (Movw 1 2 0 3 65536)",
        "Ext (Movw 0 2 1 1 3)",
        "Ext (Dp3 1 0 1 0 1 2 3)",
        "Ext (Dp3 1 0 0 0 1 2 31)",
        "Ext (Dp3 1 0 0 0 1 2 3",
    ] {
        assert!(read(&[malformed.into()]).is_none());
    }
}

#[test]
fn preserve_baseline_modes() {
    use super::super::{optimize, Hints, Level};
    let input = ["Mul 10 1 2", "Add 0 10 3", "Ret"].map(String::from);
    let mut hints = Hints {
        leaf: Some(Leaf::default()),
        ..Hints::default()
    };
    for mode in [Level::Basic, Level::Flow] {
        assert!(optimize(&input, &hints, mode, false).is_none());
    }
    assert_eq!(
        optimize(&input, &hints, Level::Integer, false).unwrap().0,
        ["Ext (Dp3 1 0 0 0 1 2 3)", "Ret"]
    );
    hints.ghost = 1;
    assert!(optimize(&input, &hints, Level::Integer, false).is_none());
}

#[test]
fn compare_and_choose() {
    use super::super::{choice, optimize, Hints, Level};
    let mut seed = 0xfa71_996d_3650_004b;
    let s = 1u64 << 63;
    let edges = [0, 1, 2, 3, 41, 42, 43, s - 2, s - 1, s, s + 1, u64::MAX];
    for (text, cc) in [
        ("Cmp 1 2; Bne 12; Mov 0 3; Ret; Mov 0 4; Ret", 0),
        ("Cmp 5 0; Blo 8; Mov 0 5; Ret", 2),
        ("Cmp 1 2; Bhs 12; Mov 0 3; Ret; Mov 0 4; Ret", 2),
        ("Mov 11 1; Cmp 11 0; Blo 12; Mov 0 3; Ret; Mov 0 2; Ret", 2),
        ("Ext (Movw 1 2 11 3 32768); Cmp 1 11; Bhs 16; Cmp 2 11; Blo 16; Branch 24; Cmp 2 11; Blo 24; Cmp 1 2; Bhs 8; Branch 12; Mov 0 3; Ret; Mov 0 4; Ret", 10),
    ] {
        let original = parse(text);
        let mut code = original.clone();
        assert!(choice::lower(&mut code));
        let out = render(&code, true);
        let selected = choice(&out).unwrap();
        assert_eq!(selected.condition, cc);
        let result = read(&out).unwrap();
        let [a, b] = selected.compare;
        for &x in &edges {
            for &y in &edges {
                let mut reg = inputs(&mut seed);
                reg[a] = x;
                reg[b] = y;
                assert_eq!(run(&original, reg, seed), run(&result, reg, seed));
            }
        }
        for _ in 0..512 {
            let reg = inputs(&mut seed);
            assert_eq!(run(&original, reg, seed), run(&result, reg, seed));
        }
    }
    let mut hints = Hints {
        leaf: Some(Leaf::default()),
        scalar: true,
        ..Hints::default()
    };
    let input = ["Cmp 1 2", "Bhs 12", "Mov 0 3", "Ret", "Mov 0 4", "Ret"].map(String::from);
    let selected = |hints: &Hints, mode| {
        optimize(&input, hints, mode, false).and_then(|(out, _)| choice(&out))
    };
    assert!(selected(&hints, Level::Integer).is_some());
    assert!(selected(&hints, Level::Flow).is_none());
    hints.ghost = 1;
    assert!(selected(&hints, Level::Integer).is_none());
    hints.ghost = 0;
    hints.scalar = false;
    assert!(selected(&hints, Level::Integer).is_none());
}

#[test]
fn do_not_discard_observable_effects_or_rare_inputs() {
    use super::super::choice;
    for text in [
        "Cmp 1 2; Bhs 12; Mov 0 3; Ret; Ldrb 0 3 4; Ret",
        "Cmp 1 2; Bhs 12; Strb 0 3 4; Ret; Mov 0 4; Ret",
        "Cmp 1 2; Bhs 12; Movz 0 1; Ret; Mov 0 4; Ret",
        "Cmp 1 2; Bhs 0; Mov 0 3; Ret; Mov 0 4; Ret",
        "Cmp 1 2; Bhs 20; Mov 0 3; Ret; Mov 0 4; Ret",
        "Cmp 1 2; Bhs 12; Cbz 3 8; Ret; Mov 0 4; Ret",
        "Movz 10 42; Cmp 1 10; Bne 8; Ret; Cmp 1 2; Bhs 12; Mov 0 3; Ret; Mov 0 4; Ret",
        "Cbz 1 20; Cmp 1 2; Bhs 16; Mov 0 3; Ret; Ret; Mov 0 4; Ret",
        "Movz 11 65535; Cmp 11 2; Blo 8; Ret; Cmp 1 2; Bhs 12; Mov 0 3; Ret; Mov 0 4; Ret",
        "Bhs 8; Ret; Cmp 0 1; Bhs 8; Mov 0 1; Ret",
        "Cmp 1 2; Bhs 12; Mov 0 3; Ret; Mov 0 16; Ret",
        "Cmp 1 2; Bhs 12; Mov 0 3; Ret; Mov 0 3; Ret",
    ] {
        let mut code = parse(text);
        assert!(!choice::lower(&mut code), "{text}");
    }
    for inst in [
        "Csel 0 1 2 2",
        "Ext (Csel 1 0 0 0 1 2 3)",
        "Ext (Csel 1 0 2 0 1 2 2)",
        "Ext (Csel 1 0 1 0 31 31 1)",
        "Ext (Csel 1 0 1 0 31 31 2)",
        "Ext (Csel 1 0 1 0 1 2 4)",
        "Csinc 0 1 2 2",
        "Ext (Csel 1 0 0 0 32 1 0)",
        "Ext (Csel 1 0 0 0 1 32 2)",
        "Ext (Csel 1 0 0 31 1 2 0)",
    ] {
        assert!(read(&[inst.to_owned()]).is_none());
    }
}

#[test]
fn selection_reads_flags_and_both_values() {
    for cc in [0, 2, 10] {
        let text =
            format!("Movz 12 7; Movz 1 13; Add 2 0 3; Cmp 4 5; Ext (Csel 1 0 0 0 1 2 {cc}); Ret");
        let result = compare(&text, Leaf::default(), true);
        assert_eq!(result.len(), 5);
        assert_eq!(&result[..3], ["Movz 1 13", "Add 2 0 3", "Cmp 4 5"]);
    }
}

#[test]
fn rotate_while_preserving_memory_flags_and_exit_paths() {
    use super::super::{rotate, rotated, Rotation};
    let mut seed = 0x2ad3_70a5_2ab3_b9fe;
    let mut changed = 0;
    for case in 0..480 {
        let n = 1 + draw(&mut seed) % 20;
        let (compare, stop) = if case % 2 == 0 {
            ("Cmp 8 9", "Bhs")
        } else {
            ("Cmp 9 8", "Blo")
        };
        let mut ops = vec![
            "CsetEq 7".into(),
            compare.into(),
            format!("{stop} {}", 4 * (n + 7)),
        ];
        random_body(&mut ops, &mut seed, n);
        ops.extend([
            "Addi 8 8 1".into(),
            "Cbz 6 20".into(),
            "Bne 12".into(),
            "Strb 0 7 8".into(),
            "CsetLo 0".into(),
            format!("Branch {}", 0u64.wrapping_sub(4 * (n + 7))),
            "CsetEq 4".into(),
            "Add 0 0 4".into(),
        ]);
        let extra = [0, 0, 1, 2][(case / 2) % 4];
        for offset in 0..extra {
            ops.push(format!("Addi 0 0 {}", offset + 1));
        }
        ops.push("Ret".into());
        let original = read(&ops).unwrap();
        assert!(rotated(&ops).is_none());
        let mut code = original.clone();
        let picked = rotate::rotate(&mut code);
        assert_eq!(picked, extra == 0, "{ops:?}");
        let lines = render(&code, true);
        if picked {
            changed += 1;
        } else {
            assert_eq!(lines, ops);
        }
        assert_eq!(lines.len(), ops.len());
        let tail = n as usize + 8;
        assert_eq!(
            rotated(&lines),
            picked.then_some(Rotation {
                first: 2,
                check: tail - 1,
                tail
            })
        );
        let mut result = read(&lines).unwrap();
        assert!(!rotate::rotate(&mut result));
        for count in 0..24 {
            let mut reg = inputs(&mut seed);
            reg[8] = (case % 2) as u64;
            reg[9] = count;
            assert_eq!(
                run(&original, reg, seed),
                run(&result, reg, seed),
                "{ops:?} -> {lines:?}, {count}"
            );
        }
    }
    assert_eq!(changed, 240);
}

#[test]
fn skip_ambiguous_loop_shapes() {
    use super::super::{rotate, rotated};
    let body = "Cmp 1 2; Bhs 12; Addi 1 1 1; Branch 18446744073709551604; Ret";
    for text in [
        format!("Cbz 0 8; {body}"),
        format!("Cbz 0 12; {body}"),
        format!("Cbz 0 16; {body}"),
        format!("Branch 0; {body}"),
        format!("Subsp 32; {body}"),
        format!("Movz 10 64001; Mov 9 10; {body}"),
        format!("Movz 19 0; {body}"),
        body.replace("Bhs 12", "Bne 12"),
        body.replace("Bhs 12", "Bhs 8"),
        body.replace("Addi 1 1 1", "Branch 12"),
        body.replace("Branch", "Blo"),
        body.replace("Ret", "Mov 0 1; Ret"),
        "Cmp 1 2; Bhs 20; Cmp 0 1; Blo 12; Addi 1 1 1; Branch 18446744073709551596; Mov 0 1; Ret"
            .into(),
    ] {
        let mut code = parse(&text);
        let before = render(&code, true);
        assert!(!rotate::rotate(&mut code), "{text}");
        assert_eq!(render(&code, true), before);
        assert!(rotated(&before).is_none());
    }
}

#[test]
fn rotate_only_in_loop_mode_with_leaf_hints() {
    use super::super::{optimize, rotated, Hints, Level};
    let input = [
        "Cmp 1 2",
        "Bhs 16",
        "Strb 0 3 1",
        "Addi 1 1 1",
        "Branch 18446744073709551600",
        "Ret",
    ]
    .map(String::from);
    let mut hints = Hints::default();
    let check = |hints: &Hints, level| {
        optimize(&input, hints, level, false).and_then(|(out, _)| rotated(&out))
    };
    assert!(check(&hints, Level::Loop).is_none());
    hints.leaf = Some(Leaf::default());
    for mode in [Level::Basic, Level::Flow, Level::Integer] {
        assert!(check(&hints, mode).is_none());
    }
    assert!(check(&hints, Level::Loop).is_some());
    hints.ghost = 1;
    assert!(check(&hints, Level::Loop).is_none());
}

#[test]
fn preserve_branch_count_for_cyclic_predicates() {
    let predicate = |op, temp, d| {
        if op == "ge" {
            format!("CsetLo {temp}; Movz 5 0; Cmp {temp} 5; CsetEq {d}")
        } else {
            format!("{op} {d}")
        }
    };
    for left in ["CsetEq", "CsetLo", "ge"] {
        for right in ["CsetEq", "CsetLo", "ge"] {
            for (l, r) in [(3, 4), (8, 9)] {
                let x = predicate(left, l, 3);
                let y = predicate(right, r, 4);
                let body = format!(
                    "Cmp 0 1; {x}; Cmp 2 7; {y}; Add 3 3 4; Movz 4 2; Cmp 3 4; Bne 8; Strb 7 0 1; Subi 7 7 1; Cbz 7 8"
                );
                let back = (4 * body.split(';').count() as u64).wrapping_neg();
                let text = format!("Movz 7 4; {body}; Branch {back}; Ret");
                let folded = left == "ge" || right == "ge";
                let out = compare(&text, Leaf::default(), folded);
                assert_eq!(out.iter().filter(|x| x.starts_with('B')).count(), 2);
                assert_eq!(out.contains(&"Movz 4 2".to_string()), !folded, "{text}");
            }
        }
    }
}

#[test]
fn merge_identical_boolean_writes_with_private_arms() {
    for kind in ["Bne", "Bhs"] {
        for addr in [3, 4] {
            let text = format!(
                "Cmp 0 1; {kind} 16; Movz 2 1; Strb 2 3 0; Branch 12; Movz 2 0; Strb 2 {addr} 0; Mov 0 2; CsetLo 4; Strb 4 1 0; Ret"
            );
            let out = compare(&text, Leaf::default(), addr == 3);
            assert_eq!(out.iter().any(|x| x.starts_with(kind)), addr != 3);
            for target in [12, 16, 20, 24, 28] {
                let shared = format!("Cbz 1 {target}; {text}");
                let mut code = parse(&shared);
                assert!(!super::boolean_store(&mut code));
                compare(&shared, Leaf::default(), false);
            }
        }
    }
}

#[test]
fn bypass_exits_only_after_initialization() {
    let mut code = parse("Movz 5 0; Movz 6 0; Movz 11 0; Cmp 6 11; Bne 72; Cmp 5 1; Bhs 64; Ldrb 7 0 5; Movz 11 48; Cmp 7 11; Bhs 12; Movz 6 1; Branch 36; Movz 10 57; Cmp 10 7; Bhs 12; Movz 6 1; Branch 16; Subi 11 7 48; Strb 11 2 5; Addi 5 5 1; Branch 18446744073709551540; Mov 0 5; Ret");
    let before = code.clone();
    let flags = Leaf { keep: 1 << 5, exits: (1 << 4) | (1 << 6) };
    assert!(super::simplify(&mut code, &flags, false));
    assert!(code.iter().all(|i| !i.defs().contains(&6) && !i.uses().contains(&6)));
    for len in 0..=24 {
        for offset in 0..256 {
            let mut state = [0; 16];
            state[0] = offset;
            state[1] = len;
            state[2] = 1024;
            state[6] = u64::MAX;
            assert_eq!(run(&before, state, len), run(&code, state, len));
        }
    }
    let mut late = before.clone();
    late[0] = super::branch("Branch", Some(2));
    assert!(!super::exits(&mut late, &flags));
    let mut retained = before;
    let visible = Leaf { keep: 1 << 6, exits: 1 << 6 };
    assert!(!super::exits(&mut retained, &visible));
}

#[test]
fn invert_equality_exits_without_changing_visits_or_live_flags() {
    use super::super::{decode_extended, optimize, rotate, Hints, Level};
    let text = "Movz 8 0; Cmp 8 1; Bhs 44; Ldrb 10 0 8; Cmp 10 2; Bne 8; Branch 28; Cmp 8 3; Bne 8; Branch 16; Strb 10 4 8; Addi 8 8 1; Branch 18446744073709551572; CsetEq 0; Ret";
    let orig = parse(text);
    let mut code = orig.clone();
    assert!(rotate::fold_exits(&mut code));
    assert!(!rotate::fold_exits(&mut code));
    let serialized = render(&code, false);
    assert_eq!(serialized.len(), orig.len() - 2);
    assert_eq!(serialized[5], "Ext (Bcond 0 24)");
    assert_eq!(serialized[7], "Ext (Bcond 0 16)");
    let folded = read(&serialized).unwrap();
    assert_eq!(render(&folded, true), serialized);
    let hints = Hints { leaf: Some(Leaf::default()), ..Hints::default() };
    let before = render(&orig, false);
    let get = |level| optimize(&before, &hints, level, false).map_or(before.clone(), |v| v.0);
    assert!(!get(Level::Integer).iter().any(|x| x.starts_with("Ext (Bcond ")));
    let final_code = get(Level::Loop);
    assert!(final_code.iter().any(|x| x.starts_with("Ext (Bcond 0 ")));
    let transformed = read(&final_code).unwrap();
    let mut seed = 0x3318_02ab_7757_6dac;
    for len in 0..33 {
        for first in 0u64..=len + 1 {
            for second in [0, first, len / 2, len, u64::MAX] {
                let mut regs = inputs(&mut seed);
                regs[1] = len;
                regs[2] = (regs[0].wrapping_add(first) ^ seed) & 255;
                regs[3] = second;
                let want = run(&orig, regs, seed);
                assert_eq!(run(&folded, regs, seed), want);
                assert_eq!(run(&transformed, regs, seed), want);
            }
        }
    }
    for text in ["Ext (Bcond 1 16)", "Ext (Bcond 0 1048576)", "Ext (Bcond 0 2)", "Ext (Bcond 0)"] {
        assert!(decode_extended(text).is_none());
    }
    assert!(read(&["Beq 4".into(), "Ret".into()]).is_none());
}

#[test]
fn retain_an_exit_with_another_entry() {
    use super::super::rotate;
    let mut code = parse("Cbz 0 16; Cmp 1 2; Bhs 20; Bne 8; Branch 12; Addi 1 1 1; Branch 18446744073709551596; Ret");
    assert!(!rotate::fold_exits(&mut code));
    code[0].to = Some(3);
    code[4].fixed = true;
    assert!(!rotate::fold_exits(&mut code));
    code[4].fixed = false;
    code[4].to = Some(6);
    assert!(!rotate::fold_exits(&mut code));
    code[4].to = Some(7);
    assert!(rotate::fold_exits(&mut code));
}

#[test]
fn all_inverted_halfwords_round_trip_as_constants() {
    for sf in 0..=1u128 {
        let mask = (1u128 << (32 << sf)) - 1;
        for hw in 0..(2 + 2 * sf) {
            let mut candidate = parse("Add 7 2 3").pop().unwrap();
            for k in 0..65536u128 {
                let v = (mask - (k << (16 * hw))) as u64;
                candidate.op.clear();
                candidate.op.push_str("Add");
                assert!(super::materialize_word(&mut candidate, v));
                assert_eq!(candidate.a[0], 7);
                assert_eq!(super::immediate(&candidate), Some(v));
            }
            for d in 0..31 {
                for k in [0, 1, 127, 0x8000, 0xfffe, 0xffff] {
                    let s = format!("Ext (Movw {sf} 0 {d} {hw} {k})");
                    let ops = parse(&s);
                    assert_eq!(super::immediate(&ops[0]), Some((mask - (k << (16 * hw))) as u64));
                    assert_eq!(render(&ops, true), [s]);
                }
            }
        }
    }
    for s in [
        "Ext (Movw 0 0 1 2 3)",
        "Ext (Movw 1 0 0 4 0)",
        "Ext (Movw 1 0 1 3 65536)",
        "Ext (Movw 2 0 1 3 7)",
        "Ext (Movw 0 0 31 1 8)",
        "Movnot 0 0 0 0",
    ] {
        assert!(read(&[s.into()]).is_none());
    }
}

#[test]
fn local_literal_folding_stops_at_control_flow_and_definitions() {
    for fence in ["Cmp 0 2; Bne 8; Mov 3 1", "Ldrq 3 0 1", "Blr 29", "Mov 3 20", "Movz 10 64000; Mov 9 10"] {
        let mut code = parse(&format!("Movz 3 4096; {fence}; Mul 0 3 3; Ret"));
        assert!(!super::local_constants(&mut code), "{fence}");
    }
    let mut seed = 141;
    for literal in [1, 7, 255, 256, 4095, 8192, 65535] {
        for add in [0, 7, 4095] {
            let original = parse(&format!(
                "Movz 2 {literal}; Movz 3 4096; Mul 2 2 3; Addi 2 2 {add}; Mul 2 2 3; Addi 0 2 {add}; Ret"
            ));
            let mut code = original.clone();
            super::local_constants(&mut code);
            let after = read(&render(&code, true)).unwrap();
            for _ in 0..12 {
                let reg = inputs(&mut seed);
                assert_eq!(run(&original, reg, seed), run(&after, reg, seed));
            }
        }
    }
}
