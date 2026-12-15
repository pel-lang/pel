use super::{draw, inputs, read, render, run, Ins, Trace};
use crate::{bulk::lower, optimize, Hints, Leaf, Level};

fn hints() -> Hints {
    Hints {
        shared_copy: 1,
        writable_bytes: 1 << 3,
        leaf: Some(Leaf {
            keep: 0x1ff,
            exits: 0,
        }),
        ..Default::default()
    }
}

fn program(mode: u8, reversed: bool, value: usize, swapped: bool) -> Vec<String> {
    let mut prefix = vec![];
    let mut add = |d, r| {
        prefix.push(if reversed {
            format!("Add {d} 8 {r}")
        } else {
            format!("Add {d} {r} 8")
        });
        d
    };
    let read = if mode & 1 != 0 { add(11, 2) } else { 8 };
    let write = if mode & 2 != 0 { add(10, 5) } else { 8 };
    if swapped {
        prefix.reverse();
    }
    let delta = (prefix.len() + 5) * 4;
    let mut code = vec!["Movz 8 0".into(), "Cmp 8 6".into(), format!("Bhs {delta}")];
    code.extend(prefix);
    code.extend([
        format!("Ldrb {value} 0 {read}"),
        format!("Strb {value} 3 {write}"),
        "Addi 8 8 1".into(),
        format!("Branch {}", 0u64.wrapping_sub(delta as u64)),
        "Mov 0 6".into(),
        "Ret".into(),
    ]);
    code
}

fn check(before: &[Ins], after: &[Ins], regs: [u64; 16], salt: u64, n: usize) {
    let baseline = run(before, regs, salt);
    let chosen = run(after, regs, salt);
    assert_eq!(baseline.ret, chosen.ret);
    assert_eq!(chosen.visits.len(), n * 2);
    for writes in [false, true] {
        let observations = |trace: &Trace| {
            trace
                .visits
                .iter()
                .copied()
                .filter(|(_, v)| v.is_some() == writes)
                .collect::<Vec<_>>()
        };
        assert_eq!(observations(&baseline), observations(&chosen));
    }
}

#[test]
fn variable_starts_lengths_and_tails() {
    let mut seed = 0x5a671bb47079u64;
    for mode in 0..4 {
        for reversed in [false, true] {
            for swapped in [false, true] {
                for value in [11, 12] {
                    let source = program(mode, reversed, value, swapped);
                    let original = read(&source).unwrap();
                    let mut code = original.clone();
                    assert!(lower(&mut code, &hints()));
                    let emitted = render(&code, false);
                    let actual = read(&emitted).unwrap();
                    assert_eq!(emitted, render(&actual, false));
                    assert!(actual.iter().any(|op| op.op == "Packed"));
                    assert!(actual.iter().any(|op| op.op == "Store"));
                    for n in (0..=34).chain([63, 64, 65, 127, 128, 129]) {
                        let mut reg = inputs(&mut seed);
                        reg[0] = 128 + draw(&mut seed) % 64;
                        reg[2] = draw(&mut seed) % 256;
                        reg[3] = 4096 + draw(&mut seed) % 64;
                        reg[5] = draw(&mut seed) % 256;
                        reg[6] = n as u64;
                        check(&original, &actual, reg, seed, n);
                    }
                }
            }
        }
    }
}

#[test]
fn no_overflow_when_the_remaining_count_is_small() {
    let mut source = program(0, false, 11, false);
    source[0] = "Mov 8 9".into();
    let original = read(&source).unwrap();
    let mut code = original.clone();
    assert!(lower(&mut code, &hints()));
    for n in 0..25 {
        let mut reg = [0; 16];
        reg[3] = 512;
        reg[6] = u64::MAX;
        reg[9] = reg[6] - n;
        check(&original, &code, reg, 147, n as usize);
    }
}

#[test]
fn only_independent_copy_iterations() {
    let source = program(3, false, 11, false);
    let code = read(&source).unwrap();
    assert!(lower(&mut code.clone(), &hints()));
    for (i, replacement) in [
        (0, "Mov 0 7"),
        (0, "Mov 3 7"),
        (1, "Cmp 8 8"),
        (2, "Bhs 12"),
        (3, "Add 11 11 8"),
        (3, "Add 11 10 8"),
        (3, "Add 11 2 9"),
        (4, "Add 10 11 8"),
        (4, "Ret"),
        (5, "Ldrb 11 3 11"),
        (5, "Ldrb 11 0 5"),
        (6, "Strb 11 0 10"),
        (6, "Strb 11 3 11"),
        (6, "Strb 5 3 10"),
        (7, "Addi 8 8 2"),
        (9, "Mov 0 11"),
        (9, "Mov 0 10"),
        (9, "Bne 4"),
    ] {
        let mut variant = source.clone();
        variant[i] = replacement.into();
        let mut parsed = read(&variant).unwrap();
        assert!(!lower(&mut parsed, &hints()), "{i}: {replacement}");
        assert_eq!(variant, render(&parsed, false));
    }
    for mut h in [
        Hints::default(),
        Hints {
            shared_copy: 0,
            ..hints()
        },
        Hints {
            writable_bytes: 0,
            ..hints()
        },
        hints(),
    ] {
        if let Some(facts) = h.leaf.as_mut() {
            if h.shared_copy != 0 && h.writable_bytes != 0 {
                facts.keep = u16::MAX;
            }
        }
        assert!(!lower(&mut code.clone(), &h));
    }
    for mode in [Level::Loop, Level::Packed, Level::Stores, Level::Bulk] {
        let code = optimize(&source, &hints(), mode, false).unwrap().0;
        assert_eq!(
            code.iter().any(|t| t.starts_with("Ext (Ldsr ")),
            mode == Level::Bulk
        );
    }
}

fn fill_program(offset: Option<bool>) -> Vec<String> {
    let length = if offset.is_some() { 20 } else { 16 };
    let mut code = vec!["Mov 8 9".into(), "Cmp 8 6".into(), format!("Bhs {length}")];
    let slot = if let Some(reversed) = offset {
        code.push(if reversed { "Add 10 8 5" } else { "Add 10 5 8" }.into());
        10
    } else {
        8
    };
    code.extend([
        format!("Strb 4 3 {slot}"),
        "Addi 8 8 1".into(),
        format!("Branch {}", 0u64.wrapping_sub(length)),
        "Mov 0 6".into(),
        "Ret".into(),
    ]);
    code
}

#[test]
fn fill_observes_each_byte_and_stops_at_count() {
    let mut seed = 0xdf115dbdf6;
    let writable = Hints {
        shared_copy: 0,
        ..hints()
    };
    for offset in [None, Some(false), Some(true)] {
        let source = fill_program(offset);
        let original = read(&source).unwrap();
        let mut lowered = original.clone();
        assert!(lower(&mut lowered, &writable));
        let text = render(&lowered, false);
        let parsed = read(&text).unwrap();
        assert_eq!(text, render(&parsed, false));
        assert!(parsed.iter().any(|ins| ins.op == "ByteOnes"));
        assert!(parsed.iter().any(|ins| ins.op == "Store"));
        for n in (0..=34).chain([63, 64, 65, 127, 128, 129]) {
            for byte in 0..=255 {
                let mut regs = inputs(&mut seed);
                regs[3] &= 511;
                regs[5] &= 255;
                regs[4] = regs[4] & !255 | byte;
                regs[9] &= 1023;
                regs[6] = regs[9] + n;
                let expected = run(&original, regs, seed);
                assert_eq!(expected.visits.len(), n as usize);
                assert_eq!(expected, run(&parsed, regs, seed));
            }
            let mut regs = [0; 16];
            regs[9] = u64::MAX - n;
            regs[6] = u64::MAX;
            regs[4] = u64::MAX;
            assert_eq!(run(&original, regs, seed), run(&parsed, regs, seed));
            regs[6] = 0;
            assert_eq!(run(&original, regs, seed), run(&parsed, regs, seed));
        }
    }
}

#[test]
fn fill_requires_exclusive_bytes_and_stable_operands() {
    let src = fill_program(Some(false));
    for (i, replacement) in [
        (0, "Mov 3 7"),
        (1, "Cmp 8 8"),
        (2, "Bhs 12"),
        (3, "Add 10 5 6"),
        (3, "Add 10 10 8"),
        (3, "Add 10 8 8"),
        (3, "Mov 10 7"),
        (3, "Add 4 8 5"),
        (4, "Strb 8 3 10"),
        (4, "Strb 10 3 10"),
        (4, "Strb 4 5 10"),
        (4, "Strb 4 3 5"),
        (4, "Strq 4 3 10"),
        (5, "Addi 8 8 2"),
        (7, "Mov 0 10"),
        (7, "Bne 4"),
    ] {
        let mut source = src.clone();
        source[i] = replacement.into();
        let mut code = read(&source).unwrap();
        assert!(!lower(&mut code, &hints()), "{i}: {replacement}");
        assert_eq!(render(&code, false), source);
    }
    let mut code = read(&src).unwrap();
    assert!(!lower(&mut code, &Hints::default()));
    let mut constrained = hints();
    constrained.leaf.as_mut().unwrap().keep = 0x7bff;
    assert!(!lower(&mut code, &constrained));
    constrained = hints();
    constrained.writable_bytes = 0;
    assert!(!lower(&mut code, &constrained));
    for mode in [Level::Stores, Level::Bulk] {
        let result = optimize(&src, &hints(), mode, false).unwrap().0;
        assert_eq!(
            result.iter().any(|ins| ins.starts_with("Ext (LogI ")),
            mode == Level::Bulk
        );
    }
    for raw in [
        "ByteOnes 10",
        "Ext (LogI 1 1 31 31 0 0 48)",
        "Ext (LogI 1 1 12 30 0 0 48)",
    ] {
        assert!(read(&[raw.into()]).is_none());
    }
}

fn literal_fill(offset: Option<bool>, init_first: bool, literal: u16) -> Vec<String> {
    let mut src = fill_program(offset);
    let i = if offset.is_some() { 4 } else { 3 };
    let distance = (i + 2) as u64 * 4;
    src[2] = format!("Bhs {distance}");
    src[i] = src[i].replace("Strb 4 ", "Strb 11 ");
    src[i + 2] = format!("Branch {}", 0u64.wrapping_sub(distance));
    src.insert(if init_first { 3 } else { i }, format!("Movz 11 {literal}"));
    src
}

#[test]
fn fill_literal_can_move_only_when_dead_on_exit() {
    let mut seed = 0x649211fc;
    for offset in [None, Some(false), Some(true)] {
        for init_first in [false, true] {
            for literal in [0, 1, 127, 128, 255, 256, 32767, 65535] {
                let source = literal_fill(offset, init_first, literal);
                let original = read(&source).unwrap();
                let mut wide = original.clone();
                assert!(lower(&mut wide, &hints()));
                let wide = read(&render(&wide, false)).unwrap();
                let head = wide.iter().filter_map(|i| i.to).min().unwrap();
                assert!(!wide[head..]
                    .iter()
                    .any(|i| matches!(i.op.as_str(), "Movz" | "Mul" | "ByteOnes")));
                assert_eq!(wide.iter().any(|i| i.op == "Mul"), literal & 255 != 0);
                for n in 0..=31 {
                    let mut regs = inputs(&mut seed);
                    regs[9] &= 511;
                    regs[6] = regs[9] + n;
                    let expected = run(&original, regs, seed);
                    assert_eq!(expected.visits.len(), n as usize);
                    assert_eq!(expected, run(&wide, regs, seed));
                    regs[6] = 0;
                    assert_eq!(run(&original, regs, seed), run(&wide, regs, seed));
                }
            }
        }
    }
    let src = literal_fill(Some(true), true, 7);
    for (i, wrong) in [
        (1, "Cmp 8 11"),
        (3, "Movz 10 7"),
        (4, "Add 10 8 11"),
        (5, "Strb 11 11 10"),
        (8, "Mov 0 11"),
    ] {
        let mut changed = src.clone();
        changed[i] = wrong.into();
        let mut code = read(&changed).unwrap();
        assert!(!lower(&mut code, &hints()), "{i}: {wrong}");
        assert_eq!(render(&code, false), changed);
    }
    let mut kept = hints();
    kept.leaf.as_mut().unwrap().keep |= 1 << 11;
    assert!(!lower(&mut read(&src).unwrap(), &kept));
}

fn within_program() -> Vec<String> {
    [
        "Cmp 2 3", "Bhs 44", "Mov 7 4", "Movz 10 0", "Cmp 10 7", "Bhs 64", "Subi 7 7 1",
        "Add 10 3 7", "Add 11 2 7", "Ldrb 11 0 11", "Strb 11 0 10", "Branch 18446744073709551584",
        "Movz 8 0", "Cmp 8 4", "Bhs 28", "Add 10 3 8", "Add 11 2 8", "Ldrb 11 0 11",
        "Strb 11 0 10", "Addi 8 8 1", "Branch 18446744073709551588", "Mov 0 4", "Ret",
    ].iter().map(|s| (*s).into()).collect()
}

fn unique() -> Hints {
    Hints {
        writable_bytes: 1,
        leaf: Some(Leaf { keep: 0x1ff, exits: 0 }),
        ..Default::default()
    }
}

#[test]
fn overlapping_copies_preserve_the_original_range() {
    let mut seed = 0xd1713234e7002167;
    for permute in [false, true] {
        let mut program = within_program();
        if permute {
            for (i, index) in [(7, 7), (15, 8)] {
                program[i] = format!("Add 11 {index} 2");
                program[i + 1] = format!("Add 10 {index} 3");
                program[i + 2] = "Ldrb 12 0 11".to_owned();
                program[i + 3] = "Strb 12 0 10".to_owned();
            }
        }
        let before = read(&program).unwrap();
        let mut after = before.clone();
        assert!(lower(&mut after, &unique()));
        let listing = render(&after, false);
        let parsed = read(&listing).unwrap();
        assert_eq!(render(&parsed, false), listing);
        assert_eq!(parsed.iter().filter(|ins| ins.op == "Packed").count(), 2);
        assert_eq!(parsed.iter().filter(|ins| ins.op == "Store").count(), 2);
        for n in 0..=34 {
            for src in 0..=17 {
                for dst in 0..=17 {
                    let mut regs = inputs(&mut seed);
                    regs[0] = draw(&mut seed) & 0xfff;
                    regs[1] = n + src.max(dst);
                    regs[2] = src;
                    regs[3] = dst;
                    regs[4] = n;
                    let salt = draw(&mut seed);
                    let expected = run(&before, regs, salt);
                    let got = run(&parsed, regs, salt);
                    assert_eq!(expected.ret, got.ret);
                    assert_eq!(n, got.ret);
                    let mut visits = got.visits;
                    let mut reference = expected.visits;
                    visits.sort_unstable();
                    reference.sort_unstable();
                    assert_eq!(visits, reference);
                    let mut original = vec![];
                    for i in 0..n {
                        original.push((regs[0] + src + i, None));
                        original.push((regs[0] + dst + i, Some(((regs[0] + src + i) ^ salt) & 255)));
                    }
                    original.sort_unstable();
                    assert_eq!(visits, original);
                }
            }
        }
    }
}

#[test]
fn guard_direction_accesses_aliasing_and_exit_values() {
    let mut cases = vec![];
    for (at, op) in [
        (0, "Cmp 3 2"), (1, "Blo 44"), (1, "Bhs 48"), (2, "Mov 7 2"), (3, "Movz 10 1"),
        (4, "Cmp 7 10"), (5, "Bhs 28"), (6, "Subi 7 7 2"), (7, "Add 10 2 7"),
        (8, "Add 11 3 7"), (9, "Ldrb 10 0 11"), (10, "Strb 11 3 10"), (11, "Branch 18446744073709551588"),
        (12, "Movz 8 1"), (13, "Cmp 8 2"), (14, "Bhs 24"), (15, "Add 10 3 7"),
        (16, "Add 11 3 8"), (17, "Ldrb 11 0 10"), (18, "Strb 11 0 11"), (19, "Addi 8 8 2"),
        (20, "Branch 18446744073709551584"), (21, "Mov 0 11"), (21, "Mov 0 10"),
    ] {
        let mut bad = within_program();
        bad[at] = op.into();
        cases.push((bad, unique()));
    }
    let mut alias = unique();
    alias.leaf.as_mut().unwrap().keep |= 1 << 11;
    cases.push((within_program(), alias));
    cases.push((within_program(), hints()));
    for (source, hints) in cases {
        let mut code = read(&source).unwrap();
        assert!(!lower(&mut code, &hints), "{source:?}");
        assert_eq!(render(&code, false), source);
    }
}

#[test]
fn flow_bulk_expands_only_copies() {
    let source = program(3, false, 11, false);
    let code = optimize(&source, &hints(), Level::FlowBulk, false).unwrap().0;
    assert!(code.iter().any(|t| t.starts_with("Ext (Ldsr 3 1 ")));
    assert!(code.iter().any(|t| t.starts_with("Ext (Ldsr 3 0 ")));
    assert!(!code.iter().any(|t| t.starts_with("Ext (") && !t.starts_with("Ext (Ldsr 3 ")));
    let fill = fill_program(Some(false));
    let writable = Hints { shared_copy: 0, ..hints() };
    let out = optimize(&fill, &writable, Level::FlowBulk, false).map(|p| p.0).unwrap_or(fill);
    assert!(!out.iter().any(|t| t.starts_with("Ext (")));
    let mut code = read(&within_program()).unwrap();
    assert!(!crate::bulk::copies(&mut code, &unique()));
}

fn word_program() -> Vec<String> {
    [
        "Movz 8 0", "Cmp 8 6", "Bhs 28", "Add 10 5 8", "Add 11 2 8", "Ldrq 11 0 11", "Strq 11 3 10",
        "Addi 8 8 1", "Branch 18446744073709551588", "Mov 0 6", "Ret",
    ]
    .iter()
    .map(|s| (*s).into())
    .collect()
}

fn words() -> Hints {
    Hints {
        shared_words: 1,
        writable_words: 1 << 3,
        leaf: Some(Leaf { keep: 0x1ff, exits: 0 }),
        ..Default::default()
    }
}

#[test]
fn word_copies_move_two_elements_per_step() {
    let mut seed = 0x5eed_0f_9a1e_5u64;
    let source = word_program();
    let before = read(&source).unwrap();
    let listing = optimize(&source, &words(), Level::FlowBulk, false).unwrap().0;
    assert_eq!(listing.iter().filter(|t| t.starts_with("Ext (Ldp 2 1 ")).count(), 1);
    assert_eq!(listing.iter().filter(|t| t.starts_with("Ext (Ldp 2 0 ")).count(), 1);
    assert_eq!(listing.iter().filter(|t| t.starts_with("Ext (AddR 1 0 0 0 ")).count(), 2);
    let parsed = read(&listing).unwrap();
    assert_eq!(render(&parsed, false), listing);
    for ins in parsed.iter().filter(|ins| ins.op == "Pair") {
        assert_ne!(ins.a[0], ins.a[1]);
    }
    for n in 0..=9u64 {
        for start in 0..=3u64 {
            for at in 0..=3u64 {
                let mut regs = inputs(&mut seed);
                regs[0] = 0x1000 + (draw(&mut seed) & 0xff) * 8;
                regs[3] = 0x9000 + (draw(&mut seed) & 0xff) * 8;
                regs[2] = start;
                regs[5] = at;
                regs[6] = n;
                let salt = draw(&mut seed);
                let expected = run(&before, regs, salt);
                let got = run(&parsed, regs, salt);
                assert_eq!(expected.ret, got.ret);
                let mut visits = got.visits;
                let mut reference = expected.visits;
                visits.sort_unstable();
                reference.sort_unstable();
                assert_eq!(visits, reference);
            }
        }
    }
}

#[test]
fn word_copies_need_both_word_hints() {
    let source = word_program();
    for hints in [
        Hints { shared_words: 0, ..words() },
        Hints { writable_words: 0, ..words() },
        Hints { shared_words: 1 << 3, ..words() },
        Hints { writable_words: 1, ..words() },
    ] {
        let mut code = read(&source).unwrap();
        assert!(!crate::bulk::copies(&mut code, &hints));
    }
    let mut bytes = read(&source).unwrap();
    assert!(!crate::bulk::copies(&mut bytes, &hints()));
}
