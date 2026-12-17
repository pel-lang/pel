use super::{parse, read, render, run_memory, Ins};
use crate::{optimize, Hints, Leaf, Level};

const SEARCH: &str =
    "Movz 4 0; Cmp 4 1; Bhs 28; Ldrb 10 0 4; Movz 11 0; Cmp 10 11; Ext (Bcond 0 12); Addi 4 4 1; Branch 18446744073709551588; Mov 0 4; Ret";
const MATCH: &str = "Movz 6 0; Cmp 6 1; Bhs 36; Cmp 6 3; Bhs 28; Ldrb 10 0 6; Ldrb 11 2 6; Cmp 10 11; Bne 12; Addi 6 6 1; Branch 18446744073709551580; Mov 0 6; Ret";

fn transformed(text: &str, mask: u16) -> (Vec<Ins>, Vec<Ins>) {
    let original = parse(text);
    let mut code = original.clone();
    assert!(super::super::lanes(&mut code, mask, 0xff));
    let printed = render(&code, false);
    let readback = read(&printed).unwrap();
    assert_eq!(printed, render(&readback, false));
    assert!(printed.iter().any(|s| s.starts_with("Vector (Vldr 16 ")));
    (original, readback)
}

#[test]
fn search_matches_scalar_across_all_tails_and_zero_positions() {
    let (original, widened) = transformed(SEARCH, 1);
    for n in 0..=80 {
        for zero in 0..=n {
            for base in [0x4123, u64::MAX - n] {
                let mut r = [u64::MAX; 16];
                r[0] = base;
                r[1] = n;
                let load = |a| {
                    assert!(base <= a && a < base + n);
                    if a == base + zero {
                        0
                    } else {
                        (a as u8).max(1)
                    }
                };
                let a = run_memory(&original, r, zero, load);
                let b = run_memory(&widened, r, zero, load);
                assert_eq!(a.ret, zero);
                assert_eq!(a.ret, b.ret);
            }
        }
    }
}

#[test]
fn two_readable_regions_with_distinct_lengths_and_aliases() {
    let (original, widened) = transformed(MATCH, 5);
    for n in 0..=68 {
        for m in [0, 1, 15, 16, 17, 32, 48, 67] {
            for mismatch in 0..=n.min(m) {
                for base in [1, 17, 4097] {
                    let mut r = [0; 16];
                    r[0] = 1;
                    r[1] = n;
                    r[2] = base;
                    r[3] = m;
                    let load = |a| {
                        assert!((1..1 + n).contains(&a) || (base..base + m).contains(&a));
                        if a == base + mismatch {
                            255
                        } else {
                            (a & 15) as u8
                        }
                    };
                    let a = run_memory(&original, r, mismatch, load);
                    let b = run_memory(&widened, r, mismatch, load);
                    assert_eq!(a.ret, b.ret);
                    if base == 1 {
                        assert_eq!(a.ret, n.min(m));
                    } else if base == 4097 {
                        assert_eq!(a.ret, mismatch);
                    }
                }
            }
        }
    }
}

#[test]
fn rejects_missing_permissions_wrong_exits_and_live_temporaries() {
    let rejected = |text: &str, mask, keep| {
        let mut code = parse(text);
        let before = render(&code, false);
        assert!(!super::super::lanes(&mut code, mask, keep), "{text}");
        assert_eq!(before, render(&code, false));
    };
    rejected(SEARCH, 0, 0);
    rejected(MATCH, 1, 0);
    rejected(MATCH, 4, 0);
    rejected(SEARCH, 1, 1 << 11);
    rejected(MATCH, 5, 0x7000);
    for text in [
        MATCH.replace("Cmp 6 3", "Cmp 6 1"),
        MATCH.replace("Bhs 28", "Blo 28"),
        MATCH.replace("Bne 12", "Bne 8"),
        MATCH.replace("Bhs 36", "Bhs 12"),
        MATCH.replace("Ldrb 10 0 6", "Ldrb 10 0 3"),
        MATCH.replace("Ldrb 11 2 6", "Ldrb 10 2 6"),
        MATCH.replace("Addi 6 6 1", "Addi 6 6 2"),
        MATCH.replace("Mov 0 6", "Mov 0 11"),
        MATCH.replace("Ldrb 10", "Strb 10"),
        MATCH.replace("Cmp 10 11", "Cmp 10 3"),
        SEARCH.replace("Movz 11 0", "Movz 11 1"),
        SEARCH.replace("Ext (Bcond 0 12)", "Bne 12"),
    ] {
        rejected(&text, 5, 0);
    }
}

#[test]
fn emission_requires_shared_bytes_and_never_optimizes_vector_input_twice() {
    let input = render(&parse(SEARCH), false);
    for (shared_bytes, vector_bytes) in [(0, 1), (1, 0), (1, 2), (1, 1)] {
        let hints = Hints {
            shared_bytes,
            vector_bytes,
            leaf: Some(Leaf { keep: 31, exits: 0 }),
            ..Default::default()
        };
        let output = optimize(&input, &hints, Level::FlowBulk, false);
        let vector = output
            .as_ref()
            .is_some_and(|(ops, _)| ops.iter().any(|v| v.starts_with("Vector ")));
        assert_eq!(vector, shared_bytes & vector_bytes != 0);
        if let Some((ops, _)) = output.filter(|_| vector) {
            assert!(optimize(&ops, &hints, Level::FlowBulk, false).is_none());
        }
    }
}

#[test]
fn comparisons_and_zero_checks_reuse_each_loaded_slice() {
    let template = "Movz 6 0; Cmp 6 1; Bhs 52; Cmp 6 3; Bhs 44; Ldrb 10 0 6; Movz 11 0; Cmp 10 11; Ext (Bcond 0 28); Ldrb 10 0 6; Ldrb 11 2 6; Cmp 10 11; Bne 12; Addi 6 6 1; Branch 18446744073709551564; Mov 0 6; Ret";
    for first in [0, 2] {
        let text = template.replacen("Ldrb 10 0 6", &format!("Ldrb 10 {first} 6"), 1);
        let (original, widened) = transformed(&text, 5);
        assert_eq!(widened.iter().filter(|ins| ins.op == "Vldr").count(), 2);
        assert!(widened.iter().any(|ins| ins.op == "Vmin"));
        for n in [1, 15, 16, 17, 63, 64, 65] {
            for different in 0..=n {
                for zero in 0..=n {
                    let mut r = [0; 16];
                    r[0] = 33;
                    r[2] = 289;
                    r[1] = n;
                    r[3] = n;
                    let load = |a| {
                        let j = (a - 33) & 255;
                        assert!(j < n);
                        if j == zero {
                            0
                        } else if j == different && a >= 289 {
                            255
                        } else {
                            1
                        }
                    };
                    let a = run_memory(&original, r, 0, load);
                    let b = run_memory(&widened, r, 0, load);
                    assert_eq!(a.ret, zero.min(different));
                    assert_eq!(a.ret, b.ret);
                }
            }
        }
    }
}

#[test]
fn nonzero_start_never_reads_the_skipped_prefix() {
    let text = "Cmp 2 1; Blo 12; Mov 0 1; Branch 44; Mov 5 2; Cmp 5 1; Bhs 28; Ldrb 10 0 5; Movz 11 0; Cmp 10 11; Ext (Bcond 0 12); Addi 5 5 1; Branch 18446744073709551588; Mov 0 5; Ret";
    let (original, widened) = transformed(text, 1);
    for n in [0, 1, 15, 16, 17, 33, 65] {
        for start in (0..n + 2).chain([u64::MAX]) {
            for zero in 0..=n {
                let mut r = [0; 16];
                r[0] = u64::MAX - n;
                r[1] = n;
                r[2] = start;
                let load = |a| {
                    let i = a - r[0];
                    assert!(start <= i && i < n);
                    u8::from(zero != i)
                };
                let a = run_memory(&original, r, 0, load);
                let b = run_memory(&widened, r, 0, load);
                assert_eq!(a.ret, if start <= zero { zero } else { n });
                assert_eq!(a.ret, b.ret);
            }
        }
    }
}

#[test]
fn a_failing_block_switches_to_scalar_once() {
    let (_, widened) = transformed(SEARCH, 1);
    for n in [15, 16, 17, 31, 32, 33, 64] {
        for stop in 0..=n {
            let mut r = [0; 16];
            r[1] = n;
            let seen = std::cell::Cell::new(0u64);
            let result = run_memory(&widened, r, 0, |i| {
                seen.set(seen.get() + 1);
                assert!(i < n);
                u8::from(i != stop)
            });
            let end = if stop == n { n } else { stop + 1 };
            let retried = if stop < n / 16 * 16 { 16 } else { 0 };
            assert_eq!(result.ret, stop);
            assert_eq!(seen.get(), end + retried);
        }
    }
}

#[test]
fn keep_the_short_comparison_when_its_flags_are_observed() {
    let text = SEARCH.replace("Mov 0 4", "CsetEq 0");
    let (original, widened) = transformed(&text, 1);
    assert!(widened.iter().any(|i| i.op == "Movz" && i.a == [11, 0]));
    for n in 0..=48 {
        for zero in 0..=n {
            let mut r = [0; 16];
            r[1] = n;
            let load = |i| u8::from(i != zero);
            assert_eq!(
                run_memory(&original, r, 1, load).ret,
                run_memory(&widened, r, 1, load).ret
            );
        }
    }
}
