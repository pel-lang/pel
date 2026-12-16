use super::{draw, inputs, parse, read, render, run};
use crate::{optimize_fused, optimize_with, values, Hints, Level, Passes};

fn indexed(n: usize, big: bool, write: bool, stride: usize) -> Vec<String> {
    let mut list = vec![];
    for i in 0..n {
        let pos = if write || big { i } else { n - 1 - i };
        let lane = if big { n - pos - 1 } else { pos };
        if stride.is_power_of_two() {
            list.push(format!("Lsli 12 3 {}", stride.trailing_zeros()));
        } else {
            list.push(format!("Movz 13 {stride}"));
            list.push("Mul 12 3 13".into());
        }
        list.push("Add 10 2 12".into());
        list.push("Addi 10 10 13".into());
        if pos > 0 {
            list.push(format!("Addi 10 10 {pos}"));
        }
        if write {
            list.push(if lane == 0 {
                "Low 11 4 8".into()
            } else {
                format!("Lsri 11 4 {}", 8 * lane)
            });
            list.push("Strb 11 0 10".into());
        } else {
            list.push("Ldrb 10 0 10".into());
            if i != 0 {
                list.push("Add 10 10 11".into());
            }
            list.push(if i + 1 == n {
                "Mov 0 10".into()
            } else {
                "Lsli 11 10 8".into()
            });
        }
    }
    if write {
        list.push("Addi 0 2 13".into());
    }
    list.push("Ret".into());
    list
}

#[test]
fn shared_addresses_preserve_byte_order_and_all_memory_visits() {
    let mut seed = 0x8a7d55f3;
    for n in [2, 4, 8] {
        for stride in [2, 4, 9, 16, 113] {
            for (big, write) in [(true, true), (false, true), (true, false), (false, false)] {
                let text = indexed(n, big, write, stride);
                let original = read(&text).unwrap();
                let mut code = original.clone();
                assert!(values::share(&mut code), "{text:?}");
                let compact = render(&code, false);
                let changed = read(&compact).unwrap();
                assert!(changed.len() < original.len());
                for _ in 0..64 {
                    let registers = inputs(&mut seed);
                    let bits = draw(&mut seed);
                    let before = run(&original, registers, bits);
                    let after = run(&changed, registers, bits);
                    assert_eq!(before, after, "{text:?} -> {compact:?}");
                }
            }
        }
    }
}

#[test]
fn reuse_preserves_producer_versions_and_aliased_memory() {
    let mut seed = 0x3d28bcdd21;
    let mut successes = 0;
    for _ in 0..2500 {
        let mut text = vec![
            "Add 10 2 3".into(),
            "Strb 4 0 10".into(),
            "Add 10 2 3".into(),
            "Ldrb 5 0 10".into(),
        ];
        for _ in 0..24 {
            let mut next = || draw(&mut seed);
            let (d, x, y) = (next() % 16, next() % 16, next() % 16);
            text.push(match next() % 14 {
                0 => format!("Add {d} {x} {y}"),
                1 => format!("Mul {d} {x} {y}"),
                2 => format!("Addi {d} {x} {}", next() % 4096),
                3 => format!("Mov {d} {x}"),
                4 => format!("Movz {d} {}", next() % 12),
                5 => format!("Lsli {d} {x} {}", next() % 64),
                6 => format!("Ldrb {d} {x} {y}"),
                7 => format!("Strb {d} {x} {y}"),
                8 => format!("Eor {d} {x} {y}"),
                9 => format!("Add {} 2 3", 10 + next() % 6),
                10 => format!("Add 2 2 {y}"),
                11 => format!("Ldrb {d} 0 10"),
                12 => format!("Strb {d} 0 10"),
                _ => format!("Mov {} 2", 10 + next() % 6),
            });
        }
        for i in 1..16 {
            text.push(format!("Add 0 0 {i}"));
        }
        text.push("Ret".into());
        let before = read(&text).unwrap();
        let mut after = before.clone();
        if values::share(&mut after) {
            successes += 1;
            let serialized = render(&after, false);
            let restored = read(&serialized).unwrap();
            for _ in 0..4 {
                let regs = inputs(&mut seed);
                let bits = draw(&mut seed);
                assert_eq!(
                    run(&before, regs, bits),
                    run(&restored, regs, bits),
                    "{text:?} -> {serialized:?}"
                );
            }
        }
    }
    assert!(successes > 1500, "{successes}");
}

#[test]
fn values_stop_before_join_and_escaping_temporary() {
    for s in [
        "Add 10 2 3; Cmp 1 2; Blo 8; Add 2 2 2; Add 10 2 3; Mov 0 10; Ret",
        "Add 10 2 3; Strb 1 0 10; Add 10 2 3; Cmp 1 10; Mov 0 10; Ret",
        "Add 10 2 3; Strb 1 0 10; Movz 2 4; Add 10 2 3; Ldrb 0 0 10; Ret",
        "Ldrb 10 0 1; Strb 2 0 1; Ldrb 10 0 1; Mov 0 10; Ret",
    ] {
        assert!(!values::share(&mut parse(s)), "{s}");
    }
}

#[test]
fn value_sharing_is_independent_of_loop_and_frame_fusion() {
    let source = indexed(4, true, false, 9);
    let hints = Hints::default();
    for fused in [0, 1, 2] {
        let ordinary = optimize_fused(&source, &hints, Level::Flow, true, false, fused, false);
        let mut flags = Passes {
            fused,
            wide: true,
            ..Default::default()
        };
        assert_eq!(ordinary, optimize_with(&source, &hints, Level::Flow, flags));
        flags.share_values = true;
        let changed = optimize_with(&source, &hints, Level::Flow, flags)
            .unwrap()
            .0;
        assert!(changed.len() < ordinary.as_ref().map_or(source.len(), |p| p.0.len()));
        assert_eq!(changed.iter().filter(|p| p.starts_with("Ldrb ")).count(), 4);
    }
}
