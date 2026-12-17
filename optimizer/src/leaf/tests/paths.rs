use super::{draw, inputs, parse, render, run, Ins};
use crate::{bounds, choice, Bound};

fn span(register: usize, min: u64, max: u64) -> Bound {
    Bound {
        register,
        min,
        max,
        below: 0,
    }
}

fn refine(text: &str, limits: &[Bound]) -> Vec<Ins> {
    let mut out = parse(text);
    bounds::simplify(&mut out, limits, &[]);
    parse(&render(&out, false).join("; "))
}

fn ops(code: &[Ins]) -> Vec<&str> {
    code.iter().map(|s| s.op.as_str()).collect()
}

fn check(text: &str, limits: &[Bound], seed: &mut u64) {
    let old = parse(text);
    let out = refine(text, limits);
    let mut selected = out.clone();
    choice::conditional_return(&mut selected, 0);
    let selected = parse(&render(&selected, false).join("; "));
    for j in 0..192 {
        let mut regs = inputs(seed);
        for &Bound {
            register: r,
            min,
            max,
            ..
        } in limits
        {
            if regs[r] < min || regs[r] > max {
                regs[r] = match (j >> r) % 3 {
                    0 => min,
                    1 => max,
                    _ => min + draw(seed) % (max - min + 1),
                };
            }
        }
        if limits
            .iter()
            .any(|q| (0..8).any(|b| q.below & (1 << b) != 0 && regs[q.register] >= regs[b]))
        {
            continue;
        }
        let flags = draw(seed);
        let expected = run(&old, regs, flags);
        for code in [&out, &selected] {
            assert_eq!(
                run(code, regs, flags),
                expected,
                "{text} {:?} {regs:?} {flags} {limits:?}",
                render(code, false)
            );
        }
    }
}

#[test]
fn conditional_ranges_obey_strictness_and_kill_writes() {
    let mut seed = 859821;
    for (text, limit, removed) in [
        (
            "Cmp 0 1; Bhs 12; Low 0 0 8; Branch 8; Movz 0 0; Ret",
            256,
            true,
        ),
        (
            "Cmp 0 1; Bhs 12; Low 0 0 8; Branch 8; Movz 0 0; Ret",
            257,
            false,
        ),
        ("Cmp 1 0; Blo 8; Low 0 0 8; Ret", 255, true),
        ("Cmp 1 0; Blo 8; Low 0 0 8; Ret", 256, false),
        ("Cmp 0 1; Bne 8; Low 0 0 8; Ret", 255, true),
        ("Cmp 0 1; Bne 8; Low 0 0 8; Ret", 256, false),
        ("Cmp 0 1; Bhs 12; Mov 0 2; Low 0 0 8; Ret", 256, false),
        ("Cmp 0 1; Mov 0 2; Bhs 8; Low 0 0 8; Ret", 256, false),
        ("Cbz 2 8; Cmp 0 1; Bhs 8; Low 0 0 8; Ret", 256, false),
        ("Cmp 0 1; Bhs 8; Mov 3 0; Low 0 0 8; Ret", 256, false),
        ("Cmp 0 1; Bhs 12; Mov 3 0; Low 0 3 8; Ret", 256, true),
    ] {
        let facts = [span(1, 0, limit)];
        let code = refine(text, &facts);
        assert_eq!(!ops(&code).contains(&"Low"), removed, "{text} {limit}");
        check(text, &facts, &mut seed);
    }
    let facts = [Bound {
        below: 4,
        ..span(1, 0, u64::MAX)
    }];
    for (test, simplified) in [
        ("Cmp 0 1; Bhs 8", true),
        ("Cmp 1 0; Blo 8", true),
        ("Cmp 0 2; Bhs 8", true),
        ("Cmp 2 0; Blo 8", false),
        ("Cmp 1 2; Bhs 8", false),
        ("Cmp 1 0; Bhs 8", false),
        ("Cmp 0 1; Bhs 12; Mov 2 3", false),
    ] {
        let text = format!("{test}; Udiv 0 0 2; Ret");
        assert_eq!(
            !ops(&refine(&text, &facts)).contains(&"Udiv"),
            simplified,
            "{text}"
        );
        check(&text, &facts, &mut seed);
    }
}

#[test]
fn unreachable_arms_do_not_remove_live_flags_or_other_entries() {
    let mut seed = 0xc039e;
    let facts = [span(0, 0, 255), span(1, 256, u64::MAX)];
    for (text, remain) in [
        ("Cmp 0 1; Bhs 8; Addi 0 0 3; Ret", vec!["Addi", "Ret"]),
        ("Cmp 0 1; Blo 8; Strb 0 1 2; Ret", vec!["Ret"]),
        (
            "Cmp 0 1; Bhs 8; Strb 0 1 2; CsetLo 0; Ret",
            vec!["Cmp", "Strb", "CsetLo", "Ret"],
        ),
        (
            "Cmp 0 1; Bne 8; Strb 0 1 2; CsetEq 0; Ret",
            vec!["Cmp", "CsetEq", "Ret"],
        ),
        (
            "Cmp 0 1; Ext (Bcond 0 8); Addi 0 0 3; Ret",
            vec!["Addi", "Ret"],
        ),
        ("Cbz 1 8; Mov 0 1; Ret", vec!["Mov", "Ret"]),
        (
            "Cbz 2 12; Cmp 0 1; Blo 8; Strb 0 1 2; Ret",
            vec!["Cbz", "Branch", "Strb", "Ret"],
        ),
        (
            "Cbz 2 8; Cmp 0 1; Blo 8; Strb 0 1 2; Ret",
            vec!["Cbz", "Cmp", "Blo", "Strb", "Ret"],
        ),
        (
            "Cmp 0 1; Bhs 8; Mov 0 1; Ext (Csel 1 0 0 0 31 2 2); Ret",
            vec!["Cmp", "Mov", "Csel", "Ret"],
        ),
    ] {
        assert_eq!(ops(&refine(text, &facts)), remain, "{text}");
        check(text, &facts, &mut seed);
    }
    for text in [
        "Cmp 0 1; Blo 8; Blr 29; Ret",
        "Cmp 0 1; Blo 8; Ldrx 4 0; Ret",
        "Cmp 0 1; Bhs 8; Ret",
        "Cmp 0 1; Blo 8; Adr 3 8; Ret",
        "Cmp 0 1; Bhs 0; Ret",
    ] {
        let mut out = parse(text);
        let calls = vec![None; text.matches("Blr").count()];
        assert!(!bounds::simplify(&mut out, &facts, &calls), "{text}");
    }
}

#[test]
fn select_uses_zero_register_and_protects_inputs_and_live_registers() {
    let mut seed = 1837463;
    for test in ["Blo", "Bhs", "Bne", "Ext (Bcond 0"] {
        let offset = if test.starts_with("Ext") { "12)" } else { "12" };
        for left in ["Movz 3 0", "Mov 3 10", "Movz 3 1", "Ext (Movw 1 0 3 3 15)"] {
            for right in ["Mov 3 11", "Movz 3 17", "Movz 3 0", "Ext (Movw 0 0 3 1 0)"] {
                let text =
                    format!("Cmp 12 13; {test} {offset}; {left}; Branch 8; {right}; Mov 0 3; Ret");
                let mut out = parse(&text);
                assert!(choice::conditional_return(&mut out, 0), "{text}");
                assert!(out
                    .iter()
                    .take(out.len() - 3)
                    .all(|i| !(12..=13).contains(&i.a[0])));
                assert!(!choice::conditional_return(&mut parse(&text), 1 << 3));
                check(&text, &[], &mut seed);
            }
        }
    }
    for text in [
        "Cmp 0 1; Blo 12; Movz 3 0; Branch 8; Ldrb 3 1 2; Mov 0 3; Ret",
        "Cmp 0 1; Bhs 12; Strb 3 0 1; Branch 8; Mov 3 0; Mov 0 3; Ret",
        "Cmp 0 1; Blo 8; Mov 3 0; Branch 8; Mov 3 1; Mov 0 3; Ret",
        "Cmp 0 1; Blo 12; Mov 3 0; Branch 8; Mov 3 1; Mov 0 2; Ret",
        "Cmp 0 1; Blo 12; Movz 3 8; Branch 8; Movz 3 2; Mov 0 3; Ret",
    ] {
        assert!(
            !choice::conditional_return(&mut parse(text), 0xfc00),
            "{text}"
        );
    }
}

#[test]
fn arithmetic_arms_do_not_capture_temporaries_or_touch_memory() {
    let mut seed = 301117;
    for prefix in ["", "Movz 12 8; "] {
        for left in ["Add 3 10 1", "Sub 3 11 10", "Addi 3 1 4", "Low 3 10 8"] {
            for right in ["Lsr8 3 11", "Mov 3 10", "Orr 3 11 12", "Subi 3 12 3"] {
                let text =
                    format!("{prefix}Cmp 13 12; Bne 12; {left}; Branch 8; {right}; Mov 0 3; Ret");
                let mut code = parse(&text);
                let used = code.iter().flat_map(Ins::uses).collect::<Vec<_>>();
                assert!(choice::conditional_return(&mut code, 0));
                let n = code.len();
                assert!(code[..n - 3]
                    .iter()
                    .all(|s| s.op == "Movz" || !used.contains(&s.a[0])));
                check(&text, &[], &mut seed);
            }
        }
    }
    for op in [
        "Ldrb 3 4 5",
        "Udiv 3 0 1",
        "Strb 3 4 5",
        "Cmp 3 7",
        "Mov 3 16",
        "Sub 3 11 16",
    ] {
        let mut code = parse(&format!(
            "Cmp 0 1; Blo 12; {op}; Branch 8; Movz 3 0; Mov 0 3; Ret"
        ));
        assert!(!choice::conditional_return(&mut code, 0));
    }
}

#[test]
fn forward_paths_preserve_results_flags_and_observable_memory() {
    let mut seed = 0x480b_dc33_ef01_85f8;
    for _ in 0..2400 {
        let n = 8 + draw(&mut seed) % 34;
        let mut code = Vec::new();
        for i in 0..n {
            let a = draw(&mut seed) % 6;
            let b = draw(&mut seed) % 6;
            let c = draw(&mut seed) % 6;
            let t = (1 + draw(&mut seed) % (n - i)) * 4;
            let k = [0, 1, 8, 254, 255, 256, 257, 4095][(draw(&mut seed) % 8) as usize];
            code.push(match draw(&mut seed) % 32 {
                0..=1 => format!("Movz {a} {k}"),
                2..=3 => format!("Mov {a} {b}"),
                4..=6 => format!("Low {a} {b} 8"),
                7 => format!("Lsr8 {a} {b}"),
                8 => format!("Add {a} {b} {c}"),
                9 => format!("Addi {a} {b} {k}"),
                10..=11 => format!("Sub {a} {b} {c}"),
                12..=13 => format!("Udiv {a} {b} {c}"),
                14 => format!("Ldrb {a} {b} {c}"),
                15 => format!("Strb {a} {b} {c}"),
                16 => format!("CsetLo {a}"),
                17 => format!("CsetEq {a}"),
                18 => format!("Ext (Csel 1 0 0 {a} {b} {c} 2)"),
                19 => format!("Cbz {a} {t}"),
                20 => format!("Branch {t}"),
                21..=23 => format!("Bhs {t}"),
                24..=25 => format!("Blo {t}"),
                26 => format!("Bne {t}"),
                27 => format!("Ext (Bcond 0 {t})"),
                _ => format!("Cmp {a} {b}"),
            });
        }
        code.push("Ret".to_owned());
        let limits = [
            Bound {
                below: (draw(&mut seed) as u16 & 1) << 1,
                ..span(0, 0, 256)
            },
            span(1, 1, 257),
            span(2, 256, u64::MAX),
            span(3, 0, 0),
            span(4, u64::MAX - 255, u64::MAX),
        ];
        check(&code.join("; "), &limits, &mut seed);
    }
}

#[test]
fn increments_are_conditional_wrapping_and_distinct_from_cset_aliases() {
    let mut seed = 199613;
    for test in ["Bhs 12", "Blo 12", "Bne 12", "Ext (Bcond 0 12)"] {
        for (yes, no) in [
            ("Addi 3 0 1", "Mov 3 1"),
            ("Mov 3 0", "Addi 3 1 1"),
            ("Addi 3 0 1", "Addi 3 1 1"),
            ("Movz 3 0", "Movz 3 1"),
            ("Movz 3 1", "Movz 3 0"),
            ("Addi 3 0 1", "Movz 3 0"),
            ("Movz 3 1", "Movz 3 1"),
        ] {
            let text = format!("Cmp 0 1; {test}; {yes}; Branch 8; {no}; Mov 0 3; Ret");
            let mut out = parse(&text);
            assert!(choice::conditional_return(&mut out, 0));
            assert!(matches!(
                out[out.len() - 2].op.as_str(),
                "Csinc" | "CsetEq" | "CsetLo"
            ));
            check(&text, &[], &mut seed);
        }
    }
    for cc in 0..=3 {
        for i in 0..32 {
            for j in 0..32 {
                let text = format!("Ext (Csel 1 0 1 0 {i} {j} {cc})");
                let result = super::read(std::slice::from_ref(&text));
                if i == 31 && j == 31 && matches!(cc, 1 | 2) {
                    assert!(result.is_none());
                } else {
                    assert_eq!(render(&result.unwrap(), false), [text]);
                }
            }
        }
    }
}
