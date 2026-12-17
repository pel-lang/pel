use super::super::narrow;
use super::{draw, inputs, parse, read, render, run};

fn sequence(bits: u32, before: i32, after: i32, source: usize) -> String {
    let half = 1i32 << (bits - 1);
    let mut s = format!("Low 4 {source} {bits}; Movz 5 {half}; Add 4 4 5;");
    for (delta, target) in [(before, 4), (after, 6)] {
        if delta != 0 {
            let op = if delta < 0 { "Subi" } else { "Addi" };
            s += &format!(" {op} {target} {target} {};", delta.abs());
        }
        if target == 4 {
            s += &format!(" Low 4 4 {bits}; Movz 6 1; Lsli 6 6 32; Sub 6 6 5;");
        }
    }
    s + " Addw 2 4 6; Mov 0 2; Ret"
}

#[test]
fn both_widths_preserve_every_residue_and_ignore_high_bits() {
    let mut seed = 811;
    for bits in [8, 16] {
        let code = parse(&sequence(bits, 0, 0, 0));
        let mut out = code.clone();
        assert!(narrow(&mut out));
        let text = render(&out, false);
        assert_eq!(
            text,
            [
                format!("Ext (Bfm 0 0 0 0 0 {})", bits - 1),
                "Ret".to_string()
            ]
        );
        let decoded = read(&text).unwrap();
        assert_eq!(render(&decoded, false), text);
        for value in 0..1u64 << bits {
            let mut reg = inputs(&mut seed);
            reg[0] = (draw(&mut seed) << bits) | value;
            assert_eq!(run(&code, reg, 0), run(&decoded, reg, 0));
        }
    }
}

#[test]
fn word_offsets_respect_position_sign_and_register_aliases() {
    let mut seed = 133;
    for bits in [8, 16] {
        for (pre, post) in [
            (0, -1),
            (1, 0),
            (-1, 0),
            (127, 4095),
            (-33, -4095),
            (0, 4095),
        ] {
            for source in [0, 2, 4, 5, 6, 15] {
                let code = parse(&sequence(bits, pre, post, source));
                let mut out = code.clone();
                assert!(narrow(&mut out));
                let text = render(&out, false);
                assert!(text.len() <= 4);
                let decoded = read(&text).unwrap();
                assert_eq!(render(&decoded, false), text);
                for _ in 0..256 {
                    let reg = inputs(&mut seed);
                    assert_eq!(run(&code, reg, seed), run(&decoded, reg, seed));
                }
            }
        }
    }
}

#[test]
fn suffix_uses_the_correct_definition_and_keeps_obligations() {
    let mut seed = 47;
    for prefix in [
        "Ldrb 0 1 2; ",
        "Strb 0 1 2; ",
        "Mul 0 2 3; ",
        "Add 1 2 3; Add 0 1 1; ",
        "Movz 10 64000; Mov 9 10; ",
    ] {
        let code = parse(&(prefix.to_owned() + &sequence(16, 2, -4, 0)));
        let mut out = code.clone();
        assert!(narrow(&mut out));
        if prefix.starts_with("Movz") {
            assert_eq!(&render(&out, true)[..2], ["Movz 10 64000", "Mov 9 10"]);
        }
        for _ in 0..128 {
            let reg = inputs(&mut seed);
            assert_eq!(run(&code, reg, seed), run(&out, reg, seed));
        }
    }
    for prefix in ["Bne 8; ", "Cbz 1 8; "] {
        let mut code = parse(&(prefix.to_owned() + &sequence(16, 0, 0, 0)));
        let before = render(&code, true);
        assert!(!narrow(&mut code));
        assert_eq!(render(&code, true), before);
    }
}

#[test]
fn reject_unknown_widths_flags_registers_and_truncated_operands() {
    for op in [
        "Ext (Bfm 0 0 0 0 0 8)",
        "Ext (Bfm 0 0 0 0 1 7)",
        "Ext (Bfm 0 0 31 0 0 7)",
        "Ext (Bfm 1 0 0 0 0 7)",
        "Ext (Bfm 0 1 0 0 0 7)",
        "Ext (Bfm 0 0 0 0 0)",
        "Ext (AddI 1 0 0 0 0 1)",
        "Ext (AddI 0 0 1 0 0 1)",
        "Ext (AddI 0 0 0 0 0 4096)",
        "Ext (AddI 0 0 0 0 31 1)",
        "Sxt 0 0 8",
        "Addiw 0 0 1",
        "Subiw 0 0 1",
    ] {
        assert!(read(&[op.into(), "Ret".into()]).is_none(), "{op}");
    }
}

#[test]
fn stores_only_need_the_written_residue() {
    use super::super::stored;
    let mut seed = 79;
    for (bits, store) in [
        (8, "Strb 2 0 3"),
        (16, "Ext (Ldsr 1 0 2 0 3 3 0)"),
        (16, "Ext (Dp1 0 1 7 2); Ext (Ldsr 1 0 7 0 3 3 0)"),
    ] {
        for before in [0, 1, -1, 40] {
            for after in [-before, 1] {
                let expr = sequence(bits, before, after, 1);
                let start = expr.strip_suffix("; Mov 0 2; Ret").unwrap();
                let code = parse(&format!("{start}; {store}; Addi 0 3 8; Ret"));
                let mut out = code.clone();
                let ok = stored(&mut out);
                assert_eq!(ok, before + after == 0);
                if ok {
                    assert!(out.len() <= 4);
                }
                for _ in 0..256 {
                    let reg = inputs(&mut seed);
                    assert_eq!(run(&code, reg, seed), run(&out, reg, seed));
                }
            }
        }
    }
    for text in [
        "Low 4 1 8; Movz 1 0; Strb 4 0 2; Ret",
        "Low 4 1 8; Ext (Ldsr 1 0 4 0 2 3 0); Ret",
        "Low 4 1 16; Ext (Dp1 0 1 5 4); Ext (Ldsr 1 0 5 0 5 3 0); Ret",
        "Low 4 1 16; Ext (Dp1 0 1 5 4); Ext (Ldsr 1 0 5 0 2 3 0); Mov 0 5; Ret",
        "Low 4 1 8; Movz 10 64000; Mov 9 10; Strb 4 0 2; Ret",
        "Low 4 1 8; Cbz 3 8; Movz 1 0; Strb 4 0 2; Ret",
    ] {
        let mut code = parse(text);
        assert!(!stored(&mut code), "{text}");
    }
}

#[test]
fn returning_a_word_only_eliminates_redundant_truncation() {
    use super::super::truncated;
    let mut seed = 137;
    for (part, ok) in [
        ("Ldrb 2 0 1", true),
        ("Ext (Ldsr 2 1 2 0 1 3 0)", true),
        ("Ext (Ldsr 3 1 2 0 1 3 0)", false),
        ("Ext (Dp1 0 2 2 3)", true),
        ("Ext (Dp1 1 3 2 3)", false),
        ("Ext (Ldsr 2 1 3 0 1 3 0)", false),
        ("Ext (Ldsr 2 0 2 0 1 3 0)", false),
        ("Cbz 1 8; Ldrb 2 0 1", false),
    ] {
        let code = parse(&format!("{part}; Low 0 2 32; Ret"));
        let mut out = code.clone();
        assert_eq!(truncated(&mut out), ok);
        for _ in 0..512 {
            let reg = inputs(&mut seed);
            assert_eq!(run(&code, reg, seed), run(&out, reg, seed));
        }
    }
}

#[test]
fn signed_loads_require_the_proved_span_and_preserve_live_registers() {
    use super::super::signed_load;
    use crate::{Offset, ReadSpan};
    let mut seed = 9927;
    for (width, load, bit) in [
        (1, "Ldrb 10 0 10", 7),
        (2, "Ext (Ldsr 1 1 10 0 10 3 0)", 15),
    ] {
        let start = Offset {
            constant: 3,
            coefficients: [0, 0, 1, 0, 0, 0, 0, 0],
        };
        let span = ReadSpan {
            base: 0,
            start,
            bytes: width,
        };
        let prefix = format!("Addi 10 2 3; {load}");
        let text = format!("{prefix}; Ext (Bfm 0 0 0 10 0 {bit}); Ret");
        let original = parse(&text);
        let mut code = original.clone();
        assert!(signed_load(&mut code, span));
        let out = render(&code, false);
        assert_eq!(out[1], format!("Ext (Ldsr {} 3 0 0 10 3 0)", width - 1));
        let roundtrip = read(&out).unwrap();
        for x in 0..1u64 << (width * 8) {
            let reg = inputs(&mut seed);
            let load = |addr: u64| {
                let index = addr
                    .wrapping_sub(reg[0])
                    .wrapping_sub(reg[2])
                    .wrapping_sub(3);
                (x >> (8 * index)) as u8
            };
            let a = super::run_memory(&original, reg, x, load);
            let b = super::run_memory(&roundtrip, reg, x, load);
            assert_eq!(a, b);
        }
        for other in [
            ReadSpan { base: 1, ..span },
            ReadSpan {
                bytes: 3 - width,
                ..span
            },
            ReadSpan {
                start: Offset {
                    constant: 2,
                    ..start
                },
                ..span
            },
        ] {
            assert!(!signed_load(&mut original.clone(), other));
        }
        for bad in [
            text.replace("Ret", "Add 0 0 10; Ret"),
            text.replace("10 2 3", "10 1 3"),
            text.replace("10 2 3", "10 2 2"),
            text.replace("10 0 10", "10 1 10"),
            text.replace(&format!("0 {bit})"), &format!("0 {})", 22 - bit)),
            format!("Cbz 3 8; {text}"),
        ] {
            assert!(!signed_load(&mut parse(&bad), span), "{bad}");
        }
    }
    for invalid in [
        "Ldsr 2 3 0 0 10 3 0",
        "Ldsr 0 3 0 0 10 2 0",
        "Ldsr 1 3 0 0 10 3 1",
        "Ldsr 0 3 0 31 10 3 0",
    ] {
        assert!(read(&[format!("Ext ({invalid})"), "Ret".to_owned()]).is_none());
    }
}
