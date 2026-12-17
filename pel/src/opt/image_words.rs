use super::encode;

#[test]
fn extensions_reject_noncanonical_shapes_and_out_of_range_fields() {
    for input in [
        "Low 1 0 0",
        "Low 1 0 65",
        "Lsli 1 2 0",
        "Lsri 1 2 64",
        "Addw 0 31 1",
        "Ext (Movw 1 1 0 0 1)",
        "Ext (Movw 0 2 19 2 0)",
        "Ext (Movw 1 2 2 4 0)",
        "Ext (Movw 1 0 2 3 65536)",
        "Ext (Movw 1 2 21 1 00)",
        "Ext (Bcond 0 5)",
        "Ext (Bcond 0 1048576)",
        "Ext (Bcond 0 0) ",
        "Ext (Bcond 0 -4)",
        "Ext (Bcond  0 4)",
        "Ext (Dp3 1 0 0 0 0 0 31)",
        "Ext (Csel 1 0 1 31 31 31 0)",
        "Ext (Csel 1 0 2 1 31 31 0)",
        "Ext (Csel 1 0 0 1 31 31 15)",
        "Ext (AddI 0 0 0 1 2 4096)",
        "Ext (AddR 1 0 0 0 1 2 3 64)",
        "Ext (AddR 1 0 0 0 1 2 3 4 0)",
        "Ext (Bfm 0 0 1 2 0 8)",
        "Ext (Dp1 0 3 0 0)",
        "Ext (LogI 1 1 0 31 0 0 49)",
        "Ext (Ldst 2 0 1 2 0 7)",
        "Ext (Ldst 3 1 1 2 0 32768)",
        "Ext (Ldsr 2 3 1 2 3 3 0)",
        "Ext (Ldsr 3 0 1 2 3 3 2)",
        "Ext (Ldsr 3 1 1 2 3 0 1)",
        "Ext (Ldp 2 1 2 2 3 0 0)",
        "Ext (Ldp 2 1 2 3 31 0 0)",
    ] {
        assert_eq!(encode(input), None, "{input}");
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn optimizer_extensions_agree_with_the_target_assembler() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let mut assembly = Vec::new();
    let mut cases = Vec::new();
    let mut add = |case: String, asm: String| {
        writeln!(assembly, "{asm}").unwrap();
        cases.push(case);
    };
    for d in 0..31 {
        let n = (d + 13) % 31;
        let m = (d + 21) % 31;
        let a = (d + 9) % 31;
        for (sf, reg) in [(0, "w"), (1, "x")] {
            for (op, mnemonic) in [(0, "movn"), (2, "movz")] {
                for hw in 0..2 << sf {
                    for v in [0, 1, 0x3d7b, 65535] {
                        add(format!("Ext (Movw {sf} {op} {d} {hw} {v})"), format!("{mnemonic} {reg}{d}, #{v}, lsl #{}", 16 * hw));
                    }
                }
            }
        }
        add(format!("Addw {d} {n} {m}"), format!("add w{d}, w{n}, w{m}"));
        add(format!("Ext (Dp3 1 0 0 {d} {n} {m} {a})"), format!("madd x{d}, x{n}, x{m}, x{a}"));
        add(format!("Ext (LogI 1 1 {d} 31 0 0 48)"), format!("orr x{d}, xzr, #0x0101010101010101"));
        for k in 0..64 {
            add(format!("Low {d} {n} {}", k + 1), format!("ubfm x{d}, x{n}, #0, #{k}"));
            add(format!("Lsri {d} {n} {k}"), format!("lsr x{d}, x{n}, #{k}"));
            if k != 0 {
                add(format!("Lsli {d} {n} {k}"), format!("lsl x{d}, x{n}, #{k}"));
            }
            for (sub, op) in [(0, "add"), (1, "sub")] {
                add(format!("Ext (AddR 1 {sub} 0 0 {d} {n} {m} {k})"), format!("{op} x{d}, x{n}, x{m}, lsl #{k}"));
            }
        }
        for (sub, op) in [(0, "add"), (1, "sub")] {
            for imm in [0, 1, 666, 4095] {
                add(format!("Ext (AddI 0 {sub} 0 {d} {n} {imm})"), format!("{op} w{d}, w{n}, #{imm}"));
            }
        }
        for (last, op) in [(7, "sxtb"), (15, "sxth")] {
            add(format!("Ext (Bfm 0 0 {d} {n} 0 {last})"), format!("{op} w{d}, w{n}"));
        }
        for (sf, kind, rev, r) in [(0, 1, "rev16", "w"), (0, 2, "rev", "w"), (1, 3, "rev", "x")] {
            add(format!("Ext (Dp1 {sf} {kind} {d} {n})"), format!("{rev} {r}{d}, {r}{n}"));
        }
        for (c, cond) in ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le"].iter().enumerate() {
            add(format!("Ext (Csel 1 0 0 {d} {n} {m} {c})"), format!("csel x{d}, x{n}, x{m}, {cond}"));
            add(format!("Ext (Csel 1 0 1 {d} {n} 31 {c})"), format!("csinc x{d}, x{n}, xzr, {cond}"));
        }
        for (load, op, pair) in [(0, "str", "stp"), (1, "ldr", "ldp")] {
            add(format!("Ext (Ldp 2 {load} {d} {m} {n} 0 0)"), format!("{pair} x{d}, x{m}, [x{n}]"));
            for (size, suffix, reg) in [(0, "b", "w"), (1, "h", "w"), (2, "", "w"), (3, "", "x")] {
                for offset in [0, 1, 15, 4095].map(|v| v << size) {
                    add(format!("Ext (Ldst {size} {load} {d} {n} 0 {offset})"), format!("{op}{suffix} {reg}{d}, [x{n}, #{offset}]"));
                }
                for (scaled, shift) in [(0, String::new()), (1, format!(", lsl #{size}"))] {
                    add(format!("Ext (Ldsr {size} {load} {d} {n} {m} 3 {scaled})"), format!("{op}{suffix} {reg}{d}, [x{n}, x{m}{shift}]"));
                    if load == 1 && size < 2 {
                        add(format!("Ext (Ldsr {size} 3 {d} {n} {m} 3 {scaled})"), format!("ldrs{suffix} w{d}, [x{n}, x{m}{shift}]"));
                    }
                }
            }
        }
    }
    for offset in [-1048576i64, -4, 0, 4, 1048572] {
        add(format!("Ext (Bcond 0 {})", offset as u64), format!("b.eq #{offset}"));
    }
    let dir = std::env::temp_dir().join(format!("pel-image-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let obj = dir.join("probe.o");
    let mut child = Command::new("cc").args(["-arch", "arm64", "-c", "-x", "assembler", "-", "-o"])
        .arg(&obj).stdin(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(&assembly).unwrap();
    assert!(child.wait().unwrap().success());
    let output = Command::new("otool").arg("-t").arg(&obj).output().unwrap();
    std::fs::remove_file(obj).unwrap();
    std::fs::remove_dir(dir).unwrap();
    assert!(output.status.success());
    let text = String::from_utf8(output.stdout).unwrap();
    let words: Vec<_> = text.lines().filter(|row| row.starts_with("0000")).flat_map(|s| s.split_whitespace().skip(1)).collect();
    assert_eq!(cases.len(), words.len());
    for (src, word) in cases.iter().zip(words) {
        assert_eq!(encode(src), Some(u32::from_str_radix(word, 16).unwrap()), "{src}");
    }
}
