use std::fmt::Write;

fn decimal(s: &str) -> Option<&str> {
    (!s.is_empty() && s.as_bytes()[0].is_ascii_digit() && (s == "0" || !s.starts_with('0')))
        .then_some(s)
}

fn field(s: &str, bits: u32) -> Option<u32> {
    let value = decimal(s)?.parse::<u32>().ok()?;
    (value < (1 << bits)).then_some(value)
}

fn displacement(s: &str, bits: u32) -> Option<u32> {
    let offset = decimal(s)?.parse::<u64>().ok()? as i64;
    let words = offset / 4;
    let range = 1i64 << (bits - 1);
    (offset % 4 == 0 && (-range..range).contains(&words))
        .then_some(words as u32 & ((1 << bits) - 1))
}

fn extended(text: &str) -> Option<u32> {
    let raw = text.strip_prefix("Ext (")?.strip_suffix(')')?;
    let args = raw.split(' ').take(10).collect::<Vec<_>>();
    let reg = |s: &str| field(s, 5).filter(|r| *r < 31);
    let pair = |d, n| Some(reg(d)? | (reg(n)? << 5));
    Some(match args.as_slice() {
        ["Movw", sf, op @ ("0" | "2"), d, half, value] => {
            let width = field(sf, 1)?;
            let hw = field(half, width + 1)?;
            0x1280_0000 | (width << 31) | (field(op, 2)? << 29) | (hw << 21)
                | (field(value, 16)? << 5) | reg(d)?
        }
        ["Bcond", "0", bytes] => 0x5400_0000 | (displacement(bytes, 19)? << 5),
        ["Dp3", "1", "0", "0", d, n, m, a] => {
            0x9b00_0000 | pair(d, n)? | (reg(a)? << 10) | (reg(m)? << 16)
        }
        ["Csel", "1", "0", inc, d, n, m, c] => {
            let cond = field(c, 4).filter(|c| *c < 14)?;
            0x9a80_0000 | reg(d)? | (field(n, 5)? << 5) | (field(inc, 1)? << 10)
                | (cond << 12) | (field(m, 5)? << 16)
        }
        ["AddI", "0", sub, "0", d, n, k] => {
            0x1100_0000 | (field(sub, 1)? << 30) | pair(d, n)? | (field(k, 12)? << 10)
        }
        ["AddR", "1", sub, "0", "0", d, n, m, k] => {
            0x8b00_0000 | (field(sub, 1)? << 30) | pair(d, n)? | (reg(m)? << 16) | (field(k, 6)? << 10)
        }
        ["Bfm", "0", "0", d, n, "0", last @ ("7" | "15")] => {
            0x1300_0000 | pair(d, n)? | (field(last, 5)? << 10)
        }
        ["Dp1", sf, kind, d, n] => {
            let op = match (*sf, *kind) {
                ("0", "1") => 0x5ac0_0400,
                ("0", "2") => 0x5ac0_0800,
                ("1", "3") => 0xdac0_0c00,
                _ => return None,
            };
            op | pair(d, n)?
        }
        ["LogI", "1", "1", d, "31", "0", "0", "48"] => 0xb200_c3e0 | reg(d)?,
        ["Ldst", size, load, t, b, "0", bytes] => {
            let size = field(size, 2)?;
            let bytes = field(bytes, size + 12)?;
            if bytes % (1 << size) != 0 {
                return None;
            }
            0x3900_0000 | (size << 30) | (field(load, 1)? << 22) | ((bytes >> size) << 10) | pair(t, b)?
        }
        ["Ldsr", size, op, t, b, x, "3", scale] => {
            let size = field(size, 2)?;
            let op = field(op, 2)?;
            if op > 1 && !(op == 3 && size <= 1) {
                return None;
            }
            0x3820_6800 | (size << 30) | (op << 22) | (reg(x)? << 16)
                | (field(scale, 1)? << 12) | pair(t, b)?
        }
        ["Ldp", "2", load, t, u, b, "0", "0"] => {
            if load == &"1" && t == u {
                return None;
            }
            0xa900_0000 | (field(load, 1)? << 22) | pair(t, b)? | (reg(u)? << 10)
        }
        _ => return None,
    })
}

pub(crate) fn encode(text: &str) -> Option<u32> {
    let reg = |s: &str| field(s, 5).filter(|r| *r < 31);
    let mut parts = text.split(' ');
    let op = parts.next()?;
    let mut arg = || parts.next();
    let bits = match op {
        "Ret" => 0xd65f_03c0,
        "Ext" => return extended(text),
        "Low" | "Lsli" | "Lsri" => {
            let regs = reg(arg()?)? | (reg(arg()?)? << 5);
            let k = field(arg()?, 7)?;
            let (r, s) = match op {
                "Low" if (1..=64).contains(&k) => (0, k - 1),
                "Lsli" if (1..64).contains(&k) => (64 - k, 63 - k),
                "Lsri" if k < 64 => (k, 63),
                _ => return None,
            };
            0xd340_0000 | (r << 16) | (s << 10) | regs
        }
        "Movz" => 0xd280_0000 | reg(arg()?)? | (field(arg()?, 16)? << 5),
        "Mov" => 0xaa00_03e0 | reg(arg()?)? | (reg(arg()?)? << 16),
        "Lsr8" => 0xd348_fc00 | reg(arg()?)? | (reg(arg()?)? << 5),
        "Cmp" => 0xeb00_001f | (reg(arg()?)? << 5) | (reg(arg()?)? << 16),
        "CsetEq" => 0x9a9f_17e0 | reg(arg()?)?,
        "CsetLo" => 0x9a9f_27e0 | reg(arg()?)?,
        "Blr" => 0xd63f_0000 | (reg(arg()?)? << 5),
        "Cbz" | "Adr" => {
            let base = if op == "Cbz" {
                0xb400_0000
            } else {
                0x1000_0000
            };
            base | reg(arg()?)? | (displacement(arg()?, 19)? << 5)
        }
        "Branch" => 0x1400_0000 | displacement(arg()?, 26)?,
        "Bne" | "Blo" | "Bhs" => {
            let cond = match op {
                "Bne" => 1,
                "Bhs" => 2,
                _ => 3,
            };
            0x5400_0000 | cond | (displacement(arg()?, 19)? << 5)
        }
        "Subsp" | "Addsp" => {
            let base = if op == "Subsp" {
                0xd100_03ff
            } else {
                0x9100_03ff
            };
            base | (field(arg()?, 12)? << 10)
        }
        "Spadd" => 0x9100_03e0 | reg(arg()?)? | (field(arg()?, 12)? << 10),
        "Strx" | "Ldrx" => {
            let base = if op == "Strx" {
                0xf900_03e0
            } else {
                0xf940_03e0
            };
            let dest = reg(arg()?)?;
            let offset = field(arg()?, 15)?;
            if offset % 8 != 0 {
                return None;
            }
            base | dest | (offset << 7)
        }
        "Subi" | "Addi" => {
            let base = if op == "Subi" {
                0xd100_0000
            } else {
                0x9100_0000
            };
            base | reg(arg()?)? | (reg(arg()?)? << 5) | (field(arg()?, 12)? << 10)
        }
        _ => {
            let base = match op {
                "Add" => 0x8b00_0000,
                "Addw" => 0x0b00_0000,
                "Sub" => 0xcb00_0000,
                "Mul" => 0x9b00_7c00,
                "Udiv" => 0x9ac0_0800,
                "Andx" => 0x8a00_0000,
                "Orr" => 0xaa00_0000,
                "Eor" => 0xca00_0000,
                "Ldrb" => 0x3860_6800,
                "Strb" => 0x3820_6800,
                "Ldrq" => 0xf860_7800,
                "Strq" => 0xf820_7800,
                _ => return None,
            };
            base | reg(arg()?)? | (reg(arg()?)? << 5) | (reg(arg()?)? << 16)
        }
    };
    parts.next().is_none().then_some(bits)
}

pub(crate) fn propose(name: &str, theory: &str) -> Option<String> {
    let unit = format!("pel_{name}");
    let (_, rest) = theory.split_once(&format!("define {unit}_code = "))?;
    let (ops, _) = rest.split_once(";\n")?;
    if ops.len() > 1 << 20 || ops.matches("Cons ").take(4097).count() > 4096 {
        return None;
    }
    let list = crate::caller::instrs(ops);
    if list.is_empty() || super::term(&list) != ops {
        return None;
    }
    let marker = format!("compute {unit}_machine = assemble {unit}_code [");
    let (start, tail) = theory.split_once(&marker)?;
    let (_, end) = tail.split_once("];\n")?;
    if !end.contains(&format!("theorem {unit}_installed:")) || !end.contains("apply load_word") {
        return None;
    }
    let mut proposal = String::with_capacity(theory.len() + 48 * list.len());
    write!(proposal, "{start}define {unit}_machine = ").ok()?;
    for ins in &list {
        for byte in encode(ins)?.to_le_bytes() {
            write!(proposal, "Byte {byte} (").ok()?;
        }
    }
    write!(proposal, "End{};\n{end}", ")".repeat(4 * list.len())).ok()?;
    Some(proposal)
}

pub(crate) fn loading(name: &str, theory: &str, previous: &str) -> Option<(String, String)> {
    let unit = format!("pel_{name}");
    let (_, rest) = theory.split_once(&format!("define {unit}_code = "))?;
    let (ops, _) = rest.split_once(";\n")?;
    let mut list = crate::caller::instrs(ops);
    if !(256..=4096).contains(&list.len()) || super::term(&list) != ops {
        return None;
    }
    let header = format!("print {unit}_code = ");
    let mut rows = previous.lines().filter_map(|s| s.strip_prefix(&header));
    let old = rows.next()?;
    if rows.next().is_some() || old.matches("Cons ").count() != list.len() {
        return None;
    }
    let mut bytes = String::new();
    let mut vars = String::new();
    let mut reqs = String::new();
    let mut count = 0;
    for (k, (new, before)) in list.iter_mut().zip(crate::caller::instrs(old)).enumerate() {
        if new == &before {
            for byte in encode(new)?.to_le_bytes() {
                write!(bytes, "Byte {byte} (").ok()?;
            }
            continue;
        }
        count += 1;
        if count > 4 {
            return None;
        }
        *new = format!("i{k}");
        write!(bytes, "Byte a{k} (Byte b{k} (Byte c{k} (Byte d{k} (").ok()?;
        write!(vars, " i{k} a{k} b{k} c{k} d{k}").ok()?;
        write!(reqs, "decode (word a{k} b{k} c{k} d{k}) = i{k} ==> ").ok()?;
    }
    if count == 0 {
        return None;
    }
    let (start, proof) = theory.split_once(&format!("theorem {unit}_installed: "))?;
    let (claim, proof) = proof.split_once("\nproof\n")?;
    let (unfold, proof) = proof.split_once("  repeat {")?;
    let (load, end) = proof.split_once("\nqed")?;
    if !claim.contains(&format!("loaded {unit}_machine mem p ==> installed {unit}_code "))
        || !load.contains(crate::lower::DECODE) || !load.contains("apply load_nil") {
        return None;
    }
    let commands = super::term(&list);
    let bytes = format!("{bytes}End{}", ")".repeat(4 * list.len()));
    let statement = claim
        .replace(&format!("{unit}_machine"), &format!("({bytes})"))
        .replace(&format!("{unit}_code"), &format!("({commands})"));
    let intro = "intro1; ".repeat(6 * count);
    let load = load.replacen("apply load_word { ", "apply load_word { assumption | ", 1);
    let lemma = format!(
        "theorem {unit}_loading: !{}. {reqs}{statement}\nproof\n  {intro}\n  repeat {{{load}\nqed\n",
        vars.trim_start()
    );
    let proof = format!(
        "{start}theorem {unit}_installed: {claim}\nproof\n{unfold}  apply {unit}_loading >> compute [decode_def, reg_def, sext_def, word_def]\nqed{end}"
    );
    Some((lemma, proof))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(list: &[String]) -> (String, String) {
        let ops = super::super::term(list);
        let decode = crate::lower::DECODE;
        let text = format!(
            "define pel_f_code = {ops};\ncompute pel_f_machine = assemble pel_f_code [pel_f_code_def];\n\
             theorem pel_f_installed: !mem p.\n  aligned p /\\ loaded pel_f_machine mem p ==> installed pel_f_code (fetch mem) p\n\
             proof\n  unfold [pel_f_machine_def, pel_f_code_def]\n  repeat {{\n    {decode}\n  }}\n  \
             intro; apply load_nil >> assumption\nqed\nprint pel_f_code;\n"
        );
        (propose("f", &text).unwrap(), format!("print pel_f_code = {ops}\n"))
    }

    #[test]
    fn load_lemma_quantifies_only_the_changed_words() {
        let mut ops = vec!["Ret".to_string(); 256];
        let (initial, old) = program(&ops);
        assert!(loading("f", &initial, &old).is_none());
        ops[0] = "Movz 7 41".into();
        ops[255] = "Branch 4".into();
        let (new, prior) = program(&ops);
        let (lemma, concrete) = loading("f", &new, &old).unwrap();
        assert!(lemma.contains("decode (word a0 b0 c0 d0) = i0 ==> decode (word a255 b255 c255 d255) = i255"));
        assert_eq!(lemma.matches("Byte ").count(), 1024);
        assert_eq!(lemma.matches("Cons Ret ").count(), 254);
        assert!(!lemma.contains("Movz 7 41"));
        assert!(concrete.contains("apply pel_f_loading >> compute [decode_def, reg_def, sext_def, word_def]"));
        assert_eq!(new.split_once("  repeat {").unwrap().0, concrete.split_once("  apply pel_f_loading").unwrap().0);
        ops[0] = "Add 8 2 1".into();
        ops[255] = "CsetLo 7".into();
        let (again, _) = program(&ops);
        let (same, next) = loading("f", &again, &prior).unwrap();
        assert_eq!(lemma, same);
        assert_ne!(concrete, next);
        assert_eq!(loading("f", &again, &old.replacen("Ret ", "ignore_this ", 1)).unwrap().0, lemma);
        for bad in [String::new(), old.replace("pel_f_", "pel_g_"), old.repeat(2), old.replacen("Cons Ret ", "", 1)] {
            assert!(loading("f", &again, &bad).is_none());
        }
        for k in 1..=3 {
            ops[k] = "Cmp 0 1".into();
        }
        assert!(loading("f", &program(&ops).0, &old).is_none());
        assert!(loading("f", &again.replace("apply load_nil", "assumption"), &prior).is_none());
        assert!(loading("f", &again.replace("loaded pel_f_machine", "loaded other"), &prior).is_none());
        assert!(loading("f", &again.replace("apply load_word", "other"), &prior).is_none());
    }

    #[test]
    fn register_widths_and_word_aligned_displacements_are_checked() {
        for (text, word) in [
            ("Movz 30 65535", 0xd29f_fffe),
            ("CsetLo 8", 0x9a9f_27e8),
            ("Bne 18446744073709551612", 0x54ff_ffe1),
            ("Cbz 9 16", 0xb400_0089),
            ("Branch 134217724", 0x15ff_ffff),
            ("Branch 18446744073575333888", 0x1600_0000),
            ("Ldrx 1 32760", 0xf97f_ffe1),
            ("Mov 1 2", 0xaa02_03e1),
            ("Ret", 0xd65f_03c0),
        ] {
            assert_eq!(encode(text), Some(word), "{text}");
        }
        for text in [
            "",
            "Ret 0",
            "Ret ",
            "Movz 31 1",
            "Movz 2 65536",
            "Movz 0 +1",
            "Movz 1 04",
            "Adr 4 1048576",
            "Blo 18446744073708503036",
            "Bhs 5",
            "Branch 134217728",
            "Branch 18446744073575333884",
            "Bne 18446744073709551616",
            "Cbz 4 -4",
            "Addi 1 2 4096",
            "Strx 1 7",
            "Ldrx 2 32768",
            "Add 1 2",
            "Ext (Low 1 2)",
        ] {
            assert_eq!(encode(text), None, "{text}");
        }
    }

    #[test]
    fn a_proposal_only_replaces_the_machine_value_and_keeps_decoding() {
        let listing = "define pel_f_code = Cons Ret (Nil);\n\n";
        let computation = "compute pel_f_machine = assemble pel_f_code [pel_f_code_def];\n";
        let proof = "\nevaluate pel_f_size sized = instr_size;\n\ntheorem pel_f_installed: installed pel_f_code\nproof apply load_word qed\n";
        let source = format!("{listing}{computation}{proof}");
        let desired = format!("{listing}define pel_f_machine = Byte 192 (Byte 3 (Byte 95 (Byte 214 (End))));\n{proof}");
        assert_eq!(propose("f", &source), Some(desired));
        assert!(propose("g", &source).is_none());
        for invalid in [
            source.replace("Cons Ret", "Cons (Ret)"),
            source.replace("Cons Ret", "Cons (Ext 5)"),
            source.replace("Cons Ret (Nil)", "Nil"),
            source.replace("assemble pel_f_code", "assemble pel_g_code"),
            source.replace("theorem pel_f_installed:", "theorem pel_g_installed:"),
            source.replace("apply load_word", ""),
            source.replace(
                "Cons Ret (Nil)",
                &super::super::term(&vec!["Ret".into(); 4097]),
            ),
        ] {
            assert!(propose("f", &invalid).is_none());
        }
    }
}

#[cfg(test)]
#[path = "image_words.rs"]
mod image_words;
