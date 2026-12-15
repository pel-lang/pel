use super::{leaders, low, squeeze, temp, Ins};

pub(super) fn call_entries(code: &[Ins], starts: &[usize]) -> Option<Vec<bool>> {
    let mut entry = vec![false; code.len() + 1];
    for t in code.iter().filter_map(|ins| ins.to) {
        entry[t] = true;
    }
    for &start in starts {
        let b = code.get(start..start + 31)?;
        let mov = |i: usize, to: usize, from: usize| {
            b[i].op == "Mov" && b[i].a == [to as u128, from as u128]
        };
        if entry[start + 1..start + 31].contains(&true)
            || !(0..10).all(|i| mov(i, i + 19, i) && mov(i + 20, i, i + 19))
            || !(0..8).all(|i| b[i + 10].op == "Mov"
                && matches!(b[i + 10].a.as_slice(), &[d, 12..=15 | 19..=28] if d == i as u128))
            || b[18].op != "Blr" || b[18].a != [29]
            || !mov(19, 10, 0)
            || b[30].op != "Mov" || !matches!(b[30].a.as_slice(), [0..=9, 10])
        {
            return None;
        }
    }
    Some(entry)
}

pub(super) fn unaffected(ins: &Ins, mut mirrors: u16) -> u16 {
    if ins.fixed || matches!(ins.op.as_str(), "Branch" | "Ret") {
        return 0;
    }
    for r in ins.defs() {
        match r {
            0..=9 => mirrors &= !(1 << r),
            19..=28 => mirrors &= !(1 << (r - 19)),
            _ => {}
        }
    }
    mirrors
}

pub(super) fn delayed(code: &[Ins], entry: &[bool], start: usize, next: usize, mut mask: u16) -> u16 {
    if next < start || entry[start..=next].contains(&true) {
        return 0;
    }
    for ins in &code[start..next] {
        if mask == 0 || ins.jumps() {
            return 0;
        }
        mask = unaffected(ins, mask) & !low(&ins.uses());
    }
    mask
}

pub(super) fn forward_loads(code: &mut Vec<Ins>) -> bool {
    let mut known: [Option<u128>; 16] = [None; 16];
    let mut slots: Vec<(u128, u128, u128)> = vec![];
    let lead = leaders(code);
    let mut gone = vec![false; code.len()];
    let mut changed = false;
    for (i, ins) in code.iter_mut().enumerate() {
        if lead[i] || ins.jumps() {
            slots.clear();
            known.fill(None);
        }
        if ins.jumps() {
            continue;
        }
        let read = |r: u128| if r < 16 { known[r as usize] } else { None };
        let mut loaded = None;
        let mut constant = None;
        match (ins.op.as_str(), ins.a.as_slice()) {
            ("Movz", &[r, x]) if r < 16 && x < 65536 => {
                if read(r) == Some(x) {
                    gone[i] = true;
                    continue;
                }
                constant = Some(x);
            }
            ("Mov", &[_, from]) => constant = read(from),
            ("Strq", &[value, base, idx]) if value < 16 && base < 16 => {
                if let Some(index) = read(idx) {
                    slots.retain(|&(b, k, _)| b == base && k != index);
                    if slots.len() < 64 {
                        slots.push((base, index, value));
                    }
                } else {
                    slots.clear();
                }
            }
            ("Ldrq", &[to, base, idx]) if to < 16 && base < 16 && to != base => {
                if let Some(index) = read(idx) {
                    match slots.iter().find(|&&(b, k, _)| b == base && k == index) {
                        Some(&(_, _, from)) if from == to => {
                            gone[i] = true;
                            continue;
                        }
                        Some(&(_, _, from)) if temp(to) => {
                            constant = read(from);
                            ins.op = "Mov".into();
                            ins.a = vec![to, from];
                            changed = true;
                        }
                        _ => loaded = Some((base, index, to)),
                    }
                }
            }
            ("Movz" | "Movwide" | "Csel" | "Madd" | "Lsr8" | "Add" | "Sub" | "Mul" | "Udiv"
            | "Andx" | "Orr" | "Eor" | "Addi" | "Subi" | "Lsli" | "Lsri" | "Low" | "Addw"
            | "Cmp" | "CsetEq" | "CsetLo" | "Ldrb" | "Ldrq" | "Fad" | "Fml" | "Fmd" | "Fmx", _) => {}
            _ => {
                slots.clear();
                known.fill(None);
            }
        }
        for r in ins.defs().into_iter().filter(|&r| r < 16) {
            known[r as usize] = constant;
            slots.retain(|&(b, _, v)| b != r && v != r);
        }
        if let Some(s) = loaded.filter(|_| slots.len() < 64) {
            slots.push(s);
        }
    }
    squeeze(code, &gone) || changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{calls, read, render, Hints};

    fn ins(text: &str) -> Vec<Ins> {
        read(&text.split("; ").map(str::to_owned).collect::<Vec<_>>()).unwrap()
    }

    fn forward(text: &str) -> String {
        let mut code = ins(text);
        forward_loads(&mut code);
        render(&code, true).join("; ")
    }

    #[test]
    fn only_the_same_word_with_stable_base_and_value_is_reusable() {
        for index in [0, 1, 65535] {
            let prefix = format!("Movz 10 {index}; Ldrq 11 1 10; Movz 12 {}", index ^ 1);
            assert_eq!(forward(&format!("{prefix}; Strq 4 1 12; Ldrq 13 1 10")),
                format!("{prefix}; Strq 4 1 12; Mov 13 11"));
            assert_eq!(forward(&format!("{prefix}; Movz 10 {index}; Ldrq 11 1 10")), prefix);
            assert_eq!(forward(&format!("{prefix}; Strq 4 1 10; Ldrq 13 1 10")),
                format!("{prefix}; Strq 4 1 10; Mov 13 4"));
        }
        assert_eq!(forward("Movz 10 1; Mov 14 10; Strq 2 1 14; Ldrq 12 1 10"),
            "Movz 10 1; Mov 14 10; Strq 2 1 14; Mov 12 2");
    }

    #[test]
    fn potential_alias_clobber_or_alternative_entry_forbids_forwarding() {
        for gap in ["Strb 3 1 10", "Strq 3 2 10", "Strq 3 1 8", "Mov 1 5", "Mov 11 4",
            "Movz 10 21", "Mov 10 3", "Cbz 1 4", "Blr 29", "Adr 29 4", "Spadd 1 8",
            "Movz 10 64001; Mov 9 10", "Fmx 1 3", "Ldrq 1 1 10", "Ext (Csel 1 0 0 11 1 3 0)"] {
            let text = format!("Movz 10 20; Ldrq 11 1 10; {gap}; Ldrq 12 1 10");
            assert_eq!(forward(&text), text);
        }
        for s in ["Cbz 1 12; Movz 10 0; Strq 2 1 10; Ldrq 11 1 10",
            "Movz 10 1; Ldrq 1 1 10; Ldrq 11 1 10",
            "Movz 10 65536; Strq 2 1 10; Ldrq 11 1 10",
            "Movz 10 0; Ldrq 10 1 10; Ldrq 12 1 10",
            "Ldrq 10 1 4; Ldrq 11 1 4"] {
            assert_eq!(forward(s), s);
        }
        let mut code = ins("Movz 10 0; Ldrq 11 1 10; Strb 4 1 10; Ldrq 12 1 10");
        for op in ["Store", "Unknown"] {
            code[2].op = op.into();
            assert!(!forward_loads(&mut code));
        }
    }

    fn call(args: &[usize], result: usize) -> Vec<String> {
        let mut code: Vec<_> = (0..10).map(|i| format!("Mov {} {i}", i + 19)).collect();
        code.extend((0..8).map(|i| format!("Mov {i} {}", 19 + args.get(i).copied().unwrap_or(0))));
        code.extend(["Blr 29".to_owned(), "Mov 10 0".to_owned()]);
        code.extend((0..10).map(|i| format!("Mov {i} {}", i + 19)));
        code.push(format!("Mov {result} 10"));
        code
    }

    fn pair(gap: &str, next: &[usize]) -> Vec<String> {
        let mut code = call(&[0, 1], 3);
        code.extend(gap.split("; ").filter(|s| !s.is_empty()).map(str::to_owned));
        code.extend(call(next, 4));
        code.extend(["Add 0 1 3".to_owned(), "Add 0 0 4".to_owned(), "Ret".to_owned()]);
        let mut block = read(&code).unwrap();
        let hints = Hints { params: 3, args: vec![3, (1 << next.len()) - 1], ..Default::default() };
        assert!(calls(&mut block, &hints, true));
        render(&block, true)
    }

    #[test]
    fn calls_delay_only_unused_restores_and_respect_argument_permutations() {
        let count = |code: &[String], op| code.iter().filter(|s| *s == op).count();
        let direct = pair("", &[3]);
        assert_eq!(count(&direct, "Mov 20 1"), 1);
        assert_eq!(count(&direct, "Mov 1 20"), 1);
        let needed = pair("Mov 4 1", &[1]);
        assert_eq!(count(&needed, "Mov 20 1"), 1);
        assert_eq!(count(&needed, "Mov 1 20"), 2);
        let swapped = pair("", &[3, 0, 1]);
        assert_eq!(count(&swapped, "Mov 20 1"), 2);
        assert_eq!(count(&swapped, "Mov 2 20"), 1);
        for gap in ["Cbz 1 4", "Movz 20 7", "Blr 29", "Spadd 3 8"] {
            let code = pair(gap, &[3]);
            assert_eq!(count(&code, "Mov 20 1"), 2, "{gap}");
            assert_eq!(count(&code, "Mov 1 20"), 2, "{gap}");
        }
        assert_eq!(count(&pair("Movz 1 7", &[1]), "Mov 20 1"), 1);
        assert_eq!(count(&pair("Mov 4 1; Movz 1 7", &[1]), "Mov 20 1"), 2);
    }

    #[test]
    fn malformed_and_interior_target_calls_are_left_intact() {
        let mut list = vec!["Cbz 1 8".to_string()];
        list.extend(call(&[0], 4));
        let hints = Hints { params: 1, args: vec![1], ..Default::default() };
        for (index, op) in [(0, "Cbz 1 8"), (2, "Mov 20 3"), (11, "Mov 0 11"),
            (18, "Mov 7 31"), (31, "Mov 15 10"), (26, "Mov 5 16")] {
            let mut input = list.clone();
            input[0] = "Cbz 1 4".to_string();
            input[index] = op.to_string();
            let mut code = read(&input).unwrap();
            assert!(!calls(&mut code, &hints, true), "{index} {op}");
            assert_eq!(render(&code, true), input);
        }
    }

    fn execute(code: &[Ins]) -> Vec<u64> {
        let mut r: [u64; 31] = std::array::from_fn(|i| i as u64 + 101);
        let mut trace = Vec::new();
        let mut pc = 0;
        let mut result = 40;
        while let Some(ins) = code.get(pc) {
            let x = |i: usize| ins.a[i] as usize;
            match ins.op.as_str() {
                "Mov" => r[x(0)] = r[x(1)],
                "Movz" => r[x(0)] = ins.a[1] as u64,
                "Add" => r[x(0)] = r[x(1)].wrapping_add(r[x(2)]),
                "Blr" => {
                    trace.extend_from_slice(&r[..3]);
                    result += 1;
                    for j in 0..16 {
                        r[j] = result * 100 + j as u64;
                    }
                }
                "Cbz" if r[x(0)] == 0 => {
                    pc = ins.to.unwrap();
                    continue;
                }
                "Cbz" => {}
                "Ret" => { trace.push(r[0]); break; }
                op => panic!("{op}"),
            }
            pc += 1;
        }
        trace
    }

    #[test]
    fn call_windows_preserve_every_argument_and_return_under_clobbers() {
        let hints = Hints { params: 1023, args: vec![7; 3], ..Default::default() };
        for i in 0..10 {
            for j in 0..10 {
                for k in 0..10 {
                    let mut list = call(&[j, k, i], i);
                    list.push(format!("Movz 9 {}", k % 2));
                    list.push("Cbz 9 8".into());
                    list.push(format!("Mov {k} {j}"));
                    list.extend(call(&[i, j, k], j));
                    list.extend(call(&[j, i, j], k));
                    list.extend((1..10).map(|n| format!("Add 0 0 {n}")));
                    list.push("Ret".into());
                    let mut code = read(&list).unwrap();
                    let expected = execute(&code);
                    assert!(calls(&mut code, &hints, true));
                    assert_eq!(execute(&code), expected, "{i} {j} {k}");
                }
            }
        }
    }
}
