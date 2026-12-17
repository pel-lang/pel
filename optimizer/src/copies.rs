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

pub(super) fn stable(
    code: &[Ins],
    starts: &[usize],
    inside: &[bool],
    defs: &[u16],
    params: u16,
    kept: impl Fn(usize) -> u16,
) -> u16 {
    if starts.len() < 2 || !super::slots::standard(code) {
        return 0;
    }
    let tail = code.len() - 14;
    let (mut seen, mut repeat) = (0, 0);
    for &s in starts {
        repeat |= seen & kept(s);
        seen |= kept(s);
    }
    let mut mask = params & 255 & repeat;
    for i in 14..tail {
        let ins = &code[i];
        if ins.to.is_some_and(|t| !(14..tail).contains(&t)) || ins.op == "Ret" {
            return 0;
        }
        if inside[i] || ins.mark {
            mask &= !defs[i];
            continue;
        }
        if ins.op == "Spadd" && ins.a[0] < 10 {
            mask &= !defs[i];
            continue;
        }
        let Some((d, u, _)) = super::shape(&ins.op) else { return 0 };
        if ins.fixed || d.iter().chain(u).any(|&k| (19..29).contains(&ins.a[k])) {
            return 0;
        }
        if !(i + 1 == tail && ins.op == "Mov" && ins.a[0] == 0) {
            mask &= !defs[i];
        }
    }
    if code[tail - 1].op != "Mov" || code[tail - 1].a[0] != 0 {
        mask &= !1;
    }
    mask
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

pub(super) struct Across {
    pub(super) saved: Vec<u16>,
    pub(super) later: Vec<u16>,
}

pub(super) fn across(
    code: &[Ins],
    starts: &[usize],
    uses: &[u16],
    kept: impl Fn(usize) -> u16,
    next: impl Fn(usize) -> Vec<usize>,
) -> Across {
    let n = code.len();
    let mut entry = vec![None; n + 1];
    let mut calls = vec![None; n];
    entry[0] = Some(0);
    for &i in starts {
        calls[i] = Some(kept(i));
    }
    for (i, ins) in code.iter().enumerate() {
        if let Some(t) = ins.to.filter(|&t| t <= i && ins.op != "Adr") {
            entry[t] = Some(0);
        }
    }
    let mut i = 0;
    while i < n {
        let end = if calls[i].is_some() { i + 30 } else { i };
        if let Some(incoming) = entry[i] {
            let out = match calls[i] {
                Some(mask) => mask,
                None if code[i].op == "Branch" => incoming,
                None => unaffected(&code[i], incoming),
            };
            for succ in next(end).into_iter().filter(|&j| j > end) {
                entry[succ] = Some(entry[succ].map_or(out, |known| known & out));
            }
        }
        i = end + 1;
    }
    let saved: Vec<_> = entry.into_iter().map(Option::unwrap_or_default).collect();
    let mut later = vec![0; n + 1];
    for i in (0..n).rev() {
        let valid = saved[i] & !uses[i];
        if valid == 0 {
            continue;
        }
        if let Some(mask) = calls[i] {
            later[i] = valid & mask;
        } else if !code[i].fixed && code[i].op != "Ret" {
            let pass = if code[i].op == "Branch" { valid } else { unaffected(&code[i], valid) };
            let mut successors = next(i).into_iter();
            if let Some(first) = successors.next() {
                later[i] = successors.fold(pass & later[first], |mask, j| mask & later[j]);
            }
        }
    }
    Across { saved, later }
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
            ("Strq", &[value, base, idx]) if value < 16 && base < 29 => {
                if let Some(index) = read(idx) {
                    slots.retain(|&(b, k, _)| b == base && k != index);
                    if slots.len() < 64 {
                        slots.push((base, index, value));
                    }
                } else {
                    slots.clear();
                }
            }
            ("Ldrq", &[to, base, idx]) if to < 16 && base < 29 && to != base => {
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
            ("Movz" | "Movwide" | "Csel" | "Csinc" | "Madd" | "Lsr8" | "Add" | "Sub" | "Mul" | "Udiv"
            | "Andx" | "Orr" | "Eor" | "Addi" | "Subi" | "Lsli" | "Lsri" | "Low" | "Addw"
            | "Cmp" | "CsetEq" | "CsetLo" | "Ldrb" | "Ldrq" | "Fad" | "Fml" | "Fmd" | "Fmx", _) => {}
            _ => {
                slots.clear();
                known.fill(None);
            }
        }
        for r in ins.defs() {
            if r < 16 {
                known[r as usize] = constant;
            }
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
    use crate::{calls, read, render, CallMode, Hints};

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
        let mut stack = [0u64; 12];
        let mut scratch = [0u64; 8];
        let mut frame = false;
        while let Some(ins) = code.get(pc) {
            let x = |i: usize| ins.a[i] as usize;
            match ins.op.as_str() {
                "Mov" => r[x(0)] = r[x(1)],
                "Movz" => r[x(0)] = ins.a[1] as u64,
                "Add" => r[x(0)] = r[x(1)].wrapping_add(r[x(2)]),
                "Subi" => r[x(0)] = r[x(1)].wrapping_sub(x(2) as u64),
                "Spadd" => r[x(0)] = 512 + x(1) as u64,
                "Ldrq" => {
                    assert_eq!(r[x(1)], 608);
                    r[x(0)] = scratch[r[x(2)] as usize];
                }
                "Strq" => {
                    assert_eq!(r[x(1)], 608);
                    scratch[r[x(2)] as usize] = r[x(0)];
                }
                "Blr" => {
                    trace.extend_from_slice(&r[..3]);
                    result += 1;
                    for j in 0..16 {
                        r[j] = result * 100 + j as u64;
                    }
                }
                "Branch" => {
                    pc = ins.to.unwrap();
                    continue;
                }
                "Cbz" if r[x(0)] == 0 => {
                    pc = ins.to.unwrap();
                    continue;
                }
                "Cbz" => {}
                "Subsp" => frame = true,
                "Addsp" => {}
                "Strx" => stack[x(1) / 8] = r[x(0)],
                "Ldrx" => r[x(0)] = stack[x(1) / 8],
                "Adr" => r[x(0)] = 1024,
                "Ret" => {
                    trace.push(r[0]);
                    if frame {
                        trace.extend_from_slice(&r[19..]);
                    }
                    break;
                }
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
                    let mut shared = read(&list).unwrap();
                    let flow = Hints { params: 1023, args: vec![7; 3], call_mode: CallMode::Joins, ..Default::default() };
                    assert!(calls(&mut shared, &flow, true));
                    assert_eq!(execute(&shared), expected, "shared {i} {j} {k}");
                }
            }
        }
    }

    #[test]
    fn only_preserved_values_cross_both_sides_of_a_branch() {
        for condition in [0, 1] {
            for written in 0..10 {
                for read_by in 0..10 {
                    for argument in 0..10 {
                        let mut list = call(&[0, 1, 2], 8);
                        list.push(format!("Movz 9 {condition}"));
                        list.push("Cbz 9 12".into());
                        list.push(format!("Mov {written} {read_by}"));
                        list.push("Branch 8".into());
                        list.push("Movz 7 38".into());
                        list.extend(call(&[8, 7, argument], 5));
                        list.extend((1..10).map(|n| format!("Add 0 0 {n}")));
                        list.push("Ret".into());
                        let mut code = read(&list).unwrap();
                        let expected = execute(&code);
                        let mut control = code.clone();
                        let mut hints = Hints { params: 1023, args: vec![7; 2], ..Default::default() };
                        assert!(calls(&mut control, &hints, true));
                        hints.call_mode = CallMode::Joins;
                        assert!(calls(&mut code, &hints, true));
                        assert!(code.len() < control.len());
                        assert_eq!(execute(&code), expected, "{condition} {written} {read_by} {argument}");
                    }
                }
            }
        }
    }

    fn framed(body: Vec<String>) -> Vec<Ins> {
        let mut list = vec!["Subsp 96".to_string()];
        let saves = |op: &str| (0..12).map(move |j| format!("{op} {} {}", 19 + j, j * 8)).collect::<Vec<String>>();
        list.extend(saves("Strx"));
        list.push(format!("Adr 29 {}", (body.len() + 15) * 4));
        list.extend(body);
        list.extend(saves("Ldrx"));
        list.push("Addsp 96".into());
        list.push("Ret".into());
        read(&list).unwrap()
    }

    #[test]
    fn stable_arguments_survive_moves_returns_joins_and_caller_clobbers() {
        let hints = Hints { call_mode: CallMode::Parameters, params: 1023, ghost: 255, args: vec![7; 3], ..Default::default() };
        for bit in 0..2 {
            for i in 0..10 {
                for j in 0..10 {
                    for k in 0..10 {
                        let mut list = call(&[i, j, k], i);
                        list.push(format!("Movz 9 {bit}"));
                        list.push("Cbz 9 8".into());
                        list.push(format!("Mov {k} {j}"));
                        list.extend(call(&[j, i, k], j));
                        list.push(format!("Mov 9 {i}"));
                        list.extend(call(&[k, j, i], k));
                        list.extend((0..9).map(|n| format!("Add 9 9 {n}")));
                        list.push("Mov 0 9".into());
                        let mut code = framed(list);
                        let expected = execute(&code);
                        assert!(calls(&mut code, &hints, true));
                        crate::frame(&mut code);
                        assert!(code.iter().any(|ins| ins.op == "Mov" && (19..29).contains(&ins.a[0])));
                        assert!(!code.iter().any(|ins| ins.op == "Mov" && ins.a == [10, 0]));
                        assert_eq!(execute(&code), expected, "{bit} {i} {j} {k}");
                    }
                }
            }
        }
    }

    #[test]
    fn reserved_registers_need_a_complete_frame_and_immutable_parameters() {
        let mut list = call(&[0, 1, 2], 3);
        list.push("Mov 1 2".into());
        list.extend(call(&[1, 2, 0], 4));
        list.push("Mov 0 4".into());
        let code = framed(list);
        let mut defs = vec![0; code.len()];
        let starts = crate::blocks(&code);
        let mut inside = vec![false; code.len()];
        for &i in &starts {
            inside[i..i + 31].fill(true);
            defs[i] = 1 << code[i + 30].a[0];
        }
        defs[45] = 2;
        defs[77] = 1;
        let mask = |ins: &[Ins]| stable(ins, &starts, &inside, &defs, 255, |_| 255);
        assert_eq!(mask(&code), 255 & !26);
        for (pos, op) in [(1, "Strx 20 0"), (78, "Ldrx 20 0"), (45, "Mov 20 2"),
            (45, "Add 1 2 23"), (45, "Ret"), (45, "Ldrx 0 0"), (45, "Branch 0")] {
            let mut broken = code.clone();
            broken[pos] = ins(op).remove(0);
            assert_eq!(mask(&broken), 0, "{op}");
        }
        let mut missing = code.clone();
        missing[77] = ins("Movz 2 0").remove(0);
        assert_eq!(mask(&missing) & 1, 0);
    }

    fn scratch(mut body: Vec<String>) -> Vec<String> {
        body.insert(0, "Spadd 6 96".into());
        body.push("Mov 0 4".into());
        let mut code = framed(body);
        let end = code.len() - 2;
        code[0].a[0] = 160;
        code[end].a[0] = 160;
        render(&code, true)
    }

    fn reduce(list: &[String], cells: Option<(usize, usize)>) -> (Vec<Ins>, Vec<(usize, usize)>) {
        let before = read(list).unwrap();
        let count = crate::blocks(&before).len();
        let hints = Hints {
            params: if cells.is_some() { 127 } else { 1023 }, ghost: 63, call_mode: CallMode::Allocate,
            cells, args: vec![7; count], ..Default::default()
        };
        let passes = crate::Passes { wide: false, reuse: true, fused: 0, forward: false, share_values: false };
        let allocated = crate::allocate(list, &hints, crate::Level::Flow, passes).unwrap();
        let after = read(&allocated.plain).unwrap();
        assert_eq!(execute(&before), execute(&after));
        (after, allocated.homes.cells)
    }

    #[test]
    fn promote_private_cells_across_calls_joins_and_loops() {
        for n in 1..5 {
            for x in 0..6 {
                for y in 0..6 {
                    for z in 0..6 {
                        let mut list = vec![format!("Movz 5 {n}")];
                        for k in 0..5 {
                            list.push(format!("Movz 10 {k}"));
                            list.push(format!("Strq {k} 6 10"));
                        }
                        let head = list.len();
                        list.push(format!("Movz 10 {}", x % 5));
                        list.push("Ldrq 7 6 10".into());
                        list.extend(call(&[x, 7, y], 8));
                        list.push(format!("Movz 9 {}", x % 2));
                        list.push("Cbz 9 12".into());
                        list.push(format!("Movz 10 {}", y % 5));
                        list.push("Strq 8 6 10".into());
                        list.push(format!("Movz 10 {}", z % 5));
                        list.push("Ldrq 7 6 10".into());
                        list.extend(call(&[8, 7, z], 4));
                        list.push("Subi 5 5 1".into());
                        list.push("Cbz 5 8".into());
                        list.push(format!("Branch {}", (1u128 << 64) - (list.len() - head) as u128 * 4));
                        for k in 0..5 {
                            list.push(format!("Movz 10 {k}"));
                            list.push("Ldrq 9 6 10".into());
                            list.push("Add 4 4 9".into());
                        }
                        let (_, homes) = reduce(&scratch(list), Some((6, 5)));
                        assert!(!homes.is_empty());
                        assert!(homes.iter().all(|&(k, r)| k < 5 && (19..29).contains(&r)));
                    }
                }
            }
        }
    }

    #[test]
    fn partial_initialization_and_escapes_keep_stack_storage() {
        let mut body = vec!["Movz 10 0".into(), "Strq 0 6 10".into()];
        body.extend(call(&[0, 1, 2], 7));
        body.push("Movz 10 0".into());
        body.push("Ldrq 4 6 10".into());
        let map = |items: Vec<String>| reduce(&scratch(items), Some((6, 1))).1;
        assert_eq!(map(body.clone()).len(), 1);
        let mut indirect = body.clone();
        indirect.insert(1, "Cbz 2 4".into());
        assert!(map(indirect).is_empty());
        let mut skipped = body.clone();
        skipped.insert(1, "Cbz 2 8".into());
        assert!(map(skipped).is_empty());
        let mut alias = body.clone();
        alias.insert(1, "Mov 8 6".into());
        assert!(map(alias).is_empty());
        let mut passed = body.clone();
        passed[12] = "Mov 0 25".into();
        assert!(map(passed).is_empty());
        assert!(reduce(&scratch(body), Some((6, 9))).1.is_empty());
    }

    #[test]
    fn copy_sources_and_constants_have_precise_lifetimes() {
        for a in 0..10 {
            for b in 0..10 {
                for c in 0..10 {
                    let mut body = vec![
                        format!("Movz {a} 52"), format!("Mov {b} {a}"), format!("Movz {a} 17"),
                        format!("Mov {c} {b}"), format!("Movz {b} 93"),
                    ];
                    body.extend(call(&[c, b, a], c));
                    body.push(format!("Mov {b} {c}"));
                    body.push(format!("Movz {a} 0"));
                    body.extend(call(&[a, c, b], 8));
                    body.push(format!("Add 4 8 {b}"));
                    body.push("Mov 0 4".into());
                    let list = render(&framed(body), true);
                    reduce(&list, None);
                }
            }
        }
    }
}
