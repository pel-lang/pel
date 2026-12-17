use super::{blocks, copies, leaders, Hints, Ins};

pub(super) fn standard(code: &[Ins]) -> bool {
    let n = code.len();
    if n < 29 || code[0].op != "Subsp" || code[13].op != "Adr"
        || code[13].to != Some(n) || code[13].a != [29] || code[n - 2].op != "Addsp"
        || code[n - 2].a != code[0].a || code[n - 1].op != "Ret"
    {
        return false;
    }
    let tail = n - 14;
    (0..12).all(|i| {
        code[1 + i].op == "Strx" && code[tail + i].op == "Ldrx"
            && code[1 + i].a == [19 + i as u128, 8 * i as u128] && code[tail + i].a == code[1 + i].a
    })
}

pub(super) fn private(code: &[Ins], hints: &Hints) -> Option<(u128, usize)> {
    let (base, count) = hints.cells?;
    if hints.call_mode != super::CallMode::Allocate || !(1..10).contains(&base) || count == 0 || count > 380 || !standard(code) || code[0].a[0] < 96 + 8 * count as u128 {
        return None;
    }
    let tail = code.len() - 14;
    let base = base as u128;
    let starts = blocks(code);
    if code[14].op != "Spadd" || code[14].a != [base, 96] || starts.is_empty() || starts.len() != hints.args.len() {
        return None;
    }
    copies::call_entries(code, &starts)?;
    let mut call = 0;
    let mut i = 15;
    while i < tail {
        if starts.get(call) == Some(&i) {
            if code[i + 30].a[0] == base || (0..8).any(|j| hints.args[call] & (1 << j) != 0 && code[i + 10 + j].a[1] == base + 19) {
                return None;
            }
            call += 1;
            i += 31;
            continue;
        }
        let ins = &code[i];
        if ins.fixed || ins.to.is_some_and(|t| !(15..tail).contains(&t)) || ins.defs().contains(&base)
            || ins.defs().into_iter().chain(ins.uses()).any(|r| (19..29).contains(&r))
        {
            return None;
        }
        match ins.op.as_str() {
            "Ldrq" | "Strq" if ins.a[1] == base && ins.a[0] != base && ins.a[2] != base => {}
            "Mov" | "Movz" | "Cmp" | "CsetEq" | "CsetLo" | "Branch" | "Cbz" | "Add" | "Sub"
                | "Udiv" | "Mul" | "Subi" | "Addi" | "Addw" | "Andx" | "Orr" | "Eor"
                | "Lsli" | "Lsri" | "Low" if !ins.uses().contains(&base) => {}
            _ => return None,
        }
        i += 1;
    }
    (call == starts.len()).then_some((base, count))
}

fn initialized(code: &[Ins], slots: &[Option<usize>], key: usize) -> bool {
    let mut seen = vec![false; code.len()];
    let mut work = vec![14];
    while let Some(i) = work.pop() {
        if i >= code.len() || seen[i] {
            continue;
        }
        seen[i] = true;
        if slots[i] == Some(key) {
            if code[i].op == "Ldrq" {
                return false;
            }
            continue;
        }
        if let Some(t) = code[i].to {
            work.push(t);
        }
        if !matches!(code[i].op.as_str(), "Branch" | "Ret") {
            work.push(i + 1);
        }
    }
    true
}

pub(super) fn promote(code: &mut Vec<Ins>, base: u128, count: usize, homes: &mut Vec<(usize, usize)>) -> bool {
    let mut free = vec![true; 10];
    let mut constants = [None; 32];
    let mut slots = vec![None; code.len()];
    let mut freq = vec![(0usize, 0usize); count];
    let lead = leaders(code);
    for i in 14..code.len() - 14 {
        let ins = &code[i];
        if lead[i] || ins.op == "Blr" {
            constants.fill(None);
        }
        let known = |r: u128| constants.get(r as usize).copied().flatten();
        let value = match ins.op.as_str() {
            "Movz" if ins.a[1] < count as u128 => Some(ins.a[1] as usize),
            "Mov" => known(ins.a[1]),
            "Strq" | "Ldrq" => {
                if ins.a[1] != base {
                    return false;
                }
                let Some(index) = known(ins.a[2]) else { return false };
                slots[i] = Some(index);
                freq[index].0 += 1;
                freq[index].1 += usize::from(ins.op == "Ldrq");
                None
            }
            _ => None,
        };
        for r in ins.defs().into_iter().chain(ins.uses()) {
            if (19..29).contains(&r) {
                free[r as usize - 19] = false;
            }
        }
        for r in ins.defs() {
            if let Some(slot) = constants.get_mut(r as usize) {
                *slot = value;
            }
        }
    }
    let mut indices: Vec<_> = (0..count).filter(|&i| freq[i].1 > 0).collect();
    indices.sort_by_key(|&i| std::cmp::Reverse(freq[i]));
    let mut map = vec![None; count];
    let mut regs = (19..29).filter(|r| free[*r as usize - 19]);
    for index in indices {
        if initialized(code, &slots, index) {
            let Some(reg) = regs.next() else { break };
            map[index] = Some(reg);
        }
    }
    homes.extend(map.iter().enumerate().filter_map(|(k, r)| r.map(|x| (k, x as usize))));
    let mut changed = false;
    for (i, ins) in code.iter_mut().enumerate() {
        let Some(k) = slots[i] else { continue };
        if let Some(reg) = map[k] {
            ins.a = if ins.op == "Strq" { vec![reg, ins.a[0]] } else { vec![ins.a[0], reg] };
            ins.op = "Mov".into();
            changed = true;
        }
    }
    changed
}

pub(super) fn coalesce(code: &mut Vec<Ins>, hints: &Hints) -> bool {
    let n = code.len();
    if n < 30 || code.iter().filter(|ins| ins.op == "Blr").count() != hints.args.len() {
        return false;
    }
    let mut join = vec![false; n + 1];
    let mut head = vec![false; n + 1];
    for (i, ins) in code.iter().enumerate() {
        if let Some(t) = ins.to {
            join[t] = true;
            head[t] |= t <= i;
        }
    }
    let mut source: [Option<u128>; 16] = [None; 16];
    let mut literals: [Option<u128>; 16] = [None; 16];
    let mut changed = false;
    for i in 14..n - 15 {
        let ins = &mut code[i];
        if join[i] || ins.mark || ins.op == "Blr" {
            source.fill(None);
            literals.fill(None);
        }
        if ins.mark {
            continue;
        }
        if let Some((_, uses, _)) = super::shape(&ins.op) {
            for j in uses {
                let r = ins.a[*j];
                if r < 16 {
                    if let Some(x) = source[r as usize] {
                        ins.a[*j] = x;
                        changed = true;
                    }
                }
            }
        }
        let mov = ins.op == "Mov";
        if mov && ins.a[1] < 16 && ins.a[0] < 10 {
            if let Some(k) = literals[ins.a[1] as usize] {
                ins.op = "Movz".into();
                ins.fixed = false;
                ins.a[1] = k;
                changed = true;
            }
        }
        for r in ins.defs() {
            for v in &mut source {
                if *v == Some(r) {
                    *v = None;
                }
            }
            if r < 16 {
                source[r as usize] = (ins.op == "Mov" && ins.a[1] != r && ins.a[1] < 31).then(|| ins.a[1]);
                literals[r as usize] = (ins.op == "Movz" && ins.a[1] < 65536).then(|| ins.a[1]);
            }
        }
        if ins.to.is_some() {
            source.fill(None);
            literals.fill(None);
        }
    }
    let bits = |regs: Vec<u128>| regs.into_iter().filter(|r| *r < 16).fold(0u16, |m, r| m | 1 << r);
    let mut uses = vec![0; n];
    let mut defs = vec![0; n];
    let mut calls = hints.args.iter();
    for (i, ins) in code.iter().enumerate() {
        (uses[i], defs[i]) = match ins.op.as_str() {
            "Blr" => (*calls.next().unwrap() as u16, u16::MAX),
            "Ret" => (1 | hints.ghost, 0),
            _ if ins.mark => (hints.ghost, 0),
            _ => (bits(ins.uses()), bits(ins.defs())),
        };
        if head[i] {
            uses[i] |= hints.ghost | hints.params;
        }
    }
    let mut before = vec![0; n + 1];
    let mut gone = vec![false; n];
    loop {
        let mut moved = false;
        for i in (0..n).rev() {
            let ins = &code[i];
            let mut after = if ins.op == "Branch" || ins.op == "Ret" { 0 } else { before[i + 1] };
            if let Some(t) = ins.to.filter(|_| ins.op != "Adr") {
                after |= before[t];
            }
            gone[i] = (14..n - 15).contains(&i) && matches!(ins.op.as_str(), "Mov" | "Movz")
                && !ins.mark && !head[i] && defs[i] != 0 && defs[i] & after == 0;
            let incoming = if gone[i] { after } else { (after & !defs[i]) | uses[i] };
            moved |= incoming != before[i];
            before[i] = incoming;
        }
        if !moved {
            break;
        }
    }
    super::squeeze(code, &gone) || changed
}
