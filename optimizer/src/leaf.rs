use super::{leaders, squeeze, Ins, Leaf};

mod lanes;
mod narrow;
pub(super) use narrow::{narrow, signed_load, stored, truncated};
pub(super) mod maps;
mod select;
mod pack;
mod store;
mod transfer;
pub(super) use transfer::lower as transfer;

const FLAGS: u32 = 1 << 16;

fn bit(reg: u128) -> u32 {
    if reg < 16 {
        1 << reg
    } else {
        0
    }
}

fn mask(regs: &[u128]) -> u32 {
    regs.iter().fold(0, |m, &r| m | bit(r))
}

fn flags(op: &str) -> bool {
    matches!(op, "Beq" | "Bne" | "Blo" | "Bhs" | "CsetEq" | "CsetLo" | "Csel" | "Csinc")
}

struct Flow {
    lead: Vec<bool>,
    out: Vec<u32>,
    input: Vec<u32>,
}

impl Flow {
    fn new(code: &[Ins], keep: u16) -> Self {
        let mut read = Vec::with_capacity(code.len());
        let mut kill = Vec::with_capacity(code.len());
        for ins in code {
            let uses = match ins.op.as_str() {
                "Ret" => 1,
                op if flags(op) => FLAGS | mask(&ins.uses()),
                _ => mask(&ins.uses()),
            };
            read.push(uses);
            kill.push(if ins.op == "Cmp" {
                FLAGS
            } else {
                mask(&ins.defs())
            });
        }
        for (i, ins) in code.iter().enumerate() {
            if let Some(head) = ins.to.filter(|h| *h <= i) {
                read[head] |= u32::from(keep);
            }
        }
        let mut live = vec![0; code.len() + 1];
        let mut out = vec![0; code.len()];
        loop {
            let mut changed = false;
            for (i, ins) in code.iter().enumerate().rev() {
                let mut active = ins.to.map_or(0, |t| live[t]);
                if !matches!(ins.op.as_str(), "Branch" | "Ret") {
                    active |= live[i + 1];
                }
                let before = read[i] | (active & !kill[i]);
                changed |= before != live[i];
                live[i] = before;
                out[i] = active;
            }
            if !changed {
                break;
            }
        }
        Self {
            lead: leaders(code),
            input: live,
            out,
        }
    }

    fn straight(&self, first: usize, last: usize) -> bool {
        !self.lead[first + 1..=last].contains(&true)
    }

    fn unused(&self, i: usize, reg: u128) -> bool {
        bit(reg) != 0 && (self.out[i] & bit(reg)) == 0
    }
}

fn branch(op: &str, to: Option<usize>) -> Ins {
    Ins {
        op: op.into(),
        a: vec![],
        to,
        fixed: false,
        mark: false,
    }
}

fn simple(ins: &Ins) -> bool {
    matches!(
        ins.op.as_str(),
        "Mov"
            | "Movz"
            | "Movwide"
            | "Movnot"
            | "Madd"
            | "Add"
            | "Sub"
            | "Mul"
            | "Udiv"
            | "Andx"
            | "Orr"
            | "Eor"
            | "Addi"
            | "Subi"
            | "Lsli"
            | "Lsri"
            | "Low"
            | "Sxt"
            | "Addiw"
            | "Subiw"
            | "Addw"
            | "Lsr8"
            | "CsetEq"
            | "CsetLo"
            | "Csel" | "Csinc"
    )
}

fn shrink(code: &mut Vec<Ins>, keep: u16) -> bool {
    let flow = Flow::new(code, keep);
    let n = code.len();
    let mut gone = vec![false; n];
    for i in 0..n {
        if gone[i] {
            continue;
        }
        let ins = &code[i];
        if ins.op == "Branch" && ins.to == Some(i + 1) && i + 2 < n {
            gone[i] = true;
            continue;
        }
        if ins.op == "Cmp" && flow.out[i] & FLAGS == 0 {
            gone[i] = true;
            continue;
        }
        if simple(ins) && flow.unused(i, ins.a[0]) {
            gone[i] = true;
            continue;
        }
        if ins.op == "Mov" && ins.a[0] == ins.a[1] && i + 2 < n {
            gone[i] = true;
            continue;
        }
        if i + 1 == n || flow.lead[i + 1] {
            continue;
        }
        let next = &code[i + 1];
        if (simple(ins) || matches!(ins.op.as_str(), "Ldrb" | "Ldrq"))
            && next.op == "Mov"
            && next.a[1] == ins.a[0]
            && bit(next.a[0]) != 0
            && flow.unused(i + 1, ins.a[0])
        {
            code[i].a[0] = next.a[0];
            gone[i + 1] = true;
            continue;
        }
        if i + 3 < n
            && matches!(ins.op.as_str(), "CsetLo" | "CsetEq")
            && next.op == "Movz"
            && next.a[1] == 0
            && next.a[0] != ins.a[0]
            && code[i + 2].op == "Cmp"
            && code[i + 2].a == [ins.a[0], next.a[0]]
            && code[i + 3].op == "Bne"
            && flow.straight(i, i + 3)
            && flow.unused(i + 3, ins.a[0])
            && flow.unused(i + 3, next.a[0])
            && flow.out[i + 3] & FLAGS == 0
        {
            let to = code[i + 3].to;
            if ins.op == "CsetLo" {
                gone[i..i + 3].fill(true);
                code[i + 3] = branch("Blo", to);
            } else if i + 4 < n && to.is_some_and(|t| t > i + 3) {
                gone[i..i + 2].fill(true);
                code[i + 2] = branch("Bne", Some(i + 4));
                code[i + 3] = branch("Branch", to);
            }
        }
    }
    squeeze(code, &gone)
}

struct Test {
    compare: usize,
    jump: &'static str,
}

fn test(code: &[Ins], end: usize, reg: u128) -> Option<Test> {
    let last = &code[end];
    if !matches!(last.op.as_str(), "CsetEq" | "CsetLo") || last.a[0] != reg {
        return None;
    }
    let cmp = code.get(end.checked_sub(1)?)?;
    if cmp.op != "Cmp" {
        return None;
    }
    if end >= 4 && last.op == "CsetEq" {
        let unit = &code[end - 3];
        let zero = &code[end - 2];
        if code[end - 4].op == "Cmp"
            && unit.op == "CsetLo"
            && zero.op == "Movz"
            && zero.a[1] == 0
            && unit.a[0] != zero.a[0]
            && cmp.a == [unit.a[0], zero.a[0]]
        {
            return Some(Test {
                compare: end - 4,
                jump: "Blo",
            });
        }
    }
    let jump = if last.op == "CsetLo" { "Bhs" } else { "Bne" };
    Some(Test {
        compare: end - 1,
        jump,
    })
}

fn conjunction(code: &mut [Ins], flow: &Flow, gone: &mut [bool], add: usize, cyclic: bool) {
    let sum = &code[add];
    let two = &code[add + 1];
    let cmp = &code[add + 2];
    let end = add + 3;
    let exit = &code[end];
    if sum.op != "Add"
        || two.op != "Movz"
        || two.a[1] != 2
        || two.a[0] == sum.a[0]
        || cmp.op != "Cmp"
        || cmp.a != [sum.a[0], two.a[0]]
        || exit.op != "Bne"
        || exit.to.is_none_or(|t| t <= end)
        || flow.out[end] & FLAGS != 0
    {
        return;
    }
    let Some(right) = test(code, add - 1, sum.a[2]) else {
        return;
    };
    let Some(first) = (0..right.compare)
        .rev()
        .take_while(|&i| !flow.lead[i + 1])
        .find(|&i| code[i].defs().contains(&sum.a[1]))
    else {
        return;
    };
    let Some(left) = test(code, first, sum.a[1]) else {
        return;
    };
    if sum.a[1] == sum.a[2] || !flow.straight(left.compare, end) {
        return;
    }
    let mut changed = 0;
    let mut lost = 0;
    for (i, ins) in code.iter().enumerate().take(end).skip(left.compare + 1) {
        if ins.op != "Cmp" && !simple(ins) {
            return;
        }
        let defs = ins.defs();
        if defs.iter().any(|r| bit(*r) == 0) {
            return;
        }
        changed |= mask(&defs);
        if i <= first {
            lost |= mask(&defs);
        } else if i <= right.compare {
            if mask(&ins.uses()) & lost != 0 || flags(&ins.op) {
                return;
            }
            lost &= !mask(&defs);
        } else if defs.contains(&sum.a[1]) && i < add {
            return;
        }
    }
    if changed & flow.out[end] != 0 {
        return;
    }
    if cyclic {
        let (x, y) = (sum.a[1], sum.a[2]);
        let target = exit.to;
        let negated = (left.jump == "Blo", right.jump == "Blo");
        for (test, last) in [(left, first), (right, add - 1)] {
            if test.jump == "Blo" {
                let start = test.compare + 1;
                code[start].a[0] = code[last].a[0];
                gone[start + 1..=last].fill(true);
            }
        }
        match negated {
            (true, true) => code[add + 1].a[1] = 0,
            (true, false) | (false, true) => {
                gone[add..add + 2].fill(true);
                code[add + 2].a = if negated.0 { vec![x, y] } else { vec![y, x] };
                code[end] = branch("Bhs", target);
            }
            (false, false) => {}
        }
        return;
    }
    let target = exit.to;
    for (test, last) in [(left, first), (right, end)] {
        code[test.compare + 1] = branch(test.jump, target);
        gone[test.compare + 2..last + 1].fill(true);
    }
}

fn boolean_store(code: &mut Vec<Ins>) -> bool {
    if code.len() < 7 {
        return false;
    }
    let mut incoming = vec![0; code.len()];
    for to in code.iter().filter_map(|ins| ins.to) {
        incoming[to] += 1;
    }
    let mut gone = vec![false; code.len()];
    for i in 0..code.len() - 6 {
        let op = match code[i].op.as_str() {
            "Bne" => "CsetEq",
            "Bhs" => "CsetLo",
            _ => continue,
        };
        let (yes, no) = (&code[i + 1], &code[i + 4]);
        let (store, alt) = (&code[i + 2], &code[i + 5]);
        if code[i].to != Some(i + 4)
            || incoming[i + 1..i + 6] != [0, 0, 0, 1, 0]
            || code[i + 3].op != "Branch"
            || code[i + 3].to != Some(i + 6)
            || !matches!(store.op.as_str(), "Strb" | "Strq")
            || alt.op != store.op
            || alt.a != store.a
            || yes.op != "Movz"
            || no.op != "Movz"
            || yes.a != [store.a[0], 1]
            || no.a != [store.a[0], 0]
        {
            continue;
        }
        code[i] = Ins {
            op: op.into(),
            a: vec![store.a[0]],
            to: None,
            fixed: false,
            mark: false,
        };
        gone[i + 1] = true;
        gone[i + 3..i + 6].fill(true);
    }
    squeeze(code, &gone)
}

fn predicates(code: &mut Vec<Ins>, keep: u16) -> bool {
    if code.len() < 9 {
        return false;
    }
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    let mut ends = vec![0; code.len()];
    for (i, ins) in code.iter().enumerate() {
        if let Some(head) = ins.to.filter(|&head| head <= i) {
            ends[head] = i + 1;
        }
    }
    let mut end = 0;
    for (i, &limit) in ends.iter().enumerate().take(code.len() - 3) {
        end = end.max(limit);
        if i >= 4 {
            let internal = code[i + 3].to.is_some_and(|to| to < end);
            conjunction(code, &flow, &mut gone, i, internal);
        }
    }
    squeeze(code, &gone)
}

fn guard(code: &[Ins], flow: &Flow, at: usize, reg: u128) -> Option<usize> {
    let [zero, cmp, jump] = code.get(at..at + 3)? else {
        return None;
    };
    if zero.op != "Movz"
        || zero.a[1] != 0
        || zero.a[0] == reg
        || !flow.unused(at + 2, zero.a[0])
        || cmp.op != "Cmp"
        || cmp.a != [reg, zero.a[0]]
        || jump.op != "Bne"
        || !flow.straight(at, at + 2)
        || flow.out[at + 2] & FLAGS != 0
    {
        return None;
    }
    jump.to
}

fn destination(code: &[Ins], flow: &Flow, at: usize, reg: u128) -> Option<usize> {
    let mut pos = at + 1;
    for _ in 0..code.len() {
        if let Some(to) = guard(code, flow, pos, reg) {
            pos = to;
        } else if code[pos].op == "Branch" {
            pos = code[pos].to?;
        } else {
            return (pos > at && flow.input[pos] & bit(reg) == 0).then_some(pos);
        }
    }
    None
}

fn redirects(code: &mut Vec<Ins>, reg: u128, flow: &Flow) -> bool {
    let mut sets = vec![];
    let mut tests = vec![];
    for (i, ins) in code.iter().enumerate() {
        if ins.defs().contains(&reg) {
            if ins.op != "Movz" {
                return false;
            }
            if ins.a[1] != 0 {
                let Some(to) = destination(code, flow, i, reg) else {
                    return false;
                };
                sets.push((i, to));
            }
        }
        if guard(code, flow, i, reg).is_some() {
            tests.push(i);
        }
    }
    if sets.is_empty() || tests.is_empty() {
        return false;
    }
    for (i, to) in sets {
        code[i] = branch("Branch", Some(to));
    }
    let mut gone = vec![false; code.len()];
    for i in tests {
        gone[i..i + 3].fill(true);
    }
    squeeze(code, &gone)
}

fn exits(code: &mut Vec<Ins>, facts: &Leaf) -> bool {
    let mut candidates = facts.exits & !facts.keep;
    while candidates != 0 {
        let reg = candidates.trailing_zeros() as u128;
        candidates &= candidates - 1;
        let first = code
            .iter()
            .take_while(|ins| !ins.jumps())
            .find(|ins| ins.defs().contains(&reg) || ins.uses().contains(&reg));
        if first.is_some_and(|ins| ins.op == "Movz" && ins.a[1] == 0)
            && redirects(code, reg, &Flow::new(code, facts.keep))
        {
            return true;
        }
    }
    false
}

fn prune(code: &mut Vec<Ins>) -> bool {
    let n = code.len();
    let mut changed = false;
    for i in (0..n).rev() {
        let Some(to) = code[i].to.filter(|t| *t > i) else {
            continue;
        };
        if code[to].op == "Branch" && code[to].to.is_some_and(|t| t > to) {
            code[i].to = code[to].to;
            changed = true;
        }
    }
    let mut gone = vec![true; n];
    let mut work = vec![0];
    while let Some(i) = work.pop() {
        if !gone[i] {
            continue;
        }
        gone[i] = false;
        if let Some(to) = code[i].to {
            work.push(to);
        }
        if !matches!(code[i].op.as_str(), "Branch" | "Ret") {
            work.push(i + 1);
        }
    }
    if gone[n - 1]
        || code
            .iter()
            .enumerate()
            .any(|(i, ins)| gone[i] && ins.to.is_some_and(|to| to <= i))
    {
        return changed;
    }
    squeeze(code, &gone) || changed
}

fn tails(code: &mut Vec<Ins>) -> bool {
    let mut lead = leaders(code);
    let mut gone = vec![false; code.len()];
    for i in 0..code.len() {
        let ins = &code[i];
        let Some(to) = ins.to.filter(|t| *t > i + 1) else {
            continue;
        };
        if ins.op != "Branch" || i == 0 || lead[i] {
            continue;
        }
        let mut k = 0;
        while k < i && to > i + k + 1 && !lead[i - k] {
            let a = &code[i - k - 1];
            let b = &code[to - k - 1];
            if !simple(a) || a.op != b.op || a.a != b.a {
                break;
            }
            k += 1;
        }
        if k > 0 {
            lead[to - k] = true;
            code[i].to = Some(to - k);
            gone[i - k..i].fill(true);
        }
    }
    squeeze(code, &gone)
}

fn results(code: &mut Vec<Ins>) -> bool {
    let Some(last) = code.len().checked_sub(2) else {
        return false;
    };
    let ins = &code[last];
    if ins.op != "Mov" || ins.a[0] != 0 || ins.a[1] == 0 || last == 0 {
        return false;
    }
    let reg = ins.a[1];
    let lead = leaders(code);
    let mut writers = vec![];
    if !matches!(code[last - 1].op.as_str(), "Ret" | "Branch") {
        writers.push(last - 1);
    }
    for (i, ins) in code.iter().enumerate().take(last) {
        if ins.to == Some(last) {
            if ins.op != "Branch" || i == 0 || lead[i] {
                return false;
            }
            writers.push(i - 1);
        }
    }
    if writers.is_empty()
        || writers.iter().any(|&i| {
            let def = &code[i];
            !(simple(def) || matches!(def.op.as_str(), "Ldrb" | "Ldrq")) || def.a[0] != reg
        })
    {
        return false;
    }
    for i in writers {
        code[i].a[0] = 0;
    }
    let mut gone = vec![false; code.len()];
    gone[last] = true;
    squeeze(code, &gone)
}

fn inverse(code: &mut Vec<Ins>) -> bool {
    let mut lead = vec![false; code.len()];
    for to in code.iter().filter_map(|i| i.to) {
        lead[to] = true;
    }
    let mut gone = vec![false; code.len()];
    for i in 0..code.len().saturating_sub(2) {
        if lead[i + 1]
            || code[i].to != Some(i + 2)
            || code[i + 1].op != "Branch"
            || code[i + 1].to.is_none_or(|to| to <= i + 1)
        {
            continue;
        }
        let op = match code[i].op.as_str() {
            "Blo" => "Bhs",
            "Bhs" => "Blo",
            _ => continue,
        };
        code[i] = branch(op, code[i + 1].to);
        gone[i + 1] = true;
    }
    squeeze(code, &gone)
}

type State = [Option<u64>; 16];

pub(super) fn immediate(ins: &Ins) -> Option<u64> {
    match (ins.op.as_str(), ins.a.as_slice()) {
        ("Movz", [_, k]) if *k < 65536 => Some(*k as u64),
        ("Movwide", [_, hw, k]) if *hw < 4 && *k < 65536 => Some((*k as u64) << (16 * hw)),
        ("Movnot", [_, sf, hw, k]) if *sf < 2 && *hw < 2 + 2 * sf && *k < 65536 => {
            let mask = if *sf == 0 { u32::MAX as u64 } else { u64::MAX };
            Some(mask ^ ((*k as u64) << (16 * hw)))
        }
        _ => None,
    }
}

fn constant(ins: &Ins, known: &State) -> Option<u64> {
    let get = |i: usize| known[ins.a[i] as usize];
    Some(match ins.op.as_str() {
        "Movz" | "Movwide" | "Movnot" => immediate(ins)?,
        "Madd" => get(1)?.wrapping_mul(get(2)?).wrapping_add(get(3)?),
        "Mov" => get(1)?,
        "Add" => get(1)?.wrapping_add(get(2)?),
        "Sub" => get(1)?.wrapping_sub(get(2)?),
        "Mul" => get(1)?.wrapping_mul(get(2)?),
        "Andx" => get(1)? & get(2)?,
        "Orr" => get(1)? | get(2)?,
        "Eor" => get(1)? ^ get(2)?,
        "Addi" => get(1)?.wrapping_add(ins.a[2] as u64),
        "Subi" => get(1)?.wrapping_sub(ins.a[2] as u64),
        _ => return None,
    })
}

fn merge(dest: &mut Option<State>, after: State) {
    if let Some(known) = dest {
        for (k, v) in known.iter_mut().zip(after) {
            if *k != v {
                *k = None;
            }
        }
    } else {
        *dest = Some(after);
    }
}

fn multiply_add(code: &mut Vec<Ins>, keep: u16) -> bool {
    if !code
        .windows(2)
        .any(|pair| pair[0].op == "Mul" && pair[1].op == "Add")
    {
        return false;
    }
    let flow = Flow::new(code, keep);
    let mut gone = vec![false; code.len()];
    for i in 1..code.len() {
        let product = &code[i - 1];
        let sum = &code[i];
        if product.op != "Mul" || sum.op != "Add" || flow.lead[i] {
            continue;
        }
        let temp = product.a[0];
        if temp != sum.a[0] && !flow.unused(i, temp) {
            continue;
        }
        let other = match (temp == sum.a[1], temp == sum.a[2]) {
            (true, false) => sum.a[2],
            (false, true) => sum.a[1],
            _ => continue,
        };
        let args = vec![sum.a[0], product.a[1], product.a[2], other];
        code[i].op = "Madd".into();
        code[i].a = args;
        gone[i - 1] = true;
    }
    squeeze(code, &gone)
}

fn materialize(ins: &mut Ins, value: u64, integer: bool) -> bool {
    if matches!(ins.op.as_str(), "Mov" | "Movz" | "Movwide" | "Movnot") {
        return false;
    }
    if let Ok(literal) = u16::try_from(value) {
        ins.op = "Movz".into();
        ins.a = vec![ins.a[0], literal.into()];
        return true;
    }
    let hw = value.trailing_zeros() / 16;
    if integer && hw > 0 {
        if let Ok(literal) = u16::try_from(value >> (16 * hw)) {
            ins.op = "Movwide".into();
            ins.a = vec![ins.a[0], hw.into(), literal.into()];
            return true;
        }
    }
    false
}

pub(super) fn materialize_word(ins: &mut Ins, value: u64) -> bool {
    if materialize(ins, value, true) {
        return true;
    }
    if matches!(ins.op.as_str(), "Mov" | "Movz" | "Movwide" | "Movnot") {
        return false;
    }
    let sf = u128::from(value > u32::MAX as u64);
    let complement = if sf == 0 { value ^ u32::MAX as u64 } else { !value };
    let half = if complement == 0 { 0 } else { complement.trailing_zeros() / 16 };
    let Ok(literal) = u16::try_from(complement >> (16 * half)) else { return false };
    ins.op = "Movnot".into();
    ins.a = vec![ins.a[0], sf, half.into(), literal.into()];
    true
}

pub(super) fn local_constants(code: &mut [Ins]) -> bool {
    let lead = crate::leaders(code);
    let mut known = [None; 16];
    let mut changed = false;
    for (i, ins) in code.iter_mut().enumerate() {
        if lead[i] {
            known.fill(None);
        }
        if ins.fixed || ins.mark || ins.jumps() || ins.op == "Blr" {
            known.fill(None);
            continue;
        }
        let Some((defs, uses, _)) = crate::shape(&ins.op) else {
            known.fill(None);
            continue;
        };
        if defs == [0] && ins.a[0] < 16 && uses.iter().all(|&j| ins.a[j] < 16) {
            let value = constant(ins, &known);
            known[ins.a[0] as usize] = value;
            if let Some(n) = value {
                changed |= materialize_word(ins, n);
            }
        } else {
            for &j in defs {
                if let Some(slot) = known.get_mut(ins.a[j] as usize) {
                    *slot = None;
                }
            }
        }
    }
    changed
}

fn constants(code: &mut Vec<Ins>, integer: bool) -> bool {
    let n = code.len();
    let mut entry = vec![None; n];
    let lead = leaders(code);
    let mut gone = vec![false; n];
    let mut changed = false;
    let unknown = [None; 16];
    entry[0] = Some(unknown);
    for (i, ins) in code.iter().enumerate() {
        if let Some(head) = ins.to.filter(|&t| t <= i) {
            entry[head] = Some(unknown);
        }
    }
    let mut start = 0;
    let mut initial = unknown;
    let mut delta = 0;
    for (i, ins) in code.iter_mut().enumerate() {
        let Some(mut known) = entry[i] else { continue };
        if lead[i] || start == i {
            start = i;
            initial = known;
            delta = 0;
        }
        if let Some(value) = constant(ins, &known) {
            let d = ins.a[0] as usize;
            gone[i] = known[d] == Some(value);
            known[d] = Some(value);
            if known[d] == initial[d] {
                delta &= !(1u32 << d);
            } else {
                delta |= 1u32 << d;
            }
            if delta == 0 {
                gone[start..=i].fill(true);
                start = i + 1;
            } else if !gone[i] {
                changed |= materialize(ins, value, integer);
            }
        } else {
            start = i + 1;
            for r in ins.defs() {
                known[r as usize] = None;
            }
        }
        if let Some(to) = ins.to.filter(|&t| t > i) {
            merge(&mut entry[to], known);
        }
        if !matches!(ins.op.as_str(), "Branch" | "Ret") {
            merge(&mut entry[i + 1], known);
        }
    }
    squeeze(code, &gone) || changed
}

fn ineligible(code: &[Ins]) -> bool {
    code.len() < 3
        || code.last().is_none_or(|ins| ins.op != "Ret")
        || code.iter().any(|ins| {
            ins.fixed
                || ins.to.is_some_and(|t| t >= code.len())
                || ins.defs().into_iter().chain(ins.uses()).any(|r| r >= 16)
        })
}

pub(super) fn select(code: &mut Vec<Ins>, bytes: u16, keep: u16) -> bool {
    bytes != 0 && !ineligible(code) && select::lower(code, bytes, keep)
}

pub(super) fn lanes(code: &mut Vec<Ins>, bytes: u16, keep: u16) -> bool {
    lanes::expand(code, bytes, keep)
}

pub(super) fn stores(code: &mut Vec<Ins>, writable: u16, keep: u16) -> bool {
    !ineligible(code) && store::lower(code, writable, keep)
}

pub(super) fn write_region(code: &mut Vec<Ins>, base: usize) -> bool {
    let first = code.iter().position(|ins| !ins.mark).unwrap_or(code.len());
    let Some(last) = code.iter().rposition(|ins| ins.op == "Strb") else { return false };
    if base >= 7 || first >= last || ineligible(&code[first..])
        || code[first..].iter().any(|ins| ins.to.is_some())
        || code[first..last].iter().any(|ins| ins.defs().contains(&(base as u128)))
    {
        return false;
    }
    let mut body = code.split_off(first);
    let changed = store::lower(&mut body, 1 << base, 0);
    code.append(&mut body);
    changed
}

pub(super) fn read_span(code: &mut Vec<Ins>, span: super::ReadSpan) -> bool {
    let first = code.iter().position(|ins| !ins.mark).unwrap_or(code.len());
    if span.base >= 8 || ineligible(&code[first..]) || code[first..].iter().any(|ins| ins.to.is_some()) {
        return false;
    }
    let mut body = code.split_off(first);
    let changed = pack::read_span(&mut body, span);
    code.append(&mut body);
    changed
}

pub(super) fn grouped(code: &mut Vec<Ins>, shared: u16, keep: u16) -> bool {
    let start = code.iter().position(|ins| !ins.mark).unwrap_or(code.len());
    if shared == 0 || ineligible(&code[start..]) || code.iter().enumerate().any(|(i, ins)| ins.to.is_some_and(|t| start != 0 || t <= i)) {
        return false;
    }
    let mut body = code.split_off(start);
    let changed = pack::lower(&mut body, shared, keep);
    if changed {
        crate::frames::return_value(&mut body);
        pack::addresses(&mut body, keep);
    }
    code.append(&mut body);
    changed
}

pub(super) fn packed(code: &mut Vec<Ins>, shared: u16, keep: u16) -> bool {
    !ineligible(code) && pack::lower(code, shared, keep)
}

pub(super) fn simplify(code: &mut Vec<Ins>, facts: &Leaf, integer: bool) -> bool {
    if ineligible(code) {
        return false;
    }
    let mut next = code.clone();
    while shrink(&mut next, facts.keep)
        || predicates(&mut next, facts.keep)
        || boolean_store(&mut next)
        || exits(&mut next, facts)
        || prune(&mut next)
        || tails(&mut next)
        || inverse(&mut next)
        || results(&mut next)
        || constants(&mut next, integer)
        || (integer && multiply_add(&mut next, facts.keep))
    {}
    if next.len() < 2 || next.len() >= code.len() {
        return false;
    }
    *code = next;
    true
}

#[cfg(test)]
mod tests;
