use super::{bit, mask, squeeze, Flow, Ins, FLAGS};
use crate::bulk::plain;

struct Interval {
    value: u128,
    low: u128,
    high: u128,
}

fn interval(code: &[Ins], flow: &Flow, at: usize) -> Option<Interval> {
    let [a, left, x, b, right, y, sum, zero, test] = &code[at.checked_sub(9)?..at] else {
        return None;
    };
    if code[at].op != "Bne"
        || a.op != "Movz"
        || b.op != "Movz"
        || left.op != "Cmp"
        || right.op != "Cmp"
        || x.op != "CsetLo"
        || y.op != "CsetLo"
        || x.a == y.a
        || x.a == [b.a[0]]
        || sum.op != "Add"
        || sum.a[1..] != [x.a[0], y.a[0]]
        || zero.op != "Movz"
        || zero.a[1] != 0
        || sum.a[0] == zero.a[0]
        || test.a != [sum.a[0], zero.a[0]]
        || flow.out[at] & FLAGS != 0
    {
        return None;
    }
    let (low, high, value) = if left.a[1] == a.a[0] && right.a == [b.a[0], left.a[0]] {
        (a.a[1], b.a[1], left.a[0])
    } else if left.a[0] == a.a[0] && right.a == [left.a[1], b.a[0]] {
        (b.a[1], a.a[1], left.a[1])
    } else {
        return None;
    };
    let writes = code[at - 9..at]
        .iter()
        .fold(0, |m, ins| m | mask(&ins.defs()));
    if low > high || writes & (bit(value) | flow.out[at]) != 0 {
        return None;
    }
    Some(Interval { value, low, high })
}

fn closed(code: &[Ins], start: usize, branch: usize, end: usize) -> bool {
    code[start..end].iter().all(|ins| !ins.fixed && !ins.mark)
        && code
            .iter()
            .enumerate()
            .all(|(i, ins)| i == branch || ins.to.is_none_or(|t| t <= start || t >= end))
}

fn propose(
    code: &[Ins],
    flow: &Flow,
    at: usize,
    bytes: u16,
    keep: u16,
) -> Option<(usize, usize, Vec<Ins>)> {
    let cmp = &code[at - 1];
    let branch = &code[at];
    if cmp.op != "Cmp" || !matches!(branch.op.as_str(), "Blo" | "Bhs" | "Beq" | "Bne") {
        return None;
    }
    let other = branch.to?;
    if !(at + 3..=at + 4).contains(&other) {
        return None;
    }
    let skip = &code[other - 1];
    if skip.op != "Branch" || skip.to != Some(other + 1) || other + 1 >= code.len() {
        return None;
    }
    let left = &code[other - 2];
    let right = &code[other];
    if left.op != "Strb"
        || right.op != "Strb"
        || left.a[1..] != right.a[1..]
        || bit(left.a[1]) & u32::from(bytes) == 0
    {
        return None;
    }
    let mut yes = left.a[0];
    let no = right.a[0];
    let operation = (other == at + 4).then(|| &code[at + 1]);
    if let Some(op) = operation {
        if !matches!(
            op.op.as_str(),
            "Movz" | "Mov" | "Subi" | "Addi" | "Low" | "Add" | "Sub" | "Andx" | "Eor" | "Orr"
        ) || op.a[0] != yes
            || left.a[1..].contains(&yes)
            || !flow.unused(other, yes)
        {
            return None;
        }
    }
    let range = interval(code, flow, at).filter(|_| closed(code, at - 9, at, other + 1));
    let start = at - if range.is_some() { 9 } else { 1 };
    if !closed(code, start, at, other + 1) {
        return None;
    }
    let reserved = flow.input[start] | flow.out[other] | u32::from(keep);
    let mut free = (10..16).filter(|&r| reserved & bit(r) == 0);
    let dest = free.next()?;
    let mut out = Vec::new();
    if let Some(op) = operation {
        let mut conditional = op.clone();
        conditional.a[0] = dest;
        out.push(conditional);
        yes = dest;
    }
    if let Some(range) = range {
        let tmp = free.next()?;
        out.push(plain("Movz", &[tmp, range.low]));
        out.push(plain("Cmp", &[range.value, tmp]));
        out.push(plain("Csel", &[dest, yes, no, 2]));
        out.push(plain("Movz", &[tmp, range.high]));
        out.push(plain("Cmp", &[tmp, range.value]));
        out.push(plain("Csel", &[dest, dest, no, 2]));
    } else {
        let cc = if matches!(branch.op.as_str(), "Blo" | "Bhs") {
            2
        } else {
            0
        };
        let (a, b) = if matches!(branch.op.as_str(), "Bhs" | "Beq") {
            (no, yes)
        } else {
            (yes, no)
        };
        out.push(cmp.clone());
        out.push(plain("Csel", &[dest, a, b, cc]));
    }
    out.push(plain("Strb", &[dest, left.a[1], left.a[2]]));
    Some((start, other + 1, out))
}

pub(super) fn lower(code: &mut Vec<Ins>, bytes: u16, keep: u16) -> bool {
    let mut changed = false;
    loop {
        let flow = Flow::new(code, keep);
        let Some((start, end, instructions)) =
            (1..code.len()).find_map(|i| propose(code, &flow, i, bytes, keep))
        else {
            return changed;
        };
        let split = start + instructions.len();
        code[start..split].clone_from_slice(&instructions);
        let mut gone = vec![false; code.len()];
        gone[split..end].fill(true);
        squeeze(code, &gone);
        changed = true;
    }
}
