use super::{bit, mask, Flow, Ins};
use crate::bulk::{jump, plain};

enum Check {
    Nonzero(u128),
    Equal(u128, u128),
}

struct Scan {
    head: usize,
    first: usize,
    index: u128,
    limits: Vec<u128>,
    bases: Vec<u128>,
    checks: Vec<Check>,
}

fn after(ins: &Ins, tail: usize, end: usize) -> bool {
    ins.to.is_some_and(|t| tail < t && t < end)
}

fn match_loop(code: &[Ins], flow: &Flow, tail: usize, bytes: u16) -> Option<Scan> {
    let branch = code.get(tail)?;
    let head = branch.to?;
    if branch.op != "Branch" || head >= tail || tail - head < 7 {
        return None;
    }
    let step = &code[tail - 1];
    let &[index, source, 1] = step.a.as_slice() else {
        return None;
    };
    if step.op != "Addi"
        || index != source
        || code
            .iter()
            .any(|ins| ins.to.is_some_and(|pc| head < pc && pc <= tail))
        || code[head..=tail].iter().any(|ins| ins.mark || ins.fixed)
    {
        return None;
    }
    let mut limits = Vec::new();
    let mut first = head;
    while let [cmp, out, ..] = &code[first..tail - 1] {
        if cmp.op != "Cmp" || out.op != "Bhs" || cmp.a[0] != index || !after(out, tail, code.len())
        {
            break;
        }
        limits.push(cmp.a[1]);
        first += 2;
    }
    let body = &code[first..tail - 1];
    if body.is_empty() || body.len() > 16 || body.len() % 4 != 0 || limits.len() > 4 {
        return None;
    }
    let mut bases = Vec::new();
    let mut checks = Vec::new();
    let mut writes = 0;
    for chunk in body.chunks_exact(4) {
        let [left, right, test, exit] = chunk else {
            return None;
        };
        if test.op != "Cmp"
            || !after(exit, tail, code.len())
            || left.op != "Ldrb"
            || !matches!(right.op.as_str(), "Movz" | "Ldrb")
            || left.a[0] == right.a[0]
            || !matches!(test.a.as_slice(), [x, y] if (*x == left.a[0] && *y == right.a[0]) || (*x == right.a[0] && *y == left.a[0]))
        {
            return None;
        }
        writes |= bit(left.a[0]) | bit(right.a[0]);
        let mut load = |ins: &Ins| {
            let base = ins.a[1];
            if ins.a[2] != index
                || base >= 7
                || bit(base) & u32::from(bytes) == 0
                || !limits.contains(&(base + 1))
                || base == index
                || base + 1 == index
            {
                return None;
            }
            if let Some(i) = bases.iter().position(|&b| b == base) {
                return Some(i as u128);
            }
            bases.push(base);
            Some((bases.len() - 1) as u128)
        };
        checks.push(match (right.op.as_str(), exit.op.as_str()) {
            ("Movz", "Beq") if right.a[1] == 0 => Check::Nonzero(load(left)?),
            ("Ldrb", "Bne") => Check::Equal(load(left)?, load(right)?),
            _ => return None,
        });
    }
    if writes & (flow.input[head] | bit(index)) != 0
        || bases
            .iter()
            .any(|base| writes & (bit(*base) | bit(*base + 1)) != 0)
        || limits
            .iter()
            .any(|r| !bases.iter().any(|base| *base + 1 == *r))
    {
        return None;
    }
    Some(Scan {
        head,
        first,
        index,
        limits,
        bases,
        checks,
    })
}

pub(super) fn expand(code: &mut Vec<Ins>, bytes: u16, keep: u16) -> bool {
    if bytes == 0
        || super::ineligible(code)
        || code.iter().any(|ins| {
            ins.fixed && !ins.mark
                || ins.op.starts_with('V')
                || matches!(ins.op.as_str(), "Fad" | "Fml" | "Fmd" | "Fmx")
        })
    {
        return false;
    }
    let mut back = code
        .iter()
        .enumerate()
        .filter(|(pc, ins)| ins.to.is_some_and(|t| t <= *pc));
    let Some((tail, _)) = back.next() else {
        return false;
    };
    if back.next().is_some() {
        return false;
    }
    let flow = Flow::new(code, keep);
    let Some(plan) = match_loop(code, &flow, tail, bytes) else {
        return false;
    };
    let used = code.iter().fold(u32::from(keep), |set, ins| {
        set | mask(&ins.uses()) | mask(&ins.defs())
    });
    let mut free = (10..16).filter(|r| bit(*r) & used == 0);
    let (Some(size), Some(tmp)) = (free.next(), free.next()) else {
        return false;
    };
    let mut guards = Vec::new();
    let mut limit = plan.limits[0];
    for &end in &plan.limits[1..] {
        guards.push(plain("Cmp", &[limit, end]));
        guards.push(plain("Csel", &[size, end, limit, 2]));
        limit = size;
    }
    guards.push(plain("Movz", &[tmp, 16]));
    guards.push(plain("Cmp", &[limit, tmp]));
    guards.push(jump("Blo", 0));
    guards.push(plain("Subi", &[size, limit, 16]));
    let head = plan.head + guards.len();
    let mut block = vec![plain("Cmp", &[size, plan.index]), jump("Blo", 0)];
    for (v, base) in plan.bases.iter().enumerate() {
        block.push(plain("Vldr", &[16, v as u128, *base, plan.index]));
    }
    let mut mask = 0;
    for (i, check) in plan.checks.iter().enumerate() {
        let at = match check {
            Check::Nonzero(v) => *v,
            Check::Equal(x, y) => {
                let dst = if plan.checks.len() == 1 {
                    0
                } else if i == 0 {
                    4
                } else {
                    5
                };
                block.push(plain("Vceq", &[dst, *x, *y]));
                dst
            }
        };
        if i == 0 {
            mask = at;
        } else {
            block.push(plain("Vmin", &[6, mask, at]));
            mask = 6;
        }
    }
    block.push(plain("Vminv", &[0, mask]));
    block.push(plain("Vmov", &[tmp, 0]));
    block.push(Ins {
        to: Some(0),
        ..plain("Cbz", &[tmp])
    });
    block.push(plain("Addi", &[plan.index, plan.index, 16]));
    block.push(jump("Branch", head));
    let delta = block.len() + guards.len();
    for ins in &mut block {
        if ins.op == "Blo" || ins.op == "Cbz" {
            ins.to = Some(plan.head + delta);
        }
    }
    for (i, ins) in code.iter_mut().enumerate() {
        if let Some(t) = &mut ins.to {
            if *t > plan.head || i == tail {
                *t += delta;
            }
        }
    }
    for ins in &mut guards {
        if let Some(t) = &mut ins.to {
            *t = plan.head + delta;
        }
    }
    let mut gone = vec![false; code.len()];
    for i in (plan.first..tail - 1).step_by(4) {
        if code[i + 1].op == "Movz" && flow.out[i + 3] & (super::FLAGS | bit(code[i + 1].a[0])) == 0
        {
            gone[i + 1] = true;
            gone[i + 2] = true;
            code[i + 3].op = "Cbz".into();
            code[i + 3].a = vec![code[i].a[0]];
        }
    }
    guards.extend(block);
    gone.splice(plan.head..plan.head, std::iter::repeat_n(false, delta));
    code.splice(plan.head..plan.head, guards);
    super::squeeze(code, &gone);
    true
}
