use super::{read, Ins};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rotation {
    pub first: usize,
    pub check: usize,
    pub tail: usize,
}

fn backedge(code: &[Ins]) -> Option<(usize, usize)> {
    let mut jumps = code
        .iter()
        .enumerate()
        .filter_map(|(i, ins)| ins.to.filter(|to| *to <= i).map(|to| (to, i)));
    let result = jumps.next()?;
    jumps.next().is_none().then_some(result)
}

pub fn rotated(lines: &[String]) -> Option<Rotation> {
    if !lines
        .iter()
        .any(|s| s.starts_with("Blo ") || s.starts_with("Bhs "))
    {
        return None;
    }
    let code = read(lines)?;
    let (first, tail) = backedge(&code)?;
    let entry = first.checked_sub(1)?;
    let check = tail.checked_sub(1)?;
    if first >= check
        || code[entry].op != "Branch"
        || code[entry].to != Some(check)
        || code[check].op != "Cmp"
        || !matches!(code[tail].op.as_str(), "Blo" | "Bhs")
    {
        return None;
    }
    Some(Rotation { first, check, tail })
}

fn lowers_bound(code: &[Ins], head: usize, tail: usize) -> bool {
    let mut distance = vec![None; code.len()];
    distance[head] = Some(0usize);
    let (mut cycle, mut exit) = (0, 0);
    for i in head..code.len() {
        let Some(steps) = distance[i] else {
            continue;
        };
        let steps = steps + 1;
        let op = code[i].op.as_str();
        if i == tail {
            cycle = steps;
        } else if op == "Ret" {
            exit = exit.max(steps);
        } else {
            let next = (op != "Branch").then_some(i + 1);
            for target in next.into_iter().chain(code[i].to) {
                if target <= i || target >= code.len() {
                    return false;
                }
                distance[target] = distance[target].max(Some(steps));
            }
        }
    }
    cycle > exit && exit > 0
}

pub(super) fn rotate(code: &mut [Ins]) -> bool {
    let Some((head, tail)) = backedge(code) else {
        return false;
    };
    if head + 2 >= tail
        || tail + 1 >= code.len()
        || code[tail].op != "Branch"
        || code[head].op != "Cmp"
        || code[head + 1].to != Some(tail + 1)
    {
        return false;
    }
    let inverse = match code[head + 1].op.as_str() {
        "Bhs" => "Blo",
        "Blo" => "Bhs",
        _ => return false,
    };
    let body = head + 2..tail;
    for (i, ins) in code.iter().enumerate() {
        if ins.fixed || ins.defs().into_iter().chain(ins.uses()).any(|r| r >= 16) {
            return false;
        }
        if let Some(to) = ins.to {
            if to >= code.len()
                || to == head + 1
                || (head + 2..=tail).contains(&to) && !body.contains(&i)
            {
                return false;
            }
        }
    }
    if !lowers_bound(code, head, tail) {
        return false;
    }
    for ins in &mut code[body] {
        if let Some(to) = &mut ins.to {
            if *to <= tail {
                *to -= 1;
            }
        }
    }
    let compare = code[head].clone();
    code[head + 1..tail].rotate_left(1);
    code[head] = Ins {
        op: "Branch".into(),
        a: vec![],
        to: Some(tail - 1),
        fixed: false,
        mark: false,
    };
    code[tail - 1] = compare;
    code[tail] = Ins {
        op: inverse.into(),
        a: vec![],
        to: Some(head + 1),
        fixed: false,
        mark: false,
    };
    true
}

pub(super) fn fold_exits(code: &mut Vec<Ins>) -> bool {
    let Some((head, tail)) = backedge(code) else {
        return false;
    };
    if code[tail].op != "Branch"
        || tail + 1 >= code.len()
        || code.iter().any(|op| op.fixed || op.to.is_some_and(|t| t >= code.len()))
    {
        return false;
    }
    let mut targeted = vec![false; code.len()];
    for target in code.iter().filter_map(|op| op.to) {
        targeted[target] = true;
    }
    let mut gone = vec![false; code.len()];
    for at in head..tail.saturating_sub(1) {
        if code[at].op == "Bne"
            && code[at].to == Some(at + 2)
            && code[at + 1].op == "Branch"
            && code[at + 1].to.is_some_and(|t| t > tail && t - at < 1 << 18)
            && !targeted[at + 1]
        {
            code[at].op = "Beq".into();
            code[at].to = code[at + 1].to;
            gone[at + 1] = true;
        }
    }
    super::squeeze(code, &gone)
}
