use super::{Ins, Interval, State};

fn order(state: &mut State, a: usize, b: usize, strict: bool) {
    let (x, y) = (state[a], state[b]);
    let gap = u64::from(strict);
    if x.min.checked_add(gap).is_none_or(|n| n > y.max) {
        return;
    }
    let up = y.origin | y.at_most | y.below;
    for (r, v) in state.iter_mut().enumerate() {
        let same = r == a || v.origin & x.origin != 0;
        if same || (v.at_most | v.below) & x.origin != 0 {
            let less = strict || v.below & x.origin != 0;
            if let Some(limit) = y.max.checked_sub(u64::from(less)).filter(|h| *h >= v.min) {
                v.max = v.max.min(limit);
                v.below |= if less { up } else { y.below };
                v.at_most |= up;
                v.proved = true;
            }
        }
        if r == b || v.origin & y.origin != 0 {
            v.min = v.min.max(x.min + gap);
            v.proved = true;
        }
    }
}

fn equality(state: &mut State, a: usize, b: usize) {
    let (x, y) = (state[a], state[b]);
    let min = x.min.max(y.min);
    let max = x.max.min(y.max);
    if min <= max {
        let joined = Interval {
            min,
            max,
            proved: true,
            origin: x.origin | y.origin,
            below: x.below | y.below,
            at_most: x.at_most | y.at_most,
        };
        for (r, slot) in state.iter_mut().enumerate() {
            if r == a || r == b || slot.origin & joined.origin != 0 {
                *slot = joined;
            }
        }
    }
}

fn exclude(x: &mut Interval, other: Interval) {
    if x.min != x.max {
        if other.exact() == Some(x.min) {
            x.min += 1;
            x.proved = true;
        } else if other.exact() == Some(x.max) {
            x.max -= 1;
            x.proved = true;
        }
    }
    x.below |= x.at_most & other.origin;
}

pub(super) fn compare(ins: &Ins) -> Option<(usize, usize)> {
    match (ins.op.as_str(), ins.a.as_slice()) {
        ("Cmp", [a, b]) if *a < 16 && *b < 16 => Some((*a as usize, *b as usize)),
        _ => None,
    }
}

pub(super) fn branch(state: &mut State, ins: &Ins, flags: Option<(usize, usize)>) -> State {
    let mut taken = *state;
    if let ("Cbz", [r]) = (ins.op.as_str(), ins.a.as_slice()) {
        if let Some(x) = state.get_mut(*r as usize) {
            exclude(x, Interval::number(0));
            taken[*r as usize] = Interval {
                proved: true,
                ..Interval::number(0)
            };
        }
    } else if let Some((a, b)) = flags {
        let (yes, no) = if matches!(ins.op.as_str(), "Blo" | "Beq") {
            (&mut taken, state)
        } else {
            (state, &mut taken)
        };
        match ins.op.as_str() {
            "Blo" | "Bhs" => {
                order(yes, a, b, true);
                order(no, b, a, false);
            }
            "Beq" | "Bne" => {
                equality(yes, a, b);
                let (x, y) = (no[a], no[b]);
                exclude(&mut no[a], y);
                exclude(&mut no[b], x);
            }
            _ => {}
        }
    }
    taken
}

pub(super) fn decide(state: &State, ins: &Ins, flags: Option<(usize, usize)>) -> Option<bool> {
    if let ("Cbz", [r]) = (ins.op.as_str(), ins.a.as_slice()) {
        let x = state.get(usize::try_from(*r).ok()?)?;
        return (x.proved && (x.min > 0 || x.max == 0)).then_some(x.max == 0);
    }
    let (a, b) = flags?;
    let (x, y) = (state[a], state[b]);
    if !x.proved && !y.proved {
        return None;
    }
    let lt = |u: Interval, v: Interval| u.max < v.min || u.below & v.origin != 0;
    let equal = a == b || x.origin & y.origin != 0 || x.exact().is_some() && x.exact() == y.exact();
    match ins.op.as_str() {
        "Blo" | "Bhs" if lt(x, y) => Some(ins.op == "Blo"),
        "Blo" | "Bhs" if equal || y.max <= x.min || y.at_most & x.origin != 0 => {
            Some(ins.op == "Bhs")
        }
        "Beq" | "Bne" if equal => Some(ins.op == "Beq"),
        "Beq" | "Bne" if lt(x, y) || lt(y, x) => Some(ins.op == "Bne"),
        _ => None,
    }
}

pub(super) fn prune(code: &mut Vec<Ins>, edges: &[Option<bool>]) -> bool {
    if !edges.iter().any(Option::is_some)
        || code.last().is_none_or(|s| s.op != "Ret")
        || code.iter().any(|s| {
            s.mark
                || s.op == "Blr"
                || s.to.is_some_and(|t| match s.op.as_str() {
                    "Adr" => t != code.len() || s.a != [29],
                    _ => t >= code.len(),
                })
        })
    {
        return false;
    }
    let mut gone = vec![true; code.len()];
    gone[0] = false;
    for (i, s) in code.iter().enumerate() {
        if gone[i] {
            if s.fixed {
                return false;
            }
            continue;
        }
        if let Some(t) = s.to.filter(|_| s.op != "Adr") {
            if edges[i] != Some(false) {
                gone[t] = false;
            }
        }
        if edges[i] != Some(true) && !matches!(s.op.as_str(), "Branch" | "Ret") {
            gone[i + 1] = false;
        }
    }
    for (i, s) in code.iter_mut().enumerate() {
        if let Some(jump) = edges[i] {
            if jump {
                s.op = "Branch".into();
                s.a.clear();
            } else {
                gone[i] = true;
            }
        }
    }
    super::squeeze(code, &gone);
    let flags = crate::fuse::flagged(code);
    let mut next = code.len();
    gone.truncate(next);
    for (i, s) in code.iter().enumerate().rev() {
        gone[i] = !s.fixed
            && (s.op == "Cmp" && !flags[i] || s.op == "Branch" && s.to.is_some_and(|t| t <= next));
        if !gone[i] {
            next = i;
        }
    }
    super::squeeze(code, &gone);
    true
}
