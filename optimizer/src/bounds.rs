use super::{shape, squeeze, Ins};

mod paths;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub register: usize,
    pub min: u64,
    pub max: u64,
    pub below: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Interval {
    min: u64,
    max: u64,
    proved: bool,
    origin: u16,
    below: u16,
    at_most: u16,
}

const UNKNOWN: Interval = Interval {
    min: 0,
    max: u64::MAX,
    proved: false,
    origin: 0,
    below: 0,
    at_most: 0,
};
type State = [Interval; 16];

impl Interval {
    fn number(value: u64) -> Self {
        Self {
            min: value,
            max: value,
            ..UNKNOWN
        }
    }

    fn exact(self) -> Option<u64> {
        (self.min == self.max).then_some(self.min)
    }

    fn with(self, min: u64, max: u64) -> Self {
        Self {
            min,
            max,
            proved: self.proved,
            ..UNKNOWN
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            min: self.min.min(other.min),
            max: self.max.max(other.max),
            proved: self.proved || other.proved,
            origin: self.origin & other.origin,
            below: self.below & other.below,
            at_most: self.at_most & other.at_most,
        }
    }
}

fn mask_width(k: u128) -> Option<u64> {
    match k {
        1..=63 => Some((1u64 << k) - 1),
        64 => Some(u64::MAX),
        _ => None,
    }
}

fn binary(op: &str, x: Interval, y: Interval) -> Option<Interval> {
    let (min, max) = match op {
        "Add" | "Addi" => (x.min.checked_add(y.min)?, x.max.checked_add(y.max)?),
        "Sub" if (y.below | y.at_most | y.origin) & x.origin != 0 => {
            (x.min.saturating_sub(y.max), x.max.checked_sub(y.min)?)
        }
        "Sub" | "Subi" => (x.min.checked_sub(y.max)?, x.max.checked_sub(y.min)?),
        "Mul" | "Lsli" => (x.min.checked_mul(y.min)?, x.max.checked_mul(y.max)?),
        "Udiv" if x.below & y.origin != 0 => (0, 0),
        "Udiv" if x.origin & y.origin != 0 && x.min.max(y.min) > 0 => (1, 1),
        "Udiv" | "Lsri" | "Lsr8" if y.min != 0 => (x.min / y.max, x.max / y.min),
        "Andx" => (0, x.max.min(y.max)),
        _ => return None,
    };
    Some(Interval {
        min,
        max,
        proved: x.proved || y.proved,
        ..UNKNOWN
    })
}

fn value(ins: &Ins, state: &State) -> Option<Interval> {
    let reg = |i: usize| state[ins.a[i] as usize];
    let op = ins.op.as_str();
    match op {
        "Movz" | "Movwide" | "Movnot" => super::leaf::immediate(ins).map(Interval::number),
        "Mov" => Some(reg(1)),
        "Csel" => Some(reg(1).join(reg(2))),
        "Madd" => binary("Add", binary("Mul", reg(1), reg(2))?, reg(3)),
        "Ldrb" => Some(UNKNOWN.with(0, 255)),
        "Low" => {
            let x = reg(1);
            let m = mask_width(ins.a[2])?;
            Some(if x.max <= m { x } else { x.with(0, m) })
        }
        "Lsr8" => binary(op, reg(1), Interval::number(256)),
        "Lsli" | "Lsri" if ins.a[2] < 64 => binary(op, reg(1), Interval::number(1 << ins.a[2])),
        "Addi" | "Subi" if ins.a[2] < 4096 => binary(op, reg(1), Interval::number(ins.a[2] as u64)),
        "Add" | "Sub" | "Mul" | "Udiv" | "Andx" => binary(op, reg(1), reg(2)),
        _ => None,
    }
}

fn identity(ins: &Ins, state: &State) -> Option<u128> {
    let left = *ins.a.get(1)?;
    let x = *state.get(usize::try_from(left).ok()?)?;
    if matches!(ins.op.as_str(), "Addi" | "Subi") && x.proved && ins.a[2] == 0 {
        return Some(left);
    }
    if ins.op == "Low" {
        return (x.proved && x.max <= mask_width(ins.a[2])?).then_some(left);
    }
    if !matches!(
        ins.op.as_str(),
        "Add" | "Sub" | "Mul" | "Andx" | "Orr" | "Eor"
    ) {
        return None;
    }
    let right = ins.a[2];
    let y = state[right as usize];
    let unit = |x: Interval, y: Interval| {
        if !x.proved && !y.proved {
            return false;
        }
        match (ins.op.as_str(), y.exact()) {
            ("Add" | "Sub" | "Orr" | "Eor", Some(0)) | ("Mul", Some(1)) => y.proved,
            ("Andx", Some(m)) => m & m.wrapping_add(1) == 0 && x.max <= m,
            _ => false,
        }
    };
    if unit(x, y) {
        Some(left)
    } else if ins.op != "Sub" && unit(y, x) {
        Some(right)
    } else {
        None
    }
}

pub(super) fn simplify(
    code: &mut Vec<Ins>,
    bounds: &[Bound],
    returns: &[Option<(u64, u64)>],
) -> bool {
    if bounds.is_empty() && returns.iter().all(Option::is_none)
        || returns.iter().flatten().any(|(a, b)| a > b)
        || code.iter().filter(|ins| ins.op == "Blr").count() != returns.len()
        || code.iter().enumerate().any(|(i, ins)| {
            (ins.op == "Blr" && (!ins.fixed || ins.a != [29]))
                || ins.to.is_some_and(|t| t <= i || t > code.len())
        })
    {
        return false;
    }
    let mut state: State = std::array::from_fn(|i| Interval {
        origin: 1 << i,
        ..UNKNOWN
    });
    for b in bounds {
        if b.min > b.max
            || b.register >= 8
            || b.below >= 256
            || b.below & (1 << b.register) != 0
            || state[b.register].proved
        {
            return false;
        }
        state[b.register] = Interval {
            min: b.min,
            max: b.max,
            proved: true,
            origin: 1 << b.register,
            below: b.below,
            at_most: b.below,
        };
    }
    let mut incoming = std::collections::BTreeMap::<usize, State>::new();
    let mut changed = false;
    let mut live = true;
    let mut results = returns.iter();
    let mut comparison = None;
    let mut edges = vec![None; code.len()];
    for (pc, ins) in code.iter_mut().enumerate() {
        let flags = comparison.take().filter(|_| !incoming.contains_key(&pc));
        if let Some(other) = incoming.remove(&pc) {
            if live {
                for (x, y) in state.iter_mut().zip(other) {
                    *x = x.join(y);
                }
            } else {
                state = other;
                live = true;
            }
        }
        if ins.op == "Blr" {
            let bounds = results.next().copied().flatten();
            state = [UNKNOWN; 16];
            if let Some((min, max)) = bounds {
                state[0] = Interval {
                    min,
                    max,
                    proved: true,
                    ..UNKNOWN
                };
            }
            continue;
        }
        if !live {
            continue;
        }
        if ins.fixed {
            if ins.op == "Mov" && !ins.mark {
                let value = state.get(ins.a[1] as usize).copied().unwrap_or(UNKNOWN);
                if let Some(slot) = state.get_mut(ins.a[0] as usize) {
                    *slot = value;
                }
            } else if ins.mark {
                state[9] = UNKNOWN;
                state[10] = UNKNOWN;
            } else if !matches!(ins.op.as_str(), "Subsp" | "Addsp" | "Strx") {
                if matches!(ins.op.as_str(), "Adr" | "Ldrx" | "Spadd") {
                    if let Some(slot) = state.get_mut(ins.a[0] as usize) {
                        *slot = UNKNOWN;
                    }
                } else {
                    state = [UNKNOWN; 16];
                }
            }
            continue;
        }
        comparison = paths::compare(ins);
        if let Some(target) = ins.to {
            edges[pc] = paths::decide(&state, ins, flags);
            let taken = paths::branch(&mut state, ins, flags);
            incoming
                .entry(target)
                .and_modify(|old| {
                    for (x, y) in old.iter_mut().zip(taken) {
                        *x = x.join(y);
                    }
                })
                .or_insert(taken);
        }
        live = !matches!(ins.op.as_str(), "Branch" | "Ret");
        let Some((defs, uses, _)) = shape(&ins.op) else {
            state = [UNKNOWN; 16];
            continue;
        };
        if defs.len() != 1 || defs.iter().chain(uses).any(|&i| ins.a[i] >= 16) {
            for &i in defs {
                if let Some(slot) = state.get_mut(ins.a[i] as usize) {
                    *slot = UNKNOWN;
                }
            }
            continue;
        }
        let dest = ins.a[0];
        let mut result = value(ins, &state).unwrap_or(UNKNOWN);
        if !matches!(
            ins.op.as_str(),
            "Mov" | "Movz" | "Movwide" | "Movnot" | "Ldrb" | "Ldrq" | "Packed"
        ) {
            if result.proved && result.exact().is_some_and(|v| super::leaf::materialize_word(ins, v)) {
                changed = true;
            } else if let Some(src) = identity(ins, &state) {
                result = state[src as usize];
                ins.op = "Mov".into();
                ins.a = vec![dest, src];
                changed = true;
            }
        }
        state[dest as usize] = result;
    }
    changed |= paths::prune(code, &edges);
    if changed {
        let gone: Vec<_> = code
            .iter()
            .map(|ins| !ins.fixed && ins.op == "Mov" && ins.a[0] == ins.a[1])
            .collect();
        squeeze(code, &gone);
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{read, render};

    fn range(register: usize, min: u64, max: u64) -> Bound {
        Bound {
            register,
            min,
            max,
            below: 0,
        }
    }

    fn run(text: &[&str], bounds: &[Bound]) -> Vec<String> {
        let lines = text.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let mut code = read(&lines).unwrap();
        if simplify(&mut code, bounds, &[]) {
            render(&code, false)
        } else {
            lines
        }
    }

    #[test]
    fn cutoff_and_arithmetic() {
        let ops = ["Addi 3 0 3", "Low 4 3 8", "Ret"];
        assert_eq!(
            run(&ops, &[range(0, 0, 252)]),
            ["Addi 3 0 3", "Mov 4 3", "Ret"]
        );
        assert_eq!(run(&ops, &[range(0, 0, 253)]), ops);
        let mask = ["Low 0 0 8", "Ret"];
        assert_eq!(run(&mask, &[range(0, 0, 255)]), ["Ret"]);
        assert_eq!(run(&mask, &[range(0, 0, 256)]), mask);
        assert_eq!(run(&mask, &[range(0, 256, 256)]), mask);
        for bounds in [
            vec![],
            vec![range(0, 9, 7)],
            vec![range(8, 0, 0)],
            vec![range(0, 0, 0), range(0, 0, 1)],
        ] {
            assert_eq!(run(&mask, &bounds), mask);
        }
        let a = Interval::number(u64::MAX);
        let z = Interval::number(0);
        assert_eq!(binary("Udiv", a, z), None);
        assert_eq!(binary("Mul", a, a), None);
        assert_eq!(binary("Add", a, a), None);
        assert_eq!(binary("Sub", z, a), None);
        assert_eq!(mask_width(64), Some(u64::MAX));
        assert_eq!(mask_width(0), None);
        assert_eq!(mask_width(65), None);
    }

    #[test]
    fn division_requires_a_single_quotient() {
        let op = ["Udiv 3 0 1", "Ret"];
        assert_eq!(
            run(&op, &[range(0, 20, 23), range(1, 8, 10)]),
            ["Movz 3 2", "Ret"]
        );
        assert_eq!(run(&op, &[range(0, 20, 24), range(1, 8, 10)]), op);
        assert_eq!(run(&op, &[range(0, 20, 23), range(1, 0, 10)]), op);
        assert_eq!(run(&op, &[range(0, 65536, 65536), range(1, 1, 1)]), ["Ext (Movw 1 2 3 1 1)", "Ret"]);
        assert_eq!(run(&op, &[range(0, 65537, 65537), range(1, 1, 1)]), op);
        let hi = u32::MAX as u64;
        let shift = ["Lsr8 3 0", "Ret"];
        assert_eq!(run(&shift, &[range(0, hi * 256, hi * 256 + 255)]), ["Ext (Movw 0 0 3 0 0)", "Ret"]);
        assert_eq!(run(&shift, &[range(0, hi * 256, hi * 256 + 256)]), shift);
        assert_eq!(run(&["Lsr8 3 0"], &[range(0, 512, 767)]), ["Movz 3 2"]);
    }

    #[test]
    fn relation_follows_values_and_not_reassigned_registers() {
        let mut fact = range(0, 0, u64::MAX);
        fact.below = 2;
        let ops = ["Mov 5 1", "Mov 1 2", "Udiv 3 0 1", "Udiv 4 0 5", "Ret"];
        assert_eq!(
            run(&ops, &[fact]),
            ["Mov 5 1", "Mov 1 2", "Udiv 3 0 1", "Movz 4 0", "Ret"]
        );
        for change in [
            "Mov 0 2",
            "Mov 1 0",
            "Addi 0 0 1",
            "Movz 1 1",
            "Ldrb 0 4 5",
            "Ldrx 1 0",
        ] {
            let ops = [change, "Udiv 3 0 1", "Ret"];
            assert_eq!(run(&ops, &[fact]), ops);
        }
        let ops = ["Mov 5 0", "Mov 0 2", "Udiv 3 5 1", "Ret"];
        assert_eq!(run(&ops, &[fact])[2], "Movz 3 0");
        fact.below = 1;
        assert_eq!(run(&ops, &[fact]), ops);
    }

    #[test]
    fn join_preserves_only_common_consequences() {
        let ops = ["Mov 4 0", "Bhs 8", "Mov 4 1", "Low 3 4 8", "Ret"];
        let small = range(0, 0, 255);
        assert_eq!(run(&ops, &[small]), ops);
        assert_eq!(run(&ops, &[small, range(1, 3, 255)])[3], "Mov 3 4");
        assert_eq!(run(&ops, &[small, range(1, 3, 256)]), ops);
        let mut x = range(0, 0, u64::MAX);
        x.below = 4;
        let mut y = range(1, 0, u64::MAX);
        let ops = ["Mov 4 0", "Bhs 8", "Mov 4 1", "Udiv 3 4 2", "Ret"];
        assert_eq!(run(&ops, &[x, y]), ops);
        y.below = 4;
        assert_eq!(run(&ops, &[x, y])[3], "Movz 3 0");
        let skip = ["Branch 8", "Mov 0 1", "Low 3 0 8", "Ret"];
        assert_eq!(run(&skip, &[small])[2], "Mov 3 0");
    }

    #[test]
    fn effect_barriers_survive_even_for_singleton_inputs() {
        for barrier in ["Blr 29", "Branch 0", "Bhs 0"] {
            let ops = ["Low 3 0 8", barrier, "Ret"];
            assert_eq!(run(&ops, &[range(0, 1, 1)]), ops);
        }
        let ops = ["Strb 0 1 2", "Ldrb 0 1 2", "Low 3 0 8", "Ret"];
        assert_eq!(run(&ops, &[range(0, 1, 1)]), ops);
        let ops = ["Mov 9 0", "Movz 10 65000", "Mov 9 10", "Low 3 9 8", "Ret"];
        assert_eq!(run(&ops, &[range(0, 1, 1)]), ops);
    }

    fn returned(text: &[&str], facts: &[Option<(u64, u64)>]) -> Vec<String> {
        let lines = text.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        let mut code = read(&lines).unwrap();
        if simplify(&mut code, &[], facts) {
            render(&code, false)
        } else {
            lines
        }
    }

    #[test]
    fn only_the_matching_return_establishes_a_range() {
        let byte = Some((0, 255));
        let ops = ["Blr 29", "Low 4 0 8", "Blr 29", "Low 7 0 8", "Ret"];
        assert_eq!(
            returned(&ops, &[byte, None]),
            ["Blr 29", "Mov 4 0", "Blr 29", "Low 7 0 8", "Ret"]
        );
        assert_eq!(
            returned(&ops, &[None, byte]),
            ["Blr 29", "Low 4 0 8", "Blr 29", "Mov 7 0", "Ret"]
        );
        for invalid in [
            &[None, Some((7, 6))][..],
            &[byte],
            &[byte, byte, byte],
            &[None, None],
        ] {
            assert_eq!(returned(&ops, invalid), ops);
        }
        let other = ["Blr 28", "Low 4 0 8", "Ret"];
        assert_eq!(returned(&other, &[byte]), other);
    }

    #[test]
    fn return_ranges_join_at_control_flow_edges_and_stop_at_calls() {
        let byte = Some((0, 255));
        let skip = ["Bhs 8", "Blr 29", "Low 4 0 8", "Ret"];
        assert_eq!(returned(&skip, &[byte]), skip);
        let ops = ["Blr 29", "Mov 2 0", "Blr 29", "Low 4 2 8", "Ret"];
        assert_eq!(returned(&ops, &[byte, byte]), ops);
        let alternative = ["Bhs 12", "Blr 29", "Branch 8", "Blr 29", "Low 4 0 8", "Ret"];
        assert_eq!(returned(&alternative, &[byte, Some((0, 256))]), alternative);
        assert_eq!(returned(&alternative, &[byte, Some((1, 45))])[4], "Mov 4 0");
        let unreachable = ["Branch 8", "Blr 29", "Blr 29", "Low 4 0 8", "Ret"];
        assert_eq!(returned(&unreachable, &[byte, None]), unreachable);
        assert_eq!(returned(&unreachable, &[None, byte])[3], "Mov 4 0");
    }

    #[test]
    fn intervals_cover_every_small_result() {
        for a in 0..8 {
            for b in a..8 {
                for c in 0..8 {
                    for d in c..8 {
                        for op in ["Add", "Sub", "Mul", "Udiv", "Andx"] {
                            let Some(bound) = binary(op, UNKNOWN.with(a, b), UNKNOWN.with(c, d))
                            else {
                                assert!(op == "Sub" && a < d || op == "Udiv" && c == 0);
                                continue;
                            };
                            for x in a..=b {
                                for y in c..=d {
                                    let v = match op {
                                        "Add" => x + y,
                                        "Sub" => x - y,
                                        "Mul" => x * y,
                                        "Udiv" => x / y,
                                        _ => x & y,
                                    };
                                    assert!((bound.min..=bound.max).contains(&v));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
