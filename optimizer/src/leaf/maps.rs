use super::{bit, mask, Flow, Ins};
use crate::bulk::{jump, plain};
use crate::Bound;

struct Shift {
    low: u128,
    high: u128,
    bias: u128,
}

fn shift(body: &[Ins], x: u128, y: u128) -> Option<Shift> {
    if x == y {
        return None;
    }
    match body {
        [op, lo, lower, a, hi, upper, b] => {
            let &[tmp, low] = lo.a.as_slice() else {
                return None;
            };
            let &[second, high] = hi.a.as_slice() else {
                return None;
            };
            let &[d, src, add] = op.a.as_slice() else {
                return None;
            };
            if d != y
                || src != x
                || add >= 4096
                || low > high
                || high > 255
                || [tmp, second].iter().any(|r| [x, y].contains(r))
                || lo.op != "Movz"
                || hi.op != "Movz"
                || lower.op != "Cmp"
                || lower.a != [x, tmp]
                || upper.op != "Cmp"
                || upper.a != [second, x]
                || a.op != "Csel"
                || b.op != "Csel"
                || a.a != [y, y, x, 2]
                || b.a != a.a
            {
                return None;
            }
            let bias = match op.op.as_str() {
                "Addi" => add % 256,
                "Subi" => (256 - add % 256) % 256,
                _ => return None,
            };
            Some(Shift { low, high, bias })
        }
        [c, new, test, choose] => {
            let &[tmp, k] = c.a.as_slice() else {
                return None;
            };
            let &[dest, value] = new.a.as_slice() else {
                return None;
            };
            if c.op != "Movz"
                || new.op != "Movz"
                || dest != y
                || k >= 256
                || value >= 65536
                || tmp == x
                || tmp == y
                || test.op != "Cmp"
                || !(test.a == [x, tmp] || test.a == [tmp, x])
                || choose.op != "Csel"
                || choose.a != [y, y, x, 0]
            {
                return None;
            }
            Some(Shift {
                low: k,
                high: k,
                bias: (value + 256 - k) % 256,
            })
        }
        _ => None,
    }
}

fn imm(reg: u128, value: u128) -> Ins {
    plain("Vimm8", &[reg, value % 32, value / 32])
}

fn plan(
    code: &[Ins],
    head: usize,
    tail: usize,
    read: u16,
    write: u16,
    keep: u16,
    bounds: &[Bound],
) -> Option<Vec<Ins>> {
    let [cmp, exit, load, mapping @ .., store, step, back] = &code[head..=tail] else {
        return None;
    };
    let &[x, src, index] = load.a.as_slice() else {
        return None;
    };
    let &[y, dst, at] = store.a.as_slice() else {
        return None;
    };
    if cmp.op != "Cmp"
        || cmp.a != [index, src + 1]
        || exit.op != "Bhs"
        || exit.to? != tail + 1
        || load.op != "Ldrb"
        || store.op != "Strb"
        || at != index
        || src == dst
        || src >= 15
        || dst >= 15
        || bit(src) & u32::from(read) == 0
        || bit(dst) & u32::from(write) == 0
        || step.op != "Addi"
        || step.a != [index, index, 1]
        || back.op != "Branch"
        || [src, src + 1, dst, dst + 1].contains(&index)
        || src.abs_diff(dst) < 2
        || code
            .iter()
            .any(|ins| ins.to.is_some_and(|to| head < to && to <= tail))
    {
        return None;
    }
    let cap = match mapping {
        [test, choose] if test.op == "Cmp" && choose.op == "Csel" => {
            let &[left, right] = test.a.as_slice() else {
                return None;
            };
            if choose.a != [y, right, left, 2] || left == right {
                return None;
            }
            let reg = if left == x {
                right
            } else if right == x {
                left
            } else {
                return None;
            };
            if reg >= 8
                || reg == index
                || !bounds
                    .iter()
                    .any(|b| b.register == reg as usize && b.max < 256)
                || code[..=tail].iter().any(|i| i.defs().contains(&reg))
            {
                return None;
            }
            Some(reg)
        }
        _ => None,
    };
    let flow = Flow::new(code, keep);
    let writes = code[head + 2..tail - 1]
        .iter()
        .fold(0, |s, ins| s | mask(&ins.defs()));
    let pinned = [src, src + 1, dst, dst + 1, index];
    if writes & (flow.input[head] | mask(&pinned)) != 0 {
        return None;
    }
    let used = code.iter().fold(u32::from(keep) | mask(&pinned), |m, ins| {
        m | mask(&ins.uses()) | mask(&ins.defs())
    });
    let mut spare = (10..16).filter(|r| bit(*r) & used == 0);
    let last = spare.next()?;
    let n = src + 1;
    if head == 0
        || code[head - 1].op != "Movz"
        || code[head - 1].a != [index, 0]
        || code
            .iter()
            .enumerate()
            .any(|(pc, x)| pc != tail && x.to == Some(head))
    {
        return None;
    }
    let mut out = Vec::new();
    let operations = if let Some(reg) = cap {
        out.push(plain("Vdup8", &[1, reg]));
        vec![plain("Vmin", &[4, 0, 1])]
    } else {
        let shift = shift(mapping, x, y)?;
        if shift.low == shift.high {
            out.push(imm(1, shift.low));
            let mut body = vec![plain("Vceq", &[4, 0, 1])];
            if shift.bias != 255 {
                out.push(imm(3, shift.bias));
                body.push(plain("Vmin", &[4, 3, 4]));
            }
            body.push(plain("Vadd8", &[4, 0, 4]));
            body
        } else {
            out.extend([
                imm(1, (256 - shift.low) % 256),
                imm(2, shift.high - shift.low),
                imm(3, shift.bias),
            ]);
            vec![
                plain("Vadd8", &[4, 0, 1]),
                plain("Vge8", &[4, 2, 4]),
                plain("Vmin", &[4, 3, 4]),
                plain("Vadd8", &[4, 0, 4]),
            ]
        }
    };
    let mut returns = Vec::new();
    let other = spare.next();
    let copies = if other.is_some() { 2 } else { 1 };
    for (width, chunks) in [(16, copies), (8, 1)] {
        let skip = out.len() + 2;
        out.extend([
            plain("Movz", &[last, width * chunks]),
            plain("Cmp", &[n, last]),
            jump("Blo", 0),
            plain("Subi", &[last, n, width * chunks]),
        ]);
        let vector = head + out.len();
        for piece in 0..chunks {
            let at = if piece == 0 {
                index
            } else {
                let reg = other?;
                out.push(plain("Addi", &[reg, index, width * piece]));
                reg
            };
            out.push(plain("Vldr", &[width, 0, src, at]));
            out.extend_from_slice(&operations);
            out.push(plain("Vstore", &[width, 4, dst, at]));
        }
        out.extend([
            plain("Addi", &[index, index, width * chunks]),
            plain("Cmp", &[last, index]),
            jump("Bhs", vector),
            plain("Cmp", &[index, n]),
        ]);
        returns.push(out.len());
        out.extend([
            jump("Bhs", 0),
            plain("Mov", &[index, last]),
            jump("Branch", vector),
        ]);
        out[skip].to = Some(head + out.len());
    }
    for site in returns {
        out[site].to = Some(tail + 2 + out.len());
    }
    Some(out)
}

pub(crate) fn expand(
    code: &mut Vec<Ins>,
    read: u16,
    write: u16,
    keep: u16,
    bounds: &[Bound],
) -> bool {
    if read == 0
        || write == 0
        || read & write != 0
        || super::ineligible(code)
        || code.iter().any(|ins| {
            ins.mark
                || ins.op.starts_with('V')
                || matches!(ins.op.as_str(), "Fad" | "Fml" | "Fmd" | "Fmx")
        })
    {
        return false;
    }
    let mut back = code
        .iter()
        .enumerate()
        .filter_map(|(pc, ins)| Some((pc, ins.to.filter(|&to| to <= pc)?)));
    let Some((tail, head)) = back.next() else {
        return false;
    };
    if back.next().is_some() {
        return false;
    }
    let Some(instructions) = plan(code, head, tail, read, write, keep, bounds) else {
        return false;
    };
    let check = code[head].clone();
    code[tail] = jump("Blo", head + 2);
    for ins in code.iter_mut() {
        if let Some(to) = ins.to.as_mut().filter(|to| **to > head) {
            *to += instructions.len() + usize::from(*to > tail);
        }
    }
    code.insert(tail, check);
    code.splice(head..head, instructions);
    true
}
