use super::{read, Ins};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    pub compare: [usize; 2],
    pub condition: u8,
    pub arms: [usize; 2],
}

pub fn choice(lines: &[String]) -> Option<Choice> {
    let code = read(lines)?;
    let [cmp, pick, ret] = code.as_slice() else {
        return None;
    };
    if cmp.op != "Cmp" || pick.op != "Csel" || pick.a[0] != 0 || ret.op != "Ret" {
        return None;
    }
    if cmp.a.iter().chain(&pick.a[..3]).any(|r| *r >= 16) {
        return None;
    }
    Some(Choice {
        compare: [cmp.a[0] as usize, cmp.a[1] as usize],
        condition: pick.a[3] as u8,
        arms: [pick.a[1] as usize, pick.a[2] as usize],
    })
}

#[derive(Clone, Copy)]
enum Value {
    Input(usize),
    Literal(u64),
}

fn literal(ins: &Ins) -> Option<u64> {
    let value = u16::try_from(*ins.a.last()?).ok()?;
    let shift = if ins.op == "Movwide" {
        16 * ins.a[1]
    } else {
        0
    };
    Some((value as u64) << shift)
}

fn partition(code: &[Ins]) -> Option<([usize; 2], Vec<u64>)> {
    if !(4..=64).contains(&code.len()) || code.last()?.op != "Ret" {
        return None;
    }
    let mut origins = vec![[0u16; 16]; code.len()];
    origins[0] = std::array::from_fn(|i| 1 << i);
    let mut mask = 0u16;
    let mut starts = vec![0, 1, 1 << 63];
    for (i, ins) in code.iter().enumerate() {
        if ins.fixed
            || ins.to.is_some_and(|t| t <= i || t >= code.len())
            || ins.defs().into_iter().chain(ins.uses()).any(|r| r >= 16)
        {
            return None;
        }
        let mut after = origins[i];
        let reg = |j: usize| ins.a[j] as usize;
        match ins.op.as_str() {
            "Cmp" => mask |= after[reg(0)] | after[reg(1)],
            "Cbz" => mask |= after[reg(0)],
            "Mov" => after[reg(0)] = after[reg(1)],
            "Movz" | "Movwide" => {
                after[reg(0)] = 0;
                let v = literal(ins)?;
                starts.extend([v, v.saturating_add(1)]);
            }
            "Bhs" | "Blo" | "Bne" | "Branch" => {}
            "Ret" => continue,
            _ => return None,
        }
        let next = (ins.op != "Branch").then_some(i + 1);
        for to in ins.to.into_iter().chain(next) {
            for (dst, bits) in origins[to].iter_mut().zip(after) {
                *dst |= bits;
            }
        }
    }
    if mask.count_ones() != 2 {
        return None;
    }
    let pair = [
        mask.trailing_zeros() as usize,
        15 - mask.leading_zeros() as usize,
    ];
    starts.sort_unstable();
    starts.dedup();
    if starts.len() > 16 {
        return None;
    }
    let mut samples = Vec::new();
    for (i, &v) in starts.iter().enumerate() {
        samples.push(v);
        if let Some(next) = v.checked_add(1) {
            if starts.get(i + 1) != Some(&next) {
                samples.push(next);
            }
        }
    }
    Some((pair, samples))
}

fn result(code: &[Ins], [a, b]: [usize; 2], x: u64, y: u64) -> Option<u16> {
    let eval = |value| match value {
        Value::Input(n) if n == a => Some(x),
        Value::Input(n) if n == b => Some(y),
        Value::Literal(v) => Some(v),
        _ => None,
    };
    let mut regs: [Value; 16] = std::array::from_fn(Value::Input);
    let mut compared: Option<std::cmp::Ordering> = None;
    let mut pc = 0;
    loop {
        let ins = code.get(pc)?;
        let reg = |j: usize| ins.a[j] as usize;
        pc += 1;
        match ins.op.as_str() {
            "Cmp" => compared = Some(eval(regs[reg(0)])?.cmp(&eval(regs[reg(1)])?)),
            "Mov" => regs[reg(0)] = regs[reg(1)],
            "Movz" | "Movwide" => regs[reg(0)] = Value::Literal(literal(ins)?),
            "Ret" => {
                let Value::Input(v) = regs[0] else {
                    return None;
                };
                let same = x == y && (v == a || v == b);
                return Some(if same { (1 << a) | (1 << b) } else { 1 << v });
            }
            op => {
                let jump = match op {
                    "Branch" => true,
                    "Bne" => !compared?.is_eq(),
                    "Blo" => compared?.is_lt(),
                    "Bhs" => compared?.is_ge(),
                    "Cbz" => eval(regs[reg(0)])? == 0,
                    _ => return None,
                };
                if jump {
                    pc = ins.to?;
                }
            }
        }
    }
}

fn select(code: &[Ins]) -> Option<Choice> {
    let (pair, samples) = partition(code)?;
    let [a, b] = pair;
    let mut possibilities = [[u16::MAX; 2]; 5];
    for &x in &samples {
        for &y in &samples {
            let options = result(code, pair, x, y)?;
            let tests = [
                x == y,
                x >= y,
                y >= x,
                x as i64 >= y as i64,
                y as i64 >= x as i64,
            ];
            for (arms, test) in possibilities.iter_mut().zip(tests) {
                arms[usize::from(!test)] &= options;
            }
        }
    }
    for ((compare, condition), [yes, no]) in [
        ([a, b], 0),
        ([a, b], 2),
        ([b, a], 2),
        ([a, b], 10),
        ([b, a], 10),
    ]
    .into_iter()
    .zip(possibilities)
    {
        if yes != 0 && no != 0 && yes & no == 0 {
            let arms = [yes.trailing_zeros() as usize, no.trailing_zeros() as usize];
            return Some(Choice {
                compare,
                condition,
                arms,
            });
        }
    }
    None
}

pub(super) fn lower(code: &mut Vec<Ins>) -> bool {
    let Some(pick) = select(code) else {
        return false;
    };
    let ins = |op: &str, a: Vec<u128>| Ins {
        op: op.into(),
        a,
        to: None,
        fixed: false,
        mark: false,
    };
    let [a, b] = pick.compare;
    let [yes, no] = pick.arms;
    *code = vec![
        ins("Cmp", vec![a as u128, b as u128]),
        ins(
            "Csel",
            vec![0, yes as u128, no as u128, pick.condition.into()],
        ),
        ins("Ret", vec![]),
    ];
    true
}

fn return_choice(code: &[Ins], keep: u16) -> Option<Vec<Ins>> {
    let first = code.iter().position(|s| s.op == "Cmp")?;
    let (prefix, region) = code.split_at(first);
    let [cmp, test, fall, skip, taken, tail @ ..] = region else { return None };
    if !prefix.iter().all(|s| super::leaf::immediate(s).is_some() && s.a[0] < 16)
        || test.to != Some(first + 4) || skip.op != "Branch" || skip.to != Some(first + 5)
        || code.last()?.op != "Ret" || code.iter().any(|i| i.fixed || i.mark)
    {
        return None;
    }
    let dest = *fall.a.first()?;
    if taken.a.first() != Some(&dest) || dest >= 16 || keep & (1 << dest) != 0 {
        return None;
    }
    match tail {
        [_] if dest == 0 => {}
        [out, _] if out.op == "Mov" && out.a == [0, dest] => {}
        _ => return None,
    }
    let (cc, yes, no) = match test.op.as_str() {
        "Bhs" => (2, taken, fall),
        "Blo" => (2, fall, taken),
        "Beq" => (0, taken, fall),
        "Bne" => (0, fall, taken),
        _ => return None,
    };
    let mut used = keep;
    for r in [cmp, yes, no].into_iter().flat_map(Ins::uses) {
        if r >= 16 {
            return None;
        }
        used |= 1 << r;
    }
    let mut spare = (10..16).filter(|r| used & (1 << r) == 0);
    let mut out = prefix.to_vec();
    let mut arm = |ins: &Ins| {
        if ins.op == "Mov" {
            return (ins.a[1] < 16).then_some(ins.a[1]);
        }
        match super::leaf::immediate(ins) {
            Some(0) => return Some(31),
            Some(_) => {}
            None if matches!(ins.op.as_str(), "Add" | "Sub" | "Addi" | "Subi" | "Lsr8" | "Low" | "Lsli" | "Lsri" | "Andx" | "Eor" | "Orr") => {}
            None => return None,
        }
        let r = spare.next()?;
        let mut load = ins.clone();
        load.a[0] = r;
        out.push(load);
        Some(r)
    };
    let literal = super::leaf::immediate;
    let increment = |ins: &Ins| match (ins.op.as_str(), ins.a.as_slice()) {
        ("Addi", [_, r, 1]) => Some(*r),
        _ if literal(ins) == Some(1) => Some(31),
        _ => None,
    };
    let mut result = cmp.clone();
    match (cc, literal(yes), literal(no)) {
        (2, Some(0), Some(1)) | (0, Some(1), Some(0)) => {
            result.op = if cc == 2 { "CsetLo" } else { "CsetEq" }.into();
            result.a = vec![0];
        }
        _ if increment(yes).is_some() => {
            result.op = "Csinc".into();
            result.a = vec![0, arm(no)?, increment(yes)?, cc ^ 1];
        }
        _ if increment(no).is_some() => {
            result.op = "Csinc".into();
            result.a = vec![0, arm(yes)?, increment(no)?, cc];
        }
        _ => {
            result.op = "Csel".into();
            result.a = vec![0, arm(yes)?, arm(no)?, cc];
        }
    }
    out.extend([cmp.clone(), result, code.last()?.clone()]);
    (out.len() < code.len()).then_some(out)
}

pub(super) fn conditional_return(code: &mut Vec<Ins>, keep: u16) -> bool {
    if let Some(shorter) = return_choice(code, keep) {
        *code = shorter;
        return true;
    }
    false
}
