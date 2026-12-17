use super::{leaders, live, shape, squeeze, temp, Ins};
use std::collections::BTreeMap;

fn eligible(ins: &Ins) -> bool {
    !ins.fixed
        && !ins.mark
        && ins.to.is_none()
        && matches!(
            ins.op.as_str(),
            "Movz"
                | "Movwide"
                | "Movnot"
                | "Mov"
                | "Add"
                | "Sub"
                | "Mul"
                | "Madd"
                | "Addi"
                | "Subi"
                | "Lsli"
                | "Lsri"
                | "Lsr8"
                | "Low"
                | "Andx"
                | "Orr"
                | "Eor"
                | "Ldrb"
                | "Strb"
                | "Ldrq"
                | "Strq"
                | "Packed"
                | "Store"
                | "Rev"
        )
        && ins.defs().into_iter().chain(ins.uses()).all(|r| r < 16)
}

struct Operation {
    args: Vec<(usize, usize)>,
    required: bool,
    kept: bool,
}

fn block(code: &[Ins]) -> Option<Vec<Ins>> {
    let mut names = std::array::from_fn::<_, 16, _>(|r| r);
    let mut nodes = Vec::with_capacity(code.len());
    let mut values = BTreeMap::new();
    let mut repeated = false;
    for (i, ins) in code.iter().enumerate() {
        let (defs, uses, _) = shape(&ins.op)?;
        let args: Vec<_> = uses
            .iter()
            .map(|&p| (p, names[ins.a[p] as usize]))
            .collect();
        let required = defs.is_empty()
            || !temp(ins.a[0])
            || matches!(ins.op.as_str(), "Ldrb" | "Ldrq" | "Packed");
        if !defs.is_empty() {
            let id = 16 + i;
            let result = if required {
                id
            } else {
                let mut key = ins.a[1..].to_vec();
                for &(p, arg) in &args {
                    key[p - 1] = arg as u128;
                }
                *values.entry((ins.op.as_str(), key)).or_insert(id)
            };
            repeated |= result != id;
            names[ins.a[0] as usize] = result;
        }
        nodes.push(Operation {
            args,
            required,
            kept: false,
        });
    }
    if !repeated {
        return None;
    }
    let mut end = vec![0; 16 + code.len()];
    for (i, node) in nodes.iter_mut().enumerate().rev() {
        if node.required || end[16 + i] > i {
            node.kept = true;
            for &(_, id) in &node.args {
                end[id] = end[id].max(i);
            }
        }
    }
    let mut places: Vec<u128> = (0..16).collect();
    places.resize(end.len(), 0);
    let mut busy: [usize; 16] = end[..16].try_into().ok()?;
    let mut out = Vec::with_capacity(code.len());
    for (i, node) in nodes.iter().enumerate() {
        if !node.kept {
            continue;
        }
        let mut ins = code[i].clone();
        for &(p, id) in &node.args {
            ins.a[p] = places[id];
        }
        if !shape(&ins.op)?.0.is_empty() {
            let mut d = ins.a[0] as usize;
            if d >= 10 && busy[d] > i {
                d = (10..16).find(|&r| busy[r] <= i)?;
            }
            busy[d] = end[16 + i];
            ins.a[0] = d as u128;
            places[16 + i] = d as u128;
        }
        out.push(ins);
    }
    (out.len() < code.len()).then_some(out)
}

pub(super) fn share(code: &mut Vec<Ins>) -> bool {
    let lead = leaders(code);
    let alive = live(code);
    let mut gone = vec![false; code.len()];
    let mut i = 0;
    while i < code.len() {
        if !eligible(&code[i]) {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        while i < code.len() && !lead[i] && eligible(&code[i]) {
            i += 1;
        }
        if alive[i - 1] != 0 || i - start < 3 {
            continue;
        }
        if let Some(next) = block(&code[start..i]) {
            gone[start + next.len()..i].fill(true);
            for (j, ins) in next.into_iter().enumerate() {
                code[start + j] = ins;
            }
        }
    }
    squeeze(code, &gone)
}
