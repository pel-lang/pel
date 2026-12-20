#![forbid(unsafe_code)]

mod bounds;
mod slots;
mod access;
pub use access::{Offset, ReadSpan};
pub use bounds::Bound;
mod bulk;
mod choice;
mod copies;
#[cfg(test)]
mod frame_tests;
#[cfg(test)]
mod dispatch_tests;
mod fuse;
#[cfg(test)]
mod within_tests;
mod leaf;
mod values;
mod frames;
mod rotate;

pub use rotate::{rotated, Rotation};

pub use choice::{choice, Choice};

const TOP: u128 = 1 << 64;

static QUIET_MARKS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn quiet_marks(on: bool) {
    QUIET_MARKS.store(on, std::sync::atomic::Ordering::Relaxed);
}

static SEP_WITHIN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn sep_within(on: bool) {
    SEP_WITHIN.store(on, std::sync::atomic::Ordering::Relaxed);
}

fn sep_within_on() -> bool {
    SEP_WITHIN.load(std::sync::atomic::Ordering::Relaxed)
}

#[derive(Clone)]
struct Ins {
    op: String,
    a: Vec<u128>,
    to: Option<usize>,
    fixed: bool,
    mark: bool,
}

const FIXED: [&str; 7] = ["Subsp", "Addsp", "Strx", "Ldrx", "Blr", "Spadd", "Adr"];

fn shape(op: &str) -> Option<(&'static [usize], &'static [usize], bool)> {
    Some(match op {
        "Movz" | "Movwide" | "Movnot" | "ByteOnes" => (&[0], &[], false),
        "Csel" | "Csinc" => (&[0], &[1, 2], false),
        "Madd" => (&[0], &[1, 2, 3], false),
        "Mov" | "Lsr8" | "Rev" | "Sxt" | "Addiw" | "Subiw" => (&[0], &[1], false),
        "Add" | "Sub" | "Mul" | "Udiv" | "Andx" | "Orr" | "Eor" => (&[0], &[1, 2], false),
        "Addi" | "Subi" | "Lsli" | "Lsri" | "Low" => (&[0], &[1], false),
        "Addw" => (&[0], &[1, 2], false),
        "Cmp" => (&[], &[0, 1], false),
        "CsetEq" | "CsetLo" => (&[0], &[], false),
        "Vldr" => (&[], &[2, 3], false),
        "Vdup8" => (&[], &[1], false),
        "Vstore" => (&[], &[2, 3], false),
        "Vadd8" | "Vge8" | "Vimm8" => (&[], &[], false),
        "Vceq" | "Vmin" | "Vminv" => (&[], &[], false),
        "Vmov" => (&[0], &[], false),
        "Ldrb" | "Ldrq" | "Packed" | "ScaledLoad" | "SignedLoad" | "Elem" => (&[0], &[1, 2], false),
        "Strb" | "Strq" | "Store" | "ScaledStore" | "Pairs" => (&[], &[0, 1, 2], false),
        "OffsetLoad" => (&[0], &[1], false),
        "OffsetStore" => (&[], &[0, 1], false),
        "Pair" => (&[0, 1], &[2], false),
        "Cbz" => (&[], &[0], true),
        "Branch" | "Beq" | "Bne" | "Blo" | "Bhs" => (&[], &[], true),
        "Ret" | "Fad" | "Fml" => (&[], &[], false),
        "Fmd" => (&[], &[1], false),
        "Fmx" => (&[0], &[], false),
        _ => return None,
    })
}

fn temp(r: u128) -> bool {
    (10..16).contains(&r)
}

impl Ins {
    fn defs(&self) -> Vec<u128> {
        if self.fixed && self.op == "Blr" {
            return (10..16).collect();
        }
        if self.fixed && !self.mark && ["Ldrx", "Spadd", "Adr"].contains(&self.op.as_str()) {
            return vec![self.a[0]];
        }
        if self.fixed && (self.mark || self.op != "Mov") {
            return vec![];
        }
        shape(&self.op).map(|s| s.0.iter().map(|i| self.a[*i]).collect()).unwrap_or_default()
    }

    fn uses(&self) -> Vec<u128> {
        if self.fixed && self.op == "Blr" {
            return vec![];
        }
        if self.fixed && !self.mark && ["Subsp", "Addsp", "Ldrx", "Spadd", "Adr"].contains(&self.op.as_str()) {
            return vec![];
        }
        if self.fixed && !self.mark && self.op == "Strx" {
            return vec![self.a[0]];
        }
        if self.fixed && self.mark && QUIET_MARKS.load(std::sync::atomic::Ordering::Relaxed) {
            return vec![];
        }
        if self.fixed && (self.mark || self.op != "Mov") {
            return (10..16).collect();
        }
        shape(&self.op).map(|s| s.1.iter().map(|i| self.a[*i]).collect()).unwrap_or_default()
    }

    fn jumps(&self) -> bool {
        (self.to.is_some() && self.op != "Adr") || self.op == "Ret" || self.fixed
    }

    fn pure(&self) -> bool {
        !self.jumps() && !self.fixed && !["Vstore", "Store", "OffsetStore", "ScaledStore", "Strb", "Strq", "Pairs", "Cmp"].contains(&self.op.as_str())
    }
}

fn extended(text: &str) -> Option<Ins> {
    if let Some(body) = text.strip_prefix("Vector (").and_then(|v| v.strip_suffix(')')) {
        let mut words = body.split_whitespace();
        let op = words.next()?;
        let a = words.map(|x| x.parse::<u128>().ok()).collect::<Option<Vec<_>>>()?;
        match (op, a.as_slice()) {
            ("Vldr", [8 | 16, d, b, x]) if *d < 8 && *b < 31 && *x < 31 => {}
            ("Vceq" | "Vmin", [d, x, y]) if *d < 8 && *x < 8 && *y < 8 => {}
            ("Vminv", [d, x]) if *d < 8 && *x < 8 => {}
            ("Vmov", [d, x]) if *d < 31 && *x < 8 => {}
            _ => return None,
        }
        return Some(Ins { op: op.into(), a, to: None, fixed: false, mark: false });
    }
    let value = text.strip_prefix("Ext (")?.strip_suffix(')')?;
    let mut words = value.split_whitespace();
    let kind = words.next()?;
    let args: Vec<u128> = words.map(|v| v.parse().ok()).collect::<Option<_>>()?;
    let (name, operands) = match (kind, args.as_slice()) {
        ("LogI", [1, 1, d, 31, 0, 0, 48]) if *d < 31 => ("ByteOnes", vec![*d]),
        ("Ldsr", [sz @ 0..=1, 3, d, n, m, 3, 0]) if [d, n, m].iter().all(|r| **r < 31) =>
            ("SignedLoad", vec![*d, *n, *m, *sz]),
        ("Ldsr", [sz @ 1..=3, op @ 0..=1, d, n, m, 3, 1]) if [d, n, m].iter().all(|r| **r < 31) =>
            (if *op == 1 { "ScaledLoad" } else { "ScaledStore" }, vec![*d, *n, *m, *sz]),
        ("Ldst", [sz @ 1..=3, op @ 0..=1, d, n, 0, k])
            if *d < 31 && *n < 31 && k % (1 << *sz) == 0 && k >> *sz < 4096 =>
            (if *op == 1 { "OffsetLoad" } else { "OffsetStore" }, vec![*d, *n, *k, *sz]),
        ("Ldsr", [sz @ 1..=3, 0, d, n, m, 3, 0]) if [d, n, m].iter().all(|r| **r < 31) =>
            ("Store", vec![*d, *n, *m, *sz]),
        ("Ldsr", [sz @ 1..=3, 1, d, n, m, 3, 0]) if [d, n, m].iter().all(|r| **r < 31) =>
            ("Packed", vec![*d, *n, *m, *sz]),
        ("AddR", [1, 0, 0, 0, d, n, m, 3]) if [d, n, m].iter().all(|r| **r < 31) => ("Elem", vec![*d, *n, *m]),
        ("Ldp", [2, 1, t, u, n, 0, 0]) if [t, u, n].iter().all(|r| **r < 31) && t != u => ("Pair", vec![*t, *u, *n]),
        ("Ldp", [2, 0, t, u, n, 0, 0]) if [t, u, n].iter().all(|r| **r < 31) => ("Pairs", vec![*t, *u, *n]),
        ("Dp1", [sf, opc, d, n]) if *d < 31 && *n < 31 => {
            let sz = match (*sf, *opc) {
                (0, 1) => 1,
                (0, 2) => 2,
                (1, 3) => 3,
                _ => return None,
            };
            ("Rev", vec![*d, *n, sz])
        }
        ("Bcond", [0, off]) if *off < (1 << 20) && *off % 4 == 0 => ("Beq", vec![*off]),
        ("Csel", [1, 0, 0, d, n, m, cc]) if *d < 31 && *n <= 31 && *m <= 31 && matches!(*cc, 0 | 2 | 10) =>
            ("Csel", vec![*d, *n, *m, *cc]),
        ("Csel", [1, 0, 1, d, n, m, cc]) if *d < 31 && *n <= 31 && *m <= 31 && *cc <= 3
            && !(*n == 31 && *m == 31 && matches!(*cc, 1 | 2)) =>
            ("Csinc", vec![*d, *n, *m, *cc]),
        ("AddI", [0, op @ (0 | 1), 0, d, n, k]) if *d < 31 && *n < 31 && *k < 4096 =>
            (if *op == 0 { "Addiw" } else { "Subiw" }, vec![*d, *n, *k]),
        ("Bfm", [0, 0, d, n, 0, bit @ (7 | 15)]) if *d < 31 && *n < 31 =>
            ("Sxt", vec![*d, *n, *bit + 1]),
        ("Dp3", [1, 0, 0, d, n, m, a]) if [d, n, m, a].iter().all(|r| **r < 31) =>
            ("Madd", vec![*d, *n, *m, *a]),
        ("Movw", [1, 2, d, hw, v]) if *d < 31 && (1..=3).contains(hw) && *v < 65536 =>
            ("Movwide", vec![*d, *hw, *v]),
        ("Movw", [sf @ (0 | 1), 0, d, hw, v]) if *d < 31 && *hw < 2 + 2 * *sf && *v < 65536 =>
            ("Movnot", vec![*d, *sf, *hw, *v]),
        _ => return None,
    };
    Some(Ins { op: name.into(), a: operands, to: None, fixed: false, mark: false })
}

pub fn decode_extended(text: &str) -> Option<(String, Vec<u64>)> {
    let ins = extended(text)?;
    Some((ins.op, ins.a.into_iter().map(|v| v as u64).collect()))
}

fn read(list: &[String]) -> Option<Vec<Ins>> {
    let mut out = vec![];
    let mut held = vec![false; list.len()];
    for i in 0..list.len() {
        if list[i] == "Mov 19 0" && i + 31 <= list.len() && list[i + 18] == "Blr 29" {
            held[i..i + 31].iter_mut().for_each(|h| *h = true);
        }
    }
    let mut mark = vec![false; list.len()];
    for i in 0..list.len().saturating_sub(1) {
        let n = list[i].strip_prefix("Movz 10 ").and_then(|n| n.parse::<u128>().ok());
        if n.is_some_and(|n| n >= 64000) && list[i + 1] == "Mov 9 10" {
            mark[i] = true;
            mark[i + 1] = true;
        }
    }
    for (i, text) in list.iter().enumerate() {
        let mut words = text.split_whitespace();
        let op = words.next()?.to_string();
        if op == "Ext" || op == "Vector" {
            if held[i] || mark[i] {
                return None;
            }
            let mut ins = extended(text)?;
            if ins.op == "Beq" {
                let offset = ins.a.pop()?;
                ins.to = Some(i + (offset / 4) as usize);
            }
            out.push(ins);
            continue;
        }
        if matches!(op.as_str(), "Vldr" | "Vceq" | "Vmin" | "Vminv" | "Vmov" | "Beq" | "Madd" | "Movwide" | "Movnot" | "Csel" | "Csinc" | "Packed" | "ScaledLoad" | "ScaledStore" | "OffsetLoad" | "OffsetStore" | "SignedLoad" | "Store" | "Rev" | "Sxt" | "Addiw" | "Subiw" | "ByteOnes" | "Elem" | "Pair" | "Pairs") {
            return None;
        }
        let mut a: Vec<u128> = words.map(|w| w.parse().ok()).collect::<Option<_>>()?;
        if matches!(op.as_str(), "Vstore" | "Vadd8" | "Vge8" | "Vimm8" | "Vdup8") {
            if held[i] || mark[i] {
                return None;
            }
            match (op.as_str(), a.as_slice()) {
                ("Vdup8", [d, x]) if *d < 8 && *x < 31 => {}
                ("Vstore", [8 | 16, d, b, x]) if *d < 8 && *b < 31 && *x < 31 => {}
                ("Vimm8", [d, l, h]) if *d < 8 && *l < 32 && *h < 8 => {}
                ("Vadd8" | "Vge8", [d, x, y]) if *d < 8 && *x < 8 && *y < 8 => {}
                _ => return None,
            }
            out.push(Ins { op, a, to: None, fixed: false, mark: false });
            continue;
        }
        if FIXED.contains(&op.as_str()) {
            let arity = if matches!(op.as_str(), "Subsp" | "Addsp" | "Blr") { 1 } else { 2 };
            if a.len() != arity {
                return None;
            }
            let to = match op.as_str() {
                "Adr" => {
                    let off = a.pop()?;
                    if off % 4 != 0 || off >= TOP / 2 {
                        return None;
                    }
                    Some(i + (off / 4) as usize)
                }
                _ => None,
            };
            out.push(Ins { op, a, to, fixed: true, mark: false });
            continue;
        }
        let (defs, uses, jump) = shape(&op)?;
        let want = defs.len().max(uses.iter().map(|u| u + 1).max().unwrap_or(0)) + usize::from(jump) + usize::from(["Movz", "Addi", "Subi", "Lsli", "Lsri", "Low", "Fmx"].contains(&op.as_str())) + 3 * usize::from(op == "Fad" || op == "Fml");
        if a.len() != want {
            return None;
        }
        let to = match jump {
            true => {
                let off = a.pop()?;
                if off >= TOP || off % 4 != 0 {
                    return None;
                }
                Some(match off < TOP / 2 {
                    true => i + (off / 4) as usize,
                    false => i.checked_sub(((TOP - off) / 4) as usize)?,
                })
            }
            false => None,
        };
        out.push(Ins { op, a, to, fixed: held[i] || mark[i], mark: mark[i] });
    }
    out.iter().all(|i| i.to.is_none_or(|t| t <= out.len())).then_some(out)
}

fn leaders(code: &[Ins]) -> Vec<bool> {
    let mut lead = vec![false; code.len() + 1];
    for (i, ins) in code.iter().enumerate() {
        if let Some(t) = ins.to {
            lead[t] = true;
        }
        if ins.jumps() {
            lead[i + 1] = true;
        }
    }
    lead
}

fn live(code: &[Ins]) -> Vec<u8> {
    let bit = |r: u128| if temp(r) { 1u8 << (r - 10) } else { 0 };
    let mut out = vec![0u8; code.len()];
    loop {
        let mut moved = false;
        for i in (0..code.len()).rev() {
            let ins = &code[i];
            let into = |j: usize| -> u8 {
                match code.get(j) {
                    Some(n) => (out[j] & !n.defs().iter().map(|d| bit(*d)).fold(0, |a, b| a | b)) | n.uses().iter().map(|u| bit(*u)).fold(0, |a, b| a | b),
                    None => 0,
                }
            };
            let mut next = 0;
            if let Some(t) = ins.to {
                next |= into(t);
            }
            if ins.op != "Branch" && ins.op != "Ret" {
                next |= into(i + 1);
            }
            if next != out[i] {
                out[i] = next;
                moved = true;
            }
        }
        if !moved {
            return out;
        }
    }
}

fn dead(after: u8, r: u128) -> bool {
    temp(r) && after & (1 << (r - 10)) == 0
}

fn round(code: &mut Vec<Ins>) -> bool {
    let lead = leaders(code);
    let mut changed = false;
    for i in 0..code.len() {
        if code[i].fixed || code[i].op != "Mov" || !temp(code[i].a[0]) || code[i].a[0] == code[i].a[1] {
            continue;
        }
        let (t, s) = (code[i].a[0], code[i].a[1]);
        for j in i + 1..code.len() {
            if lead[j] || code[j].fixed {
                break;
            }
            let places = shape(&code[j].op).map(|p| p.1).unwrap_or(&[]);
            for p in places {
                if code[j].a[*p] == t {
                    code[j].a[*p] = s;
                    changed = true;
                }
            }
            let defs = code[j].defs();
            if defs.contains(&t) || defs.contains(&s) || code[j].jumps() {
                break;
            }
        }
    }
    let alive = live(code);
    let lead = leaders(code);
    let mut gone = vec![false; code.len()];
    for i in 0..code.len() {
        let ins = code[i].clone();
        let defs = ins.defs();
        if ins.op == "Branch" && ins.to == Some(i + 1) && i + 16 < code.len() {
            gone[i] = true;
            continue;
        }
        if ins.pure() && defs.len() == 1 && dead(alive[i], defs[0]) {
            gone[i] = true;
            continue;
        }
        if i + 1 >= code.len() || lead[i + 1] || gone[i + 1] {
            continue;
        }
        let next = code[i + 1].clone();
        if next.fixed {
            continue;
        }
        if ins.pure() && defs.len() == 1 && temp(defs[0]) && next.op == "Mov" && next.a[1] == defs[0] && next.a[0] != defs[0] && dead(alive[i + 1], defs[0]) {
            code[i].a[0] = next.a[0];
            gone[i + 1] = true;
            continue;
        }
        let jump = match ins.op.as_str() {
            "CsetLo" => Some("Bhs"),
            "CsetEq" => Some("Bne"),
            _ => None,
        };
        if let (Some(op), false, "Cbz") = (jump, ins.fixed, next.op.as_str()) {
            if temp(ins.a[0]) && next.a[0] == ins.a[0] && dead(alive[i + 1], ins.a[0]) {
                code[i + 1] = Ins { op: op.into(), a: vec![], to: next.to, fixed: false, mark: false };
                gone[i] = true;
                continue;
            }
        }
        if !ins.fixed && ins.op == "Movz" && ins.a[1] < 4096 && ["Add", "Sub"].contains(&next.op.as_str()) && dead(alive[i + 1], ins.a[0]) {
            let t = ins.a[0];
            let other = match (next.a[1] == t, next.a[2] == t) {
                (false, true) => Some(next.a[1]),
                (true, false) if next.op == "Add" => Some(next.a[2]),
                _ => None,
            };
            if let Some(n) = other {
                code[i + 1] = Ins { op: format!("{}i", next.op), a: vec![next.a[0], n, ins.a[1]], to: None, fixed: false, mark: false };
                gone[i] = true;
            }
        }
    }
    squeeze(code, &gone) || changed
}

fn squeeze(code: &mut Vec<Ins>, gone: &[bool]) -> bool {
    if !gone.contains(&true) {
        return false;
    }
    let mut place = vec![0usize; code.len() + 1];
    for i in 0..code.len() {
        place[i + 1] = place[i] + usize::from(!gone[i]);
    }
    let mut out = vec![];
    for (i, ins) in code.iter().enumerate() {
        if !gone[i] {
            out.push(Ins { to: ins.to.map(|t| place[t]), ..ins.clone() });
        }
    }
    *code = out;
    true
}

fn power(v: u128) -> Option<u128> {
    (v.is_power_of_two() && v > 1 && v < TOP).then(|| v.trailing_zeros() as u128)
}

fn shift(ins: &Ins) -> Option<(u128, u128, u128)> {
    match ins.op.as_str() {
        "Lsr8" => Some((ins.a[0], ins.a[1], 8)),
        "Lsri" => Some((ins.a[0], ins.a[1], ins.a[2])),
        _ => None,
    }
}

fn right(like: &Ins, d: u128, n: u128, k: u128) -> Ins {
    match k {
        8 => Ins { op: "Lsr8".into(), a: vec![d, n], ..like.clone() },
        _ => Ins { op: "Lsri".into(), a: vec![d, n, k], ..like.clone() },
    }
}

fn select(code: &mut Vec<Ins>) -> bool {
    let lead = leaders(code);
    let mut changed = false;
    let mut known: Vec<Option<u128>> = vec![None; 32];
    for i in 0..code.len() {
        if lead[i] {
            known.iter_mut().for_each(|k| *k = None);
        }
        let ins = code[i].clone();
        if ins.fixed || ins.jumps() {
            known.iter_mut().for_each(|k| *k = None);
            continue;
        }
        let at = |r: u128| known.get(r as usize).copied().flatten();
        let mut value = None;
        match ins.op.as_str() {
            "Movz" => value = Some(ins.a[1]),
            "Mov" => value = at(ins.a[1]),
            "Mul" => match (at(ins.a[1]), at(ins.a[2])) {
                (Some(x), Some(y)) => value = x.checked_mul(y).filter(|v| *v < TOP),
                (None, Some(c)) | (Some(c), None) => {
                    if let Some(k) = power(c) {
                        let x = if at(ins.a[1]).is_none() { ins.a[1] } else { ins.a[2] };
                        code[i] = Ins { op: "Lsli".into(), a: vec![ins.a[0], x, k], ..ins.clone() };
                        changed = true;
                    }
                }
                _ => {}
            },
            "Udiv" => {
                if let (None, Some(k)) = (at(ins.a[1]), at(ins.a[2]).and_then(power)) {
                    code[i] = right(&ins, ins.a[0], ins.a[1], k);
                    changed = true;
                }
            }
            _ => {}
        }
        for d in ins.defs() {
            if let Some(k) = known.get_mut(d as usize) {
                *k = None;
            }
        }
        if let (Some(v), Some(k)) = (value, known.get_mut(ins.a[0] as usize)) {
            *k = Some(v);
        }
    }
    let alive = live(code);
    let mut gone = vec![false; code.len()];
    for i in 0..code.len() {
        if gone[i] || code[i].fixed {
            continue;
        }
        let free = |j: usize| j < code.len() && !lead[j] && !code[j].fixed;
        if let (Some((q, x, k)), true, true) = (shift(&code[i]), free(i + 1), free(i + 2)) {
          if code[i + 1].op == "Lsli" && code[i + 2].op == "Sub" {
            let (m, s) = (code[i + 1].clone(), code[i + 2].clone());
            if temp(q) && q != x && m.a == vec![q, q, k] && s.a[1] == x && s.a[2] == q && (s.a[0] == q || dead(alive[i + 2], q)) {
                code[i + 2] = Ins { op: "Low".into(), a: vec![s.a[0], x, k], ..s };
                gone[i] = true;
                gone[i + 1] = true;
                continue;
            }
          }
        }
        if let (Some((d, x, k)), true) = (shift(&code[i]), free(i + 1)) {
            if let Some((d2, x2, k2)) = shift(&code[i + 1]) {
                if x2 == d && k + k2 < 64 && (d2 == d || temp(d) && dead(alive[i + 1], d)) {
                    code[i + 1] = right(&code[i + 1].clone(), d2, x, k + k2);
                    gone[i] = true;
                    continue;
                }
            }
        }
        if code[i].op == "Add" && free(i + 1) && code[i + 1].op == "Low" {
            let (t, n) = (code[i].a[0], code[i + 1].clone());
            if n.a[1] == t && n.a[2] == 32 && temp(t) && (n.a[0] == t || dead(alive[i + 1], t)) {
                code[i + 1] = Ins { op: "Addw".into(), a: vec![n.a[0], code[i].a[1], code[i].a[2]], ..n };
                gone[i] = true;
            }
        }
    }
    squeeze(code, &gone) || changed
}

fn render(code: &[Ins], marks: bool) -> Vec<String> {
    let mut place = vec![0usize; code.len() + 1];
    for i in 0..code.len() {
        place[i + 1] = place[i] + usize::from(marks || !code[i].mark);
    }
    code.iter()
        .enumerate()
        .filter(|(_, ins)| marks || !ins.mark)
        .map(|(i, ins)| {
            let a = &ins.a;
            match ins.op.as_str() {
                "Vldr" | "Vceq" | "Vmin" | "Vminv" | "Vmov" => {
                    let values = a.iter().map(u128::to_string).collect::<Vec<_>>().join(" ");
                    return format!("Vector ({} {values})", ins.op);
                }
                "ByteOnes" => return format!("Ext (LogI 1 1 {} 31 0 0 48)", a[0]),
                "OffsetLoad" | "OffsetStore" => return format!("Ext (Ldst {} {} {} {} 0 {})", a[3], u8::from(ins.op == "OffsetLoad"), a[0], a[1], a[2]),
                "ScaledLoad" | "ScaledStore" => return format!("Ext (Ldsr {} {} {} {} {} 3 1)", a[3], u8::from(ins.op == "ScaledLoad"), a[0], a[1], a[2]),
                "Store" => return format!("Ext (Ldsr {} 0 {} {} {} 3 0)", a[3], a[0], a[1], a[2]),
                "Packed" => return format!("Ext (Ldsr {} 1 {} {} {} 3 0)", a[3], a[0], a[1], a[2]),
                "SignedLoad" => return format!("Ext (Ldsr {} 3 {} {} {} 3 0)", a[3], a[0], a[1], a[2]),
                "Elem" => return format!("Ext (AddR 1 0 0 0 {} {} {} 3)", a[0], a[1], a[2]),
                "Pair" => return format!("Ext (Ldp 2 1 {} {} {} 0 0)", a[0], a[1], a[2]),
                "Pairs" => return format!("Ext (Ldp 2 0 {} {} {} 0 0)", a[0], a[1], a[2]),
                "Rev" => return format!("Ext (Dp1 {} {} {} {})", u8::from(a[2] == 3), a[2], a[0], a[1]),
                "Csinc" => return format!("Ext (Csel 1 0 1 {} {} {} {})", a[0], a[1], a[2], a[3]),
                "Csel" => return format!("Ext (Csel 1 0 0 {} {} {} {})", a[0], a[1], a[2], a[3]),
                "Addiw" | "Subiw" => return format!("Ext (AddI 0 {} 0 {} {} {})", u8::from(ins.op == "Subiw"), a[0], a[1], a[2]),
                "Sxt" => return format!("Ext (Bfm 0 0 {} {} 0 {})", a[0], a[1], a[2] - 1),
                "Madd" => return format!("Ext (Dp3 1 0 0 {} {} {} {})", a[0], a[1], a[2], a[3]),
                "Movwide" => return format!("Ext (Movw 1 2 {} {} {})", a[0], a[1], a[2]),
                "Movnot" => return format!("Ext (Movw {} 0 {} {} {})", a[1], a[0], a[2], a[3]),
                _ => {}
            }
            let mut words = vec![ins.op.clone()];
            words.extend(ins.a.iter().map(|v| v.to_string()));
            if let Some(t) = ins.to {
                let (i, t) = (place[i], place[t]);
                words.push(match t >= i {
                    true => (4 * (t - i)).to_string(),
                    false => (TOP - 4 * (i - t) as u128).to_string(),
                });
            }
            if ins.op == "Beq" {
                return format!("Ext (Bcond 0 {})", words[1]);
            }
            words.join(" ")
        })
        .collect()
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct Leaf {
    pub keep: u16,
    pub exits: u16,
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallMode {
    #[default]
    Local,
    Joins,
    Parameters,
    Allocate,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub struct Hints {
    pub leaf: Option<Leaf>,
    pub scalar: bool,
    pub shared_bytes: u16,
    pub shared_copy: u16,
    pub transfer_bytes: bool,
    pub grouped_reads: u16,
    pub writable_bytes: u16,
    pub shared_words: u16,
    pub writable_words: u16,
    pub params: u16,
    pub ghost: u16,
    pub omit_frame: bool,
    pub direct_return: bool,
    pub bounds: Vec<Bound>,
    pub targets: Vec<String>,
    pub returns: Vec<Option<(u64, u64)>>,
    pub read_span: Option<ReadSpan>,
    pub write_base: Option<usize>,
    pub vector_bytes: u16,
    pub map_bytes: u16,
    pub select_bytes: u16,
    pub call_mode: CallMode,
    pub cells: Option<(usize, usize)>,
    pub args: Vec<u8>,
    pub selectors: Vec<u16>,
}

fn low(list: &[u128]) -> u16 {
    list.iter().filter(|r| **r < 10).fold(0, |m, r| m | 1 << r)
}

fn blocks(code: &[Ins]) -> Vec<usize> {
    (0..code.len())
        .filter(|i| {
            i + 31 <= code.len()
                && code[*i].fixed
                && code[*i].op == "Mov"
                && code[*i].a == [19, 0]
                && code[i + 18].op == "Blr"
                && (*i == 0 || !(code[i - 1].fixed && code[i - 1].op == "Mov" && code[i - 1].a.first().is_some_and(|d| (19..29).contains(d))))
        })
        .collect()
}

#[cfg(test)]
fn calls(code: &mut Vec<Ins>, hints: &Hints, reuse: bool) -> bool {
    arrange(code, hints, reuse, &mut Homes::default())
}

fn arrange(code: &mut Vec<Ins>, hints: &Hints, reuse: bool, homes: &mut Homes) -> bool {
    let starts = blocks(code);
    if starts.is_empty() || starts.len() != hints.args.len() {
        return false;
    }
    let entries = if reuse {
        let Some(entry) = copies::call_entries(code, &starts) else { return false };
        Some(entry)
    } else {
        None
    };
    let pinned = if reuse { slots::private(code, hints).map(|(b, _)| b) } else { None };
    let n = code.len();
    let mut inside = vec![false; n];
    let (mut uses, mut defs) = (vec![0u16; n], vec![0u16; n]);
    let mut shapes = vec![];
    for (c, s) in starts.iter().enumerate() {
        inside[*s..s + 31].iter_mut().for_each(|x| *x = true);
        let a: Vec<u128> = (0..8)
            .map(|j| match code[s + 10 + j].a[1] {
                from @ 19.. => from - 19,
                from => from,
            })
            .collect();
        let d = code[s + 30].a[0];
        let used: Vec<usize> = (0..8).filter(|j| hints.args[c] & (1 << j) != 0).collect();
        uses[*s] = low(&used.iter().map(|j| a[*j]).collect::<Vec<_>>());
        defs[*s] = 1 << d;
        shapes.push((a, d, used));
    }
    let mut head = vec![false; n + 1];
    for (i, ins) in code.iter().enumerate() {
        if let Some(t) = ins.to.filter(|t| *t <= i && ins.op != "Adr") {
            head[t] = true;
        }
        if inside[i] || ins.mark {
            continue;
        }
        match ins.op.as_str() {
            "Spadd" => defs[i] = low(&ins.a[..1]),
            "Ret" => uses[i] = 1,
            _ if ins.fixed => {}
            _ => {
                let (d, u, _) = shape(&ins.op).unwrap_or((&[], &[], false));
                defs[i] = low(&d.iter().map(|k| ins.a[*k]).collect::<Vec<_>>());
                uses[i] = low(&u.iter().map(|k| ins.a[*k]).collect::<Vec<_>>());
            }
        }
    }
    let next = |i: usize| -> Vec<usize> {
        let ins = &code[i];
        let mut out = vec![];
        if let Some(t) = ins.to.filter(|_| ins.op != "Adr") {
            out.push(t);
        }
        if ins.op != "Branch" && ins.op != "Ret" {
            out.push(i + 1);
        }
        out.into_iter().filter(|j| *j < n).collect()
    };
    let mut alive = vec![0u16; n];
    let mut known = vec![0u16; n + 1];
    known[0] = hints.params;
    loop {
        let mut moved = false;
        for i in (0..n).rev() {
            let mut out = if !reuse || hints.call_mode != CallMode::Allocate || code[i].mark || code[i].op == "Ret" { hints.ghost } else { 0 };
            for j in next(i) {
                out |= (alive[j] & !defs[j]) | uses[j] | if head[j] { hints.params | hints.ghost } else { 0 };
            }
            if out != alive[i] {
                alive[i] = out;
                moved = true;
            }
        }
        for i in 0..n {
            let out = known[i] | defs[i];
            for j in next(i) {
                if known[j] | out != known[j] {
                    known[j] |= out;
                    moved = true;
                }
            }
        }
        if !moved {
            break;
        }
    }
    let kept = |i: usize| (alive[i + 30] & known[i] & !defs[i]) & 0x3ff;
    let stable = if reuse && hints.call_mode >= CallMode::Parameters {
        copies::stable(code, &starts, &inside, &defs, hints.params, kept)
    } else {
        0
    };
    homes.parameters = stable;
    let stable = stable | pinned.map_or(0, |r| 1 << r);
    let kept = |i| kept(i) & !stable;
    let remap = |r: u128| if r < 10 && stable & (1 << r) != 0 { r + 19 } else { r };
    let across = (reuse && hints.call_mode >= CallMode::Joins).then(|| copies::across(code, &starts, &uses, kept, next));
    let fix = |op: &str, a: Vec<u128>| Ins { op: op.into(), a, to: None, fixed: true, mark: false };
    let mut place = vec![0usize; n + 1];
    let mut out: Vec<Ins> = vec![];
    let mut i = 0;
    let mut c = 0;
    let mut mirrors = 0u16;
    while i < n {
        if i == 14 && stable != 0 {
            for r in 0..8 {
                if remap(r) != r && pinned != Some(r) {
                    out.push(fix("Mov", vec![remap(r), r]));
                }
            }
        }
        place[i] = out.len();
        if entries.as_ref().is_some_and(|e| e[i]) {
            mirrors = 0;
        }
        if c < starts.len() && starts[c] == i {
            let (a, d, used) = &shapes[c];
            let keep: Vec<u128> = (0..10u128).filter(|y| kept(i) & (1 << y) != 0).collect();
            if let Some(plan) = &across {
                mirrors = plan.saved[i];
            }
            let mut held: Vec<u128> = keep.iter().copied().filter(|r| mirrors & (1 << r) == 0).collect();
            let mut wrote: Vec<u128> = vec![];
            let mut moves = vec![];
            for j in used {
                let (to, from) = (*j as u128, a[*j]);
                if remap(from) != from {
                    moves.push(fix("Mov", vec![to, remap(from)]));
                    wrote.push(to);
                    continue;
                }
                if to == from {
                    continue;
                }
                if !held.contains(&from) && wrote.contains(&from) {
                    held.push(from);
                }
                moves.push(match held.contains(&from) {
                    true => fix("Mov", vec![to, from + 19]),
                    false => fix("Mov", vec![to, from]),
                });
                wrote.push(to);
            }
            held.sort();
            for y in &held {
                out.push(fix("Mov", vec![y + 19, *y]));
            }
            out.extend(moves);
            out.push(code[i + 18].clone());
            let later = match (&across, &entries, starts.get(c + 1)) {
                (Some(plan), _, _) => plan.later[i + 31],
                (None, Some(entry), Some(&j)) => {
                    let mask = low(&keep) & alive[j + 30] & known[j] & !defs[j] & !uses[j];
                    copies::delayed(code, entry, i + 31, j, mask)
                }
                _ => 0,
            };
            let direct = reuse && hints.call_mode >= CallMode::Parameters && *d != 0;
            if direct && (hints.call_mode != CallMode::Allocate || alive[i + 30] & (1 << d) != 0) {
                out.push(fix("Mov", vec![*d, 0]));
            }
            let through = !direct && keep.contains(&0);
            if through {
                out.push(fix("Mov", vec![10, 0]));
            }
            for y in &keep {
                if later & (1 << y) == 0 {
                    out.push(fix("Mov", vec![*y, y + 19]));
                }
            }
            if through {
                out.push(fix("Mov", vec![*d, 10]));
            } else if !direct && *d != 0 {
                out.push(Ins { op: "Mov".into(), a: vec![*d, 0], to: None, fixed: false, mark: false });
            }
            mirrors = if reuse { low(&keep) } else { 0 };
            for k in i..i + 31 {
                place[k] = place[i];
            }
            i += 31;
            c += 1;
            continue;
        }
        if mirrors != 0 {
            mirrors = copies::unaffected(&code[i], mirrors);
        }
        let mut ins = code[i].clone();
        if stable != 0 && !ins.mark && !ins.fixed {
            if let Some((_, u, _)) = shape(&ins.op) {
                for &k in u {
                    ins.a[k] = remap(ins.a[k]);
                }
            }
        }
        out.push(ins);
        if let Some(r) = pinned.filter(|_| i == 14) {
            out.push(fix("Mov", vec![remap(r), r]));
        }
        i += 1;
    }
    place[n] = out.len();
    for ins in out.iter_mut() {
        ins.to = ins.to.map(|t| place[t]);
    }
    let shorter = out.len() < n;
    *code = out;
    shorter
}

fn frame(code: &mut Vec<Ins>) -> bool {
    let n = code.len();
    let cnt = code.iter().skip(1).take_while(|i| i.op == "Strx").count();
    if cnt == 0 || n < 2 * cnt + 6 || code[0].op != "Subsp" || code[cnt + 1].op != "Adr" || code[n - 1].op != "Ret" || code[n - 2].op != "Addsp" {
        return false;
    }
    let tail = n - 2 - cnt;
    if (0..cnt).any(|k| code[tail + k].op != "Ldrx" || code[tail + k].a != code[1 + k].a || code[1 + k].a != [code[1 + k].a[0], 8 * k as u128]) {
        return false;
    }
    if code.iter().any(|ins| ins.to.is_some_and(|t| (2..=cnt).contains(&t) || (tail + 1..tail + cnt).contains(&t))) {
        return false;
    }
    let mut used = vec![29u128, 30];
    for ins in &code[cnt + 2..tail] {
        if ins.mark {
            continue;
        }
        if ins.op == "Mov" {
            used.extend(ins.a.iter().filter(|r| (19..29).contains(*r)));
        } else if let Some((defs, uses, _)) = shape(&ins.op) {
            if defs.iter().chain(uses).any(|&i| (29..31).contains(&ins.a[i])) {
                return false;
            }
            used.extend(defs.iter().chain(uses).map(|&i| ins.a[i]).filter(|r| (19..29).contains(r)));
        } else if matches!(ins.op.as_str(), "Spadd" | "Ldrx" | "Strx" | "Adr" | "Blr") && (19..29).contains(&ins.a[0]) {
            return false;
        }
    }
    let keep: Vec<u128> = code[1..=cnt].iter().map(|i| i.a[0]).filter(|r| used.contains(r)).collect();
    if keep.len() == cnt {
        return false;
    }
    let fix = |op: &str, a: Vec<u128>| Ins { op: op.into(), a, to: None, fixed: true, mark: false };
    let mut place = vec![0usize; n + 1];
    let mut out: Vec<Ins> = vec![];
    for i in 0..n {
        place[i] = out.len();
        if i == 1 {
            out.extend(keep.iter().enumerate().map(|(k, r)| fix("Strx", vec![*r, 8 * k as u128])));
        } else if i == tail {
            out.extend(keep.iter().enumerate().map(|(k, r)| fix("Ldrx", vec![*r, 8 * k as u128])));
        }
        if (1..=cnt).contains(&i) || (tail..tail + cnt).contains(&i) {
            continue;
        }
        out.push(code[i].clone());
    }
    place[n] = out.len();
    for ins in out.iter_mut() {
        ins.to = ins.to.map(|t| place[t]);
    }
    *code = out;
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Level {
    #[default]
    Basic,
    Flow,
    Integer,
    FlowLoop,
    Loop,
    Packed,
    Stores,
    Bulk,
    FlowBulk,
}

pub fn optimize(list: &[String], hints: &Hints, level: Level, wide: bool) -> Option<(Vec<String>, Vec<String>)> {
    optimize_with_copies(list, hints, level, wide, false)
}

pub fn optimize_with_copies(list: &[String], hints: &Hints, level: Level, wide: bool, reuse: bool) -> Option<(Vec<String>, Vec<String>)> {
    optimize_fused(list, hints, level, wide, reuse, 0, false)
}

pub fn optimize_fused(list: &[String], hints: &Hints, level: Level, wide: bool, reuse: bool, fused: u8, forward: bool) -> Option<(Vec<String>, Vec<String>)> {
    optimize_with(list, hints, level, Passes { wide, reuse, fused, forward, share_values: false })
}

#[derive(Clone, Copy, Default)]
pub struct Passes {
    pub wide: bool,
    pub reuse: bool,
    pub fused: u8,
    pub forward: bool,
    pub share_values: bool,
}

pub fn optimize_with(list: &[String], hints: &Hints, level: Level, passes: Passes) -> Option<(Vec<String>, Vec<String>)> {
    allocate(list, hints, level, passes).map(|a| (a.plain, a.marked))
}

#[derive(Default)]
pub struct Homes {
    pub parameters: u16,
    pub cells: Vec<(usize, usize)>,
}

pub struct Allocation {
    pub plain: Vec<String>,
    pub marked: Vec<String>,
    pub homes: Homes,
}

fn route(code: &mut Vec<Ins>, selectors: &[u16]) -> Option<()> {
    if selectors.is_empty() {
        return Some(());
    }
    let mut sites = selectors.iter();
    let mut positions = Vec::with_capacity(code.len() + 1);
    let mut output = Vec::with_capacity(code.len() + selectors.len());
    for ins in code.drain(..) {
        positions.push(output.len());
        if ins.op == "Blr" {
            if ins.a != [29] {
                return None;
            }
            output.push(Ins { op: "Movz".into(), a: vec![8, u128::from(*sites.next()?)], to: None, fixed: true, mark: false });
        }
        output.push(ins);
    }
    if sites.next().is_some() {
        return None;
    }
    positions.push(output.len());
    for ins in &mut output {
        if let Some(index) = ins.to.as_mut() {
            *index = *positions.get(*index)?;
        }
    }
    *code = output;
    Some(())
}

pub fn routed(list: &[String], selectors: &[u16]) -> Option<Allocation> {
    let mut code = read(list)?;
    route(&mut code, selectors)?;
    Some(Allocation { plain: render(&code, false), marked: render(&code, true), homes: Homes::default() })
}

pub fn allocate(list: &[String], hints: &Hints, level: Level, passes: Passes) -> Option<Allocation> {
    let mut homes = Homes::default();
    let Passes { wide, reuse, fused, forward, share_values } = passes;
    let mut code = read(list)?;
    if code.iter().any(|ins| ins.op.starts_with('V')) {
        return None;
    }
    let cells = reuse.then(|| slots::private(&code, hints)).flatten();
    let mut any = arrange(&mut code, hints, reuse, &mut homes);
    route(&mut code, &hints.selectors)?;
    let reduce = reuse && hints.call_mode == CallMode::Allocate && any && slots::standard(&code);
    if !reduce {
        any |= frame(&mut code);
    }
    if fused != 0 && hints.leaf.is_none() {
        any |= fuse::fuse(&mut code, fused > 1);
    }
    for _ in 0..50 {
        let picked = wide && select(&mut code);
        if !round(&mut code) && !picked {
            break;
        }
        any = true;
    }
    if (reuse || forward && hints.leaf.is_none()) && copies::forward_loads(&mut code) {
        any = true;
        for _ in 0..50 {
            if !round(&mut code) {
                break;
            }
        }
    }
    if reduce {
        let assigned = cells.is_some_and(|(base, count)| slots::promote(&mut code, base + 19, count, &mut homes.cells));
        let moved = slots::coalesce(&mut code, hints);
        if leaf::local_constants(&mut code) || moved || assigned {
            for _ in 0..50 {
                if !round(&mut code) {
                    break;
                }
            }
        }
        any |= frame(&mut code);
    }
    if share_values && values::share(&mut code) {
        any = true;
        for _ in 0..50 {
            if !round(&mut code) {
                break;
            }
        }
    }
    let ranged = share_values && bounds::simplify(&mut code, &hints.bounds, &hints.returns);
    if ranged {
        any = true;
        for _ in 0..50 {
            if !round(&mut code) {
                break;
            }
        }
    }
    if ranged && !hints.returns.is_empty() {
        frames::forward_result(&mut code);
    }
    let mut rotated = false;
    let mut expanded = false;
    if let Some(facts) = hints.leaf.as_ref().filter(|_| level != Level::Basic && hints.ghost == 0) {
        let integer = matches!(level, Level::Integer | Level::Loop | Level::Packed | Level::Stores | Level::Bulk);
        any |= leaf::simplify(&mut code, facts, integer);
        if hints.transfer_bytes && matches!(level, Level::FlowBulk | Level::Bulk) {
            any |= leaf::transfer(&mut code, hints.shared_copy, hints.writable_bytes, facts.keep);
        }
        if hints.select_bytes != 0 && matches!(level, Level::FlowBulk | Level::Bulk) {
            any |= leaf::select(&mut code, hints.select_bytes & hints.writable_bytes, facts.keep);
        }
        if matches!(level, Level::Packed | Level::Stores | Level::Bulk) && hints.shared_bytes != 0 {
            any |= leaf::packed(&mut code, hints.shared_bytes, facts.keep);
        } else if level == Level::FlowBulk && hints.grouped_reads != 0 {
            any |= leaf::grouped(&mut code, hints.grouped_reads & hints.shared_bytes, facts.keep);
        }
        if matches!(level, Level::Stores | Level::Bulk) && hints.writable_bytes != 0 {
            any |= leaf::stores(&mut code, hints.writable_bytes, facts.keep);
        }
        if level == Level::Bulk {
            expanded = bulk::lower(&mut code, hints);
            any |= expanded;
        } else if level == Level::FlowBulk {
            expanded = bulk::copies(&mut code, hints);
            any |= expanded;
        }
        if !expanded && matches!(level, Level::Loop | Level::FlowLoop | Level::Packed | Level::Stores | Level::Bulk | Level::FlowBulk) {
            any |= rotate::fold_exits(&mut code);
            if hints.map_bytes != 0 && matches!(level, Level::FlowBulk | Level::Bulk) {
                expanded = leaf::maps::expand(&mut code, hints.map_bytes & hints.shared_copy, hints.select_bytes & hints.writable_bytes, facts.keep, &hints.bounds);
                any |= expanded;
            }
            if !expanded && hints.vector_bytes != 0 && matches!(level, Level::FlowBulk | Level::Bulk) {
                expanded = leaf::lanes(&mut code, hints.vector_bytes & hints.shared_bytes, facts.keep);
                any |= expanded;
            }
            rotated = !expanded && rotate::rotate(&mut code);
            any |= rotated;
        }
        if hints.scalar && integer {
            any |= choice::lower(&mut code);
        }
    }
    if share_values && hints.omit_frame && frames::omit(&mut code) {
        if let Some(span) = hints.read_span {
            leaf::read_span(&mut code, span);
        } else if hints.grouped_reads != 0 {
            leaf::grouped(&mut code, hints.grouped_reads, 0);
        }
        if let Some(base) = hints.write_base {
            leaf::write_region(&mut code, base);
        }
        if hints.direct_return {
            frames::return_value(&mut code);
        }
        any = true;
    }
    if share_values && hints.direct_return && !expanded {
        if ranged && hints.ghost == 0 && hints.args.is_empty() && hints.cells.is_none() {
            any |= choice::conditional_return(&mut code, hints.leaf.as_ref().map_or(0, |f| f.keep));
        }
        any |= leaf::narrow(&mut code);
        if hints.write_base.is_some() {
            any |= leaf::stored(&mut code);
        }
        if let Some(span) = hints.read_span {
            any |= leaf::truncated(&mut code);
            any |= leaf::signed_load(&mut code, span);
        }
    }
    if !any || !expanded && (code.len() > list.len() || code.len() == list.len() && !rotated && !ranged) {
        return None;
    }
    Some(Allocation { plain: render(&code, false), marked: render(&code, true), homes })
}

pub fn registers(list: &[String]) -> Option<u32> {
    let mut used = 1;
    for ins in read(list)? {
        if ins.fixed {
            return None;
        }
        for r in ins.defs().into_iter().chain(ins.uses()) {
            if r < 32 {
                used |= 1 << r;
            }
        }
    }
    Some(used)
}
