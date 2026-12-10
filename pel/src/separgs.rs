use crate::sepgen::Val;
use std::collections::BTreeSet;

const KEEP: [&str; 24] = ["Fmx", "Movz", "Mov", "Add", "Sub", "Mul", "Udiv", "Andx", "Orr", "Eor", "Lsr8", "Addi", "Subi", "Spadd", "Adr", "CsetEq", "CsetLo", "Ldrb", "Ldrq", "Ldrx", "Lsli", "Lsri", "Low", "Addw"];

fn plain(v: &Val) -> Option<String> {
    match v {
        Val::Orig(j) if *j < 31 => Some(format!("r {j}")),
        Val::Num(n) => Some(n.to_string()),
        _ => None,
    }
}

fn cond(op: &str, taken: bool, a: &Option<String>, b: &Option<String>) -> Option<String> {
    let (a, b) = (a.as_ref()?, b.as_ref()?);
    let t = match (op, taken) {
        ("Beq", true) | ("Bne", false) | ("Cbz", true) | ("Cbnz", false) => format!("{a} = {b}"),
        ("Beq", false) | ("Bne", true) | ("Cbz", false) | ("Cbnz", true) => format!("~({a} = {b})"),
        ("Blo", true) | ("Bhs", false) => format!("{a} < {b}"),
        ("Blo", false) | ("Bhs", true) => format!("{b} <= {a}"),
        ("Bhi", true) | ("Bls", false) => format!("{b} < {a}"),
        ("Bhi", false) | ("Bls", true) => format!("{a} <= {b}"),
        _ => return None,
    };
    Some(t)
}

pub(crate) fn guards(code: &[(String, Vec<u64>)], head: usize, heads: &[usize]) -> Vec<String> {
    let mut todo: Vec<(usize, Vec<Val>, (Option<String>, Option<String>), Vec<String>)> = vec![(0, (0..64).map(Val::Orig).collect(), (None, None), vec![])];
    let mut found: Option<BTreeSet<String>> = None;
    let mut steps = 0;
    while let Some((mut pc, mut regs, mut cmp, mut cs)) = todo.pop() {
        loop {
            steps += 1;
            if steps > 20000 {
                return vec![];
            }
            if pc == head {
                let here: BTreeSet<String> = cs.iter().cloned().collect();
                found = Some(match found {
                    None => here,
                    Some(f) => f.intersection(&here).cloned().collect(),
                });
                break;
            }
            if heads.contains(&pc) {
                return vec![];
            }
            let Some((op, a)) = code.get(pc / 4) else { break };
            let op = op.as_str();
            let k = a.last().copied().unwrap_or(0);
            match op {
                "Ret" => break,
                "Blr" => {
                    for (y, v) in regs.iter_mut().enumerate() {
                        if !(16..64).contains(&y) || y == 30 {
                            *v = Val::Unk;
                        }
                    }
                    cmp = (None, None);
                    pc += 4;
                }
                "Cmp" => {
                    cmp = (plain(&regs[a[0] as usize]), plain(&regs[a[1] as usize]));
                    pc += 4;
                }
                "Branch" => {
                    if k >= 1 << 40 {
                        break;
                    }
                    pc = (pc as u64).wrapping_add(k) as usize;
                }
                "Beq" | "Bne" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                    let ops = match op {
                        "Cbz" | "Cbnz" => (plain(&regs[a[0] as usize]), Some("0".to_string())),
                        _ => cmp.clone(),
                    };
                    let mut ct = cs.clone();
                    if let Some(c) = cond(op, true, &ops.0, &ops.1) {
                        ct.push(c);
                    }
                    if k < 1 << 40 {
                        todo.push(((pc as u64).wrapping_add(k) as usize, regs.clone(), cmp.clone(), ct));
                    }
                    if let Some(c) = cond(op, false, &ops.0, &ops.1) {
                        cs.push(c);
                    }
                    pc += 4;
                }
                _ => {
                    if KEEP.contains(&op) {
                        let d = a[0] as usize;
                        let v = match op {
                            "Movz" => Val::Num(a[1]),
                            "Mov" => regs.get(a[1] as usize).cloned().unwrap_or(Val::Unk),
                            "Addi" | "Subi" | "Add" | "Sub" | "Mul" | "Andx" | "Orr" | "Eor" | "Lsr8" | "Lsli" | "Lsri" | "Low" | "Addw" => match crate::sepsub::fold(op, a, &regs) {
                                Val::Num(n) => Val::Num(n),
                                _ => Val::Unk,
                            },
                            _ => Val::Unk,
                        };
                        if d < regs.len() {
                            regs[d] = v;
                        }
                    }
                    pc += 4;
                }
            }
        }
    }
    found.map(|f| f.into_iter().collect()).unwrap_or_default()
}

fn sub(s: &str, a: &str, b: &str) -> String {
    use crate::sepsub::wrap;
    format!("sq_sub {} {} {}", wrap(s), wrap(a), wrap(b))
}

pub(crate) fn kept2(list: &[crate::sepgen::Pt], sp: &crate::sepsub::Split) -> bool {
    let s = &sp.orig.seq;
    list.len() >= 2 && list[0].seq == sub(s, "0", &sp.l) && list[1].seq == sub(s, &sp.l, &sp.orig.len)
}

pub(crate) fn kept3(list: &[crate::sepgen::Pt], sp: &crate::sepsub::Split, al: &str) -> bool {
    let s = &sp.orig.seq;
    list.len() >= 3 && list[0].seq == sub(s, &sp.a, al) && list[1].seq == sub(s, "0", &sp.a) && list[2].seq == sub(s, al, &sp.orig.len)
}

pub(crate) fn alias(cs: &crate::sepgen::Shape, mine: &[crate::sepgen::Pt], j: usize) -> usize {
    match cs.pieces.get(j) {
        Some(p) if !p.mutable && j < mine.len() => (0..j).find(|i| !cs.pieces[*i].mutable && mine[*i].text() == mine[j].text()).unwrap_or(j),
        _ => j,
    }
}

pub(crate) fn flow_val(op: &str, a: &[u64], regs: &[Val]) -> Val {
    match crate::sepsub::fold(op, a, regs) {
        v if crate::sepsub::portable(&v) && !matches!(&v, Val::T(t) if t.starts_with("q + ")) => v,
        _ => Val::Unk,
    }
}

pub(crate) fn put_meet(list: &[crate::sepgen::Pt], sts: &[crate::sepsub::St]) -> Result<Vec<crate::sepgen::Pt>, String> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    static TAG: AtomicUsize = AtomicUsize::new(0);
    let mut l = list.to_vec();
    for st in sts {
        match crate::sepsub::put(&l, std::slice::from_ref(st)) {
            Ok(x) => l = x,
            Err(e) => {
                let Some(bt) = st.base.text() else { return Err(e) };
                let bl = crate::sepsub::parse(&bt);
                let kind = if st.wide { "Wmu" } else { "Mu" };
                let Some(k) = l.iter().position(|x| x.kind == kind && x.base != "b + n" && bl.add(&crate::sepsub::parse(&x.base), -1).nonneg()) else { return Err(e) };
                l[k].seq = format!("written{}", TAG.fetch_add(1, Ordering::Relaxed));
            }
        }
    }
    Ok(l)
}

pub(crate) fn norm(list: &mut Vec<crate::sepgen::Pt>, k: usize, pre: &mut Vec<String>) -> String {
    use crate::sepgen::{list_text, Pt};
    use crate::sepsub::parse;
    let p = list[k].clone();
    let (b, l) = (parse(&p.base).text(), parse(&p.len).text());
    if b == p.base && l == p.len || parse(&p.len).as_num().is_none() {
        return p.base;
    }
    let t = list.remove(k);
    pre.push(format!("{{ apply cs_pull \"{k}\" \"{}\" \"{}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def, pdel_def] }} | %I% }} }}", t.text(), list_text(list)));
    let y = Pt { base: b.clone(), len: l, ..t };
    pre.push(format!("{{ apply cs_rebase \"{}\" >> {{ {{ rewrite [piece_{}_inj]; conjs >> {{ arith | {{ diffs; arith }} | simp [] }} }} | %I% }} }}", y.text(), y.kind));
    list.insert(0, y);
    b
}

thread_local! {
    static ARRAYS: std::cell::RefCell<Vec<(usize, usize)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn set_arrays(arrays: &[(usize, usize, String, bool)]) {
    let mut at = 96;
    let mut v = vec![];
    for (b, n, _, w) in arrays {
        v.push((*b, at));
        at += crate::lower::bytes(*n, *w);
    }
    ARRAYS.with(|a| *a.borrow_mut() = v);
}

pub(crate) fn starts(off: usize) -> bool {
    ARRAYS.with(|a| a.borrow().iter().any(|(_, o)| *o == off))
}

pub(crate) fn array_at(list: &[crate::sepgen::Pt], vid: usize) -> Option<String> {
    let off = ARRAYS.with(|a| a.borrow().iter().find(|(b, _)| *b == vid).map(|(_, o)| *o))? as i128;
    let p = list.iter().find(|p| {
        let l = crate::sepsub::parse(&p.base);
        l.c == off && matches!(l.atoms.as_slice(), [(a, 1)] if a.starts_with("DIFF (r 31) "))
    })?;
    Some(format!("sq_at {}", crate::sepsub::wrap(&p.seq)))
}

thread_local! {
    static LIST: std::cell::RefCell<Vec<crate::sepgen::Pt>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn set_list(list: &[crate::sepgen::Pt]) {
    LIST.with(|l| *l.borrow_mut() = list.to_vec());
}

pub(crate) fn word(v: Val, a: &[u64], regs: &[Val], st: &[crate::sepsub::St]) -> Val {
    use crate::sepsub::parse;
    if v != Val::Unk {
        return v;
    }
    let g = |i: usize| regs.get(a[i] as usize).cloned().unwrap_or(Val::Unk);
    let (Some(b), Some(i)) = (g(1).text(), g(2).text().and_then(|t| parse(&t).as_num())) else { return Val::Unk };
    let bl = parse(&b);
    LIST.with(|l| {
        let l = l.borrow();
        for p in l.iter().filter(|p| p.kind == "Wmu" || p.kind == "Wro") {
            let Some(d) = bl.add(&parse(&p.base), -1).as_num() else { continue };
            let k = d / 8 + i;
            if d < 0 || d % 8 != 0 || parse(&p.len).as_num().is_none_or(|n| k >= n) || p.seq.starts_with("written") {
                continue;
            }
            let hit = st.iter().any(|x| x.wide && x.base.text().is_some_and(|t| parse(&t).add(&parse(&p.base), -1).as_num().is_some_and(|e| e >= 0 && e < 8 * parse(&p.len).as_num().unwrap_or(0))));
            if hit {
                return Val::Unk;
            }
            return Val::T(format!("sq_at {} {k}", crate::sepsub::wrap(&p.seq)));
        }
        Val::Unk
    })
}
