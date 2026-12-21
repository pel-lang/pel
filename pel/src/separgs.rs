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

pub(crate) fn array_at(list: &[crate::sepgen::Pt], vid: usize) -> Option<String> {
    let off = crate::sepsub::array_offset(vid)? as i128;
    let p = list.iter().find(|p| {
        let l = crate::sepsub::parse(&p.base);
        l.c == off && matches!(l.atoms.as_slice(), [(a, 1)] if a.starts_with("DIFF (r 31) "))
    })?;
    Some(format!("sq_at {}", crate::sepsub::wrap(&p.seq)))
}

fn pieces(text: &str) -> Vec<&str> {
    let (mut out, mut depth, mut start) = (vec![], 0usize, None);
    for (i, c) in text.char_indices() {
        match c {
            '(' => {
                if depth == 0 && start.is_none() {
                    start = Some(i);
                }
                depth += 1;
            }
            ')' => depth = depth.saturating_sub(1),
            ' ' if depth == 0 => {
                if let Some(s) = start.take() {
                    out.push(&text[s..i]);
                }
            }
            _ => {
                if start.is_none() {
                    start = Some(i);
                }
            }
        }
    }
    if let Some(s) = start {
        out.push(&text[s..]);
    }
    out
}

fn unwrapped(text: &str) -> &str {
    let t = text.trim();
    match t.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
        Some(inner) if pieces(t).len() == 1 => inner.trim(),
        _ => t,
    }
}

fn put_at(seq: &str, k: i128) -> Option<String> {
    let mut cur = unwrapped(seq);
    loop {
        let parts = pieces(cur);
        if parts.len() != 4 || parts[0] != "sq_put" {
            return None;
        }
        let at: i128 = unwrapped(parts[2]).parse().ok()?;
        if at == k {
            return Some(unwrapped(parts[3]).to_string());
        }
        cur = unwrapped(parts[1]);
    }
}

fn under_puts(seq: &str, k: i128) -> &str {
    let mut cur = unwrapped(seq);
    loop {
        let parts = pieces(cur);
        if parts.len() != 4 || parts[0] != "sq_put" || unwrapped(parts[2]).parse::<i128>().map_or(true, |at| at == k) {
            return cur;
        }
        cur = unwrapped(parts[1]);
    }
}

pub(crate) fn loaded(list: &[crate::sepgen::Pt], a: &[u64], regs: &[Val], st: &[crate::sepsub::St], wide: bool) -> Val {
    use crate::sepsub::{parse, wrap};
    if wide {
        let v = crate::sepsub::load(st, a, regs);
        if v != Val::Unk {
            return v;
        }
    }
    let text = |i: usize| regs.get(a[i] as usize).and_then(Val::text);
    let (Some(b), Some(idx)) = (text(1), text(2)) else { return Val::Unk };
    let bl = parse(&b);
    let index = parse(&idx).as_num();
    let unit: i128 = if wide { 8 } else { 1 };
    for p in list {
        if !matches!((wide, p.kind.as_str()), (true, "Wmu" | "Wro") | (false, "Mu" | "Ro"))
            || p.seq.starts_with("written") || crate::sepsub::unknown(p)
        {
            continue;
        }
        let base = parse(&p.base);
        let Some(d) = bl.add(&base, -1).as_num() else { continue };
        let Some(i) = index else {
            if !wide && d == 0 && p.kind == "Ro" && p.regs.is_some() {
                return Val::T(format!("sq_at {} ({idx})", wrap(&p.seq)));
            }
            continue;
        };
        let k = d / unit + i;
        let count = parse(&p.len).as_num();
        let in_piece = match count {
            Some(n) => k < n,
            None => d == 0 && p.regs.is_some(),
        };
        if d < 0 || d % unit != 0 || k < 0 || !in_piece {
            continue;
        }
        let hit = st.iter().any(|x| {
            let Some(t) = x.base.text() else { return true };
            let store = parse(&t);
            let Some(e) = store.add(&base, -1).as_num() else {
                let frame = regs.get(31).and_then(Val::text).and_then(|sp| store.add(&parse(&sp), -1).as_num());
                return count.is_none() && frame.is_none();
            };
            let size = if x.wide { 8 } else { 1 };
            let Some(j) = x.idx.text().and_then(|j| parse(&j).as_num()) else {
                return count.is_none_or(|n| e < unit * n);
            };
            let offset = e + j * size - unit * k;
            offset < unit && offset > -size
        });
        if hit {
            return Val::Unk;
        }
        return Val::T(put_at(&p.seq, k).unwrap_or_else(|| format!("sq_at {} {k}", wrap(under_puts(&p.seq, k)))));
    }
    Val::Unk
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sepgen::Pt;
    use crate::sepsub::St;

    fn load(p: &Pt, base: Val, index: Val, stores: &[St]) -> Option<String> {
        let mut regs: Vec<_> = (0..32).map(Val::Orig).collect();
        regs[6] = base;
        regs[7] = index;
        loaded(std::slice::from_ref(p), &[8, 6, 7], &regs, stores, p.kind.starts_with('W')).text()
    }

    fn input() -> Pt {
        Pt { kind: "Wmu".into(), base: "r 3".into(), len: "r 4".into(), seq: "s_w".into(), regs: Some((3, 4)) }
    }

    #[test]
    fn word_arguments_preserve_fixed_indices_across_spills() {
        let spill = St { base: Val::T("r 31 + 48".into()), idx: Val::Num(0), val: Val::Unk, wide: true };
        for kind in ["Wmu", "Wro"] {
            let p = Pt { kind: kind.into(), ..input() };
            assert_eq!(load(&p, Val::Orig(3), Val::Num(2), std::slice::from_ref(&spill)).as_deref(), Some("sq_at s_w 2"));
            assert!(load(&p, Val::Orig(3), Val::Unk, &[]).is_none());
            assert!(load(&p, Val::T("r 3 + 8".into()), Val::Num(1), &[]).is_none());
        }
    }

    #[test]
    fn word_arguments_invalidate_overlapping_and_ambiguous_stores() {
        let read = |base, idx, wide| load(&input(), Val::Orig(3), Val::Num(2), &[St { base, idx, wide, val: Val::Unk }]);
        assert!(read(Val::Orig(3), Val::Num(2), true).is_none());
        assert!(read(Val::Orig(3), Val::Num(23), false).is_none());
        assert!(read(Val::Orig(3), Val::Unk, true).is_none());
        assert!(read(Val::Unk, Val::Num(0), true).is_none());
        assert!(read(Val::T("r 3 + r 7".into()), Val::Num(0), true).is_none());
        assert_eq!(read(Val::Orig(3), Val::Num(24), false).as_deref(), Some("sq_at s_w 2"));
        assert_eq!(read(Val::Orig(3), Val::Num(1), true).as_deref(), Some("sq_at s_w 2"));
    }

    #[test]
    fn word_arguments_keep_unknown_fragments_and_fixed_limits() {
        let check = |p| load(&p, Val::Orig(3), Val::Num(2), &[]);
        assert!(check(Pt { regs: None, ..input() }).is_none());
        assert!(check(Pt { seq: "written".into(), ..input() }).is_none());
        assert!(check(Pt { len: "2".into(), ..input() }).is_none());
        assert_eq!(check(Pt { len: "3".into(), ..input() }).as_deref(), Some("sq_at s_w 2"));
    }

    #[test]
    fn byte_reads_use_the_current_piece_and_respect_overlapping_writes() {
        let p = Pt { kind: "Mu".into(), seq: "sq_put (sq_put bytes 1 7) 2 9".into(), ..input() };
        let read = |i, st: &[St]| load(&p, Val::Orig(3), Val::Num(i), st);
        assert_eq!(read(1, &[]).as_deref(), Some("7"));
        assert_eq!(read(2, &[]).as_deref(), Some("9"));
        assert_eq!(read(3, &[]).as_deref(), Some("sq_at bytes 3"));
        let mut store = St { base: Val::Orig(3), idx: Val::Num(1), val: Val::Unk, wide: true };
        assert!(read(8, std::slice::from_ref(&store)).is_none());
        assert!(read(15, std::slice::from_ref(&store)).is_none());
        assert_eq!(read(16, std::slice::from_ref(&store)).as_deref(), Some("sq_at bytes 16"));
        store.wide = false;
        assert!(read(1, std::slice::from_ref(&store)).is_none());
        assert_eq!(read(2, std::slice::from_ref(&store)).as_deref(), Some("9"));
        store.idx = Val::Unk;
        assert!(read(1, &[store]).is_none());
        assert!(load(&p, Val::Orig(3), Val::Orig(4), &[]).is_none());
    }

    #[test]
    fn byte_loads_keep_fragment_bounds_and_do_not_reuse_retired_bytes() {
        let p = Pt { kind: "Mu".into(), len: "4".into(), regs: None, seq: "next".into(), ..input() };
        let base = Val::T("r 3 + 2".into());
        assert_eq!(load(&p, base.clone(), Val::Num(1), &[]).as_deref(), Some("sq_at next 3"));
        assert!(load(&p, base.clone(), Val::Num(2), &[]).is_none());
        let retired = Pt { seq: "written".into(), ..p.clone() };
        assert!(load(&retired, base.clone(), Val::Num(1), &[]).is_none());
        let unknown = Pt { seq: "?".into(), ..p };
        assert!(load(&unknown, base, Val::Num(1), &[]).is_none());
    }
}
