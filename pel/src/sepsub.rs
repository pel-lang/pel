use crate::sepgen::Val;

const W: u128 = 1 << 64;

#[derive(Clone, PartialEq, Debug, Default)]
pub(crate) struct Lin {
    pub atoms: Vec<(String, i128)>,
    pub c: i128,
}

impl Lin {
    pub fn num(c: i128) -> Lin {
        Lin { atoms: vec![], c }
    }
    pub fn atom(a: &str) -> Lin {
        Lin { atoms: vec![(a.to_string(), 1)], c: 0 }
    }
    pub fn add(&self, o: &Lin, k: i128) -> Lin {
        let mut out = self.clone();
        for (a, x) in &o.atoms {
            match out.atoms.iter_mut().find(|(b, _)| b == a) {
                Some(e) => e.1 += k * x,
                None => out.atoms.push((a.clone(), k * x)),
            }
        }
        out.atoms.retain(|(_, x)| *x != 0);
        out.c += k * o.c;
        out
    }
    pub fn scale(&self, k: i128) -> Lin {
        Lin::num(0).add(self, k)
    }
    pub fn as_num(&self) -> Option<i128> {
        self.atoms.is_empty().then_some(self.c)
    }
    pub fn nonneg(&self) -> bool {
        self.atoms.iter().all(|(_, x)| *x > 0) && self.c >= 0
    }
    fn word_offset(&self) -> Option<Lin> {
        if !self.nonneg() || self.c % 8 != 0 || self.atoms.iter().any(|(_, n)| n % 8 != 0) {
            return None;
        }
        Some(Lin { atoms: self.atoms.iter().map(|(a, n)| (a.clone(), n / 8)).collect(), c: self.c / 8 })
    }
    fn dominates(&self, rhs: &Lin) -> bool {
        self.c >= rhs.c && self.nonneg() && rhs.nonneg() && rhs.atoms.iter().all(|(a, n)| {
            self.atoms.iter().any(|(b, m)| a == b && n <= m)
        })
    }
    pub fn text(&self) -> String {
        let part = |pos: bool| -> String {
            let mut t: Vec<String> = vec![];
            for (a, x) in &self.atoms {
                if (*x > 0) == pos {
                    let a = if a.contains(' ') && !a.starts_with('(') && !is_app(a) { format!("({a})") } else { a.clone() };
                    t.push(match x.abs() {
                        1 => a,
                        k => format!("{k} * {}", wrap(&a)),
                    });
                }
            }
            if (self.c > 0) == pos && self.c != 0 {
                t.push(self.c.abs().to_string());
            }
            t.join(" + ")
        };
        let (p, m) = (part(true), part(false));
        match (p.is_empty(), m.is_empty()) {
            (true, true) => "0".to_string(),
            (false, true) => p,
            (true, false) => format!("DIFF 0 ({m})"),
            (false, false) => format!("DIFF ({p}) ({m})"),
        }
    }
}

fn is_app(a: &str) -> bool {
    let w: Vec<&str> = a.split(' ').collect();
    w.len() == 2 && w[1].chars().all(|c| c.is_ascii_digit())
}

pub(crate) fn wrap(t: &str) -> String {
    match t.contains(' ') && !(t.starts_with('(') && t.ends_with(')') && close_of(t, 0) == Some(t.len() - 1)) {
        true => format!("({t})"),
        false => t.to_string(),
    }
}

fn close_of(t: &str, open: usize) -> Option<usize> {
    let mut d = 0;
    for (i, ch) in t.char_indices().skip(open) {
        match ch {
            '(' => d += 1,
            ')' => {
                d -= 1;
                if d == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn top_split<'a>(t: &'a str, op: &str) -> Vec<&'a str> {
    let mut out = vec![];
    let (mut d, mut last) = (0, 0);
    let b = t.as_bytes();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'(' => d += 1,
            b')' => d -= 1,
            _ => {}
        }
        if d == 0 && t[i..].starts_with(op) {
            out.push(t[last..i].trim());
            i += op.len();
            last = i;
            continue;
        }
        i += 1;
    }
    out.push(t[last..].trim());
    out
}

pub(crate) fn parse(t: &str) -> Lin {
    let t = t.trim();
    if t.starts_with('(') && close_of(t, 0) == Some(t.len() - 1) {
        return parse(&t[1..t.len() - 1]);
    }
    let terms = top_split(t, " + ");
    if terms.len() > 1 {
        return terms.iter().fold(Lin::num(0), |acc, x| acc.add(&parse(x), 1));
    }
    let f = top_split(t, " * ");
    if f.len() == 2 {
        if let Ok(k) = f[0].parse::<i128>() {
            return parse(f[1]).scale(k);
        }
    }
    if let Ok(k) = t.parse::<i128>() {
        return Lin::num(k);
    }
    if t.starts_with("DIFF (r 31) ") {
        return Lin::atom(t);
    }
    if let Some(rest) = t.strip_prefix("DIFF ") {
        let args = top_split(rest, " ");
        if args.len() == 2 {
            return parse(args[0]).add(&parse(args[1]), -1);
        }
    }
    Lin::atom(t)
}

fn lin_of(v: &Val) -> Option<Lin> {
    match v {
        Val::Orig(j) => Some(Lin::atom(&format!("r {j}"))),
        Val::Num(n) => Some(Lin::num(*n as i128)),
        Val::T(t) if t.starts_with("q + ") => None,
        Val::T(t) => Some(parse(t)),
        Val::Unk => None,
    }
}

pub(crate) fn of_lin(l: Lin) -> Val {
    match l.as_num() {
        Some(k) if (0..W as i128).contains(&k) => Val::Num(k as u64),
        Some(_) => Val::Unk,
        None => match (l.atoms.as_slice(), l.c) {
            ([(a, 1)], 0) if a.starts_with("r ") && is_app(a) => a[2..].parse().map(Val::Orig).unwrap_or(Val::Unk),
            _ => Val::T(l.text()),
        },
    }
}

pub(crate) fn fold(op: &str, a: &[u64], regs: &[Val]) -> Val {
    if ["Addi", "Subi", "Lsli", "Lsri"].contains(&op) && a.get(2) == Some(&0) {
        if let Some(v) = regs.get(a[1] as usize).filter(|v| **v != Val::Unk) {
            return v.clone();
        }
    }
    let num = |i: usize| match regs.get(a[i] as usize) {
        Some(Val::Num(v)) => Some(*v as u128),
        _ => None,
    };
    let v = match op {
        "Add" => num(1).zip(num(2)).map(|(x, y)| (x + y) % W),
        "Sub" => num(1).zip(num(2)).map(|(x, y)| (x + W - y) % W),
        "Mul" => num(1).zip(num(2)).map(|(x, y)| x * y % W),
        "Andx" => num(1).zip(num(2)).map(|(x, y)| x & y),
        "Orr" => num(1).zip(num(2)).map(|(x, y)| x | y),
        "Eor" => num(1).zip(num(2)).map(|(x, y)| x ^ y),
        "Addi" => num(1).map(|x| (x + a[2] as u128) % W),
        "Subi" => num(1).map(|x| (x + W - a[2] as u128 % W) % W),
        "Lsr8" => num(1).map(|x| x / 256),
        "Lsri" => num(1).map(|x| x >> a[2]),
        "Lsli" => num(1).map(|x| (x << a[2]) % W),
        "Low" => num(1).map(|x| x % (1u128 << a[2])),
        "Addw" => num(1).zip(num(2)).map(|(x, y)| (x + y) % (1 << 32)),
        _ => None,
    };
    if let Some(x) = v {
        return Val::Num(x as u64);
    }
    let lin = |i: usize| regs.get(a[i] as usize).and_then(lin_of);
    let below = |l: &Lin| l.c < 0 || l.atoms.iter().any(|(_, k)| *k < 0);
    let text = |i: usize| regs.get(a[i] as usize).and_then(|v| v.text());
    match op {
        "Sub" if lin(1).is_some_and(|x| below(&x)) || lin(2).is_some_and(|y| below(&y)) => {
            if let (Some(x), Some(y)) = (text(1), text(2)) {
                return Val::T(format!("DIFF {} {}", wrap(&x), wrap(&y)));
            }
        }
        "Subi" if lin(1).is_some_and(|x| below(&x)) => {
            if let Some(x) = text(1) {
                return Val::T(format!("DIFF {} {}", wrap(&x), a[2]));
            }
        }
        _ => {}
    }
    let l = match op {
        "Add" => lin(1).zip(lin(2)).map(|(x, y)| x.add(&y, 1)),
        "Sub" => lin(1).zip(lin(2)).map(|(x, y)| x.add(&y, -1)),
        "Addi" => lin(1).map(|x| x.add(&Lin::num(a[2] as i128), 1)),
        "Subi" => lin(1).map(|x| x.add(&Lin::num(a[2] as i128), -1)),
        "Mul" => match (lin(1), lin(2)) {
            (Some(x), Some(y)) => match (x.as_num(), y.as_num()) {
                (Some(k), _) => Some(y.scale(k)),
                (_, Some(k)) => Some(x.scale(k)),
                _ => None,
            },
            _ => None,
        },
        "Lsli" => lin(1).map(|x| x.scale(1 << a[2])),
        "Spadd" => regs.get(31).and_then(lin_of).map(|x| x.add(&Lin::num(a[1] as i128), 1)),
        _ => None,
    };
    match l {
        Some(l) if op == "Sub" || l.atoms.iter().all(|(_, k)| *k >= 0) => of_lin(l),
        _ => Val::Unk,
    }
}

pub(crate) fn portable(v: &Val) -> bool {
    match v {
        Val::Orig(_) | Val::Num(_) => true,
        Val::T(t) => t.starts_with("q + ") || parse(t).atoms.iter().all(|(a, _)| a.starts_with("r ") && is_app(a) || a.starts_with("DIFF (r 31)")),
        Val::Unk => false,
    }
}

pub(crate) fn own(regs: Vec<Val>) -> Vec<Val> {
    regs.into_iter().enumerate().map(|(x, v)| if v == Val::Unk && x < 30 { Val::T(format!("r1 {x}")) } else { v }).collect()
}

use crate::sepgen::{list_text, Pt};

pub(crate) struct Split {
    kind: String,
    x: String,
    n: String,
    pub(crate) a: String,
    pub(crate) l: String,
    mid: String,
    right: String,
    pub(crate) orig: Pt,
}

const PULL: &str = "{ simp [pcount_def] } | { simp [pnth_def] } | { simp [pdel_def] }";
const LE: &str = "arith | { diffs; arith } | { simp [UPDATE_def, kregs_def, clob_def]; arith } | { simp [UPDATE_def, kregs_def, clob_def]; diffs; arith } | { diffs; close } | { simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put]; { arith | { diffs; arith } } }";

fn pull(list: &mut Vec<Pt>, k: usize, pre: &mut Vec<String>) {
    if k == 0 {
        return;
    }
    let t = list.remove(k);
    let rest = list_text(list);
    pre.push(format!("{{ apply cs_pull \"{k}\" \"{}\" \"{rest}\" >> {{ {PULL} | %I% }} }}", t.text()));
    list.insert(0, t);
}

fn flat_sum(text: &str) -> bool {
    let mut depth = 0usize;
    for c in text.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '+' | '*' if depth > 0 => return false,
            _ => {}
        }
    }
    true
}

fn rebase(list: &mut [Pt], to: &str, pre: &mut Vec<String>) {
    let from = list[0].base.clone();
    if from == to || flat_sum(&from) && flat_sum(to) && from.replace(['(', ')'], "") == to.replace(['(', ')'], "") {
        list[0].base = to.to_string();
        return;
    }
    let y = Pt { base: to.to_string(), ..list[0].clone() };
    let k = &list[0].kind;
    let eq = format!("{{ simp [] }} | {{ rewrite [sp0] }} | {{ rewrite [sp0, piece_{k}_inj]; conjs >> {{ arith | simp [] }} }} | {{ have e \"{from} = {to}\" {{ arith | {{ diffs; arith }} | {{ simp []; arith }} }}; rewrite [e] }}");
    pre.push(format!("{{ apply cs_rebase \"{}\" >> {{ {eq} | %I% }} }}", y.text()));
    list[0] = y;
}

pub(crate) fn wrap_all(ws: &[String], inner: &str) -> String {
    ws.iter().rev().fold(inner.to_string(), |acc, w| w.replace("%I%", &acc))
}

fn same(a: &str, b: &str) -> bool {
    a == b || parse(a) == parse(b)
}

pub(crate) fn select(
    list: &mut Vec<Pt>, pieces: &[crate::sepgen::Piece], regs: &[Val], c: &str,
    pre: &mut Vec<String>, splits: &mut Vec<Split>, shared_reads: bool,
) -> Result<Vec<Pt>, String> {
    let bases = pieces.iter().map(|p| {
        regs[p.base].text().map(|t| parse(&t)).ok_or_else(|| format!("sep: {c} gets a pointer that is not known (x{})", p.base))
    }).collect::<Result<Vec<_>, _>>()?;
    let mut order: Vec<_> = (0..pieces.len()).collect();
    if order.len() > 1 {
        order.sort_by_cached_key(|&i| {
            std::cmp::Reverse(bases.iter().filter(|base| bases[i] != **base && bases[i].dominates(base)).count())
        });
    }
    let mut selected: Vec<(usize, Pt)> = vec![];
    for i in order {
        let p = &pieces[i];
        let used: Vec<_> = selected.iter()
            .filter(|(j, _)| !shared_reads || p.mutable || pieces[*j].mutable)
            .map(|(_, x)| x.text()).collect();
        let part = pick(list, p.wide, p.mutable, &regs[p.base], &regs[p.len], c, pre, splits, &used)?;
        selected.push((i, part));
    }
    selected.sort_by_key(|(i, _)| *i);
    Ok(selected.into_iter().map(|(_, x)| x).collect())
}

fn pick(list: &mut Vec<Pt>, wide: bool, mutable: bool, base: &Val, len: &Val, c: &str, pre: &mut Vec<String>, splits: &mut Vec<Split>, used: &[String]) -> Result<Pt, String> {
    let (Some(bt), Some(lt)) = (base.text(), len.text()) else {
        return Err(format!("sep: {c} gets a {} that is not known", if base.text().is_none() { "pointer" } else { "length" }));
    };
    let kind_ok = |x: &Pt| x.kind.starts_with('W') == wide && (!mutable || x.kind == "Mu" || x.kind == "Wmu") && !used.contains(&x.text());
    if let Some(k) = list.iter().position(|x| kind_ok(x) && same(&x.base, &bt) && same(&x.len, &lt)) {
        return Ok(list[k].clone());
    }
    let bl = parse(&bt);
    let k = (0..list.len())
        .filter(|k| kind_ok(&list[*k]) && bl.add(&parse(&list[*k].base), -1).nonneg() && (!wide || bl.add(&parse(&list[*k].base), -1).word_offset().is_some()))
        .min_by_key(|k| {
            let d = bl.add(&parse(&list[*k].base), -1);
            (d.atoms.len(), d.c)
        })
        .ok_or_else(|| { if std::env::var("SUBDBG").is_ok() { eprintln!("SUBDBG {bt} {lt} {:?}", list.iter().map(|x| x.text()).collect::<Vec<_>>()); } format!("sep: no piece for an argument of {c}") })?;
    pull(list, k, pre);
    let p = list[0].clone();
    if wide {
        let off = bl.add(&parse(&p.base), -1).word_offset().ok_or("sep: invalid word offset")?;
        let a = off.text();
        let (x, n, s) = (p.base.clone(), p.len.clone(), p.seq.clone());
        let sum = parse(&lt).add(&off, 1);
        let e = match sum.as_num() {
            Some(v) => v.to_string(),
            None => format!("{} + {}", wrap(&a), wrap(&lt)),
        };
        let lem = match p.kind.as_str() {
            "Wro" => WRO.with(|w| format!("{}wro_split3e", w.borrow())),
            _ => "cs_wmu_split3e".to_string(),
        };
        pre.push(format!("{{ apply {lem} \"{x}\" \"{n}\" \"{s}\" \"{a}\" \"{lt}\" \"{e}\" >> {{ {LE} | %I% }} }}"));
        let mid = Pt { kind: p.kind.clone(), base: format!("{} + 8 * {}", wrap(&x), wrap(&a)), len: lt.clone(), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&a), wrap(&e)), regs: None };
        let left = Pt { kind: p.kind.clone(), base: x.clone(), len: a.clone(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(&a)), regs: None };
        let right = Pt { kind: p.kind.clone(), base: format!("{} + 8 * {}", wrap(&x), wrap(&e)), len: format!("DIFF {} {}", wrap(&n), wrap(&e)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&e), wrap(&n)), regs: None };
        list.remove(0);
        list.insert(0, right.clone());
        list.insert(0, left);
        list.insert(0, mid);
        rebase(list, &bt, pre);
        splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt, mid: bt, right: right.base, orig: p });
        return Ok(list[0].clone());
    }
    let a = bl.add(&parse(&p.base), -1).text();
    let lem = match p.kind.as_str() {
        "Mu" => "cs_mu_split3",
        "Ro" => "cs_ro_split3",
        _ => return Err(format!("sep: no piece for an argument of {c}")),
    };
    let (x, n, s) = (p.base.clone(), p.len.clone(), p.seq.clone());
    if a == "0" {
        let lem2 = lem.replace("split3", "split2");
        pre.push(format!("{{ apply {lem2} \"{x}\" \"{n}\" \"{s}\" \"{lt}\" >> {{ {LE} | %I% }} }}"));
        let mid = Pt { kind: p.kind.clone(), base: x.clone(), len: lt.clone(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(&lt)), regs: None };
        let right = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(&lt)), len: format!("DIFF {} {}", wrap(&n), wrap(&lt)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&lt), wrap(&n)), regs: None };
        list.remove(0);
        list.insert(0, right.clone());
        list.insert(0, mid);
        rebase(list, &bt, pre);
        splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt, mid: bt, right: right.base, orig: p });
        return Ok(list[0].clone());
    }
    let sum = parse(&a).add(&parse(&lt), 1);
    let al = match sum.as_num() {
        Some(v) => v.to_string(),
        None => format!("{} + {}", wrap(&a), wrap(&lt)),
    };
    pre.push(format!("{{ apply {lem}e \"{x}\" \"{n}\" \"{s}\" \"{a}\" \"{lt}\" \"{al}\" >> {{ {LE} | %I% }} }}"));
    let mid = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(&a)), len: lt.clone(), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&a), wrap(&al)), regs: None };
    let left = Pt { kind: p.kind.clone(), base: x.clone(), len: a.clone(), seq: format!("sq_sub {} 0 {}", wrap(&s), wrap(&a)), regs: None };
    let right = Pt { kind: p.kind.clone(), base: format!("{} + {}", wrap(&x), wrap(&al)), len: format!("DIFF {} {}", wrap(&n), wrap(&al)), seq: format!("sq_sub {} {} {}", wrap(&s), wrap(&al), wrap(&n)), regs: None };
    list.remove(0);
    list.insert(0, right.clone());
    list.insert(0, left);
    list.insert(0, mid);
    rebase(list, &bt, pre);
    splits.push(Split { kind: p.kind.clone(), x, n, a, l: lt, mid: bt, right: right.base, orig: p });
    Ok(list[0].clone())
}

pub(crate) fn unsplit(list: &mut Vec<Pt>, splits: &[Split]) -> Result<Vec<String>, String> {
    let mut pre = vec![];
    for sp in splits.iter().rev() {
        let find = |list: &[Pt], b: &str, len: Option<&str>| list.iter().position(|x| x.kind == sp.kind && x.base == b && len.is_none_or(|l| x.len == l));
        let r = find(list, &sp.right, None).ok_or("sep: a split piece is lost")?;
        pull(list, r, &mut pre);
        if sp.a == "0" && !sp.kind.starts_with('W') {
            let m = find(list, &sp.mid, Some(&sp.l)).ok_or("sep: a split piece is lost")?;
            pull(list, m, &mut pre);
            rebase(list, &sp.x, &mut pre);
            lens(list, 1, &mut pre);
            let lem = if sp.kind == "Mu" { "cs_mu_join2" } else { "cs_ro_join2" };
            if crate::separgs::kept2(list, sp) {
                pre.push(format!("{{ apply {lem}s \"{}\" \"{}\" \"{}\" \"{}\" >> {{ assumption | {LE} | %I% }} }}", sp.x, sp.n, sp.orig.seq, sp.l));
                let _ = (list.remove(0), list.remove(0));
                list.insert(0, sp.orig.clone());
                continue;
            }
            pre.push(format!("{{ apply {lem} \"{}\" \"{}\" \"{}\" >> {{ {LE} | %I% }} }}", sp.x, sp.n, sp.l));
            let (m, r) = (list.remove(0), list.remove(0));
            list.insert(0, Pt { seq: format!("sq_cat {} {}", wrap(&m.seq), wrap(&r.seq)), ..sp.orig.clone() });
            continue;
        }
        let l = find(list, &sp.x, Some(&sp.a)).ok_or("sep: a split piece is lost")?;
        pull(list, l, &mut pre);
        let m = find(list, &sp.mid, Some(&sp.l)).ok_or("sep: a split piece is lost")?;
        pull(list, m, &mut pre);
        let wide = sp.kind.starts_with('W');
        let mb = match wide {
            true => format!("{} + 8 * {}", wrap(&sp.x), wrap(&sp.a)),
            false => format!("{} + {}", wrap(&sp.x), wrap(&sp.a)),
        };
        rebase(list, &mb, &mut pre);
        lens(list, 2, &mut pre);
        let lem = match sp.kind.as_str() {
            "Mu" => "cs_mu_join3".to_string(),
            "Wmu" => "cs_wmu_join3".to_string(),
            "Wro" => WRO.with(|w| format!("{}wro_join3", w.borrow())),
            _ => "cs_ro_join3".to_string(),
        };
        let sum = parse(&sp.a).add(&parse(&sp.l), 1);
        let al = match sum.as_num() {
            Some(v) => v.to_string(),
            None => format!("{} + {}", wrap(&sp.a), wrap(&sp.l)),
        };
        if crate::separgs::kept3(list, sp, &al) {
            pre.push(format!("{{ apply {lem}s \"{}\" \"{}\" \"{}\" \"{}\" \"{}\" \"{al}\" >> {{ assumption | {LE} | %I% }} }}", sp.x, sp.n, sp.orig.seq, sp.a, sp.l));
            let _ = (list.remove(0), list.remove(0), list.remove(0));
            list.insert(0, sp.orig.clone());
            continue;
        }
        pre.push(format!("{{ apply {lem}e \"{}\" \"{}\" \"{}\" \"{}\" \"{al}\" >> {{ {LE} | %I% }} }}", sp.x, sp.n, sp.a, sp.l));
        let (m, l, r) = (list.remove(0), list.remove(0), list.remove(0));
        list.insert(0, Pt { seq: format!("sq_cat {} (sq_cat {} {})", wrap(&l.seq), wrap(&m.seq), wrap(&r.seq)), ..sp.orig.clone() });
    }
    Ok(pre)
}

pub(crate) fn outs(list: &[Pt], k: usize) -> Vec<String> {
    let mut pre = vec![];
    lens(list, k, &mut pre);
    pre
}

fn lens(list: &[Pt], k: usize, pre: &mut Vec<String>) {
    for (i, p) in list.iter().take(k).enumerate() {
        let lem = if p.kind.starts_with('W') { "cs_wlen" } else { "cs_bound" };
        pre.push(format!(
            "{{ apply {lem} \"{}\" \"{}\" \"{}\" \"{}\" >> {{ {{ left; simp [pnth_def] }} | {{ right; simp [pnth_def] }} | {{ intro; %I% }} }} }}",
            i + 1,
            p.base,
            p.len,
            p.seq
        ));
    }
}

pub(crate) fn bounds(list: &[Pt]) -> Vec<String> {
    let mut out = vec![];
    for (k, p) in list.iter().enumerate() {
        if p.regs.is_some() && p.kind.starts_with('W') {
            out.push(format!(
                "{{ apply cs_wbound \"{}\" \"{}\" \"{}\" \"{}\" >> {{ {{ left; simp [pnth_def] }} | {{ right; simp [pnth_def] }} | {{ intro; %I% }} }} }}",
                k + 1,
                p.base,
                p.len,
                p.seq
            ));
        }
        if p.regs.is_some() && (p.kind == "Mu" || p.kind == "Ro") {
            for lem in ["cs_bound", "cs_bytes"] {
                out.push(format!(
                    "{{ apply {lem} \"{}\" \"{}\" \"{}\" \"{}\" >> {{ {{ left; simp [pnth_def] }} | {{ right; simp [pnth_def] }} | {{ intro; %I% }} }} }}",
                    k + 1,
                    p.base,
                    p.len,
                    p.seq
                ));
            }
        }
    }
    out
}

pub(crate) struct Local {
    pub off: usize,
    pub words: usize,
    pub wide: bool,
}

pub(crate) fn locals(code: &[(String, Vec<u64>)], bytes: usize, kept: usize, uses: &dyn Fn(&[Val]) -> Vec<(Val, Val, bool)>) -> Result<Vec<Local>, String> {
    let Some(first) = code.iter().filter(|(o, _)| o == "Spadd").map(|(_, a)| a[1] as usize).min() else { return Ok(vec![]) };
    let first = first / 8 * 8;
    if first < kept || first >= bytes {
        return Err("sep: a local outside the frame".into());
    }
    for (o, a) in code.iter().skip(1) {
        if (o == "Strx" || o == "Ldrx") && a[1] as usize >= first {
            return Err("sep: a stack slot inside the locals".into());
        }
    }
    let n = (bytes - first) / 8;
    let mut kind = vec![0u8; n];
    let sp = format!("DIFF (r 31) {bytes}");
    let at = |v: &Val| -> Option<i128> {
        let l = match v {
            Val::T(t) => parse(t),
            _ => return None,
        };
        match l.atoms.as_slice() {
            [(a, 1)] if *a == sp && l.c >= first as i128 && l.c < bytes as i128 => Some(l.c - first as i128),
            _ => None,
        }
    };
    let mark = |kind: &mut Vec<u8>, from: i128, to: i128, k: u8| -> Result<(), String> {
        for w in (from / 8)..=((to - 1).max(from) / 8) {
            let Some(x) = kind.get_mut(w as usize) else { return Err("sep: a local runs off the frame".into()) };
            if *x != 0 && *x != k {
                return Err("sep: a local is used both as words and as bytes".into());
            }
            *x = k;
        }
        Ok(())
    };
    let mut regs: Vec<Val> = (0..64).map(Val::Orig).collect();
    regs[31] = Val::T(sp.clone());
    let mut saved: std::collections::HashMap<usize, Vec<Val>> = Default::default();
    let mut dead = false;
    for (i, (op, a)) in code.iter().enumerate().skip(1) {
        if let Some(s) = saved.get(&i) {
            for (y, v) in regs.iter_mut().enumerate() {
                if dead || matches!(v, Val::Unk) {
                    *v = s[y].clone();
                }
            }
            dead = false;
        }
        if ["Branch", "Bne", "Beq", "Blo", "Bhs", "Bhi", "Bls", "Cbz", "Cbnz"].contains(&op.as_str()) {
            let k = a.last().copied().unwrap_or(0);
            if k != 0 && k < 1 << 40 && k % 4 == 0 {
                let to = saved.entry(i + (k / 4) as usize).or_insert_with(|| regs.clone());
                for (y, v) in to.iter_mut().enumerate() {
                    if matches!(v, Val::Unk) {
                        *v = regs[y].clone();
                    }
                }
            }
        }
        if op == "Branch" || op == "Ret" {
            dead = true;
        }
        match op.as_str() {
            "Strq" | "Ldrq" => {
                if let Some(o) = at(&regs[a[1] as usize]) {
                    match lin_of(&regs[a[2] as usize]).and_then(|x| x.as_num()) {
                        Some(i) => {
                            let o = o + 8 * i;
                            if o % 8 != 0 {
                                return Err("sep: a local that is not word aligned".into());
                            }
                            mark(&mut kind, o, o + 8, 1)?;
                        }
                        None => {
                            let (s, e) = array_of(o + first as i128).ok_or("sep: a word of a local at an index that is not known")?;
                            mark(&mut kind, s - first as i128, e - first as i128, 1)?;
                        }
                    }
                }
            }
            "Strb" | "Ldrb" => {
                if let Some(o) = at(&regs[a[1] as usize]) {
                    match lin_of(&regs[a[2] as usize]).and_then(|x| x.as_num()) {
                        Some(i) => mark(&mut kind, o + i, o + i + 1, 2)?,
                        None => {
                            let (s, e) = array_of(o + first as i128).ok_or("sep: a byte of a local at an index that is not known")?;
                            mark(&mut kind, s - first as i128, e - first as i128, 2)?;
                        }
                    }
                }
            }
            "Blr" => {
                for (b, l, w) in uses(&regs) {
                    if let Some(o) = at(&b) {
                        let len = lin_of(&l).and_then(|x| x.as_num()).unwrap_or(1).max(1);
                        match w {
                            true => mark(&mut kind, o, o + 8 * len, 1)?,
                            false => mark(&mut kind, o, o + len, 2)?,
                        }
                    }
                }
                for (y, v) in regs.iter_mut().enumerate() {
                    if !(16..64).contains(&y) || y == 30 {
                        *v = Val::Unk;
                    }
                }
                continue;
            }
            _ => {}
        }
        if ["Movz", "Mov", "Add", "Sub", "Mul", "Addi", "Subi", "Spadd", "Lsli"].contains(&op.as_str()) {
            let d = a[0] as usize;
            let v = match op.as_str() {
                "Movz" => Val::Num(a[1]),
                "Mov" => regs[a[1] as usize].clone(),
                _ => fold(op, a, &regs),
            };
            regs[d] = v;
        } else if ["Udiv", "Andx", "Orr", "Eor", "Lsr8", "Adr", "CsetEq", "CsetLo", "Ldrb", "Ldrq", "Ldrx", "Lsri", "Low", "Addw", "Fmx"].contains(&op.as_str()) {
            regs[a[0] as usize] = Val::Unk;
        }
    }
    let mut out: Vec<Local> = vec![];
    let starts: Vec<usize> = ARRAYS.with(|a| a.borrow().iter().map(|x| x.1).collect());
    for (w, k) in kind.iter().enumerate() {
        let wide = *k != 2;
        match out.last_mut() {
            Some(l) if l.wide == wide && !starts.contains(&(first + 8 * w)) => l.words += 1,
            _ => out.push(Local { off: first + 8 * w, words: 1, wide }),
        }
    }
    Ok(out)
}

pub(crate) fn carve(list: &mut Vec<Pt>, ls: &[Local], bytes: usize, pre: &mut Vec<String>) {
    let sp = format!("(DIFF (r 31) {bytes})");
    let mut at = 0;
    let mut cur = "b + n".to_string();
    for (i, l) in ls.iter().enumerate() {
        let k = list.iter().position(|p| p.kind == "Wmu" && p.regs.is_none() && p.base == cur).unwrap_or(0);
        pull(list, k, pre);
        let p = list[0].clone();
        let (x, n, s) = (p.base.clone(), p.len.clone(), p.seq.clone());
        let a = l.off / 8 - at;
        let w = l.words;
        let e = a + w;
        pre.push(format!("{{ apply cs_wmu_split3e \"{x}\" \"{n}\" \"{s}\" \"{a}\" \"{w}\" \"{e}\" >> {{ {LE} | %I% }} }}"));
        let mid = Pt { kind: "Wmu".into(), base: format!("{} + 8 * {a}", wrap(&x)), len: w.to_string(), seq: format!("sq_sub {} {a} {e}", wrap(&s)), regs: None };
        let left = Pt { kind: "Wmu".into(), base: x.clone(), len: a.to_string(), seq: format!("sq_sub {} 0 {a}", wrap(&s)), regs: None };
        let right = Pt { kind: "Wmu".into(), base: format!("{} + {}", wrap(&x), 8 * e), len: parse(&format!("DIFF {} {e}", wrap(&n))).text(), seq: format!("sq_sub {} {e} {}", wrap(&s), wrap(&n)), regs: None };
        list.remove(0);
        list.insert(0, right);
        list.insert(0, left);
        list.insert(0, mid);
        rebase(list, &format!("{sp} + {}", l.off), pre);
        if !l.wide {
            let b = list[0].base.clone();
            pre.push(format!("{{ apply cs_wbytese \"{b}\" \"{w}\" \"{}\" >> {{ arith | {{ intro_as \"lt{i}\"; %I% }} }} }}", 8 * w));
            list[0] = Pt { kind: "Mu".into(), base: b, len: (8 * w).to_string(), seq: format!("lt{i}"), regs: None };
            lens(list, 1, pre);
        }
        cur = crate::separgs::norm(list, 2, pre);
        at = l.off / 8 + w;
    }
}

#[derive(Clone)]
pub(crate) struct St {
    pub(crate) base: Val,
    pub(crate) idx: Val,
    pub(crate) val: Val,
    pub(crate) wide: bool,
}

impl St {
    pub(crate) fn of(a: &[u64], regs: &[Val], wide: bool) -> St {
        let g = |i: usize| regs.get(a[i] as usize).cloned().unwrap_or(Val::Unk);
        St { base: g(1), idx: g(2), val: g(0), wide }
    }
}

pub(crate) fn load(st: &[St], a: &[u64], regs: &[Val]) -> Val {
    let g = |i: usize| regs.get(a[i] as usize).cloned().unwrap_or(Val::Unk);
    let (Some(b), Some(i)) = (g(1).text(), lin_of(&g(2)).and_then(|x| x.as_num())) else { return Val::Unk };
    for x in st.iter().rev() {
        let (Some(xb), Some(xi)) = (x.base.text(), lin_of(&x.idx).and_then(|v| v.as_num())) else { return Val::Unk };
        let Some(d) = parse(&xb).add(&parse(&b), -1).as_num() else { continue };
        if !x.wide {
            if (0..8).contains(&(d + xi - 8 * i)) {
                return Val::Unk;
            }
            continue;
        }
        let (p, q) = (d + 8 * xi, 8 * i);
        if p == q {
            return x.val.clone();
        }
        if (p - q).abs() < 8 {
            return Val::Unk;
        }
    }
    Val::Unk
}

pub(crate) fn put(list: &[Pt], sts: &[St]) -> Result<Vec<Pt>, String> {
    let mut l = list.to_vec();
    for st in sts {
        let Some(bt) = st.base.text() else { return Err("sep: a store before a call goes to a pointer that is not known".into()) };
        let i = lin_of(&st.idx).and_then(|x| x.as_num());
        let v = match (&st.val, st.wide) {
            (Val::Num(v), false) => Some((v % 256).to_string()),
            (x, true) => x.text(),
            _ => None,
        };
        let bl = parse(&bt);
        let kind = if st.wide { "Wmu" } else { "Mu" };
        let unit = if st.wide { 8 } else { 1 };
        let fits = |x: &Pt, o: i128| o >= 0 && o % unit == 0 && parse(&x.len).as_num().is_none_or(|n| o / unit + i.unwrap_or(0) < n);
        let Some((k, off)) = l.iter().enumerate().find_map(|(k, x)| (x.kind == kind).then(|| bl.add(&parse(&x.base), -1).as_num()).flatten().filter(|o| fits(x, *o)).map(|o| (k, o))) else {
            return Err(format!("sep: a store before a call goes to no piece ({} bytes at {bt} + {})", unit, i.map_or("an index that is not known".to_string(), |n| (n * unit).to_string())));
        };
        let (Some(i), Some(v)) = (i, v) else {
            l[k].seq = UNKNOWN.to_string();
            continue;
        };
        let at = off / unit + i;
        l[k].seq = format!("sq_put {} {at} {}", wrap(&l[k].seq), wrap(&v));
    }
    Ok(l)
}

pub(crate) const UNKNOWN: &str = "?";

pub(crate) fn unknown(p: &Pt) -> bool {
    p.seq.contains(UNKNOWN)
}

pub(crate) fn name_seqs(list: &mut [Pt], site: usize) -> Vec<String> {
    let mut pre = vec![];
    let defs = "pnth_def, pseq_def, pset_def, pwith_def";
    for i in 0..list.len() {
        if !unknown(&list[i]) {
            continue;
        }
        let g = format!("g{site}_{i}");
        list[i].seq = g.clone();
        pre.push(format!("{{ apply cs_seq \"{i}\" >> {{ intro_as \"{g}\"; take \"eg{site}_{i}\"; once {{ simp_at eg{site}_{i} [{defs}] }}; %I% }} }}"));
    }
    if !pre.is_empty() {
        pre.push(format!("{{ apply cs_list \"{}\" >> {{ {{ simp [{defs}] }} | %I% }} }}", list_text(list)));
    }
    pre
}

pub(crate) fn local_at<'a>(list: &'a [Pt], regs: &[Val], n: usize) -> Option<&'a Pt> {
    let b = regs.get(n)?.text()?;
    list.iter().find(|p| p.regs.is_none() && p.base != "b + n" && same(&p.base, &b))
}

pub(crate) fn name_args(regs: &mut [Val], ks: &[usize], site: usize) -> Vec<String> {
    let mut pre = vec![];
    for &k in ks {
        if regs.get(k) != Some(&Val::Unk) {
            continue;
        }
        let v = format!("a{site}_{k}");
        regs[k] = Val::T(v.clone());
        pre.push(format!("{{ apply cs_namel \"{k}\" >> {{ intro_as \"{v}\"; take \"ea{site}_{k}\"; once {{ simp_at ea{site}_{k} [UPDATE_def, kregs_def, clob_def] }}; once {{ words [] }}; %I% }} }}"));
    }
    pre
}

thread_local! {
    static WRO: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

pub(crate) fn set_wro(prefix: &str) {
    WRO.with(|w| *w.borrow_mut() = prefix.to_string());
}

thread_local! {
    static ARRAYS: std::cell::RefCell<Vec<(usize, usize, usize)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(crate) fn arrays() -> Vec<(usize, usize, usize)> {
    ARRAYS.with(|a| a.borrow().clone())
}

pub(crate) fn set_arrays(v: Vec<(usize, usize, usize)>) {
    ARRAYS.with(|a| *a.borrow_mut() = v);
}

fn array_of(o: i128) -> Option<(i128, i128)> {
    ARRAYS.with(|a| a.borrow().iter().find(|x| x.1 as i128 <= o && o < (x.1 + x.2) as i128).map(|x| (x.1 as i128, (x.1 + x.2) as i128)))
}

pub(crate) fn array_offset(vid: usize) -> Option<usize> {
    ARRAYS.with(|a| a.borrow().iter().find(|x| x.0 == vid).map(|x| x.1))
}

pub(crate) fn array_at(list: &[Pt], vid: usize) -> Option<&Pt> {
    let at = array_offset(vid)?;
    list.iter().find(|p| {
        let l = parse(&p.base);
        p.regs.is_none() && l.c == at as i128 && matches!(l.atoms.as_slice(), [(a, 1)] if a.starts_with("DIFF (r 31) "))
    })
}

thread_local! {
    static FACTS: std::cell::RefCell<std::collections::BTreeMap<usize, Vec<Vec<String>>>> = const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

pub(crate) fn note_facts(pc: usize, facts: &[String]) {
    FACTS.with(|f| f.borrow_mut().entry(pc).or_default().push(facts.to_vec()));
}

pub(crate) fn take_facts(pc: usize) -> Vec<String> {
    let all = FACTS.with(|f| f.borrow_mut().remove(&pc)).unwrap_or_default();
    let Some(first) = all.first() else { return vec![] };
    first.iter().filter(|x| all.iter().all(|l| l.contains(x))).cloned().collect()
}

pub(crate) fn decided(op: &str, a: &[u64], regs: &[Val], cmp: &Option<(Val, Val)>) -> Option<bool> {
    let num = |v: &Val| lin_of(v).and_then(|l| l.as_num()).filter(|k| (0..W as i128).contains(k));
    let two = || cmp.as_ref().and_then(|(x, y)| num(x).zip(num(y)));
    match op {
        "Beq" | "CsetEq" => two().map(|(x, y)| x == y),
        "Bne" => two().map(|(x, y)| x != y),
        "Blo" | "CsetLo" => two().map(|(x, y)| x < y),
        "Bhs" => two().map(|(x, y)| x >= y),
        "Bhi" => two().map(|(x, y)| x > y),
        "Bls" => two().map(|(x, y)| x <= y),
        "Cbz" => regs.get(a[0] as usize).and_then(num).map(|x| x == 0),
        "Cbnz" => regs.get(a[0] as usize).and_then(num).map(|x| x != 0),
        _ => None,
    }
}

pub(crate) fn branch_facts(op: &str, a: &[u64], regs: &[Val], cmp: &Option<(Val, Val)>) -> (Vec<String>, Vec<String>) {
    let text = |v: &Val| match v {
        Val::T(t) if t.starts_with("q + ") => None,
        v if portable(v) => v.text().map(|t| wrap(&t)),
        _ => None,
    };
    let two = |f: &dyn Fn(String, String) -> (String, String)| match cmp {
        Some((x, y)) => match (text(x), text(y)) {
            (Some(x), Some(y)) => {
                let (p, q) = f(x, y);
                (vec![format!("({p})")], vec![format!("({q})")])
            }
            _ => (vec![], vec![]),
        },
        None => (vec![], vec![]),
    };
    match op {
        "Beq" => two(&|x, y| (format!("{x} = {y}"), format!("~({x} = {y})"))),
        "Bne" => two(&|x, y| (format!("~({x} = {y})"), format!("{x} = {y}"))),
        "Blo" => two(&|x, y| (format!("~({y} <= {x})"), format!("{y} <= {x}"))),
        "Bhs" => two(&|x, y| (format!("{y} <= {x}"), format!("~({y} <= {x})"))),
        "Cbz" => match regs.get(a[0] as usize).and_then(text) {
            Some(x) => (vec![format!("({x} = 0)")], vec![format!("~({x} = 0)")]),
            None => (vec![], vec![]),
        },
        _ => (vec![], vec![]),
    }
}

thread_local! {
    static CARRY: std::cell::RefCell<(Vec<String>, Vec<Vec<String>>)> = const { std::cell::RefCell::new((vec![], vec![])) };
}

pub(crate) fn carry(f: Vec<String>) {
    CARRY.with(|c| c.borrow_mut().0 = f);
}

pub(crate) fn take_carry() -> Vec<String> {
    CARRY.with(|c| { c.borrow_mut().1.clear(); std::mem::take(&mut c.borrow_mut().0) })
}

pub(crate) fn note_site(f: &[String]) {
    CARRY.with(|c| c.borrow_mut().1.push(f.to_vec()));
}

pub(crate) fn take_sites() -> Vec<Vec<String>> {
    CARRY.with(|c| std::mem::take(&mut c.borrow_mut().1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_load_sees_past_a_byte_store_that_does_not_overlap_it() {
        let v = |s: &str| Val::T(s.to_string());
        let mut regs = vec![Val::Unk; 12];
        regs[5] = v("fb");
        regs[10] = Val::Num(1);
        let word = St { base: v("fb"), idx: Val::Num(1), val: v("k1 0"), wide: true };
        let far = St { base: v("fb + 112"), idx: Val::Num(0), val: Val::Num(45), wide: false };
        let near = St { base: v("fb + 8"), idx: Val::Num(3), val: Val::Num(45), wide: false };
        assert!(load(&[word.clone(), far.clone()], &[10, 5, 10], &regs) == v("k1 0"));
        assert!(load(&[word.clone(), near], &[10, 5, 10], &regs) == Val::Unk);
        assert!(load(&[far], &[10, 5, 10], &regs) == Val::Unk);
    }
    #[test]
    fn a_byte_local_is_seen_past_a_call_on_another_way() {
        let i = |o: &str, a: &[u64]| (o.to_string(), a.to_vec());
        let code = vec![
            i("Subsp", &[32]),
            i("Spadd", &[5, 16]),
            i("Cmp", &[3, 11]),
            i("Bhs", &[12]),
            i("Blr", &[29]),
            i("Ret", &[]),
            i("Movz", &[10, 0]),
            i("Movz", &[6, 45]),
            i("Strb", &[6, 5, 10]),
            i("Ret", &[]),
        ];
        let ls = locals(&code, 32, 16, &|_| vec![]).unwrap();
        assert_eq!(ls.iter().map(|l| (l.off, l.words, l.wide)).collect::<Vec<_>>(), vec![(16, 1, false), (24, 1, true)]);
    }
    use crate::sepgen::Piece;

    fn selected(wide: bool, pointers: &[(&str, bool)], shared: bool) -> Result<(Vec<Pt>, Vec<Split>), String> {
        let p = Pt {
            kind: if wide { "Wmu" } else { "Mu" }.into(),
            base: "p".into(), len: "n".into(), seq: "s".into(), regs: None,
        };
        let mut pieces = vec![];
        let mut regs = vec![];
        for &(pointer, mutable) in pointers {
            let base = regs.len();
            pieces.push(Piece { mutable, wide, base, len: base + 1, seq: format!("s{base}") });
            regs.push(Val::T(pointer.into()));
            regs.push(Val::T("m".into()));
        }
        let mut splits = vec![];
        let result = select(&mut vec![p], &pieces, &regs, "callee", &mut vec![], &mut splits, shared)?;
        Ok((result, splits))
    }

    #[test]
    fn a_branch_on_two_numbers_has_one_side() {
        let regs = vec![Val::Num(0), Val::Num(7), Val::Orig(2)];
        let nums = Some((Val::Num(3), Val::Num(5)));
        assert_eq!(decided("Blo", &[8], &regs, &nums), Some(true));
        assert_eq!(decided("Bhs", &[8], &regs, &nums), Some(false));
        assert_eq!(decided("Beq", &[8], &regs, &nums), Some(false));
        assert_eq!(decided("Bne", &[8], &regs, &nums), Some(true));
        assert_eq!(decided("CsetEq", &[1], &regs, &Some((Val::Num(4), Val::Num(4)))), Some(true));
        assert_eq!(decided("Cbz", &[0, 8], &regs, &None), Some(true));
        assert_eq!(decided("Cbz", &[1, 8], &regs, &None), Some(false));
        assert_eq!(decided("Cbz", &[2, 8], &regs, &None), None);
        assert_eq!(decided("Blo", &[8], &regs, &Some((Val::Orig(2), Val::Num(5)))), None);
        assert_eq!(decided("Blo", &[8], &regs, &None), None);
        assert_eq!(decided("Tbz", &[0, 1, 8], &regs, &nums), None);
    }

    #[test]
    fn symbolic_partitions_preserve_argument_order_and_alignment() {
        for (wide, end) in [(false, "p + k + m"), (true, "p + 8 * k + 8 * m")] {
            for mut pointers in [[("p", true), (end, false)], [(end, true), ("p", false)]] {
                for _ in 0..2 {
                    let (pieces, splits) = selected(wide, &pointers, true).unwrap();
                    assert_eq!(pieces.len(), 2);
                    for i in 0..2 {
                        assert!(same(&pieces[i].base, pointers[i].0));
                    }
                    assert!(same(&splits[0].mid, end));
                    assert!(same(&splits[0].a, "k + m"));
                    pointers.reverse();
                }
            }
        }
        for pointer in ["p + 8 * k + 1", "p + k", "p + 9 * m + 8 * k", "p + 4"] {
            assert!(selected(true, &[(pointer, false)], true).is_err());
        }
    }

    #[test]
    fn wide_reads_split_and_join_with_read_only_lemmas() {
        set_wro("pel_f_");
        let mut list = vec![Pt { kind: "Wro".into(), base: "p".into(), len: "n".into(), seq: "s".into(), regs: None }];
        let pieces = [Piece { mutable: false, wide: true, base: 0, len: 1, seq: "q".into() }];
        let regs = [Val::T("p + 8 * k".into()), Val::T("m".into())];
        let (mut pre, mut splits) = (vec![], vec![]);
        let got = select(&mut list, &pieces, &regs, "callee", &mut pre, &mut splits, true).unwrap();
        assert_eq!(got[0].kind, "Wro");
        assert!(pre.iter().any(|l| l.contains("apply pel_f_wro_split3e ")), "{pre:?}");
        assert!(!pre.iter().any(|l| l.contains("cs_wmu_split3e")));
        let back = unsplit(&mut list, &splits).unwrap();
        assert!(back.iter().any(|l| l.contains("apply pel_f_wro_join3s ")), "{back:?}");
        assert!(!back.iter().any(|l| l.contains("cs_ro_join3")));
        assert_eq!(list[0].text(), Pt { kind: "Wro".into(), base: "p".into(), len: "n".into(), seq: "s".into(), regs: None }.text());
    }

    #[test]
    fn repeated_reads_share_only_when_enabled_and_immutable() {
        for wide in [false, true] {
            let (pieces, splits) = selected(wide, &[("p", false), ("p", false)], true).unwrap();
            assert_eq!(pieces[0].text(), pieces[1].text());
            assert_eq!(splits.len(), 1);
            for (a, b, shared) in [(true, false, true), (false, true, true), (true, true, true), (false, false, false)] {
                if let Ok((xs, splits)) = selected(wide, &[("p", a), ("p", b)], shared) {
                    assert_ne!(xs[0].text(), xs[1].text());
                    assert!(splits.len() >= 2);
                }
            }
        }
    }
}
