use super::{rename, specs, words, Ctx, Shape};
use std::path::Path;

fn com(out: &Path, name: &str) -> Option<String> {
    for f in [format!("{name}_code.thy"), format!("{name}_draft.thy")] {
        let Ok(t) = std::fs::read_to_string(out.join(f)) else { continue };
        for kind in ["com", "prog"] {
            let head = format!("define pel_{name}_{kind} ");
            if let Some(start) = t.find(&head) {
                let end = t[start..].find("\n\n").map(|e| start + e).unwrap_or(t.len());
                return Some(t[start..end].to_string());
            }
        }
    }
    None
}

fn pcs(printed: &str, name: &str, count: usize) -> Option<Vec<usize>> {
    let line = printed.lines().find(|l| l.starts_with(&format!("print pel_{name}_marked")))?;
    let list: Vec<&str> = line.split("Cons ").skip(1).collect();
    let mut out = vec![];
    for j in 0..count {
        let key = format!("(Movz 10 {})", crate::direct::MARK + j);
        let at = list.iter().position(|i| i.trim().starts_with(&key))?;
        out.push(4 * (at.checked_sub(2 * j)?));
    }
    Some(out)
}

pub(super) fn arm_ends(printed: &str, name: &str, count: usize) -> Vec<bool> {
    let Some(line) = printed.lines().find(|l| l.starts_with(&format!("print pel_{name}_marked"))) else { return vec![false; count] };
    let list: Vec<&str> = line.split("Cons ").skip(1).collect();
    let mut targets = vec![];
    for (i, t) in list.iter().enumerate() {
        let t = t.trim().trim_start_matches('(');
        let inner = t.split(')').next().unwrap_or_default();
        let mut words = inner.split_whitespace();
        let op = words.next().unwrap_or_default();
        if !["Branch", "Bne", "Beq", "Blo", "Bhs", "Bhi", "Bls", "Cbz", "Cbnz"].contains(&op) {
            continue;
        }
        if let Some(k) = words.last().and_then(|w| w.parse::<usize>().ok()).filter(|k| *k < 1 << 40) {
            targets.push(i + k / 4);
        }
    }
    (0..count)
        .map(|j| {
            let key = format!("(Movz 10 {})", crate::direct::MARK + j);
            list.iter().position(|i| i.trim().starts_with(&key)).is_some_and(|at| targets.contains(&(at + 2)))
        })
        .collect()
}

pub(super) fn marks(out: &Path, name: &str, printed: &str) -> Result<Vec<(String, usize)>, String> {
    let Some(com) = com(out, name) else { return Ok(vec![]) };
    let preds = crate::direct::asserts(&com).0;
    if preds.is_empty() {
        return Ok(vec![]);
    }
    let at = pcs(printed, name, preds.len()).ok_or("drive: the places of the asserts are not known")?;
    Ok(preds.into_iter().zip(at).collect())
}

pub(super) fn unwrapped(text: &str) -> String {
    unwrap(text)
}

fn tries(name: &str) -> String {
    let defs = specs();
    let defs = defs.trim_end().trim_end_matches(',').trim();
    let mut lemmas = String::new();
    let logged = if crate::sepgen::sepev::on() { " | { simp [gread_len, gwrote_len]; { assumption | arith } }" } else { "" };
    let lengths = if crate::sepgen::sepev::on() { ", gread_len, gwrote_len" } else { "" };
    for l in crate::lower::lemmas_called(name) {
        match l.strip_prefix('=') {
            Some(d) => lemmas += &format!("{{ simp [spec_{d}_def] }} | {{ unfold [spec_{d}_def]; decide }} | "),
            None => lemmas += &format!("{{ apply lemma_{l} }} | {{ simp [lemma_{l}{lengths}]; {{ assumption | arith | hfrw }} }} | {{ intro; apply lemma_{l} >> {{ assumption | arith | {{ simp [] }}{logged} | {{ unfold [{defs}]; assumption }} | {{ focus [h]; auto [sq_at_put_if, sq_len_put, {defs}] }} }} }} | "),
        }
    }
    let named: Vec<String> = crate::lower::lemmas_called(name).iter().filter(|l| !l.starts_with('=')).map(|l| format!("lemma_{l}")).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
    let akin = match named.is_empty() {
        true => String::new(),
        false => format!(" | {{ intro; conjs >> {{ akin [{0}] | {{ intro; akin [{0}] }} }} }}", named.join(", ")),
    };
    let local = if defs.is_empty() { "" } else { "{ unhold; focus [h]; brief { auto [] } } | " };
    format!("conjs >> {{ assumption | {{ simp [] }} | arith | {lemmas}{{ unhold; focus [h]; intro; cross [{defs}]; once {{ wordsr [] }}; close }} | {local}{{ unhold; focus [h]; auto [{defs}] }} | {{ unhold; focus [h]; auto [sq_at_put_if, sq_len_put, {defs}] }}{akin} }}")
}

fn local_views(text: String, pieces: &[super::Pt]) -> String {
    let mut out = String::new();
    let mut after = 0;
    for (start, head) in text.match_indices("(sq_of ") {
        let Some((n, rest)) = text[start + head.len()..].split_once(' ') else { continue };
        let Some(rest) = rest.strip_prefix("(sq_at (pseq (pnth xs ") else { continue };
        let Some((index, rest)) = rest.split_once("))))") else { continue };
        let (Ok(n), Ok(i)) = (n.parse::<usize>(), index.parse::<usize>()) else { continue };
        let Some(p) = i.checked_sub(1).and_then(|k| pieces.get(k)) else { continue };
        if p.regs.is_some() || p.kind != "Mu" {
            continue;
        }
        let Ok(capacity) = p.len.parse::<usize>() else { continue };
        if n > capacity {
            continue;
        }
        out.push_str(&text[after..start]);
        let seq = format!("(pseq (pnth xs {i}))");
        out += &if n == capacity { seq } else { format!("(sq_sub {seq} 0 {n})") };
        after = text.len() - rest.len();
    }
    if after == 0 {
        return text;
    }
    out.push_str(&text[after..]);
    out
}

pub(super) fn wire(out: &Path, name: &str, printed: &str, text: &str, s: &Shape, cx: Option<&Ctx>) -> String {
    let text = unwrap(text);
    let text = text.as_str();
    let Some(com) = com(out, name) else { return text.to_string() };
    let preds = crate::direct::asserts(&com).0;
    if preds.is_empty() || !text.contains("\n  have cq \"") {
        return text.to_string();
    }
    let Some(at) = pcs(printed, name, preds.len()) else { return text.to_string() };
    let mem = |n: usize, pc: usize| -> Option<String> {
        match cx {
            None => s.pieces.iter().position(|p| p.base == n).map(|i| match s.pieces[i].mutable {
                true => format!("sq_at (pseq (pnth xs {i}))"),
                false => format!("sq_at {}", s.pieces[i].seq),
            }),
            Some(cx) => {
                let list = &cx.fl.start;
                let regs = cx.fl.regs.get(pc / 4).cloned().flatten().unwrap_or_default();
                let p = list.iter().find(|p| p.regs.is_some_and(|r| r.0 == n)).or_else(|| crate::sepsub::local_at(list, &regs, n)).or_else(|| crate::sepsub::array_at(list, n))?;
                let i = list.iter().position(|x| x.base == p.base)?;
                match p.kind.as_str() {
                    "Mu" | "Wmu" => Some(format!("sq_at (pseq (pnth xs {}))", i + 1)),
                    _ => Some(format!("sq_at {}", crate::sepsub::wrap(&p.seq))),
                }
            }
        }
    };
    let mut marks = String::new();
    let mut alts = vec![];
    let proof = tries(name);
    let mut quantified = vec![];
    let mut logged = false;
    for (j, (p, pc)) in preds.iter().zip(&at).enumerate() {
        let mut t = p.split_whitespace().collect::<Vec<_>>().join(" ");
        for (n, a) in &s.scalars {
            t = rename(&t, n, &format!("({a})"));
        }
        let mut ok = true;
        let t = words(&t, &|c, n| match c {
            's' => Some(format!("x {n}")),
            'l' => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_len {}", p.seq)),
            _ => mem(n, *pc),
        });
        let mut t = match cx {
            Some(cx) => local_views(t, &cx.fl.start),
            None => t,
        };
        for p in s.pieces.iter().filter(|p| p.mutable) {
            let head = format!("(sq_of (sq_len {}) (sq_at (pseq (pnth xs ", p.seq);
            while let Some(k) = t.find(&head) {
                let rest = &t[k + head.len()..];
                let n: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if n.is_empty() || !rest[n.len()..].starts_with("))))") {
                    break;
                }
                t = format!("{}(pseq (pnth xs {n})){}", &t[..k], &rest[n.len() + 4..]);
            }
        }
        if ["(s ", "(l ", "(a "].iter().any(|v| t.contains(v)) {
            ok = false;
        }
        if !ok {
            continue;
        }
        let seen = t.strip_prefix('(').and_then(|u| u.strip_suffix(')')).filter(|u| u.starts_with(&format!("({} ", crate::observation::SEEN))).map(|u| u[..(u.len() - 3) / 2].to_string()).filter(|l| t == format!("({l} = {l})"));
        if let Some(l) = seen {
            logged = true;
            marks += &format!("have smkl{j} \"pel_{name}_markl (q + {pc}) {j} (\\(x:num -> num) (xs:pieces) (e:elog). {l} (gread e) (ecount e) (gwrote e) (wcount e) (sview e) (scount e) (zview e) (zcount e) e)\" {{ simp [pel_{name}_markl_def] }}\n  ");
            let ks = crate::sepgen::sepev::ksplit();
            let sizes = format!("UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put, eapp_nil_left, gwrote_split, gread_split, wlen_app, elen_app, wcount_app, ecount_app, gread_len, gwrote_len, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub, diff_cancel{}{}", crate::sepgen::sepev::ksplit(), crate::sepgen::sepev::kv());
            let empty = crate::sepgen::sepev::empty_views();
            let projected = "conjs >> { assumption | arith | { intro; intro; simp_all [gread_len, gwrote_len, sq_at_sub, sq_len_sub, diff_none]; { assumption | arith | { relevant; { akin | auto } } } } }";
            alts.push(format!("{{ apply pel_{name}_route \"{j}\"; {{ {{ once {{ intro }}; simp [{empty}] }} | {{ conjs >> {{ assumption | {{ simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put]; {{ assumption | {{ ifs; assumption }} }} }} }} }} | {{ {projected} }} | {{ simp_all [{sizes}]; {{ arith | {{ paths 300 [] }} }} }} | {{ intro; simp_all [{sizes}]; paths 300 [] }} | {proof} | {{ intro; unhold; akin }} | {{ intro; unhold; simp [gwrote_split, gread_split{ks}]; ifcases >> {{ akin | auto | {{ simp_all [anyseq_len]; auto }} }} }} }} }}"));
            continue;
        }
        if t.starts_with("(!") {
            quantified.push(j);
        }
        marks += &format!("have smk{j} \"pel_{name}_mark (q + {pc}) {j} (\\(x:num -> num) (xs:pieces). {t})\" {{ simp [pel_{name}_mark_def] }}\n  ");
        alts.push(format!("{{ apply pel_{name}_route \"{j}\"; {proof} }}"));
    }
    if alts.is_empty() {
        return text.to_string();
    }
    let each = if logged && super::sepev::sys() {
        "conjs >> { assumption | hfrw | arith | { hfrw; arith } | { rewrite [sview_def, scount_def, kseq_len, sq_len_sub, diff_none]; { assumption | arith | { intro; intro; simp_all [sq_at_sub, sq_len_sub, diff_none]; { assumption | arith | { relevant; { akin | auto } } } } } } }"
    } else {
        "conjs >> { assumption | hfrw | arith | { hfrw; arith } }"
    };
    let ens = format!("rewrite [pel_{name}_ensures_def]; conjs >> {{ assumption | hfrw | arith | {{ hfrw; arith }} | {{ {each} }} }}");
    let alt = format!("hfrw | {{ {} }} | {{ {each} }} | {{ left; {each} }} | {{ right; {each} }} | {{ right; {ens} }} | {{ left; {ens} }} | ", alts.join(" | "));
    let mut body = text.to_string();
    for pat in ["symex >> { ", "symex [kregs_def, clob_def] >> { "] {
        body = body.replace(pat, &format!("{pat}{alt}"));
    }
    if !quantified.is_empty() {
        let upd = if cx.is_some() { "UPDATE_def, kregs_def, clob_def" } else { "UPDATE_def" };
        let defs = specs();
        let defs = defs.trim_end().trim_end_matches(',').trim();
        let each = "unhold; repeat { each hf }; intro";
        let simp = format!("once {{ simp [{upd}, sq_at_put_if, sq_len_put] }}");
        let mut alts = vec![
            "assumption".to_string(),
            format!("{{ {each}; unfold [{upd}]; once {{ wordsr [] }}; close }}"),
            format!("{{ {each}; unfold [{upd}]; fit }}"),
            format!("{{ {simp}; {each}; focus [h]; auto [sq_at_put_if] }}"),
        ];
        if !defs.is_empty() {
            alts.push(format!("{{ {simp}; {each}; focus [h]; auto [sq_at_put_if, {defs}] }}"));
        }
        let old = format!("{{ unfold [pel_{name}_ensures_def, diff_cancel]; conjs >> {{ {} }} }}", alts.join(" | "));
        body = match body.contains("; clauses ") || body.contains("]; clauses") {
            true => last_alt(&body, "apply_some cq >> { ", &old),
            false => body.replace("apply_some cq >> { ", &format!("apply_some cq >> {{ {old} | ")),
        };
    }
    let body = unwrap(&body).replace("conjs >> { assumption | arith | ", "conjs >> { assumption | hfrw | { hfrw; arith } | arith | ");
    let mut body = if logged && super::sepev::sys() && body.contains("clauses ") {
        last_alt(&body, "apply_some cq >> { ", &format!("{{ {ens} }}"))
    } else {
        body.replace("apply_some cq >> { ", &format!("apply_some cq >> {{ {{ {ens} }} | "))
    };
    let i = body.find("\n  have cq \"").unwrap_or(0) + 3;
    let e = body[i..].find('\n').map(|e| i + e + 3).unwrap_or(i);
    body.insert_str(e, &marks);
    let hold = if cx.is_some() { format!("define pel_{name}_hold (b:bool) = b;\n\n") } else { String::new() };
    let hold = match logged {
        true => format!("{hold}define pel_{name}_markl (p:num) (j:num) (P:(num -> num) -> pieces -> elog -> bool) = T;\n\n"),
        false => hold,
    };
    format!(
        "define pel_{name}_mark (p:num) (j:num) (P:(num -> num) -> pieces -> bool) = T;\n\n{hold}\
         theorem pel_{name}_route: !(j:num) b. b ==> (j = j /\\ b)\n\
         proof intro; split {{ simp [] }} {{ assumption }} qed\n\n{body}"
    )
}

fn last_alt(body: &str, pat: &str, alt: &str) -> String {
    let mut out = String::new();
    let mut rest = body;
    while let Some(i) = rest.find(pat) {
        let from = i + pat.len();
        let mut depth = 1usize;
        let mut end = None;
        for (j, c) in rest[from..].char_indices() {
            match c {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(from + j);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = end else { break };
        out.push_str(rest[..end].trim_end());
        out.push_str(&format!(" | {alt} "));
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

fn unwrap(text: &str) -> String {
    let head = "(sq_of (sq_len ";
    let ident = |t: &str| -> usize { t.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').count() };
    let (mut out, mut rest) = (String::new(), text);
    while let Some(k) = rest.find(head) {
        out += &rest[..k];
        let t = &rest[k + head.len()..];
        let a = ident(t);
        let done = t[a..].strip_prefix(") (sq_at ").and_then(|u| {
            let b = ident(u);
            u[b..].strip_prefix("))").filter(|_| a > 0 && b > 0).map(|w| (&u[..b], w))
        });
        match done {
            Some((name, tail)) => {
                out += name;
                rest = tail;
            }
            None => {
                out += head;
                rest = t;
            }
        }
    }
    out + rest
}

pub(super) fn leaf(out: &Path, name: &str, printed: &str, text: &str) -> String {
    match super::shape(out, name) {
        Ok(s) => wire(out, name, printed, text, &s, None),
        Err(_) => text.to_string(),
    }
}

pub(super) fn byte_bounds(cj: &[String], list: &[super::Pt]) -> Vec<String> {
    let mut out = vec![];
    for c in cj {
        let t = c.trim();
        let t = t.strip_prefix('(').and_then(|x| x.strip_suffix(')')).unwrap_or(t);
        let Some((l, r)) = t.split_once(" = ") else { continue };
        let l = l.trim().trim_start_matches('(').trim_end_matches(')');
        if !l.starts_with("r1 ") || l[3..].parse::<usize>().is_err() {
            continue;
        }
        let r = r.trim_start_matches('(');
        let Some(seq) = r.strip_prefix("sq_at ") else { continue };
        let seq = seq.split(|ch: char| ch == ')' || ch == ' ').next().unwrap_or_default();
        if list.iter().any(|p| (p.kind == "Mu" || p.kind == "Ro") && p.seq == seq) {
            out.push(format!("{l} < 256"));
        }
    }
    out
}

pub(super) fn outer_measures(fl: &super::flowgen::Flow, pc: usize, tr: &dyn Fn(&str) -> String) -> Vec<String> {
    (0..fl.heads.len()).filter(|k| fl.heads[*k] < pc && pc <= fl.ends[*k]).map(|k| format!("{} = mw{}", tr(&fl.loops[k].1), fl.heads[k])).collect()
}

#[derive(Clone, PartialEq)]
enum Sv {
    R(usize),
    N(u64),
    Div(usize, u64),
    DivMul(usize, u64),
    Mod(usize, u64),
    C(String),
    U,
}

fn sv_text(v: &Sv) -> Option<String> {
    match v {
        Sv::R(j) => Some(format!("r {j}")),
        Sv::N(n) => Some(n.to_string()),
        Sv::Mod(j, c) => Some(format!("MOD (r {j}) {c}")),
        _ => None,
    }
}

fn neg(b: &str) -> String {
    match b.strip_prefix("~(").and_then(|x| x.strip_suffix(')')) {
        Some(x) => x.to_string(),
        None => format!("~({b})"),
    }
}

fn sv_cond(op: &str, taken: bool, x: &Sv, y: &Sv) -> Option<String> {
    if let (Sv::C(b), Sv::N(0)) = (x, y) {
        let zero = matches!(op, "Cbz" | "Beq") == taken;
        return matches!(op, "Cbz" | "Cbnz" | "Beq" | "Bne").then(|| if zero { neg(b) } else { b.clone() });
    }
    let (a, b) = (sv_text(x)?, sv_text(y)?);
    Some(match (op, taken) {
        ("Beq", true) | ("Bne", false) | ("Cbz", true) | ("Cbnz", false) => format!("{a} = {b}"),
        ("Beq", false) | ("Bne", true) | ("Cbz", false) | ("Cbnz", true) => format!("~({a} = {b})"),
        ("Blo", true) | ("Bhs", false) => format!("{a} < {b}"),
        ("Blo", false) | ("Bhs", true) => format!("{b} <= {a}"),
        ("Bhi", true) | ("Bls", false) => format!("{b} < {a}"),
        ("Bhi", false) | ("Bls", true) => format!("{a} <= {b}"),
        _ => return None,
    })
}

pub(super) fn path_facts(code: &[(String, Vec<u64>)], head: usize, heads: &[usize]) -> Vec<String> {
    let start: Vec<Sv> = (0..64).map(|j| if j < 31 { Sv::R(j) } else { Sv::U }).collect();
    let mut todo = vec![(0usize, start, (Sv::U, Sv::U), Vec::<String>::new())];
    let mut found: Option<Vec<String>> = None;
    let mut steps = 0;
    while let Some((mut pc, mut regs, mut cmp, mut cs)) = todo.pop() {
        loop {
            steps += 1;
            if steps > 20000 || heads.contains(&pc) && pc != head {
                return vec![];
            }
            if pc == head {
                found = Some(match found {
                    None => cs.clone(),
                    Some(f) => f.into_iter().filter(|x| cs.contains(x)).collect(),
                });
                break;
            }
            let Some((op, a)) = code.get(pc / 4) else { break };
            let op = op.as_str();
            let k = a.last().copied().unwrap_or(0);
            let reg = |i: usize| regs.get(a[i] as usize).cloned().unwrap_or(Sv::U);
            match op {
                "Ret" => break,
                "Blr" => {
                    for (y, v) in regs.iter_mut().enumerate() {
                        if !(19..29).contains(&y) {
                            *v = Sv::U;
                        }
                    }
                    cmp = (Sv::U, Sv::U);
                    pc += 4;
                }
                "Cmp" => {
                    cmp = (reg(0), reg(1));
                    pc += 4;
                }
                "Branch" => {
                    if k >= 1 << 40 {
                        break;
                    }
                    pc = (pc as u64).wrapping_add(k) as usize;
                }
                "Beq" | "Bne" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                    let (x, y) = match op {
                        "Cbz" | "Cbnz" => (reg(0), Sv::N(0)),
                        _ => cmp.clone(),
                    };
                    let mut ct = cs.clone();
                    if let Some(c) = sv_cond(op, true, &x, &y) {
                        ct.push(c);
                    }
                    if k < 1 << 40 {
                        todo.push(((pc as u64).wrapping_add(k) as usize, regs.clone(), cmp.clone(), ct));
                    }
                    if let Some(c) = sv_cond(op, false, &x, &y) {
                        cs.push(c);
                    }
                    pc += 4;
                }
                _ => {
                    let d = a.first().copied().unwrap_or(99) as usize;
                    let v = match op {
                        "Movz" => Sv::N(a[1]),
                        "Mov" => reg(1),
                        "Udiv" => match (reg(1), reg(2)) {
                            (Sv::R(j), Sv::N(c)) if c > 0 => Sv::Div(j, c),
                            _ => Sv::U,
                        },
                        "Lsri" => match reg(1) {
                            Sv::R(j) => Sv::Div(j, 1 << a[2]),
                            _ => Sv::U,
                        },
                        "Low" => match reg(1) {
                            Sv::R(j) => Sv::Mod(j, 1 << a[2]),
                            _ => Sv::U,
                        },
                        "Mul" => match (reg(1), reg(2)) {
                            (Sv::Div(j, c), Sv::N(e)) | (Sv::N(e), Sv::Div(j, c)) if c == e => Sv::DivMul(j, c),
                            _ => Sv::U,
                        },
                        "Sub" => match (reg(1), reg(2)) {
                            (Sv::R(j), Sv::DivMul(i, c)) if i == j => Sv::Mod(j, c),
                            _ => Sv::U,
                        },
                        "CsetEq" | "CsetLo" => {
                            let rel = if op == "CsetEq" { "=" } else { "<" };
                            match &cmp {
                                (Sv::C(b), Sv::N(0)) if op == "CsetEq" => Sv::C(neg(b)),
                                (x, y) => match (sv_text(x), sv_text(y)) {
                                    (Some(x), Some(y)) => Sv::C(format!("{x} {rel} {y}")),
                                    _ => Sv::U,
                                },
                            }
                        }
                        _ => Sv::U,
                    };
                    if d < regs.len() && !matches!(op, "Strb" | "Strq" | "Strx" | "Subsp" | "Addsp" | "Fmd" | "Fad" | "Fml") {
                        regs[d] = v;
                    }
                    pc += 4;
                }
            }
        }
    }
    found.unwrap_or_default().into_iter().filter(|c| c.contains("MOD ")).map(|c| format!("({c})")).collect()
}

#[cfg(test)]
mod tests {
    use crate::sepgen::Pt;

    #[test]
    fn local_byte_slices_keep_their_logical_size() {
        let local = Pt { kind: "Mu".into(), base: "sp".into(), len: "8".into(), seq: "tmp".into(), regs: None };
        let arg = Pt { regs: Some((1, 2)), ..local.clone() };
        let word = Pt { kind: "Wmu".into(), ..local.clone() };
        let pieces = [arg, local, word];
        let view = |n: &str, i| format!("(sq_of {n} (sq_at (pseq (pnth xs {i}))))");
        let text = format!("{} = {} /\\ {}", view("3", 2), view("8", 2), view("0", 2));
        assert_eq!(super::local_views(text, &pieces),
            "(sq_sub (pseq (pnth xs 2)) 0 3) = (pseq (pnth xs 2)) /\\ (sq_sub (pseq (pnth xs 2)) 0 0)");
        for unchanged in [view("3", 0), view("3", 1), view("9", 2), view("n", 2), view("3", 3), view("3", 4)] {
            assert_eq!(super::local_views(unchanged.clone(), &pieces), unchanged);
        }
    }

    #[test]
    fn an_alternative_goes_last_in_each_block() {
        let body = "a { apply_some cq >> { x | { y; fits \"{ p | q }\" } } } b { apply_some cq >> { z } }";
        let out = super::last_alt(body, "apply_some cq >> { ", "{ w }");
        assert_eq!(out, "a { apply_some cq >> { x | { y; fits \"{ p | q }\" } | { w } } } b { apply_some cq >> { z | { w } } }");
    }
}
