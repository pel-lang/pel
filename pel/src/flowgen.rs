use super::*;
use std::cell::RefCell;
use std::collections::BTreeSet;

pub fn budget(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + text.len() / 8);
    let mut quoted = false;
    let mut skip = 0;
    for (i, c) in text.char_indices() {
        if skip > 0 {
            skip -= 1;
            continue;
        }
        if c == '"' {
            quoted = !quoted;
        }
        if !quoted && text[i..].starts_with("auto") {
            let before = text[..i].trim_end();
            let after = &text[i + 4..];
            let lead = before.ends_with('{') || before.ends_with('|') || before.ends_with(';') || before.ends_with(">>");
            let tail = after.is_empty() || after.starts_with(" }") || after.starts_with(" |") || after.starts_with(';') || after.starts_with('\n') || after.starts_with('}');
            if lead && tail && !before.ends_with("brief {") {
                out += "brief { auto }";
                skip = 3;
                continue;
            }
        }
        out.push(c);
    }
    out
}

pub fn steps() -> String {
    std::env::var("PEL_SEP_STEPS").unwrap_or_else(|_| "360000000".to_string())
}

pub fn ran_out(name: &str, log: &std::path::Path) {
    let Ok(text) = std::fs::read_to_string(log) else { return };
    let lines: Vec<&str> = text.lines().collect();
    for l in lines.iter().take(3) {
        println!("  {name}: ran out of its step budget at {l}");
    }
    if lines.len() > 3 {
        println!("  {name}: ran out of its step budget {} more time(s)", lines.len() - 3);
    }
}


pub(super) struct Flow {
    pub heads: Vec<usize>,
    pub ends: Vec<usize>,
    pub loops: Vec<(String, String)>,
    pub regs: Vec<Option<Vec<Val>>>,
    pub done: RefCell<BTreeSet<usize>>,
    pub lalts: String,
    pub start: Vec<Pt>,
    pub depth: std::cell::Cell<usize>,
    pub exact: Option<(String, String, Vec<String>)>,
    pub ghosts: Vec<Option<String>>,
}

const CONDS: [&str; 8] = ["Bne", "Beq", "Blo", "Bhs", "Bhi", "Bls", "Cbz", "Cbnz"];

pub(super) fn target(pc: usize, k: u64) -> usize {
    (pc as u64).wrapping_add(k) as usize
}

fn dataflow(code: &[(String, Vec<u64>)]) -> Vec<Option<Vec<Val>>> {
    let n = code.len();
    let mut st: Vec<Option<Vec<Val>>> = vec![None; n];
    if n == 0 {
        return st;
    }
    st[0] = Some((0..64).map(Val::Orig).collect());
    let mut work = vec![0usize];
    while let Some(i) = work.pop() {
        let Some(mut regs) = st[i].clone() else { continue };
        let (op, a) = &code[i];
        let pc = 4 * i;
        let k = a.last().copied().unwrap_or(0);
        let mut succ = vec![];
        match op.as_str() {
            "Ret" => {}
            "Blr" => {
                regs = regs.iter().enumerate().map(|(y, v)| if (16..64).contains(&y) && y != 30 { v.clone() } else { Val::Unk }).collect();
                regs[0] = Val::T(format!("@{pc}"));
                succ.push(pc + 4);
            }
            "Branch" => succ.push(target(pc, k)),
            o if CONDS.contains(&o) => {
                succ.push(pc + 4);
                succ.push(target(pc, k));
            }
            o => {
                if o == "Subsp" && regs.len() > 31 {
                    regs[31] = Val::T(format!("DIFF (r 31) {}", a[0]));
                }
                if DEST.contains(&o) {
                    let d = a[0] as usize;
                    let v = match o {
                        "Movz" => Val::Num(a[1]),
                        "Mov" => regs.get(a[1] as usize).cloned().unwrap_or(Val::Unk),
                        "Adr" => Val::T(format!("q + {}", pc as u64 + a[1])),
                        _ => crate::separgs::flow_val(o, a, &regs),
                    };
                    if d < regs.len() {
                        regs[d] = v;
                    }
                }
                if o == "Subsp" {
                    regs[31] = Val::T(format!("DIFF (r 31) {}", a[0]));
                }
                succ.push(pc + 4);
            }
        }
        for s in succ {
            let j = s / 4;
            if j >= n {
                continue;
            }
            let changed = match &mut st[j] {
                None => {
                    st[j] = Some(regs.clone());
                    true
                }
                Some(old) => {
                    let mut c = false;
                    for (o, v) in old.iter_mut().zip(&regs) {
                        if *o != *v && *o != Val::Unk {
                            *o = Val::Unk;
                            c = true;
                        }
                    }
                    c
                }
            };
            if changed {
                work.push(j);
            }
        }
    }
    st
}

fn loop_texts(prog: &str) -> Res<Vec<(String, String)>> {
    let mut out = vec![];
    let mut at = 0;
    loop {
        let w = match (prog[at..].find("(While "), prog[at..].find("(Loop ")) {
            (Some(a), Some(b)) => at + a.min(b),
            (Some(a), None) | (None, Some(a)) => at + a,
            (None, None) => break,
        };
        let (_, b) = group(prog, w + 6).ok_or("sep: loop test")?;
        let (i0, i1) = group(prog, b).ok_or("sep: loop invariant")?;
        let (m0, m1) = group(prog, i1).ok_or("sep: loop measure")?;
        let inv = prog[i0 + 1..i1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: invariant form")?.trim().to_string();
        let mes = prog[m0 + 1..m1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: measure form")?.trim().to_string();
        let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
        out.push((flat(&inv), flat(&mes)));
        at = w + 6;
    }
    Ok(out)
}

pub(super) fn flow(out: &Path, name: &str, printed: &str, code: &[(String, Vec<u64>)]) -> Res<Flow> {
    let heads = heads(printed)?;
    let mut loops = vec![];
    if !heads.is_empty() {
        let key = format!("define pel_{name}_prog ");
        let text = [format!("{name}_code.thy"), format!("{name}_draft.thy")]
            .iter()
            .find_map(|f| std::fs::read_to_string(out.join(f)).ok().filter(|t| t.contains(&key)))
            .ok_or("sep: no structured program")?;
        let start = text.find(&key).unwrap_or(0);
        let end = text[start..].find("\n\n").map(|e| start + e).unwrap_or(text.len());
        loops = loop_texts(&text[start..end])?;
        if loops.len() != heads.len() {
            return Err(format!("sep: {} loops in the source and {} in the code", loops.len(), heads.len()));
        }
    }
    let mut ghosts = vec![];
    for l in loops.iter_mut() {
        let (inv, ghost) = crate::observation::seen_split(&l.0);
        l.0 = inv;
        ghosts.push(ghost);
    }
    Ok(Flow { ghosts, ends: ends(code, &heads), heads, loops, regs: dataflow(code), done: Default::default(), lalts: String::new(), start: vec![], depth: Default::default(), exact: None })
}

fn conjuncts(t: &str) -> Vec<String> {
    let t = t.trim();
    if top(t, " \\/ ").is_some() || top(t, " ==> ").is_some() {
        return vec![t.to_string()];
    }
    if let Some(i) = top(t, " /\\ ") {
        let mut v = conjuncts(&t[..i]);
        v.extend(conjuncts(&t[i + 4..]));
        return v;
    }
    let inner = t.strip_prefix('(').and_then(|x| x.strip_suffix(')'));
    match inner {
        Some(x) if group(t, 0) == Some((0, t.len())) && top(x, " /\\ ").is_some() && top(x, " \\/ ").is_none() && top(x, " ==> ").is_none() => conjuncts(x),
        _ => vec![t.to_string()],
    }
}

thread_local! {
    static OUTER: std::cell::RefCell<Vec<(usize, String)>> = const { std::cell::RefCell::new(vec![]) };
}

pub(super) fn loop_cut(cx: &Ctx, s: &Shape, pc: usize, ins: &[(Vec<Val>, Vec<Pt>)], saved: &str) -> Res<String> {
    cx.fl.done.borrow_mut().insert(pc);
    let l = cx.fl.heads.iter().position(|h| *h == pc).ok_or("sep: loop head")?;
    let (inv, mes) = &cx.fl.loops[l];
    let regs = cx.fl.regs.get(pc / 4).cloned().flatten().ok_or("sep: loop head not reached")?;
    let l0 = &ins[0].1;
    let mut list = vec![];
    let mut vars = vec![];
    let mut lens = vec![];
    for (i, p) in l0.iter().enumerate() {
        if ins.iter().any(|(_, l)| l.len() != l0.len() || l[i].base != p.base || l[i].len != p.len || l[i].kind != p.kind) {
            return Err(format!("sep: the pieces differ where paths meet at q + {pc}"));
        }
        let fresh = (p.kind == "Mu" || p.kind == "Wmu") && p.base != "b + n" || ins.iter().any(|(_, l)| l[i].seq != p.seq) || crate::sepsub::unknown(p);
        match fresh {
            false => list.push(p.clone()),
            true => {
                let v = format!("t{pc}_{i}");
                lens.push(format!("sq_len {v} = {}", p.len));
                vars.push(v.clone());
                list.push(Pt { seq: v, ..p.clone() });
            }
        }
    }
    let tr = |t: &str| {
        let mut t = t.to_string();
        for (n, a) in &s.scalars {
            t = rename(&t, n, &format!("({a})"));
        }
        words(&t, &|c, n| match c {
            's' => Some(format!("r1 {n}")),
            'l' => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_len {}", p.seq)),
            _ => list.iter().find(|p| p.regs.is_some_and(|r| r.0 == n)).or_else(|| crate::sepsub::local_at(&list, &regs, n)).or_else(|| crate::sepsub::array_at(&list, n)).map(|p| format!("sq_at {}", p.seq)).or_else(|| crate::separgs::array_at(&list, n)),
        })
    };
    let mut prem = vec![format!("sq_len sk{pc} = n"), "r1 31 = b + n".to_string()];
    let mut facts = vec![];
    for (x, v) in regs.iter().enumerate() {
        if let Some(t) = v.text() {
            match t.strip_prefix('@') {
                Some(at) if x < 31 && x != 30 => facts.extend(at.parse().ok().and_then(|p| result(cx, p, x)).unwrap_or_default()),
                Some(_) => {}
                None if x < 31 && x != 30 => prem.push(format!("r1 {x} = {t}")),
                None => {}
            }
        }
    }
    prem.push(format!("abi_on ({saved}) r1 r"));
    prem.extend(crate::separgs::guards(&cx.code, pc, &cx.fl.heads).into_iter().map(|c| format!("({c})")));
    prem.extend(super::sepfacts::path_facts(&cx.code, pc, &cx.fl.heads));
    prem.extend(lens);
    prem.extend(facts);
    prem.extend(crate::sepsub::take_facts(pc));
    let cj = conjuncts(&tr(inv));
    let bb = super::sepfacts::byte_bounds(&cj, &list);
    prem.extend(cj.into_iter().map(|c| format!("({c})")));
    prem.extend(bb);
    prem.extend(super::sepfacts::outer_measures(&cx.fl, pc, &tr));
    for x in OUTER.with(|o| o.borrow().iter().map(|(p, m)| format!("({} <= mw{p})", tr(m))).collect::<Vec<_>>()) {
        if !prem.contains(&x) {
            prem.push(x);
        }
    }
    let prem = prem.join(" ==> ");
    let raw = mes.clone();
    let mes = tr(mes);
    let hd = super::sepev::head(pc, l, &mes, &tr, cx.fl.ghosts.get(l).cloned().flatten());
    let prem = match &hd {
        Some(h) => prem.replacen(" ==> abi_on", &format!(" ==> {} ==> abi_on", h.prem), 1),
        None => prem,
    };
    let goal = format!("tri f (cst (q + {pc}) r1 z1 c1 (stars (Pcons (Mu b n sk{pc}) {}) U V)) {}", match list_text(&list).as_str() {
        "Pend" => "Pend".to_string(),
        t => format!("({t})"),
    }, hd.as_ref().map(|h| h.post.clone()).unwrap_or_else(|| "(fpost r G)".to_string()));
    let mut vars = vars;
    vars.extend(hd.as_ref().map(|h| h.var.clone()));
    let vs: String = vars.iter().map(|v| format!(" {v}")).collect();
    let all = format!("(r1:num -> num) z1 c1 sk{pc}{vs}");
    let inside: Vec<Val> = regs.iter().enumerate().map(|(x, v)| match v {
        Val::Unk if x < 31 && x != 30 => Val::T(format!("r1 {x}")),
        Val::T(t) if t.starts_with('@') && x < 31 && x != 30 => Val::T(format!("r1 {x}")),
        Val::T(t) if t.starts_with('@') => Val::Unk,
        v => v.clone(),
    }).collect();
    let d = cx.fl.depth.replace(0);
    let bnd = crate::sepsub::bounds(&list);
    let body = alts(cx, pc, inside, list);
    let le = hd.as_ref().map(|h| h.le.clone()).unwrap_or_default();
    let exl = match hd.is_some() {
        true => format!("{{ exists \"ev{pc}\"; conjs >> assumption }} | "),
        false => String::new(),
    };
    if let Some(h) = hd {
        super::sepev::head_done(h);
    }
    cx.fl.depth.set(d);
    let body = format!("{le}{}", crate::sepsub::wrap_all(&bnd, &format!("symex [kregs_def, clob_def] >> {{ {} }}", body?)));
    let end = cx.fl.ends[l];
    let mut inner = vec![];
    OUTER.with(|o| o.borrow_mut().push((pc, raw)));
    let walked = (|| -> Res<()> {
        loop {
            let next = cx.arrivals.borrow().iter().find(|(p, _)| **p > pc && **p <= end).map(|(p, v)| (*p, v.clone()));
            let Some((p, ins)) = next else { break };
            cx.arrivals.borrow_mut().remove(&p);
            match cx.fl.heads.contains(&p) {
                true if cx.fl.done.borrow().contains(&p) => {}
                true => inner.push(loop_cut(cx, s, p, &ins, saved)?),
                false => inner.push(join_cut(cx, p, &ins, saved)?),
            }
        }
        Ok(())
    })();
    OUTER.with(|o| o.borrow_mut().pop());
    walked?;
    inner.reverse();
    let inner = inner.concat().replace("\n  ", "\n    ");
    if super::sepev::open() && super::sepev::looping(l) {
        let exit = super::sepev::exit(pc);
        let lg = format!("lg{pc}");
        let left = format!("bud <= esize {lg} + mwa{pc}");
        return Ok(format!(
            "have lp{pc} \"!mwa{pc} mw{pc} {all}. {prem} ==> {left} ==> mw{pc} = {mes} ==> {goal}\" {{\n    \
             apply wf_induct \"\\mwa{pc}. !mw{pc} {all}. {prem} ==> {left} ==> mw{pc} = {mes} ==> {goal}\"\n    \
             intro_as \"mwa{pc}\"; take \"iha{pc}\"\n    \
             apply wf_induct \"\\mw{pc}. !{all}. {prem} ==> {left} ==> mw{pc} = {mes} ==> {goal}\"\n    \
             intro_as \"mw{pc}\"; take \"ih{pc}\"\n    \
             have cut{pc} \"!{all}. {prem} ==> eprog bud {lg} mwa{pc} ({mes}) mw{pc} ==> {goal}\" {{ intro\n      \
             have sp{pc} \"espent bud {lg} \\/ (?a1. a1 < mwa{pc} /\\ bud <= esize {lg} + a1) \\/ (bud <= esize {lg} + mwa{pc} /\\ {mes} < mw{pc})\" {{ apply eprog_split; assumption }}\n      \
             cases sp{pc} {{ {exit} }} {{ have ia{pc} \"!mw{pc} {all}. {prem} ==> bud <= esize {lg} + a1 ==> mw{pc} = {mes} ==> {goal}\" {{ apply iha{pc}; assumption }}; apply ia{pc} \"{mes}\" >> {{ assumption | arith | {exl}simp }} }} {{ apply ih{pc} \"{mes}\" >> {{ assumption | arith | {exl}simp }} }} }}\n    \
             {inner}intro\n    \
             {body} }}\n  \
             have cutl{pc} \"!{all}. {prem} ==> {goal}\" {{ intro; apply lp{pc} \"bud\" \"{mes}\" >> {{ assumption | arith | {exl}simp }} }}\n  "
        ));
    }
    Ok(format!(
        "have lp{pc} \"!mw{pc} {all}. {prem} ==> {mes} = mw{pc} ==> {goal}\" {{\n    \
         apply wf_induct \"\\mw{pc}. !{all}. {prem} ==> {mes} = mw{pc} ==> {goal}\"\n    \
         intro_as \"mw{pc}\"; take \"ih{pc}\"\n    \
         have cut{pc} \"!{all}. {prem} ==> {mes} < mw{pc} ==> {goal}\" {{ intro; apply ih{pc} \"{mes}\" >> {{ assumption | arith | {exl}simp }} }}\n    \
         {inner}intro\n    \
         {body} }}\n  \
         have cutl{pc} \"!{all}. {prem} ==> {goal}\" {{ intro; apply lp{pc} \"{mes}\" >> {{ assumption | arith | {exl}simp }} }}\n  "
    ))
}

pub(super) fn lalts(jalts: &[String]) -> String {
    let sp = specs();
    let upd = "UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put";
    let mut v = jalts.to_vec();
    v.push("arith".to_string());
    v.push("{ diffs; arith }".to_string());
    v.push("close".to_string());
    v.push(format!("{{ rewrite [{upd}]; ifs; assumption }}"));
    v.push(format!("{{ simp [{upd}]; {{ assumption | arith | {{ diffs; arith }} }} }}"));
    v.push(format!("{{ intro; simp [{upd}]; {{ assumption | arith | {{ diffs; arith }} }} }}"));
    v.push("brief { words []; { arith | { diffs; arith } } }".to_string());
    v.push(format!("brief {{ simp [{upd}]; words []; {{ arith | {{ diffs; arith }} }} }}"));
    v.push(format!("{{ unhold; simp [{upd}]; auto }}"));
    v.push(format!("{{ unhold; unfold [{sp}diff_cancel]; simp [{upd}]; {{ auto | {{ diffs; auto }} }} }}"));
    v.push(format!("{{ simp [{upd}, sq_put_def]; {{ assumption | arith | {{ diffs; arith }} | auto }} }}"));
    v.push(format!("{{ simp_all [{upd}]; {{ arith | {{ paths 300 [] }} }} }}"));
    v.push(format!("{{ intro; simp_all [{upd}]; {{ arith | {{ paths 300 [] }} }} }}"));
    v.join(" | ")
}

pub(super) fn no_writes(writes: &str, upd: &str) -> String {
    format!("{{ simp [pickm_def, {writes}owned_def, lens_def, {upd}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def] }}")
}

pub(super) fn ends(code: &[(String, Vec<u64>)], heads: &[usize]) -> Vec<usize> {
    let mut out: Vec<usize> = heads.to_vec();
    for (i, (op, a)) in code.iter().enumerate() {
        let k = a.last().copied().unwrap_or(0);
        if (op == "Branch" || CONDS.contains(&op.as_str())) && k >= 1 << 40 {
            let t = target(4 * i, k);
            if let Some(j) = heads.iter().position(|h| *h == t) {
                out[j] = out[j].max(4 * i);
            }
        }
    }
    out
}

fn inside(heads: &[usize], ends: &[usize], k: usize, j: usize) -> bool {
    j != k && heads[k] < heads[j] && heads[j] <= ends[k]
}

fn parent(heads: &[usize], ends: &[usize], j: usize) -> Option<usize> {
    (0..heads.len()).filter(|k| inside(heads, ends, *k, j)).max_by_key(|k| heads[*k])
}

pub(super) fn nested(cs: &[Cut], close: &str, ends: &[usize]) -> String {
    let heads: Vec<usize> = cs.iter().map(|c| c.pc).collect();
    let mut text = String::new();
    for k in (0..cs.len()).rev().filter(|k| parent(&heads, ends, *k).is_none()) {
        text += &one(cs, close, ends, &heads, k, None);
    }
    text
}

fn one(cs: &[Cut], close: &str, ends: &[usize], heads: &[usize], k: usize, up: Option<usize>) -> String {
    let c = &cs[k];
    let (prepare, solve) = c.lanes.as_ref().map_or(("", close), |proof| (proof.prepare.as_str(), proof.solve.as_str()));
    let cj = match up {
        Some(p) => format!("{} /\\ {} <= mw{p}", c.j, cs[p].mes),
        None => c.j.clone(),
    };
    if c.transit {
        return format!("have cutl{k} \"!(r1:num -> num) z1 c1 {}. {cj} ==> {}\" {{ intro\n    {}{prepare}symex >> {{ {solve} }} }}\n  ",
            c.ts, c.goal, crate::sepclose::loop_words(&cj));
    }
    let body = format!("{} ==> {} = mw{k} ==> {}", cj, c.mes, c.goal);
    let mut inner = String::new();
    for j in (0..cs.len()).rev().filter(|j| parent(heads, ends, *j) == Some(k)) {
        inner += &one(cs, close, ends, heads, j, Some(k)).replace("\n  ", "\n    ");
    }
    format!(
        "have lp{k} \"!mw{k} (r1:num -> num) z1 c1 {ts}. {body}\" {{\n    \
         apply wf_induct \"\\mw{k}. !(r1:num -> num) z1 c1 {ts}. {body}\"\n    \
         intro_as \"mw{k}\"; take \"ih{k}\"\n    \
         have cut{k} \"!(r1:num -> num) z1 c1 {ts}. {j} ==> {mes} < mw{k} ==> {goal}\" {{ intro; apply ih{k} \"{mes}\" >> {{ assumption | arith | simp | {{ focus [h]; auto }} }} }}\n    \
         {inner}intro\n    \
         {lw}{prepare}symex >> {{ {solve} }} }}\n  \
         have cutl{k} \"!(r1:num -> num) z1 c1 {ts}. {j} ==> {goal}\" {{ intro; apply lp{k} \"{mes}\" >> {{ assumption | arith | simp | {{ focus [h]; auto }} }} }}\n  ",
        lw = crate::sepclose::loop_words(&format!("{} {}", c.j, c.mes)),
        ts = c.ts,
        j = cj,
        mes = c.mes,
        goal = c.goal
    )
}

fn args_of(text: &str) -> Vec<String> {
    let mut out = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for c in text.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if c == ' ' && depth == 0 {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn result(cx: &Ctx, p: usize, x: usize) -> Option<Vec<String>> {
    if cx.code.get(p / 4)?.0 != "Blr" {
        return None;
    }
    let regs = cx.fl.regs.get(p / 4)?.clone()?;
    let idx = match cx.callees.len() {
        1 => 0,
        _ => match regs[7] {
            Val::Num(k) => k as usize,
            _ => return None,
        },
    };
    let c = cx.callees.get(idx)?;
    let cs = shape(cx.out, c).ok()?;
    if !cs.outs.is_empty() || !cs.value {
        return None;
    }
    let plain = |k: usize| match regs.get(k)? {
        Val::Orig(j) => Some(format!("(r {j})")),
        Val::Num(v) => Some(v.to_string()),
        _ => None,
    };
    let mut act = cs.actual.clone();
    for p in &cs.pieces {
        let (Val::Orig(b), Val::Orig(l)) = (&regs[p.base], &regs[p.len]) else { return None };
        let y = cx.fl.start.iter().find(|y| y.regs == Some((*b, *l)) && (y.kind == "Ro" || y.kind == "Wro"))?;
        act = rename(&act, &p.seq, &format!("%{}%", y.seq));
    }
    if subst_r(&act, &|k| match plain(k) { Some(_) => None, None => Some("?".to_string()) }).contains('?') {
        return None;
    }
    let act = subst_r(&act.replace('%', ""), &plain);
    let mut args = args_of(&act);
    args.push(rename(&cs.vt, "v", &format!("(r1 {x})")));
    let face = std::fs::read_to_string(cx.out.join(format!("{c}_face.thy"))).ok()?;
    let def = line(&face, &format!("define pel_{c}_ensures ")).ok()?;
    let (head, body) = def.split_once(" =")?;
    let names: Vec<String> = head.split('(').skip(1).filter_map(|t| t.split(':').next().map(String::from)).collect();
    if names.len() != args.len() {
        return None;
    }
    let mut body = body.trim().to_string();
    for (n, a) in names.iter().zip(&args) {
        body = rename(&body, n, &format!("%({a})%"));
    }
    Some(conjuncts(&body.replace('%', "")).into_iter().map(|c| format!("({c})")).collect())
}

fn walk(j: usize, saved: &str, start: &str) -> Vec<String> {
    let put = "repeat { repeat { apply abi_on_put { { simp [clob_def, sq_at_put_if, sq_len_put] } | { right; left; diffs; arith } } }; apply abi_on_fclob }; repeat { apply abi_on_put { { simp [clob_def, sq_at_put_if, sq_len_put] } | { right; left; diffs; arith } } }";
    let mid = format!("apply abi_on_kregs; {put}; ").repeat(j.min(1));
    let mut out = vec![format!("{{ {start}{put}; {mid}apply abi_on_end }}")];
    if !saved.is_empty() {
        out.push(format!("{{ {start}{put}; {mid}apply abi_on_mono \"{saved}\" >> {{ assumption | {{ alone; intro; simp []; auto }} | {{ intro; simp []; auto }} }} }}"));
    }
    out
}

pub(super) fn close(cx: &Ctx) -> String {
    match &cx.fl.exact {
        Some((n, saved, _)) => ccloser_walks(n, &walk(cx.fl.depth.get(), saved, "apply abi_start; ")),
        None => cx.close.clone(),
    }
}

pub(super) fn jalts_at(cx: &Ctx) -> String {
    match &cx.fl.exact {
        Some((n, saved, base)) => {
            let mut v = base.clone();
            v.extend(walk(cx.fl.depth.get(), saved, ""));
            v.push(crate::sepclose::opened(n, &specs(), "UPDATE_def, kregs_def, clob_def"));
            v.join(" | ")
        }
        None => cx.jalts.clone(),
    }
}

pub(super) fn lalts_at(cx: &Ctx) -> String {
    match &cx.fl.exact {
        Some((n, saved, base)) => {
            let mut v = base.clone();
            v.extend(walk(cx.fl.depth.get(), saved, ""));
            v.push(crate::sepclose::opened(n, &specs(), "UPDATE_def, kregs_def, clob_def"));
            lalts(&v)
        }
        None => cx.fl.lalts.clone(),
    }
}

pub(super) fn exact_on() -> bool {
    !std::env::var("PEL_EXACT_WALKS").is_ok_and(|v| v == "0")
}
