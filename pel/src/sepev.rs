use super::{alts, clauses, feet, actual_of, lens, list_text, pulls_to, reg_of, rename, subst_r, use_lemma, wcases, flowgen, Ctx, Fr, Pt, Shape, Val};
use crate::syntax::Item;
use crate::Res;
use std::path::Path;

pub fn shape(items: &[Item], face: &str) -> Res<String> {
    let q = crate::modular::shape(items, face)?;
    if q.is_empty() {
        return Ok(q);
    }
    let at = q.find("(Q:num -> (num -> num) -> bool) =\n  ?").ok_or("sep: spec2 head")?;
    let end = at + q[at..].find(";\n\n").ok_or("sep: spec2 end")?;
    let body = &q[at + "(Q:num -> (num -> num) -> bool) =\n  ".len()..end];
    let mut out = format!("{}(t:elog) (Q:num -> (num -> num) -> elog -> bool) =\n  evlog t /\\ ({body}){}", &q[..at], &q[end..]);
    let (h0, h1) = (" !U V r h Q. ", " U V r h Q <=> ");
    let e = out.find("_spec2_eq:").ok_or("sep: spec2_eq")?;
    let (a, b) = out.split_at(e);
    let b = b.replacen(h0, " !U V r h t Q. ", 1).replacen(h1, " U V r h t Q <=> ", 1).replacen("_spec2 U V r h Q\n", "_spec2 U V r h t Q\n", 1).replacen("afar_def]\n  ", "afar_def, evlog_def]\n  apply and_iff_r; intro\n  ", 1);
    out = format!("{a}{b}");
    Ok(out)
}


pub struct Ev {
    pub head: String,
    pub counted: bool,
    pub own: (String, String),
    pub kids: Vec<(String, Option<(Vec<String>, String, String)>)>,
    pub path: Vec<(String, Option<(String, String)>)>,
    pub name: String,
}

static EV: std::sync::Mutex<Option<Ev>> = std::sync::Mutex::new(None);

pub fn set(e: Option<Ev>) {
    if let Ok(mut g) = EV.lock() {
        *g = e;
    }
}

pub fn on() -> bool {
    EV.lock().map(|g| g.is_some()).unwrap_or(false)
}

fn with<T>(f: impl FnOnce(&mut Ev) -> T) -> Option<T> {
    EV.lock().ok().and_then(|mut g| g.as_mut().map(f))
}

pub(super) fn counted() -> bool {
    with(|e| e.counted).unwrap_or(false)
}

fn log() -> String {
    with(|e| e.path.last().map(|p| p.0.clone())).flatten().unwrap_or_else(|| "t".to_string())
}

fn may(c: &str) -> Option<(Vec<String>, String, String)> {
    with(|e| e.kids.iter().find(|k| k.0 == c).and_then(|k| k.1.clone())).flatten()
}

fn select(i: usize, m: usize, inner: &str, upd: &str) -> String {
    match m {
        1 => inner.to_string(),
        _ => format!("unfold [pick2_def]; {}", crate::sepclose::select(i, m, inner, upd)),
    }
}


pub(super) fn call(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
    let site = cx.sites.get();
    cx.sites.set(site + 1);
    let idx = match cx.callees.len() {
        1 => 0,
        _ => match regs[7] {
            Val::Num(k) => k as usize,
            _ => return Err("sep: cannot tell which function is called".into()),
        },
    };
    let c = cx.callees.get(idx).ok_or("sep: callee index")?.clone();
    let tp = log();
    let cs = super::shape(cx.out, &c)?;
    let mv = may(&c).map(|(params, k, n)| {
        let (k, n) = crate::observation::bounds(k, n, cs.scalars.iter().map(|(x, v)| (x, v)));
        (params, k, n)
    });
    if cs.outs.len() != cs.pieces.iter().filter(|p| p.mutable).count() {
        return Err(format!("sep: the outputs of {c} are not its mutable pieces"));
    }
    let mut regs = regs;
    let named_args = cs.name_arguments(&mut regs, site);
    let val = |k: usize| {
        regs.get(k).and_then(Val::text).ok_or_else(|| format!("sep: argument register {k} of {c} is not known"))
    };
    let mut list = list;
    let (mut pre, mut splits) = (vec![], vec![]);
    let mut mine: Vec<Pt> = vec![];
    for p in &cs.pieces {
        let used: Vec<String> = mine.iter().map(|x| x.text()).collect();
        mine.push(crate::sepsub::pick(&mut list, p.wide, p.mutable, &regs[p.base], &regs[p.len], &c, &mut pre, &mut splits, &used)?);
    }
    let order: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).chain((0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable)).collect();
    let nm = cs.outs.len();
    let mut l = list.clone();
    let mut pulls = vec![];
    for j in order.iter().rev() {
        let y = &mine[*j];
        let k = l.iter().position(|x| x.text() == y.text()).unwrap_or(0);
        let t = l.remove(k);
        pulls.push((k, t.text(), list_text(&l)));
        l.insert(0, t);
    }
    let ys: Vec<Pt> = l[..nm].to_vec();
    let ws: Vec<Pt> = l[nm..].to_vec();
    let rest: Vec<Pt> = l[order.len()..].to_vec();
    let os: Vec<String> = (0..nm).map(|j| format!("o{site}_{j}")).collect();
    let zs: Vec<Pt> = ys.iter().zip(&os).map(|(y, o)| Pt { seq: o.clone(), ..y.clone() }).collect();
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("SEQ{j}Q"));
    }
    let mut act = subst_r(&act, &|k| val(k).ok().map(|t| format!("({t})")));
    for j in 0..cs.pieces.len() {
        act = act.replace(&format!("SEQ{j}Q"), &crate::sepsub::wrap(&mine[j].seq));
    }
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs_o: String = ord.iter().map(|j| format!(" {}", os[*j])).collect();
    let vt = |v: &str| if cs.value { format!(" {}", rename(&cs.vt, "v", v)) } else { String::new() };
    let ex = match os.is_empty() {
        true => String::new(),
        false => format!("?{}. ", os.join(" ")),
    };
    let inst = |t: &str| {
        let mut a = t.to_string();
        for (j, p) in cs.pieces.iter().enumerate() {
            a = rename(&a, &p.seq, &format!("SEQ{j}Q"));
        }
        let mut a = subst_r(&a, &|k| val(k).ok().map(|t| format!("({t})")));
        for j in 0..cs.pieces.len() {
            a = a.replace(&format!("SEQ{j}Q"), &crate::sepsub::wrap(&mine[j].seq));
        }
        a
    };
    let read = cs.observation.args(&format!("e{site}"));
    let post = match &mv {
        Some((_, k, n)) => format!(
            "\\v zs t1. ?{}e{site}. zs = {} /\\ t1 = eapp e{site} {tp} /\\ reads_only e{site} /\\ ecount e{site} <= {} /\\ elen e{site} <= {} /\\ pel_{c}_ensures {act}{outs_o}{}{read}{}",
            os.iter().map(|o| format!("{o} ")).collect::<String>(),
            list_text(&zs),
            inst(k),
            inst(n),
            vt("v"),
            cs.vb
        ),
        None => format!("\\v zs t1. {ex}zs = {} /\\ t1 = eapp Enil {tp} /\\ pel_{c}_ensures {act}{outs_o}{}{}", list_text(&zs), vt("v"), cs.vb),
    };
    let upd = "UPDATE_def, kregs_def, clob_def";
    let mut args = vec![];
    for y in &mine {
        args.push(format!("\"{}\" \"{}\" \"{}\"", y.base, y.len, y.seq));
    }
    args.push(format!("\"{}\" \"U\" \"V\"", list_text(&rest)));
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        args.push(format!("\"{}\"", val(k)?));
    }
    let lemma = format!("pel_{}_use{site}_{c}", cx.n);
    let made = match &mv {
        Some(m) => use_ev(&lemma, &c, &cs, &mine, &order, m)?,
        None => use_lemma(cx.out, &lemma, &c, &cs, &mine, &order)?,
    };
    cx.uses.borrow_mut().push_str(&made);
    let wz: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let wsn: Vec<String> = (0..nm).map(|j| format!("\"w{j}\"")).collect();
    let mut wsn = wsn;
    if mv.is_some() {
        wsn.push("\"e\"".to_string());
    }
    let post_ex = match wsn.len() {
        0 => "conjs >> { simp [] | assumption | { simp [eapp_def] } }".to_string(),
        _ => format!("exists {}; conjs >> {{ simp [] | assumption | {{ simp [eapp_def] }} }}", wsn.join(" ")),
    };
    let use_ = format!(
        "apply {lemma} {} >> {{ assumption | arith | {{ diffs; arith }} | {{ simp [{upd}]; apply wadd_small >> {{ arith | {{ simp_all [sq_len_sub]; arith }} }} }} | {{ simp [{upd}] }} | {{ simp [{upd}]; assumption }} | {{ simp [{upd}]; arith }} | {{ simp [{upd}]; diffs; arith }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}]; auto }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put] }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put]; auto }} | {{ unfold [pel_{c}_requires_def]; simp_all [holds_stars, all_ok_def, pok_def, {upd}]; auto }} | {{ intro; exists \"{}\"; split {{ {post_ex} }} {{ assumption }} }} }}",
        args.join(" "),
        list_text(&wz),
    );
    let use_ = match mv {
        Some(_) => use_,
        None => format!("apply liftq_use >> {{ assumption | {{ {use_} }} }}"),
    };
    let zalt = format!("{{ repeat {{ rewrite [pcat_def] }}; intro; {} }}", select(idx, cx.callees.len(), &use_, upd));
    let mut rest_regs: Vec<Val> = (0..regs.len()).map(|y| if (16..64).contains(&y) && y != 30 { regs[y].clone() } else { Val::Unk }).collect();
    rest_regs[0] = Val::T(format!("k{site} 0"));
    let mut after_list = zs.clone();
    after_list.extend(ws.iter().cloned());
    let mut joins = crate::sepsub::outs(&after_list, zs.len());
    joins.extend(crate::sepsub::unsplit(&mut after_list, &splits)?);
    let (back, after_list) = pulls_to(&after_list, &cx.canon, "%NEXT%");
    cx.fl.depth.set(cx.fl.depth.get() + 1);
    let bound = Some(mv.as_ref().map(|m| (format!("e{site}"), inst(&m.2))).unwrap_or(("Enil".to_string(), String::new())));
    with(|e| e.path.push((format!("lg{site}"), bound)));
    let next = alts(cx, pc + 4, rest_regs, after_list);
    with(|e| e.path.pop());
    cx.fl.depth.set(cx.fl.depth.get() - 1);
    let next = next?;
    let next_sx = crate::sepsub::wrap_all(&joins, &back.replace("%NEXT%", &format!("symex [kregs_def, clob_def] >> {{ {next} }}")));
    let et = format!("pel_{c}_ensures {act}{outs_o}{}{}", vt(&format!("(k{site} 0)")), if mv.is_some() { read } else { String::new() });
    let le = match &mv {
        Some(_) => format!("have le{site} \"lg{site} = eapp e{site} {tp}\" {{ assumption }}\n        "),
        None => format!("have le{site} \"lg{site} = eapp Enil {tp}\" {{ assumption }}\n        "),
    };
    let cont = format!(
        "{{ intro_as \"k{site}\" \"z{site}\" \"c{site}\" \"zs{site}\" \"s{site}\" \"lg{site}\"; intro\n        \
         {le}have ez{site} \"zs{site} = {}\" {{ assumption }}\n        \
         have et{site} \"{et}\" {{ assumption }}\n        \
         unfold_at et{site} [pel_{c}_ensures_def{}]\n        \
         rewrite [ez{site}, pcat_def]\n        \
         {next_sx} }}",
        list_text(&zs),
        if mv.is_some() { ", sq_len_sub, gread_len" } else { "" }
    );
    let std = [
        "{ simp [pcat_def] }".to_string(),
        "assumption".to_string(),
        format!("{{ simp [{upd}] }}"),
        format!("{{ simp [{upd}]; arith }}"),
        "{ apply wadd_small; arith }".to_string(),
        format!("{{ simp [{upd}]; diffs; arith }}"),
        format!("{{ simp [pickm_def, {}{upd}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto }}", cx.writes),
    ];
    let mut std = std.to_vec();
    if !cs.pieces.iter().any(|p| p.mutable) {
        std.insert(2, format!("{{ simp [pickm_def, {}owned_def] }}", cx.writes));
    }
    std.push(crate::sepclose::dead(&cx.writes, upd));
    if let Some(w) = wcases(cx.out, &c, upd, &cx.writes) {
        let at = std.len() - 1;
        std.insert(at, w);
    }
    if cs.pieces.is_empty() {
        std.insert(std.len() - 1, flowgen::no_writes(&cx.writes, upd));
    }
    let x = cx.code[pc / 4].1.first().copied().unwrap_or(29);
    let mut text = format!(
        "{{ apply cs_callpt \"{}\" \"{}\" \"{post}\" \"q + {}\" \"n\" \"{}\" \"{}\" \"q + {}\" \"{x}\"\n      >> {{ {zalt} | {cont} | {} }} }}",
        list_text(&ys),
        list_text(&ws),
        cx.size,
        cx.m,
        cx.z,
        pc + 4,
        std.join(" | ")
    );
    for (k, y, rest) in pulls.iter().rev() {
        text = format!("{{ apply cs_pull \"{k}\" \"{y}\" \"{rest}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def, pdel_def] }} | {text} }} }}");
    }
    Ok(crate::sepsub::wrap_all(&named_args, &crate::sepsub::wrap_all(&pre, &text)))
}

fn use_ev(lemma: &str, c: &str, cs: &Shape, mine: &[Pt], order: &[usize], m: &(Vec<String>, String, String)) -> Res<String> {
    let mut vars = vec![];
    let mut eqs = vec![];
    let mut map = std::collections::HashMap::new();
    for (j, p) in cs.pieces.iter().enumerate() {
        vars.push(format!("a{j} l{j} s{j}"));
        eqs.push(format!("r {} = a{j}", p.base));
        eqs.push(format!("r {} = l{j}", p.len));
        map.insert(p.base, format!("a{j}"));
        map.insert(p.len, format!("l{j}"));
    }
    vars.push("ws U V".to_string());
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        vars.push(format!("x{k}"));
        eqs.push(format!("r {k} = x{k}"));
        map.insert(k, format!("x{k}"));
    }
    let sub = |t: &str| subst_r(t, &|k| map.get(&k).cloned());
    let held: Vec<Pt> = order.iter().map(|j| Pt { base: format!("a{j}"), len: format!("l{j}"), seq: format!("s{j}"), regs: None, ..mine[*j].clone() }).collect();
    let nm = cs.outs.len();
    let ys: Vec<Pt> = held[..nm].to_vec();
    let zs: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let yt = list_text(&ys);
    let hr = list_text(&held);
    let chain = held.iter().rev().fold("ws".to_string(), |acc, p| format!("Pcons ({}) ({acc})", p.text()));
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("s{j}"));
    }
    let act = sub(&act);
    let mut kn = format!("ecount e <= {} ==> elen e <= {}", m.1, m.2);
    for (j, p) in cs.pieces.iter().enumerate() {
        kn = rename(&kn, &p.seq, &format!("s{j}"));
    }
    let kn = sub(&kn);
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs: String = ord.iter().map(|j| format!(" w{j}")).collect();
    let vt = if cs.value { format!(" {}", cs.vt) } else { String::new() };
    let vb = cs.vb.replacen(" /\\ ", " ==> ", 1);
    let bounds = match cs.bounds.is_empty() {
        true => "T".to_string(),
        false => sub(&cs.bounds),
    };
    let ws: Vec<String> = (0..nm).map(|j| format!("w{j}")).collect();
    let read = cs.observation.args("e");
    let defs = cs.observation.definitions();
    let cont = format!("!{} v e h1. reads_only e ==> {kn} ==> pel_{c}_ensures {act}{outs}{vt}{read}{vb} ==> stars ({}) U V (feet_d ({yt})) (feet_e ({yt})) h1 ==> (Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e t)", ws.join(" "), list_text(&zs)).replace("!  v e h1", "!v e h1").replace("! v e h1", "!v e h1");
    let mut ex = vec![];
    for p in &cs.params {
        let j = cs.pieces.iter().position(|x| x.seq == *p).ok_or("sep: param")?;
        ex.push(format!("\"s{j}\""));
    }
    let names: Vec<String> = (0..eqs.len()).map(|i| format!("e{i}")).collect();
    let haves: String = eqs.iter().zip(&names).map(|(e, k)| format!("have {k} \"{e}\" {{ assumption }}\n  ")).collect();
    let apply_k = match nm {
        0 => "apply kq \"v\" \"e\"".to_string(),
        1 => "apply kq \"w\" \"v\" \"e\"".to_string(),
        _ => format!("apply kq {}", (0..nm).map(|i| format!("\"w {i}\"")).collect::<Vec<_>>().join(" ") + " \"v\" \"e\""),
    };
    let lay = "holds_stars, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, afar_def, cond_true, cond_false";
    Ok(format!(
        "theorem {lemma}: !{} r U1 V1 h t (Q:num -> (num -> num) -> elog -> bool). {} ==>\n  \
         evlog t ==> holds (stars ({chain}) U V) h ==>\n  \
         (!q. feet_d ({chain}) q ==> U1 q /\\ V1 q) ==> (!q. feet_e ({chain}) q ==> U1 q) ==>\n  \
         {bounds} ==> pel_{c}_requires {act} ==>\n  \
         ({cont}) ==>\n  \
         pel_{c}_spec U1 V1 r h t Q\n\
         proof\n  \
         intro\n  \
         have ho \"holds (stars ({hr}) U V) h\" {{ apply holds_lhs \"{hr}\" \"ws\"; rewrite [pcat_def]; assumption }}\n  \
         have hs \"holds (stars ({hr}) U1 V1) h\" {{ apply holds_sub \"{hr}\" \"ws\" \"U\" \"V\" >> {{ {{ rewrite [pcat_def]; assumption }} | {{ intro; rewrite [pcat_def]; assumption }} | {{ rewrite [pcat_def]; assumption }} }} }}\n  \
         {haves}have kq \"{cont}\" {{ assumption }}\n  \
         unfold_at ho [{lay}]\n  \
         unfold_at hs [{lay}]\n  \
         rewrite [pel_{c}_spec2_eq, pel_{c}_spec2_def, pel_{c}_layout_def, pel_{c}_pieces_def, pel_{c}_call_def, {defs}, {lay}, {}]\n  \
         split\n  \
         {{ assumption }}\n  \
         {{ exists {}\n  \
         conjs >> {{ assumption | {{ simp [] }} | {{ intro; {apply_k} >> {{ assumption | {{ conjs >> {{ assumption | {{ simp []; assumption }} }} }} | {{ simp []; assumption }} | {{ conjs >> assumption }} | {{ rewrite [stars_iff, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, afar_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def]; conjs >> {{ assumption | simp [] | auto }} }} }} }} }} }}\n\
         qed\n\n",
        vars.join(" "),
        eqs.join(" ==> "),
        names.join(", "),
        ex.join(" ")
    ))
}

pub(super) fn quiet_head(head: &str, name: &str) -> String {
    let key = "meets2 tlog (sys_conv lo hi m0) n ";
    if !on() {
        return head.to_string();
    }
    let Some((_, rest)) = head.split_once(key) else { return head.to_string() };
    let mz = rest.split(" ==> meets2 tlog ").next().unwrap_or_default();
    let mz = mz.trim_end().strip_suffix(&format!("(q + pel_{name}_size)")).unwrap_or(mz).trim_end().replacen(" anyl ", " ", 1);
    with(|e| {
        e.head = head.to_string();
        e.name = name.to_string();
    });
    format!("meets f (q + pel_{name}_size) n {mz} ==> meets f q ")
}

pub(super) fn close(text: String) -> String {
    if !on() {
        return text;
    }
    let path = with(|e| e.path.clone()).unwrap_or_default();
    let les: Vec<String> = path.iter().enumerate().map(|(i, _)| format!("le{}", path[i].0.trim_start_matches("lg"))).rev().collect();
    let es: Vec<(String, String)> = path.iter().filter_map(|p| p.1.clone()).collect();
    let n = with(|e| e.name.clone()).unwrap_or_default();
    let mut step = String::new();
    for (e, b) in es.iter().filter(|x| !x.1.is_empty()) {
        step.push_str(&format!("have b{e} \"elen {e} <= {b}\" {{ assumption }}\n    "));
    }
    if !les.is_empty() {
        step.push_str(&format!("rewrite [{}]\n    ", les.join(", ")));
    }
    if es.iter().any(|x| x.0 == "Enil") {
        step.push_str("rewrite [eapp_nl]\n    ");
    }
    let es: Vec<(String, String)> = es.into_iter().filter(|x| x.0 != "Enil").collect();
    match es.is_empty() {
        true => step.push_str("apply kont_nil\n    "),
        false => {
            if es.len() > 1 {
                step.push_str("rewrite [eapp_back]\n    ");
            }
            step.push_str("apply kont_ret\n    ");
        }
    }
    let upd = "UPDATE_def, kregs_def, clob_def";
    let joined = if es.len() > 1 { "gread_split, " } else { "" };
    let values = if counted() {
        " | { intro; ifs; { assumption | arith | { seqs; { assumption | arith | simp [] } } } } | { focus [h]; relevant; auto [sq_at_put_if] }"
    } else {
        ""
    };
    let alts = format!(
        "{{ rewrite [ro_app_eq]; conjs >> {{ assumption | {{ apply ro_nil }} }} }} | {{ apply ro_nil }} | arith | {{ simp [ecount_app, ecount_nil]; arith }} | {{ simp [elen_app, elen_nil, sq_len_sub]; arith }} | {{ simp_all [elen_app, elen_nil, sq_len_sub]; arith }} | \
         {{ unfold [pel_{n}_ensures_def, {}diff_cancel]; simp [{joined}gread_len, elen_app, elen_nil, ecount_app, ecount_nil, {upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ wordsr []; arith }}{values} }} }} | ",
        super::specs()
    );
    let e = format!("unfold [pel_{n}_ensures_def, ");
    text.replace(&e, &format!("{e}gread_len, elen_app, elen_nil, ecount_app, ecount_nil, "))
        .replacen("unfold [fpost_def, ", &format!("{step}unfold [fpost_def, "), 1).replacen("{ apply_some cq >> { assumption | ", &format!("{{ apply_some cq >> {{ assumption | {alts}"), 1)
}

fn post_ev(name: &str, s: &Shape, args: &[String], k: &str, n: &str) -> String {
    let ts: Vec<String> = s.outs.iter().map(|o| format!(" {}", o.0)).collect();
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let cl = match s.outs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", clauses(s)),
    };
    let read = s.observation.args("e");
    let mut kn = format!("ecount e <= {k} ==> elen e <= {n}");
    for (p, a) in s.params.iter().zip(args) {
        kn = rename(&kn, p, &format!("SEQ{a}Q"));
    }
    for a in args {
        kn = kn.replace(&format!("SEQ{a}Q"), a);
    }
    format!(
        "(!e{} v h1. reads_only e ==> {kn} ==> {cl}pel_{name}_ensures {}{}{v}{read}{} ==> G v h1 (eapp e t))",
        ts.concat(),
        actual_of(s, args),
        ts.concat(),
        s.vb.replacen(" /\\ ", " ==> ", 1)
    )
}

pub(super) fn build(out: &Path, name: &str, fr: Fr) -> Res<String> {
    let s = super::shape(out, name)?;
    let (head, own) = with(|e| (e.head.clone(), e.own.clone())).ok_or("sep: no event state")?;
    let params = s.params.join(" ");
    let typed: String = s.params.iter().map(|p| format!(" ({p}:seq)")).collect();
    let xs: Vec<String> = (0..s.params.len()).map(|k| format!("(x {k})")).collect();
    let bounds = match s.bounds.is_empty() {
        true => "T".to_string(),
        false => s.bounds.clone(),
    };
    let lens_p = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &s.params),
    };
    let lens_x = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &xs),
    };
    let post_p = post_ev(name, &s, &s.params, &own.0, &own.1);
    let post_x = post_ev(name, &s, &xs, &own.0, &own.1);
    let n = name;
    let act = actual_of(&s, &s.params);
    let w = fr.words;
    let fprem = format!(
        "code_is f lo hi m0 ==> meets2 tlog (sys_conv lo hi m0) n {} anyl {} (q + pel_{name}_size) ==> r 31 = b + n + 8 * {w} ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = {w} ==>\n  ",
        fr.m, fr.z
    );
    let state = format!("stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) {w} fr) (pel_{name}_pieces r {params}))) U V");
    let fhave = format!(
        "have sp0 \"DIFF (r 31) {} = b + n\" {{ diffs; arith }}\n  have md \"MOD (b + n) 16 = 0\" {{ arith }}\n  have mt \"meets2 tlog (sys_conv lo hi m0) n {} anyl {} (q + pel_{name}_size)\" {{ assumption }}\n  unfold_at mt [pel_{name}_size_def]\n  ",
        fr.bytes, fr.m, fr.z
    );
    let wd = crate::sepclose::facts(out, n, &s.scalars, &super::specs()) + &crate::sepclose::words(&act, &s.pieces.iter().flat_map(|p| [p.base, p.len]).collect::<Vec<_>>());
    let start = crate::sepsub::wrap_all(&fr.carve, &format!("symex >> {{ {} }}", fr.alts));
    let tri = format!(
        "theorem pel_{n}_tri: !f lo hi m0 q (r:num -> num) z c (U:num -> bool) (V:num -> bool) (t:elog) (G:num -> (num -> num) -> elog -> bool){typed} n b cs fr.\n  \
         {fprem}installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> {lens_p} ==> {bounds} ==>\n  \
         pel_{n}_requires {act} ==> evlog t ==>\n  \
         {post_p} ==>\n  \
         tri f (cst q r z c ({state})) (kont lo hi m0 t (\\u y. fpost r (\\v h. G v h y) u))\n\
         proof\n  \
         intro\n  \
         have ti \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at ti [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         have rq \"pel_{n}_requires {act}\" {{ assumption }}\n  \
         unfold_at rq [pel_{n}_requires_def]\n  \
         have cq \"{post_p}\" {{ assumption }}\n  \
         {fhave}{wd}rewrite [pel_{n}_pieces_def]\n  \
         {}{start}\n\
         qed\n",
        fr.cuts
    );
    let x = {
        let mut x = s.params.last().cloned().unwrap_or_default();
        for (k, p) in s.params.iter().enumerate().rev().skip(1) {
            x = format!("if j = {k} then {p} else {x}");
        }
        match s.params.is_empty() {
            true => "@y:'a. T".to_string(),
            false => format!("\\j. {x}"),
        }
    };
    let feet = feet(n, &s, &xs.join(" "));
    let ensw = match s.outs.len() {
        1 => "w".to_string(),
        k => (0..k).map(|i| format!("(w {i})")).collect::<Vec<_>>().join(" "),
    };
    let wn = match s.outs.len() {
        1 => s.outs[0].0.clone(),
        _ => {
            let mut w = s.outs.last().map(|o| o.0.clone()).unwrap_or_default();
            for (k, o) in s.outs.iter().enumerate().rev().skip(1) {
                w = format!("if j = {k} then {} else {w}", o.0);
            }
            format!("\\j. {w}")
        }
    };
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let read = s.observation.args("e");
    let defs = s.observation.definitions();
    let (cw, wv) = match s.outs.is_empty() {
        true => (format!("!e v. reads_only e /\\ ecount e <= {} /\\ elen e <= {} /\\ pel_{n}_ensures {act}{v}{read}{} ==> (!h1. G v h1 (eapp e t))", own.0, own.1, s.vb), "\"e\" \"v\"".to_string()),
        false => (format!("!e w v. reads_only e /\\ ecount e <= {} /\\ elen e <= {} /\\ pel_{n}_ensures {act} {ensw}{v}{read}{} ==> (!h1. {} ==> G v h1 (eapp e t))", own.0, own.1, s.vb, s.body), format!("\"e\" \"{wn}\" \"v\"")),
    };
    let act_x = actual_of(&s, &xs);
    let contract = format!(
        "{head}\n\
         proof\n  \
         intro\n  \
         apply meets2_eqn \"tlog\" \"sys_conv lo hi m0\" \"n + 8 * {w}\" >> {{ arith | {{\n  \
         apply tri_fnt \"within lo hi (fetch m0)\" \"lo\" \"hi\" \"m0\" \"q\" \"n\" \"{w}\" \"pel_{n}_writes\" \"pel_{n}_spec\" \"\\r x. pel_{n}_pieces r {xsj}\" \"\\r x t G. {lens_x} /\\ {bounds} /\\ pel_{n}_requires {act_x} /\\ evlog t /\\ {post_x}\"\n  \
         {{ simp [code_is_def] }}\n  \
         {{ intro; apply pel_{n}_tri >> {{ assumption | simp [] | {{ simp [code_is_def] }} }} }}\n  \
         {{ intro\n    \
         have sp \"pel_{n}_spec U V r h t G\" {{ assumption }}\n    \
         unfold_at sp [pel_{n}_spec2_eq, pel_{n}_spec2_def, pel_{n}_layout_def, pel_{n}_call_def, {defs}]\n    \
         have hl \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption | {{ unfold [holds_stars, pel_{n}_pieces_def, all_ok_def, spread_def]; simp [] }} }}\n    \
         have ln \"{lens_p}\" {{ {{ have y \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}; unfold_at y [holds_stars, pel_{n}_pieces_def, all_ok_def, pok_def, spread_def]; conjs >> assumption }} | simp [] }}\n    \
         have cw \"{cw}\" {{ assumption }}\n    \
         exists \"{x}\"\n    \
         simp []\n    \
         conjs >> {{ assumption | {{ intro; apply cw {wv} >> {{ assumption | {{ conjs >> assumption }} | {{ simp []; assumption }} | {{ intro; simp []; auto }} | auto }} }} }} }}\n  \
         {{ intro; apply pel_{n}_spec_log \"U\" \"V\" \"r\" \"h\" \"t\" \"G\"; assumption }}\n  \
         {{ {feet} }} }} }}\n\
         qed\n",
        xsj = xs.join(" "),
    );
    let bytes = format!("theorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [pel_{n}_machine_def, pel_{n}_size_def] qed\n");
    Ok(format!("{tri}\n{bytes}\n{contract}"))
}

static GH: std::sync::Mutex<(Vec<String>, Vec<u64>)> = std::sync::Mutex::new((vec![], vec![]));

pub fn loops(g: &[String], kr: &[u64]) {
    if let Ok(mut x) = GH.lock() {
        *x = (g.to_vec(), kr.to_vec());
    }
}

pub(super) struct Head {
    pub var: String,
    pub prem: String,
    pub post: String,
    pub le: String,
    saved: Vec<(String, Option<(String, String)>)>,
}

pub(super) fn head(pc: usize, l: usize, mes: &str, tr: &dyn Fn(&str) -> String) -> Option<Head> {
    if !on() {
        return None;
    }
    let (g, kr) = GH.lock().ok().map(|x| (x.0.get(l).cloned().unwrap_or_default(), x.1.get(l).copied().unwrap_or(0)))?;
    let own = with(|e| e.own.0.clone())?;
    let ev = format!("ev{pc}");
    let mut prem = format!("lg{pc} = eapp {ev} t /\\ reads_only {ev} /\\ ecount {ev} + {kr} * ({mes}) <= {own}");
    if !g.is_empty() && g != "T" {
        let gt = crate::observation::instantiate(&tr(&g), &format!("(elen {ev})"), &ev);
        prem.push_str(&format!(" /\\ {gt}"));
    }
    let saved = with(|e| std::mem::replace(&mut e.path, vec![(format!("lg{pc}"), Some((ev.clone(), String::new())))]))?;
    Some(Head {
        var: format!("lg{pc}"),
        prem: format!("evlog lg{pc} ==> (?{ev}. {prem})"),
        post: format!("(kont lo hi m0 lg{pc} (\\u y. fpost r (\\v h. G v h y) u))"),
        le: format!("have le{pc} \"lg{pc} = eapp {ev} t\" {{ assumption }}\n    "),
        saved,
    })
}

pub(super) fn head_done(h: Head) {
    with(|e| e.path = h.saved);
}

pub(super) fn witness() -> Option<String> {
    if !on() {
        return None;
    }
    let path = with(|e| e.path.clone())?;
    let mut w = "Enil".to_string();
    let mut les = vec![];
    for (lg, b) in &path {
        les.push(format!("le{}", lg.trim_start_matches("lg")));
        let x = b.as_ref().map(|b| b.0.clone()).unwrap_or_else(|| "Enil".to_string());
        w = match w.as_str() {
            "Enil" => x,
            _ => format!("eapp {x} ({w})"),
        };
    }
    les.reverse();
    let rw = les.iter().map(|l| format!("{l}, ")).collect::<String>();
    let upd = "UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put";
    let observed = if counted() {
        format!("{{ simp [ecount_app, elen_app, elen_def, ecount_def, gread_len, {upd}]; focus [h]; relevant; auto }} | ")
    } else {
        String::new()
    };
    Some(format!(
        "{{ exists \"{w}\"; conjs >> {{ {{ simp [{rw}eapp_assoc, eapp_def] }} | {{ simp [ro_app_eq, reads_only_def]; conjs >> assumption }} | {{ simp [ecount_app, ecount_def, {upd}]; {{ arith | {{ diffs; arith }} }} }} | {{ simp [elen_app, elen_def, gread_len, {upd}]; {{ arith | {{ diffs; arith }} }} }} | {observed}assumption | {{ simp [{upd}]; {{ arith | {{ diffs; arith }} }} }} | {{ simp [UPDATE_def, kregs_def, clob_def]; intro; simp [gread_split, elen_app, elen_def, gread_len, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub, sq_at_put_if, sq_len_put]; paths 300 [] }} | {{ intro; simp [{upd}, gread_split, elen_app, elen_def, gread_len, sq_at_cat, sq_len_cat, sq_at_sub, sq_len_sub]; brief {{ auto }} }} }} }}"
    ))
}

