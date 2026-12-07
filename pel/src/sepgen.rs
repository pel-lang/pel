use crate::Res;
use std::path::Path;

pub fn chosen() -> bool {
    std::env::var("PEL_LOGIC").is_ok_and(|v| v == "sep")
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub mutable: bool,
    pub wide: bool,
    pub base: usize,
    pub len: usize,
    pub seq: String,
}

pub struct Shape {
    pub params: Vec<String>,
    pub pieces: Vec<Piece>,
    pub bounds: String,
    pub outs: Vec<(String, usize)>,
    pub value: bool,
    pub body: String,
    pub actual: String,
    pub scalars: Vec<(String, String)>,
    pub vb: String,
    pub vt: String,
}

fn line<'a>(text: &'a str, head: &str) -> Res<&'a str> {
    let at = text.find(head).ok_or_else(|| format!("sep: no `{head}`"))?;
    let rest = &text[at..];
    let end = rest.find(";\n").unwrap_or(rest.len());
    Ok(&rest[..end])
}

fn seq_params(header: &str) -> Vec<String> {
    header.split('(').filter_map(|p| p.strip_suffix(":seq) ").or_else(|| p.strip_suffix(":seq)")).map(String::from)).collect()
}

fn num_after(s: &str) -> Option<(usize, &str)> {
    let d: String = s.chars().take_while(|c| c.is_ascii_digit()).collect();
    Some((d.parse().ok()?, &s[d.len()..]))
}

pub fn shape(out: &Path, name: &str) -> Res<Shape> {
    let read = |f: &str| std::fs::read_to_string(out.join(f)).map_err(|e| format!("sep: {f}: {e}"));
    let shape = read(&format!("{name}_shape.thy"))?;
    let face = read(&format!("{name}_face.thy"))?;
    let def = line(&shape, &format!("define pel_{name}_pieces "))?;
    let (header, body) = def.split_once(" = ").ok_or("sep: pieces")?;
    let params = seq_params(header);
    let mut pieces = vec![];
    for (tag, mutable, wide) in [("(Mu (r ", true, false), ("(Ro (r ", false, false), ("(Wmu (r ", true, true), ("(Wro (r ", false, true)] {
        let mut rest = body;
        while let Some(at) = rest.find(tag) {
            let s = &rest[at + tag.len()..];
            let (base, s) = num_after(s).ok_or("sep: piece base")?;
            let s = s.strip_prefix(") (r ").ok_or("sep: piece length")?;
            let (len, s) = num_after(s).ok_or("sep: piece length")?;
            let s = s.strip_prefix(") ").ok_or("sep: piece seq")?;
            let seq: String = s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            pieces.push((at + body.len() - rest.len(), Piece { mutable, wide, base, len, seq }));
            rest = &rest[at + tag.len()..];
        }
    }
    pieces.sort_by_key(|p| p.0);
    let pieces: Vec<Piece> = pieces.into_iter().map(|p| p.1).collect();
    let spec2 = line(&shape, &format!("define pel_{name}_spec2 "))?;
    let lay = format!("pel_{name}_layout U V r h {} /\\ ", params.join(" "));
    let from = spec2.find(&lay).ok_or("sep: spec2 layout")? + lay.len();
    let call = format!("pel_{name}_call ");
    let to = spec2.find(&call).ok_or("sep: spec2 call")?;
    let bounds = spec2[from..to].trim_end().trim_end_matches("/\\").trim().to_string();
    let after = &spec2[to + call.len()..];
    let open = after.find(" (\\v").ok_or("sep: spec2 continuation")?;
    let actual = after[..open].to_string();
    let cont = after[open..].trim_start_matches(" (\\v w. !h1. ").trim_start_matches(" (\\v. !h1. ");
    let ens = line(&face, &format!("define pel_{name}_ensures "))?;
    let (eh, _) = ens.split_once(" =").ok_or("sep: ensures")?;
    let all = seq_params(eh);
    let ts: Vec<String> = all.iter().filter(|t| t.starts_with("t_")).cloned().collect();
    let value = eh.contains("(v_");
    let cd = line(&face, &format!("define pel_{name}_call"))?;
    let lam = cd.split_once(". pel_").map(|x| x.1).unwrap_or_default();
    let lam = lam.rsplit_once(") Q").map(|x| x.0).unwrap_or(lam);
    let (head, vb) = match top(lam, " /\\ ") {
        Some(i) => (&lam[..i], lam[i..].to_string()),
        None => (lam, String::new()),
    };
    let vt = match value {
        true => last_arg(head).ok_or("sep: result")?,
        false => String::new(),
    };
    let mut outs = vec![];
    for (k, t) in ts.iter().enumerate() {
        let w = match ts.len() {
            1 => "w".to_string(),
            _ => format!("(w {k})"),
        };
        let key = format!("sq_len {w} = r ");
        let at = cont.find(&key).ok_or("sep: output length")?;
        let (len, _) = num_after(&cont[at + key.len()..]).ok_or("sep: output length")?;
        let p = pieces.iter().find(|p| p.mutable && p.len == len).ok_or("sep: output piece")?;
        outs.push((t.clone(), p.base));
    }
    if outs.len() != pieces.iter().filter(|p| p.mutable).count() {
        return Err("sep: outputs and mutable pieces differ".into());
    }
    let body = match outs.is_empty() {
        true => String::new(),
        false => cont.split(" ==> Q v h1)").next().unwrap_or_default().to_string(),
    };
    let req = line(&face, &format!("define pel_{name}_requires "))?;
    let names: Vec<String> = req.split_once(" =").map(|x| x.0).unwrap_or("").split('(').skip(1).filter_map(|p| p.split(':').next().map(String::from)).collect();
    let mut args = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for c in actual.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if c == ' ' && depth == 0 {
            if !cur.is_empty() {
                args.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        args.push(cur);
    }
    let scalars = names.into_iter().zip(args).filter(|(n, _)| !params.contains(n)).collect();
    Ok(Shape { params, pieces, bounds, outs, value, body, actual, scalars, vb, vt })
}

fn top(text: &str, pat: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ if depth == 0 && text[i..].starts_with(pat) => return Some(i),
            _ => {}
        }
    }
    None
}

fn last_arg(text: &str) -> Option<String> {
    let t = text.trim_end();
    if !t.ends_with(')') {
        return t.rsplit(' ').next().map(String::from);
    }
    let mut depth = 0i32;
    for (i, c) in t.char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(t[i..].to_string());
                }
            }
            _ => {}
        }
    }
    None
}

fn piece_of(s: &Shape, base: usize) -> &Piece {
    s.pieces.iter().find(|p| p.base == base).expect("piece")
}

fn clauses(s: &Shape) -> String {
    s.outs
        .iter()
        .map(|(t, b)| {
            let p = piece_of(s, *b);
            match p.wide {
                false => format!("sq_len {t} = r {} /\\ (!i. i < r {} ==> h1 (r {} + i) = sq_at {t} i)", p.len, p.len, p.base),
                true => format!("sq_len {t} = r {} /\\ (!i. i < r {} ==> load 8 h1 (r {} + 8 * i) = sq_at {t} i)", p.len, p.len, p.base),
            }
        })
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn lens(s: &Shape, args: &[String]) -> String {
    s.pieces
        .iter()
        .map(|p| {
            let k = s.params.iter().position(|x| *x == p.seq).unwrap_or(0);
            format!("sq_len {} = r {}", args[k], p.len)
        })
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn actual_of(s: &Shape, args: &[String]) -> String {
    let mut a = s.actual.clone();
    for (p, x) in s.params.iter().zip(args) {
        a = rename(&a, p, &format!("%{x}%"));
    }
    a.replace('%', "")
}

fn post_of(name: &str, s: &Shape, args: &[String]) -> String {
    let ts: Vec<String> = s.outs.iter().map(|o| format!(" {}", o.0)).collect();
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let cl = match s.outs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", clauses(s)),
    };
    format!("(!{} v h1. {cl}pel_{name}_ensures {}{}{v}{} ==> G v h1)", ts.concat().trim_start(), actual_of(s, args), ts.concat(), s.vb.replacen(" /\\ ", " ==> ", 1))
}

fn heads(printed: &str) -> Res<Vec<usize>> {
    let mut out = vec![];
    let first = printed.lines().find(|l| l.contains("Cons ")).unwrap_or_default();
    for (i, ins) in first.split("Cons ").skip(1).enumerate() {
        if let Some(rest) = ins.strip_prefix("(Branch ") {
            let (off, _) = num_after(rest).ok_or("sep: branch")?;
            if off >= 1 << 63 {
                let back = (1usize << 63) - (off - (1 << 63));
                let head = (4 * i).checked_sub(back).ok_or("sep: a jump before the code")?;
                if !out.contains(&head) {
                    out.push(head);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn group(text: &str, from: usize) -> Option<(usize, usize)> {
    let start = from + text[from..].find('(')?;
    let mut depth = 0;
    for (i, c) in text[start..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((start, start + i + 1));
                }
            }
            _ => {}
        }
    }
    None
}

fn loops(com: &str) -> Res<Vec<(String, String)>> {
    let mut out = vec![];
    let mut at = 0;
    while let Some(k) = com[at..].find("(While ") {
        let w = at + k;
        let (_, b) = group(com, w + 7).ok_or("sep: loop test")?;
        let (i0, i1) = group(com, b).ok_or("sep: loop invariant")?;
        let (m0, m1) = group(com, i1).ok_or("sep: loop measure")?;
        let inv = com[i0 + 1..i1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: invariant form")?.trim().to_string();
        let mes = com[m0 + 1..m1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: measure form")?.trim().to_string();
        let (body0, body1) = group(com, m1).ok_or("sep: loop body")?;
        if com[body0..body1].contains("(While ") {
            return Err("sep: nested loops are not handled by the separation path yet".into());
        }
        let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
        out.push((flat(&inv), flat(&mes)));
        at = w + 7;
    }
    Ok(out)
}

fn words(text: &str, f: &dyn Fn(char, usize) -> Option<String>) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        let before = i == 0 || !(b[i - 1].is_alphanumeric() || b[i - 1] == '_');
        if before && "sla".contains(c) && i + 2 < b.len() && b[i + 1] == ' ' && b[i + 2].is_ascii_digit() {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            let after = j == b.len() || !(b[j].is_alphanumeric() || b[j] == '_');
            let n: usize = b[i + 2..j].iter().collect::<String>().parse().unwrap_or(0);
            if after {
                if let Some(t) = f(c, n) {
                    out += &t;
                    i = j;
                    continue;
                }
            }
        }
        out.push(c);
        i += 1;
    }
    out
}

fn rename(text: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(k) = rest.find(from) {
        let ok_before = k == 0 || !rest[..k].ends_with(|c: char| c.is_alphanumeric() || c == '_');
        let tail = &rest[k + from.len()..];
        let ok_after = !tail.starts_with(|c: char| c.is_alphanumeric() || c == '_');
        out += &rest[..k];
        out += if ok_before && ok_after { to } else { from };
        rest = tail;
    }
    out + rest
}

struct Cut {
    pc: usize,
    j: String,
    mes: String,
    goal: String,
    ts: String,
}

fn cuts(out: &Path, name: &str, s: &Shape, printed: &str) -> Res<Vec<Cut>> {
    let hs = heads(printed)?;
    if hs.is_empty() {
        return Ok(vec![]);
    }
    let com = [format!("{name}_code.thy"), format!("{name}_draft.thy")]
        .iter()
        .find_map(|f| std::fs::read_to_string(out.join(f)).ok().filter(|t| t.contains(&format!("define pel_{name}_com "))))
        .ok_or("sep: no structured program")?;
    let start = com.find(&format!("define pel_{name}_com ")).unwrap_or(0);
    let end = com[start..].find("\n\n").map(|e| start + e).unwrap_or(com.len());
    let ls = loops(&com[start..end])?;
    if ls.len() != hs.len() {
        return Err(format!("sep: {} loops in the source and {} in the code", ls.len(), hs.len()));
    }
    let shape = std::fs::read_to_string(out.join(format!("{name}_shape.thy"))).map_err(|e| e.to_string())?;
    let def = line(&shape, &format!("define pel_{name}_pieces "))?;
    let mut pieces = def.split_once(" = ").ok_or("sep: pieces")?.1.trim().to_string();
    let seq_of = |p: &Piece| s.outs.iter().find(|o| o.1 == p.base).map(|o| o.0.clone()).unwrap_or(p.seq.clone());
    for p in s.pieces.iter().filter(|p| p.mutable) {
        pieces = rename(&pieces, &p.seq, &seq_of(p));
    }
    let ts: Vec<String> = s.outs.iter().map(|o| o.0.clone()).collect();
    let mut out = vec![];
    for (pc, (inv, mes)) in hs.iter().zip(ls) {
        let tr = |t: &str| {
            let mut t = t.to_string();
            for (n, a) in &s.scalars {
                t = rename(&t, n, &format!("({a})"));
            }
            words(&t, &|c, n| match c {
                's' => Some(format!("r1 {n}")),
                'l' => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_len {}", p.seq)),
                _ => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_at {}", seq_of(p))),
            })
        };
        let mut j = vec![];
        for p in &s.pieces {
            j.push(format!("r1 {b} = r {b} /\\ r1 {l} = r {l}", b = p.base, l = p.len));
        }
        j.push("r1 30 = r 30 /\\ abi r1 r".to_string());
        for p in s.pieces.iter().filter(|p| p.mutable) {
            j.push(format!("sq_len {} = r {}", seq_of(p), p.len));
        }
        j.push(format!("({})", tr(&inv)));
        out.push(Cut {
            pc: *pc,
            j: j.join(" /\\ "),
            mes: tr(&mes),
            goal: format!("tri f (cst (q + {pc}) r1 z1 c1 (stars {pieces} U V)) (fpost r G)"),
            ts: ts.join(" "),
        });
    }
    Ok(out)
}

fn loop_text(cs: &[Cut], close: &str) -> String {
    let mut text = String::new();
    for (k, c) in cs.iter().enumerate().rev() {
        let body = format!("{} ==> {} = m ==> {}", c.j, c.mes, c.goal);
        text += &format!(
            "have lp{k} \"!m (r1:num -> num) z1 c1 {ts}. {body}\" {{\n    \
             apply wf_induct \"\\m. !(r1:num -> num) z1 c1 {ts}. {body}\"\n    \
             intro1; take \"ih\"\n    \
             have cut{k} \"!(r1:num -> num) z1 c1 {ts}. {j} ==> {mes} < n ==> {goal}\" {{ intro; apply ih \"{mes}\" >> {{ assumption | arith | simp }} }}\n    \
             intro\n    \
             symex >> {{ {close} }} }}\n  ",
            ts = c.ts,
            j = c.j,
            mes = c.mes,
            goal = c.goal
        );
    }
    for (k, c) in cs.iter().enumerate() {
        text += &format!(
            "have cutl{k} \"!(r1:num -> num) z1 c1 {ts}. {j} ==> {goal}\" {{ intro; apply lp{k} \"{mes}\" >> {{ assumption | arith | simp }} }}\n  ",
            ts = c.ts,
            j = c.j,
            mes = c.mes,
            goal = c.goal
        );
    }
    text
}

pub fn proof(out: &Path, name: &str, printed: &str) -> Res<String> {
    build(out, name, printed, None)
}

struct Fr {
    words: usize,
    bytes: usize,
    head: String,
    m: String,
    z: String,
    alts: String,
}

fn build(out: &Path, name: &str, printed: &str, fr: Option<Fr>) -> Res<String> {
    let s = shape(out, name)?;
    if s.pieces.is_empty() {
        return Err("sep: no memory pieces".into());
    }
    let cs = cuts(out, name, &s, printed)?;
    if fr.is_some() && !cs.is_empty() {
        return Err("sep: loops in a function that calls".into());
    }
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
    let post_p = post_of(name, &s, &s.params);
    let post_x = post_of(name, &s, &xs);
    let n = name;
    let close = closer(n, &s);
    let rf = crate::reflectgen::on() && fr.is_none();
    let (rdefs, ck, tac) = match rf {
        true => (
            crate::reflectgen::defs(n, &instrs(printed, n)?, &cs.iter().map(|c| c.pc).collect::<Vec<_>>())?,
            format!("have ck \"cok f q pel_{n}_cd\" {{ apply pel_{n}_cok >> assumption }}\n  "),
            format!("reflect [pel_{n}]"),
        ),
        false => (String::new(), String::new(), "symex".to_string()),
    };
    let lt = loop_text(&cs, &close).replace("symex >> {", &format!("{tac} >> {{"));
    let act = actual_of(&s, &s.params);
    let act_x = actual_of(&s, &xs);
    let (fvars, fprem, state, fhave, alts) = match &fr {
        None => (String::new(), String::new(), format!("stars (pel_{name}_pieces r {params}) U V"), String::new(), close.clone()),
        Some(f) => (
            " n b cs fr".to_string(),
            format!("(!p. tame (f p)) ==> meets f (q + pel_{name}_size) n {} {} ==> r 31 = b + n + 8 * {w} ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = {w} ==>\n  ", f.m, f.z, w = f.words),
            format!("stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) {} fr) (pel_{name}_pieces r {params}))) U V", f.words),
            format!(
                "have sp0 \"DIFF (r 31) {} = b + n\" {{ diffs; arith }}\n  have md \"MOD (b + n) 16 = 0\" {{ arith }}\n  have mt \"meets f (q + pel_{name}_size) n {} {}\" {{ assumption }}\n  unfold_at mt [pel_{name}_size_def]\n  ",
                f.bytes, f.m, f.z
            ),
            f.alts.clone(),
        ),
    };
    let tri = format!(
        "theorem pel_{n}_tri: !f q (r:num -> num) z c (U:num -> bool) (V:num -> bool) (G:num -> (num -> num) -> bool){typed}{fvars}.\n  \
         {fprem}installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> {lens_p} ==> {bounds} ==>\n  \
         pel_{n}_requires {act} ==>\n  \
         {post_p} ==>\n  \
         tri f (cst q r z c ({state})) (fpost r G)\n\
         proof\n  \
         intro\n  \
         have t \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at t [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         {ck}have rq \"pel_{n}_requires {act}\" {{ assumption }}\n  \
         unfold_at rq [pel_{n}_requires_def]\n  \
         have cq \"{post_p}\" {{ assumption }}\n  \
         {fhave}rewrite [pel_{n}_pieces_def]\n  \
         {lt}{tac} >> {{ {alts} }}\n\
         qed\n"
    );
    let w = match s.outs.len() {
        1 => s.outs[0].0.clone(),
        _ => {
            let mut w = s.outs.last().map(|o| o.0.clone()).unwrap_or_default();
            for (k, o) in s.outs.iter().enumerate().rev().skip(1) {
                w = format!("if j = {k} then {} else {w}", o.0);
            }
            format!("\\j. {w}")
        }
    };
    let x = {
        let mut x = s.params.last().cloned().unwrap_or_default();
        for (k, p) in s.params.iter().enumerate().rev().skip(1) {
            x = format!("if j = {k} then {p} else {x}");
        }
        format!("\\j. {x}")
    };
    let feet = feet(n, &s, &xs.join(" "));
    let ensw = match s.outs.len() {
        1 => "w".to_string(),
        k => (0..k).map(|i| format!("(w {i})")).collect::<Vec<_>>().join(" "),
    };
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let (cw, wv) = match s.outs.is_empty() {
        true => (format!("!v. pel_{n}_ensures {act}{v}{} ==> (!h1. G v h1)", s.vb), "\"v\"".to_string()),
        false => (format!("!w v. pel_{n}_ensures {act} {ensw}{v}{} ==> (!h1. {} ==> G v h1)", s.vb, s.body), format!("\"{w}\" \"v\"")),
    };
    let (chead, capply, cend) = match &fr {
        None => (
            format!("theorem pel_{n}_contract: !f q n. installed pel_{n}_code f q /\\ q + pel_{n}_size < WORD ==>\n  meets f q n pel_{n}_writes pel_{n}_spec"),
            "apply tri_leaf \"f\" \"q\" \"n\"".to_string(),
            String::new(),
        ),
        Some(f) => (
            f.head.clone(),
            format!("apply meets_eq \"f\" \"q\" \"n + 8 * {w}\" >> {{ {{ arith }} | {{\n  apply tri_fn \"f\" \"q\" \"n\" \"{w}\"", w = f.words),
            " } }".to_string(),
        ),
    };
    let contract = format!(
        "{chead}\n\
         proof\n  \
         intro\n  \
         {capply} \"pel_{n}_writes\" \"pel_{n}_spec\" \"\\r x. pel_{n}_pieces r {xsj}\" \"\\r x G. {lens_x} /\\ {bounds} /\\ pel_{n}_requires {act_x} /\\ {post_x}\"\n  \
         {{ intro; apply pel_{n}_tri >> assumption }}\n  \
         {{ intro\n    \
         have sp \"pel_{n}_spec U V r h G\" {{ assumption }}\n    \
         unfold_at sp [pel_{n}_spec2_eq, pel_{n}_spec2_def, pel_{n}_layout_def, pel_{n}_call_def, contract_def, contract_sq_def, contract_sqn_def]\n    \
         have hl \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}\n    \
         have ln \"{lens_p}\" {{ have y \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}; unfold_at y [holds_stars, pel_{n}_pieces_def, all_ok_def, pok_def, spread_def]; conjs >> assumption }}\n    \
         have cw \"{cw}\" {{ assumption }}\n    \
         exists \"{x}\"\n    \
         simp []\n    \
         conjs >> {{ assumption | {{ intro; apply cw {wv} >> {{ assumption | {{ conjs >> assumption }} | {{ simp []; assumption }} | {{ intro; simp []; auto }} | auto }} }} }} }}\n  \
         {{ {feet} }}{cend}\n\
         qed\n",
        xsj = xs.join(" "),
    );
    let bytes = format!("theorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [pel_{n}_machine_def, pel_{n}_size_def] qed\n");
    Ok(format!("{rdefs}{tri}\n{bytes}\n{contract}"))
}

fn closer(n: &str, s: &Shape) -> String {
    let _ = s;
    format!(
        "{{ intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n    \
         unfold_at st [stars_iff, all_ok_def, pok_def, reads_def, readq_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n    \
         unfold [fpost_def, mpc_def, regs_def, memory_def]\n    \
         conjs\n    \
         {{ simp [UPDATE_def] }}\n    \
         {{ repeat {{ apply abi_low {{ arith }} }}; {{ apply abi_same | assumption }} }}\n    \
         {{ apply_some cq >> {{ assumption | {{ apply rb }} | {{ intro; auto }} | {{ unfold [pel_{n}_ensures_def, sq_put_def]; simp [UPDATE_def]; {{ auto | {{ diffs; auto }} }} }} }} }} }} | \
         {{ repeat {{ apply abi_low {{ arith }} }}; {{ apply abi_same | assumption }} }} | arith | {{ diffs; arith }} | {{ simp [UPDATE_def, sq_put_def]; {{ assumption | arith | {{ diffs; arith }} | auto }} }}"
    )
}

fn feet(n: &str, s: &Shape, xs: &str) -> String {
    let mut alts = vec![];
    let mut ranges = vec![];
    for p in s.pieces.iter().filter(|p| p.mutable) {
        let w = if p.wide { "8 * " } else { "" };
        ranges.push(format!("(r {b} <= p /\\ p < r {b} + {w}r {l})", b = p.base, l = p.len));
        alts.push(format!(
            "{{ obtain \"?d. p = r {b} + d\" {{ exists \"DIFF p (r {b})\"; apply diff_spec; assumption }}; exists \"{b}\" \"d\"; simp [UPDATE_def]; conjs >> arith }}",
            b = p.base
        ));
    }
    if ranges.is_empty() {
        return format!(
            "intro; have w0 \"feet_d (pel_{n}_pieces r {xs}) p\" {{ assumption }}; simp_at w0 [pel_{n}_pieces_def, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto"
        );
    }
    format!(
        "intro\n    \
         have w \"{}\" {{ have w0 \"feet_d (pel_{n}_pieces r {xs}) p\" {{ assumption }}; simp_at w0 [pel_{n}_pieces_def, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto }}\n    \
         unfold [pel_{n}_writes_def, owned_def, lens_def]\n    \
         {{ assumption | {{ simp []; assumption }} | {{ cases w >> {{ {} {} }} }} }}",
        ranges.join(" \\/ "),
        alts.join(" | "),
        if s.pieces.iter().any(|p| p.wide) { "| { left; assumption } | { right; assumption } | { right; right; assumption } | { right; left; assumption }" } else { "" }
    )
}

#[derive(Clone, PartialEq)]
enum Val {
    Orig(usize),
    Num(u64),
    Unk,
}

#[derive(Clone)]
struct Pt {
    kind: String,
    base: String,
    len: String,
    seq: String,
    regs: Option<(usize, usize)>,
}

impl Pt {
    fn text(&self) -> String {
        let wrap = |t: &str| if t.contains(' ') { format!("({t})") } else { t.to_string() };
        format!("{} {} {} {}", self.kind, wrap(&self.base), wrap(&self.len), wrap(&self.seq))
    }
}

fn list_text(xs: &[Pt]) -> String {
    xs.iter().rev().fold("Pend".to_string(), |acc, p| format!("Pcons ({}) {}", p.text(), if acc == "Pend" { acc.clone() } else { format!("({acc})") }))
}

fn instrs(printed: &str, name: &str) -> Res<Vec<(String, Vec<u64>)>> {
    let head = format!("print pel_{name}_code = ");
    let l = printed.lines().find(|l| l.starts_with(&head)).ok_or("sep: no code")?;
    let mut rest = &l[head.len()..];
    let mut out = vec![];
    while let Some(r) = rest.strip_prefix("Cons ") {
        let (ins, after) = match r.strip_prefix('(') {
            Some(t) => {
                let end = t.find(')').ok_or("sep: code")?;
                (&t[..end], &t[end + 1..])
            }
            None => {
                let end = r.find(' ').ok_or("sep: code")?;
                (&r[..end], &r[end..])
            }
        };
        let mut it = ins.split(' ');
        let op = it.next().unwrap_or_default().to_string();
        let args = it.map(|a| a.parse::<u64>().map_err(|_| format!("sep: operand {a}"))).collect::<Res<Vec<u64>>>()?;
        out.push((op, args));
        rest = after.trim_start_matches(' ').trim_start_matches('(');
    }
    Ok(out)
}

fn reg_of(t: &str) -> Option<usize> {
    t.trim_start_matches('(').trim_end_matches(')').strip_prefix("r ").and_then(|x| x.parse().ok())
}

fn subst_r(text: &str, f: &dyn Fn(usize) -> Option<String>) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let before = i == 0 || !(b[i - 1].is_alphanumeric() || b[i - 1] == '_');
        if before && b[i] == 'r' && i + 2 < b.len() && b[i + 1] == ' ' && b[i + 2].is_ascii_digit() {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            let n: usize = b[i + 2..j].iter().collect::<String>().parse().unwrap_or(0);
            if let Some(t) = f(n) {
                out += &t;
                i = j;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

const DEST: [&str; 19] = ["Movz", "Mov", "Add", "Sub", "Mul", "Udiv", "Andx", "Orr", "Eor", "Lsr8", "Addi", "Subi", "Spadd", "Adr", "CsetEq", "CsetLo", "Ldrb", "Ldrq", "Ldrx"];

struct Ctx<'a> {
    n: &'a str,
    out: &'a Path,
    code: Vec<(String, Vec<u64>)>,
    callees: Vec<String>,
    m: String,
    z: String,
    size: usize,
    sites: std::cell::Cell<usize>,
    close: String,
    writes: String,
    uses: std::cell::RefCell<String>,
}

fn reach(cx: &Ctx, pc: usize, regs: Vec<Val>) -> Res<(Vec<(usize, Vec<Val>)>, bool)> {
    let mut todo = vec![(pc, regs)];
    let mut sites = vec![];
    let mut ret = false;
    let mut steps = 0;
    while let Some((mut pc, mut regs)) = todo.pop() {
        loop {
            steps += 1;
            if steps > 100000 {
                return Err("sep: too many paths".into());
            }
            let (op, a) = cx.code.get(pc / 4).ok_or("sep: the code runs off its end")?;
            let op = op.as_str();
            if op == "Blr" {
                sites.push((pc, regs.clone()));
                break;
            }
            if op == "Ret" {
                ret = true;
                break;
            }
            if ["Strx", "Spadd"].contains(&op) && pc > 4 * 16 {
                return Err(format!("sep: {op} after the frame is set up"));
            }
            if DEST.contains(&op) {
                let d = a[0] as usize;
                let v = match op {
                    "Movz" => Val::Num(a[1]),
                    "Mov" => regs.get(a[1] as usize).cloned().unwrap_or(Val::Unk),
                    _ => Val::Unk,
                };
                if d < regs.len() {
                    regs[d] = v;
                }
            }
            let k = a.last().copied().unwrap_or(0) as usize;
            match op {
                "Branch" => {
                    if k == 0 || k >= 1 << 40 {
                        return Err("sep: a branch goes back".into());
                    }
                    pc += k;
                }
                "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                    if k == 0 || k >= 1 << 40 {
                        return Err("sep: a branch goes back".into());
                    }
                    todo.push((pc + k, regs.clone()));
                    pc += 4;
                }
                _ => pc += 4,
            }
        }
    }
    Ok((sites, ret))
}

fn alts(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
    let (sites, ret) = reach(cx, pc, regs)?;
    let mut out = vec![];
    for (p, r) in sites {
        out.push(call(cx, p, r, list.clone())?);
    }
    if ret {
        out.push(cx.close.clone());
    }
    Ok(out.join(" | "))
}

fn select(i: usize, m: usize, inner: &str, upd: &str) -> String {
    match (m, i) {
        (1, _) => inner.to_string(),
        (_, 0) => format!("unfold [pick_def]; left; split {{ simp [{upd}] }} {{ {inner} }}"),
        _ => format!("unfold [pick_def]; right; split {{ simp [{upd}] }} {{ {} }}", select(i - 1, m - 1, inner, upd)),
    }
}

fn call(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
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
    let cs = shape(cx.out, &c)?;
    if cs.pieces.is_empty() {
        return Err(format!("sep: {c} has no memory pieces"));
    }
    if cs.outs.len() != cs.pieces.iter().filter(|p| p.mutable).count() {
        return Err(format!("sep: the outputs of {c} are not its mutable pieces"));
    }
    let val = |k: usize| -> Res<String> {
        match regs.get(k) {
            Some(Val::Orig(j)) => Ok(format!("r {j}")),
            Some(Val::Num(v)) => Ok(v.to_string()),
            _ => Err(format!("sep: argument register {k} of {c} is not known")),
        }
    };
    let mut mine = vec![];
    for p in &cs.pieces {
        let (Val::Orig(b), Val::Orig(n)) = (&regs[p.base], &regs[p.len]) else { return Err(format!("sep: {c} gets a pointer that is not a parameter")) };
        let fits = |x: &Pt| x.regs == Some((*b, *n)) && x.kind.starts_with('W') == p.wide && (!p.mutable || x.kind.ends_with("mu") || x.kind == "Mu");
        let k = list.iter().position(fits).ok_or(format!("sep: no piece for an argument of {c}"))?;
        mine.push(list[k].clone());
    }
    let order: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).chain((0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable)).collect();
    let nm = cs.outs.len();
    let mut l = list.clone();
    let mut pulls = vec![];
    for j in order.iter().rev() {
        let y = &mine[*j];
        let k = l.iter().position(|x| x.regs == y.regs).unwrap_or(0);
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
        act = rename(&act, &p.seq, &format!("%{}%", mine[j].seq));
    }
    let act = subst_r(&act.replace('%', ""), &|k| val(k).ok().map(|t| format!("({t})")));
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs_o: String = ord.iter().map(|j| format!(" {}", os[*j])).collect();
    let vt = |v: &str| if cs.value { format!(" {}", rename(&cs.vt, "v", v)) } else { String::new() };
    let ex = match os.is_empty() {
        true => String::new(),
        false => format!("?{}. ", os.join(" ")),
    };
    let post = format!("\\v zs. {ex}zs = {} /\\ pel_{c}_ensures {act}{outs_o}{}{}", list_text(&zs), vt("v"), cs.vb);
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
    cx.uses.borrow_mut().push_str(&use_lemma(cx.out, &lemma, &c, &cs, &mine, &order)?);
    let wz: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let wsn: Vec<String> = (0..nm).map(|j| format!("\"w{j}\"")).collect();
    let post_ex = match nm {
        0 => "conjs >> { simp [] | assumption }".to_string(),
        _ => format!("exists {}; conjs >> {{ simp [] | assumption }}", wsn.join(" ")),
    };
    let use_ = format!(
        "apply {lemma} {} >> {{ assumption | arith | {{ simp [{upd}] }} | {{ simp [{upd}]; assumption }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}]; auto }} | {{ intro; exists \"{}\"; split {{ {post_ex} }} {{ assumption }} }} }}",
        args.join(" "),
        list_text(&wz),
    );
    let zalt = format!("{{ rewrite [pcat_def]; intro; {} }}", select(idx, cx.callees.len(), &use_, upd));
    let rest_regs: Vec<Val> = (0..regs.len()).map(|y| if (16..64).contains(&y) && y != 30 { regs[y].clone() } else { Val::Unk }).collect();
    let mut after_list = zs.clone();
    after_list.extend(ws.iter().cloned());
    let next = alts(cx, pc + 4, rest_regs, after_list)?;
    let et = format!("pel_{c}_ensures {act}{outs_o}{}", vt(&format!("(k{site} 0)")));
    let cont = format!(
        "{{ intro_as \"k{site}\" \"z{site}\" \"c{site}\" \"zs{site}\" \"s{site}\"; intro\n        \
         have ez{site} \"zs{site} = {}\" {{ assumption }}\n        \
         have et{site} \"{et}\" {{ assumption }}\n        \
         unfold_at et{site} [pel_{c}_ensures_def]\n        \
         rewrite [ez{site}, pcat_def]\n        \
         symex [kregs_def, clob_def] >> {{ {next} }} }}",
        list_text(&zs)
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
    if let Some(w) = wcases(cx.out, &c, upd, &cx.writes) {
        std.push(w);
    }
    let x = cx.code[pc / 4].1.first().copied().unwrap_or(29);
    let mut text = format!(
        "{{ apply cs_callp \"{}\" \"{}\" \"{post}\" \"q + {}\" \"n\" \"{}\" \"{}\" \"q + {}\" \"{x}\"\n      >> {{ {zalt} | {cont} | {} }} }}",
        list_text(&ys),
        list_text(&ws),
        cx.size,
        cx.m,
        cx.z,
        pc + 4,
        std.join(" | ")
    );
    for (k, y, rest) in pulls.iter().rev() {
        text = format!("{{ apply cs_pull \"{k}\" \"{y}\" \"{rest}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def] }} | {{ simp [pdel_def] }} | {text} }} }}");
    }
    Ok(text)
}

fn wcases(out: &Path, c: &str, upd: &str, writes: &str) -> Option<String> {
    let face = std::fs::read_to_string(out.join(format!("{c}_face.thy"))).ok()?;
    let def = line(&face, &format!("define pel_{c}_writes ")).ok()?;
    let at = def.find("owned (")? + 7;
    let inner = &def[at..def.find(" (lens r)")?];
    let mut pairs = vec![];
    let mut rest = inner;
    while let Some(i) = rest.find(") ") {
        let mut it = rest[i + 2..].split(|ch: char| ch == ' ' || ch == ')');
        let (Some(k), Some(t)) = (it.next(), it.next()) else { break };
        if let Ok(k) = k.parse::<usize>() {
            pairs.push((k, t.to_string()));
        }
        rest = &rest[i + 2..];
    }
    let base = if inner.contains("(\\y. Dead)") { "Dead" } else { return None };
    let mut text = base.to_string();
    for (k, t) in &pairs {
        text = format!("if x = {k} then {t} else {}", if text.starts_with("if") { text.clone() } else { text.clone() });
    }
    let mut body = format!("have u \"({text}) = Unique\" {{ assumption }}; simp_at u []");
    for (k, _) in pairs.iter() {
        body = format!("cases \"x = {k}\" {{ simp_all []; auto }} {{ {body} }}");
    }
    Some(format!(
        "{{ intro1; take \"wq\"; simp_at wq [pickm_def, {writes}owned_def, lens_def, {upd}]; simp [feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; {body} }}"
    ))
}

fn use_lemma(_out: &Path, lemma: &str, c: &str, cs: &Shape, mine: &[Pt], order: &[usize]) -> Res<String> {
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
    let cont = format!("!{} v h1. pel_{c}_ensures {act}{outs}{vt}{vb} ==> stars ({}) U V (feet_d ({yt})) (feet_e ({yt})) h1 ==> (Q:num -> (num -> num) -> bool) v h1", ws.join(" "), list_text(&zs)).replace("!  v h1", "!v h1").replace("! v h1", "!v h1");
    let mut ex = vec![];
    for p in &cs.params {
        let j = cs.pieces.iter().position(|x| x.seq == *p).ok_or("sep: param")?;
        ex.push(format!("\"s{j}\""));
    }
    let names: Vec<String> = (0..eqs.len()).map(|i| format!("e{i}")).collect();
    let haves: String = eqs.iter().zip(&names).map(|(e, k)| format!("have {k} \"{e}\" {{ assumption }}\n  ")).collect();
    let apply_k = match nm {
        0 => "apply kq \"v\"".to_string(),
        1 => "apply kq \"w\" \"v\"".to_string(),
        _ => format!("apply kq {}", (0..nm).map(|i| format!("\"w {i}\"")).collect::<Vec<_>>().join(" ") + " \"v\""),
    };
    let lay = "holds_stars, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, afar_def";
    Ok(format!(
        "theorem {lemma}: !{} r U1 V1 h (Q:num -> (num -> num) -> bool). {} ==>\n  \
         holds (stars ({chain}) U V) h ==>\n  \
         (!q. feet_d ({chain}) q ==> U1 q /\\ V1 q) ==> (!q. feet_e ({chain}) q ==> U1 q) ==>\n  \
         {bounds} ==> pel_{c}_requires {act} ==>\n  \
         ({cont}) ==>\n  \
         pel_{c}_spec U1 V1 r h Q\n\
         proof\n  \
         intro\n  \
         have ho \"holds (stars ({hr}) U V) h\" {{ apply holds_lhs \"{hr}\" \"ws\"; rewrite [pcat_def]; assumption }}\n  \
         have hs \"holds (stars ({hr}) U1 V1) h\" {{ apply holds_sub \"{hr}\" \"ws\" \"U\" \"V\" >> {{ {{ rewrite [pcat_def]; assumption }} | {{ intro; rewrite [pcat_def]; assumption }} | {{ rewrite [pcat_def]; assumption }} }} }}\n  \
         {haves}have kq \"{cont}\" {{ assumption }}\n  \
         unfold_at ho [{lay}]\n  \
         unfold_at hs [{lay}]\n  \
         rewrite [pel_{c}_spec2_eq, pel_{c}_spec2_def, pel_{c}_layout_def, pel_{c}_pieces_def, pel_{c}_call_def, contract_def, contract_sq_def, contract_sqn_def, {lay}, {}]\n  \
         exists {}\n  \
         conjs >> {{ assumption | {{ simp [] }} | {{ intro; {apply_k} >> {{ assumption | {{ simp []; assumption }} | {{ conjs >> assumption }} | {{ rewrite [stars_iff, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, afar_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def]; conjs >> {{ assumption | simp [] | auto }} }} }} }} }}\n\
         qed\n\n",
        vars.join(" "),
        eqs.join(" ==> "),
        names.join(", "),
        ex.join(" ")
    ))
}

fn ccloser(n: &str, k: usize) -> String {
    let put = "repeat { apply abi_on_put { { simp [clob_def, sq_at_put_if, sq_len_put] } | { right; left; diffs; arith } } }";
    let abi: Vec<String> = (0..=k).map(|j| format!("{{ apply abi_start; {put}; {}apply abi_on_end }}", format!("apply abi_on_kregs; {put}; ").repeat(j))).collect();
    format!(
        "{{ intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n    \
         unfold_at st [stars_iff, all_ok_def, pok_def, reads_def, readq_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n    \
         unfold [fpost_def, mpc_def, regs_def, memory_def]\n    \
         conjs\n    \
         {{ simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put] }}\n    \
         {{ {} }}\n    \
         {{ apply_some cq >> {{ assumption | {{ apply rb }} | {{ intro; auto }} | {{ simp [UPDATE_def, kregs_def, clob_def] }} | {{ unfold [pel_{n}_ensures_def, sq_put_def]; simp [UPDATE_def, kregs_def, clob_def]; {{ auto | {{ diffs; auto }} }} }} }} }} }}",
        abi.join(" | ")
    )
}

pub fn caller(out: &Path, name: &str, printed: &str, old: &str) -> Res<String> {
    let code = instrs(printed, name)?;
    let Some(("Subsp", [bytes])) = code.first().map(|(o, a)| (o.as_str(), a.as_slice())) else { return Err("sep: no frame".into()) };
    let bytes = *bytes as usize;
    if bytes % 16 != 0 {
        return Err("sep: frame size".into());
    }
    let words = bytes / 8;
    let mut fr = "fr".to_string();
    let mut k = 1;
    while let Some(("Strx", [t, o])) = code.get(k).map(|(o, a)| (o.as_str(), a.as_slice())) {
        fr = format!("sq_put ({fr}) {} (r {t})", o / 8);
        k += 1;
    }
    let fr = fr.replacen("sq_put (fr)", "sq_put fr", 1);
    if code.iter().skip(k).any(|(o, _)| o == "Strx" || o == "Spadd" || o == "Subsp") {
        return Err("sep: stack slots other than the saved registers".into());
    }
    let ht = format!("theorem pel_{name}_contract: ");
    let at = old.find(&ht).ok_or("sep: no contract")?;
    let head = old[at..].split("\nproof").next().unwrap_or_default().to_string();
    let key = format!("meets f (q + pel_{name}_size) n ");
    let mz = head.split_once(&key).ok_or("sep: no callee contract")?.1;
    let mz = mz.split(" ==> meets f q ").next().unwrap_or_default();
    let mut toks = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for ch in mz.chars() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if ch == ' ' && depth == 0 {
            if !cur.is_empty() {
                toks.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        toks.push(cur);
    }
    let [m, z] = toks.as_slice() else { return Err("sep: callee contract".into()) };
    let callees: Vec<String> = z.split("pel_").skip(1).filter_map(|t| t.strip_suffix("_spec").or_else(|| t.split("_spec").next())).map(|t| t.trim_end_matches(|c: char| !c.is_alphanumeric() && c != '_').to_string()).collect();
    let writes: String = callees.iter().map(|c| format!("pel_{c}_writes_def, ")).collect();
    let s = shape(out, name)?;
    let list: Vec<Pt> = std::iter::once(Pt { kind: "Wmu".into(), base: "b + n".into(), len: words.to_string(), seq: fr, regs: None })
        .chain(s.pieces.iter().map(|p| Pt {
            kind: match (p.wide, p.mutable) {
                (true, true) => "Wmu",
                (true, false) => "Wro",
                (false, true) => "Mu",
                (false, false) => "Ro",
            }
            .into(),
            base: format!("r {}", p.base),
            len: format!("r {}", p.len),
            seq: p.seq.clone(),
            regs: Some((p.base, p.len)),
        }))
        .collect();
    let ncalls = code.iter().filter(|(o, _)| o == "Blr").count();
    let cx = Ctx {
        n: name,
        out,
        code,
        callees: callees.clone(),
        m: m.clone(),
        z: z.clone(),
        size: 0,
        sites: std::cell::Cell::new(1),
        close: ccloser(name, ncalls),
        writes,
        uses: std::cell::RefCell::new(String::new()),
    };
    let size = 4 * cx.code.len();
    let cx = Ctx { size, ..cx };
    let regs: Vec<Val> = (0..64).map(Val::Orig).collect();
    let alts = alts(&cx, 0, regs, list)?;
    let uses = cx.uses.borrow().clone();
    let body = build(out, name, printed, Some(Fr { words, bytes, head, m: m.clone(), z: z.clone(), alts }))?;
    Ok(format!("{uses}{body}"))
}
