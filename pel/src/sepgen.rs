use crate::Res;
use std::path::Path;

pub fn chosen() -> bool {
    std::env::var("PEL_LOGIC").is_ok_and(|v| v == "sep")
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub mutable: bool,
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
    if body.contains("(Wro ") || body.contains("(Wmu ") {
        return Err("sep: word slices are not handled by the separation path yet".into());
    }
    let mut pieces = vec![];
    for (tag, mutable) in [("(Mu (r ", true), ("(Ro (r ", false)] {
        let mut rest = body;
        while let Some(at) = rest.find(tag) {
            let s = &rest[at + tag.len()..];
            let (base, s) = num_after(s).ok_or("sep: piece base")?;
            let s = s.strip_prefix(") (r ").ok_or("sep: piece length")?;
            let (len, s) = num_after(s).ok_or("sep: piece length")?;
            let s = s.strip_prefix(") ").ok_or("sep: piece seq")?;
            let seq: String = s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            pieces.push((at + body.len() - rest.len(), Piece { mutable, base, len, seq }));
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
    Ok(Shape { params, pieces, bounds, outs, value, body, actual, scalars })
}

fn piece_of(s: &Shape, base: usize) -> &Piece {
    s.pieces.iter().find(|p| p.base == base).expect("piece")
}

fn clauses(s: &Shape) -> String {
    s.outs
        .iter()
        .map(|(t, b)| {
            let p = piece_of(s, *b);
            format!("sq_len {t} = r {} /\\ (!i. i < r {} ==> h1 (r {} + i) = sq_at {t} i)", p.len, p.len, p.base)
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
    let v = if s.value { " v" } else { "" };
    let cl = match s.outs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", clauses(s)),
    };
    format!("(!{} v h1. {cl}pel_{name}_ensures {}{}{v} ==> G v h1)", ts.concat().trim_start(), actual_of(s, args), ts.concat())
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
    let s = shape(out, name)?;
    let cs = cuts(out, name, &s, printed)?;
    let params = s.params.join(" ");
    let typed: String = s.params.iter().map(|p| format!(" ({p}:seq)")).collect();
    let xs: Vec<String> = (0..s.params.len()).map(|k| format!("(x {k})")).collect();
    let bounds = match s.bounds.is_empty() {
        true => "T".to_string(),
        false => s.bounds.clone(),
    };
    let lens_p = lens(&s, &s.params);
    let lens_x = lens(&s, &xs);
    let post_p = post_of(name, &s, &s.params);
    let post_x = post_of(name, &s, &xs);
    let n = name;
    let close = closer(n, &s);
    let lt = loop_text(&cs, &close);
    let act = actual_of(&s, &s.params);
    let act_x = actual_of(&s, &xs);
    let tri = format!(
        "theorem pel_{n}_tri: !f q (r:num -> num) z c (U:num -> bool) (V:num -> bool) (G:num -> (num -> num) -> bool){typed}.\n  \
         installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> {lens_p} ==> {bounds} ==>\n  \
         pel_{n}_requires {act} ==>\n  \
         {post_p} ==>\n  \
         tri f (cst q r z c (stars (pel_{n}_pieces r {params}) U V)) (fpost r G)\n\
         proof\n  \
         intro\n  \
         have t \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at t [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         have rq \"pel_{n}_requires {act}\" {{ assumption }}\n  \
         unfold_at rq [pel_{n}_requires_def]\n  \
         have cq \"{post_p}\" {{ assumption }}\n  \
         rewrite [pel_{n}_pieces_def]\n  \
         {lt}symex >> {{ {close} }}\n\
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
    let v = if s.value { " v" } else { "" };
    let (cw, wv) = match s.outs.is_empty() {
        true => (format!("!v. pel_{n}_ensures {act}{v} ==> (!h1. G v h1)"), "\"v\"".to_string()),
        false => (format!("!w v. pel_{n}_ensures {act} {ensw}{v} ==> (!h1. {} ==> G v h1)", s.body), format!("\"{w}\" \"v\"")),
    };
    let contract = format!(
        "theorem pel_{n}_contract: !f q n. installed pel_{n}_code f q /\\ q + pel_{n}_size < WORD ==>\n  \
         meets f q n pel_{n}_writes pel_{n}_spec\n\
         proof\n  \
         intro\n  \
         apply tri_leaf \"f\" \"q\" \"n\" \"pel_{n}_writes\" \"pel_{n}_spec\" \"\\r x. pel_{n}_pieces r {xsj}\" \"\\r x G. {lens_x} /\\ {bounds} /\\ pel_{n}_requires {act_x} /\\ {post_x}\"\n  \
         {{ intro; apply pel_{n}_tri >> assumption }}\n  \
         {{ intro\n    \
         have sp \"pel_{n}_spec U V r h G\" {{ assumption }}\n    \
         unfold_at sp [pel_{n}_spec2_eq, pel_{n}_spec2_def, pel_{n}_layout_def, pel_{n}_call_def, contract_def, contract_sq_def, contract_sqn_def]\n    \
         have hl \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}\n    \
         have ln \"{lens_p}\" {{ have y \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}; unfold_at y [holds_stars, pel_{n}_pieces_def, all_ok_def, pok_def, spread_def]; conjs >> assumption }}\n    \
         have cw \"{cw}\" {{ assumption }}\n    \
         exists \"{x}\"\n    \
         simp []\n    \
         conjs >> {{ assumption | {{ intro; apply cw {wv} >> {{ assumption | {{ simp []; assumption }} | {{ intro; simp []; auto }} | auto }} }} }} }}\n  \
         {{ {feet} }}\n\
         qed\n",
        xsj = xs.join(" "),
    );
    let bytes = format!("theorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [pel_{n}_machine_def, pel_{n}_size_def] qed\n");
    Ok(format!("{tri}\n{bytes}\n{contract}"))
}

fn closer(n: &str, s: &Shape) -> String {
    let _ = s;
    format!(
        "{{ intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n    \
         unfold_at st [stars_iff, all_ok_def, pok_def, reads_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n    \
         unfold [fpost_def, mpc_def, regs_def, memory_def]\n    \
         conjs\n    \
         {{ simp [UPDATE_def] }}\n    \
         {{ repeat {{ apply abi_low {{ arith }} }}; {{ apply abi_same | assumption }} }}\n    \
         {{ apply_some cq >> {{ assumption | {{ intro; auto }} | {{ unfold [pel_{n}_ensures_def, sq_put_def]; simp [UPDATE_def]; {{ auto | {{ diffs; auto }} }} }} }} }} }} | \
         {{ repeat {{ apply abi_low {{ arith }} }}; {{ apply abi_same | assumption }} }} | arith | {{ diffs; arith }} | {{ simp [UPDATE_def, sq_put_def]; {{ assumption | arith | {{ diffs; arith }} | auto }} }}"
    )
}

fn feet(n: &str, s: &Shape, xs: &str) -> String {
    let mut alts = vec![];
    let mut ranges = vec![];
    for p in s.pieces.iter().filter(|p| p.mutable) {
        ranges.push(format!("(r {b} <= p /\\ p < r {b} + r {l})", b = p.base, l = p.len));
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
         cases w >> {{ {} }}",
        ranges.join(" \\/ "),
        alts.join(" | ")
    )
}
