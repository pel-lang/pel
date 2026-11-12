use crate::lower::{signature, take_loops, take_stops, Place};
use crate::modular::{declared, given, leaf, perms_of, post, unfolds};
use crate::syntax::Item;
use crate::Res;

pub fn supported(face: &[Item], items: &[Item], known: &[Item]) -> bool {
    let _ = take_loops();
    let ok = leaf(face, items, known).is_ok();
    let _ = take_loops();
    ok
}

pub fn code(face: &[Item], items: &[Item], known: &[Item]) -> Res<String> {
    let f = declared(face)?;
    let name = format!("pel_{}", f.name);
    let text = leaf(face, items, known)?;
    let _ = take_loops();
    let installed = format!("theorem {name}_installed");
    let blocks: Vec<&str> = text
        .split("\n\n")
        .filter(|b| {
            let t = b.trim_start();
            !t.starts_with("theorem") || t.starts_with(&installed)
        })
        .collect();
    Ok(format!("{}\n\nprint {name}_code;\n{}", blocks.join("\n\n"), marked(&name, "com", &blocks)))
}

pub(crate) fn marked(name: &str, kind: &str, blocks: &[&str]) -> String {
    let com = blocks.iter().find(|b| b.trim_start().starts_with(&format!("define {name}_{kind} ")));
    let eval = blocks.iter().find(|b| b.trim_start().starts_with(&format!("evaluate {name}_code ")));
    let (Some(com), Some(eval)) = (com, eval) else { return String::new() };
    let (preds, text) = asserts(com);
    if preds.is_empty() {
        return String::new();
    }
    let rename = |t: &str| {
        let t = ident_replace(t, &format!("{name}_{kind}"), &format!("{name}_m{kind}"));
        let t = ident_replace(&t, &format!("{name}_{kind}_def"), &format!("{name}_m{kind}_def"));
        let t = ident_replace(&t, &format!("{name}_code"), &format!("{name}_marked"));
        ident_replace(&t, &format!("{name}_compiled"), &format!("{name}_markedc"))
    };
    format!("\n{}\n\n{}\n\nprint {name}_marked;\n", rename(&text), rename(eval))
}

const MARK: usize = 64000;

fn asserts(com: &str) -> (Vec<String>, String) {
    let open = "(Assert (\\s l a. ";
    let (mut preds, mut out, mut rest) = (vec![], String::new(), com);
    while let Some(i) = rest.find(open) {
        out += &rest[..i];
        let inner = &rest[i + open.len()..];
        let mut depth = 0usize;
        let mut end = inner.len();
        for (j, ch) in inner.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = j;
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        out += &format!("(Assign 9 (Lit {}))", MARK + preds.len());
        preds.push(inner[..end].to_string());
        rest = inner.get(end + 2..).unwrap_or("");
    }
    (preds, out + rest)
}

pub(crate) type Marks = (Vec<(usize, String, u32)>, Vec<u32>, Vec<u32>);

pub(crate) fn marks(name: &str, kind: &str, text: &str, printed: &str) -> Res<(String, Marks)> {
    let lines = crate::lower::take_lines();
    let of = |k: char| -> Vec<u32> { lines.iter().filter(|l| l.0 == k).map(|l| l.1).collect() };
    let (asserted, loops, calls) = (of('a'), of('l'), of('c'));
    let tag = format!("print {name}_marked");
    let main: String = printed.lines().filter(|l| !l.starts_with(&tag)).collect::<Vec<_>>().join("\n");
    let com = text.split("\n\n").find(|b| b.trim_start().starts_with(&format!("define {name}_{kind} "))).unwrap_or("");
    let (preds, _) = asserts(com);
    if preds.is_empty() {
        return Ok((main, (vec![], loops, calls)));
    }
    let known = asserted.len() == preds.len();
    let line = printed.lines().find(|l| l.starts_with(&tag)).ok_or("direct: the marked code is missing")?;
    let list: Vec<&str> = line.split("Cons ").skip(1).collect();
    let mut out = vec![];
    for (j, p) in preds.into_iter().enumerate() {
        let key = format!("(Movz 10 {})", MARK + j);
        if main.contains(&key) {
            return Err("direct: the code uses a marker number".into());
        }
        let at = list.iter().position(|i| i.trim().starts_with(&key)).ok_or("direct: an assert marker is missing")?;
        out.push((4 * (at - 2 * j), p, if known { self::nth(&lines, j) } else { 0 }));
    }
    if list.len() != main.split("Cons ").count() - 1 + 2 * out.len() {
        return Err("direct: the marked code has an unexpected size".into());
    }
    Ok((main, (out, loops, calls)))
}

fn nth(lines: &[(char, u32)], j: usize) -> u32 {
    lines.iter().filter(|l| l.0 == 'a').nth(j).map(|l| l.1).unwrap_or(0)
}

pub(crate) fn ident_replace(text: &str, from: &str, to: &str) -> String {
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(from) {
        let before = rest[..i].chars().last().or(out.chars().last());
        let after = rest[i + from.len()..].chars().next();
        out += &rest[..i];
        if before.is_some_and(word) || after.is_some_and(word) {
            out += from;
        } else {
            out += to;
        }
        rest = &rest[i + from.len()..];
    }
    out + rest
}

pub(crate) fn reads(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("((a ") {
        out += &rest[..i];
        let after = &rest[i + 4..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        let tail = &after[digits.len()..];
        if digits.is_empty() || !tail.starts_with(") ") {
            out += "((a ";
            rest = after;
            continue;
        }
        let body = &tail[2..];
        let mut depth = 0usize;
        let mut end = None;
        for (j, ch) in body.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' if depth == 0 => {
                    end = Some(j);
                    break;
                }
                ')' => depth -= 1,
                _ => {}
            }
        }
        let Some(end) = end else {
            out += "((a ";
            rest = after;
            continue;
        };
        out += &format!("(h1 (r {digits} + {}))", reads(&body[..end]));
        rest = &body[end + 1..];
    }
    out + rest
}

struct Layout {
    heads: Vec<usize>,
    size: usize,
}

fn layout(printed: &str) -> Res<Layout> {
    let instrs: Vec<&str> = printed.split("Cons ").skip(1).collect();
    let mut loops = vec![];
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(rest) = ins.strip_prefix("(Branch ") {
            let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
            let off: u128 = digits.parse().map_err(|_| "direct: a branch offset")?;
            if off >= 1 << 63 {
                let back = (1u128 << 64) - off;
                let head = (4 * i as u128).checked_sub(back).ok_or("direct: a jump before the code")? as usize;
                loops.push((head, 4 * i));
            }
        }
    }
    loops.sort();
    let mut heads: Vec<usize> = loops.iter().map(|l| l.0).collect();
    heads.dedup();
    Ok(Layout { heads, size: 4 * instrs.len() })
}

pub fn proof(face: &[Item], items: &[Item], known: &[Item], printed: &str) -> Res<String> {
    let f = declared(face)?;
    let g = signature(f)?;
    let name = format!("pel_{}", f.name);
    let _ = take_loops();
    let _ = take_stops();
    let _ = crate::lower::take_lines();
    let text = leaf(face, items, known)?;
    let loops = take_loops();
    let stops = take_stops();
    let (main, marks) = marks(&name, "com", &text, printed)?;
    let printed = main.as_str();
    let Layout { heads, size } = layout(printed)?;
    if loops.len() != heads.len() {
        return Err(format!("direct: {} loops in the source and {} in the code", loops.len(), heads.len()));
    }
    let specs = unfolds(&[known, face, items]);
    let defs = |extra: &str| format!("[{}]", format!("{specs}diff_cancel, diff_cancel2, {extra}").trim_end_matches([',', ' ']));
    let (_, spec_facts, actual) = given(f, &g);
    let actual = actual.join(" ");
    let mut vars = String::new();
    let mut hyp = vec![
        format!("installed {name}_code f q"),
        format!("q + {size} < WORD"),
        "(!y. r y < WORD)".to_string(),
        "(!p. h p < 256)".to_string(),
    ];
    let mut slots = vec![];
    let mut shared = vec![];
    let mut unique = None;
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(n, _) | Place::Unique(n, _) => {
                let m = n + 1;
                vars += &format!(" (v_{x}:num -> num)");
                hyp.push(format!("r {n} + r {m} < WORD"));
                hyp.push(format!("(!i. i < r {m} ==> R (r {n} + i) /\\ h (r {n} + i) = v_{x} i)"));
                slots.push(format!("k {n} = r {n} /\\ k {m} = r {m}"));
                match &g.before[x] {
                    Place::Unique(..) => {
                        hyp.push(format!("(!i. i < r {m} ==> W (r {n} + i))"));
                        unique = Some((*n, x.clone()));
                    }
                    _ => shared.push((*n, x.clone())),
                }
            }
            Place::Param(n) => slots.push(format!("k {n} = r {n}")),
            _ => {}
        }
    }
    hyp.extend(spec_facts.iter().filter(|t| !t.starts_with("reads") && !t.contains(" V (")).cloned());
    hyp.push(format!("{name}_requires {actual}"));
    let hyp = hyp.join(" /\\\n  ");
    let frame = match &unique {
        Some((n, _)) => format!("(!p. ~(r {n} <= p /\\ p < r {n} + r {}) ==> h1 p = h p)", n + 1),
        None => "(!p. h1 p = h p)".to_string(),
    };
    let written = unique.as_ref().map(|(n, _)| format!(" (\\i. h1 (r {n} + i))")).unwrap_or_default();
    let ens = post(f, &format!("{actual}{written}"), "(k 0)")?;
    let mut rets: Vec<Option<String>> = vec![];
    for (_, _, r) in &loops {
        rets.push(match r {
            Some((d, v)) => Some(format!("k {d} = 1 /\\ {}", post(f, &format!("{actual}{written}"), &format!("(k {v})"))?)),
            None => None,
        });
    }
    let fin_body = format!("p1 = r 30 /\\ (!y. 16 <= y ==> k y = r y) /\\ {frame} /\\ {ens}");
    let fin = format!("(\\k z1 c1 p1 h1. {fin_body})");
    let disj = |preds: &[String], u: &str| -> String {
        preds.iter().map(|p| format!("at {u} {p}")).collect::<Vec<_>>().join(" \\/ ")
    };
    let opens = format!(
        "  have t \"installed {name}_code f q\" {{ assumption }}\n  \
         unfold_at t [{name}_code_def, installed_def, add_assoc]\n  \
         have rq \"{name}_requires {actual}\" {{ assumption }}\n  \
         unfold_at rq [{name}_requires_def]\n"
    );
    let names: String = f
        .params
        .iter()
        .filter(|(x, _)| matches!(g.before[x], Place::Slice(..) | Place::Unique(..)))
        .map(|(x, _)| format!(" \"v_{x}\""))
        .collect();
    let given_all = format!("\"f\" \"R\" \"W\" \"q\" \"r\" \"z\" \"c\" \"h\"{names}");
    let binders = 6 + f.params.iter().filter(|(x, _)| matches!(g.before[x], Place::Slice(..) | Place::Unique(..))).count() + 1;
    let mut frame_reads = String::new();
    for (n, x) in &shared {
        let m = n + 1;
        frame_reads += &match &unique {
            Some((u, _)) => format!(
                "  have rd_{x} \"!i. i < r {m} ==> h1 (r {n} + i) = v_{x} i\"\n    \
                 {{ apply frame_read \"h1\" \"h\" \"r {u}\" \"r {}\" \"r {n}\" \"r {m}\" \"v_{x}\" >> {{ assumption | {{ intro; auto }} | auto }} }}\n",
                u + 1
            ),
            None => format!("  have rd_{x} \"!i. i < r {m} ==> h1 (r {n} + i) = v_{x} i\" {{ intro; auto }}\n"),
        };
    }
    let shows = format!("unfold [{specs}diff_cancel]; conjs >> {{ assumption | arith | {{ simp [diff_cancel, diff_cancel2]; assumption }} }}");
    let ens_tac = format!(
        "{{ {{ focus [pre, inv, rd]; auto 300 {e} }} | auto {} | {{ antisym; simp_all [diff_cancel2]; unfold [{name}_ensures_def]; \
         conjs >> {{ assumption | arith | {{ intro; auto }} | {{ right; {shows} }} | {{ intro; {shows} }} | {{ left; conjs >> {{ assumption | arith | auto {} }} }} | {{ focus [pre, inv, rd]; auto 300 {} }} | auto {} }} }} }}",
        defs(&format!("{name}_ensures_def")),
        defs(""),
        defs(""),
        defs(""),
        e = defs(&format!("{name}_ensures_def"))
    );
    let mut out = String::new();
    let d = defs("");
    let au = format!("{{ {{ focus [pre, inv, rd]; auto 300 {d} }} | auto 300 {d} }}");
    let alts = format!(
        "{{ repeat {{ apply upd_low {{ arith }} }}; assumption }} | {{ apply upd_inside >> {{ assumption | arith }} }} | \
         {{ apply done_lt0; arith }} | {{ simp [update_at]; apply done_lt0; arith }} | \
         {{ apply done_lt1 >> {{ arith | {{ apply diff_down; arith }} }} }} | {{ simp [update_at]; apply done_lt1 >> {{ arith | {{ apply diff_down; arith }} }} }} | \
         {{ apply_pred upd_pred0 >> {{ assumption | {au} }} }} | {{ apply_upd upd_out >> {{ {{ intro; arith }} | assumption | {au} }} }} | \
         {{ apply_upd upd_any >> {au} }} | {{ apply diff_down; arith }} | arith | assumption | \
         {{ apply all_next0 >> {{ assumption | {au} }} }} | {au}"
    );
    let backs: Vec<String> = rets
        .iter()
        .map(|r| match r {
            Some(_) => format!(
                "{{ left; conjs >> {{ {alts} }} }} | {{ right; conjs >> {{ assumption | arith | {ens_tac} }} }} | \
                 {{ focus [pre, inv, rd]; unfold [{name}_ensures_def]; auto 300 {d} }} | {alts}"
            ),
            None => alts.clone(),
        })
        .collect();
    let leaf = crate::caller::Leaf {
        ens: ens_tac.clone(),
        backs,
        frame: ident_replace(&frame, "h1", "@H@"),
        written: ident_replace(&written, "h1", "@H@"),
        actual: actual.clone(),
    };
    let pro = crate::caller::leaf_run(f, &g, &name, printed, d.trim_start_matches('[').trim_end_matches(']'), leaf, &fin, &loops, &stops, marks)?;
    let preds0 = vec![fin.clone()];
    out += &format!(
        "theorem {name}_pro: !f R W q (r:num -> num) z c h{vars}.\n  {hyp} ==>\n  \
         ?u. reaches f R W (Mach r z c q h) u /\\ ({})\nproof\n  {}\n  intro_role pre\n{opens}{pro}\nqed\n\n",
        disj(&preds0, "u"),
        vec!["intro1"; binders + 1].join("; ")
    );
    let chain = |start: &str, preds: &[String], first: usize| -> String {
        let mut text = format!("{{ exists \"u\"; split >> assumption }}");
        let mut opened = String::new();
        let mut closing = String::new();
        let mut parts = vec![];
        for (j, p) in preds.iter().enumerate().skip(1) {
            let k = first + j - 1;
            parts.push(format!(
                "cases \"at u {p}\"\n      {{ obtain \"?w. reaches f R W u w /\\ at w {fin}\" {{ apply loop{k}; assumption }}\n        \
                 exists \"w\"; split {{ apply reaches_trans \"f\" \"R\" \"W\" \"{start}\" \"u\" >> assumption }} {{ assumption }} }}"
            ));
        }
        for p in parts {
            opened += &format!("\n      {{ {p}");
            closing += " }";
        }
        let _ = &mut text;
        format!("cases \"at u {fin}\"\n      {text}{opened}\n      {{ meson }}{closing}")
    };
    let runs = String::new();
    out += &format!(
        "theorem {name}_runs: !f R W q (r:num -> num) z c h{vars}.\n  {hyp} ==>\n  \
         ?k z1 c1 p1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 p1 h1) /\\ {fin_body}\n\
         proof\n  intro\n{runs}  \
         obtain \"?u. reaches f R W (Mach r z c q h) u /\\ ({})\" {{ apply {name}_pro {given_all} >> assumption }}\n  \
         have all \"?w. reaches f R W (Mach r z c q h) w /\\ at w {fin}\"\n    {{ {} }}\n  \
         obtain \"?w. reaches f R W (Mach r z c q h) w /\\ at w {fin}\" {{ assumption }}\n  \
         apply at_reach \"f\" \"R\" \"W\" \"Mach r z c q h\" \"w\" >> assumption\nqed\n\n",
        disj(&preds0, "u"),
        chain("Mach r z c q h", &preds0, 0)
    );
    let qt = "(Q:num -> (num -> num) -> bool)";
    let (cq, use_q, frame_proof) = match &unique {
        Some((n, x)) => {
            let m = n + 1;
            let perms = perms_of(&g);
            let _ = x;
            (
                format!(
                    "!w v. {} ==> (!h1. (!i. i < r {m} ==> h1 (r {n} + i) = w i) ==> {qt} v h1)",
                    post(f, &format!("{actual} w"), "v")?
                ),
                format!("apply cq \"\\i. h1 (r {n} + i)\" >> {{ assumption | {{ intro; simp [] }} }}"),
                format!(
                    "{{ intro1; intro\n        have nw \"~(r {n} <= p /\\ p < r {n} + r {m})\"\n          \
                     {{ intro\n            have ow \"{name}_writes r p\"\n              \
                     {{ unfold [{name}_writes_def]; apply owned_take \"{perms}\" \"lens r\" \"r\" \"{n}\" \"p\" >> \
                     {{ simp [UPDATE_def] | {{ simp [lens_def]; arith }} | arith }} }}\n            absurd }}\n        auto }}"
                ),
            )
        }
        None => (
            format!("!v. {} ==> (!h1. {qt} v h1)", post(f, &actual, "v")?),
            "apply cq >> assumption".to_string(),
            "{ intro1; intro; auto }".to_string(),
        ),
    };
    out += &format!(
        "theorem {name}_bytes: blen {name}_machine = {name}_size\nproof simp [{name}_machine_def, {name}_size_def] qed\n\n\
         theorem {name}_contract: !f q n. installed {name}_code f q /\\ q + {name}_size < WORD ==>\n  \
         meets f q n {name}_writes {name}_spec\nproof\n  intro\n  \
         have sz \"q + {size} < WORD\" {{ have a \"q + {name}_size < WORD\" {{ assumption }}; unfold_at a [{name}_size_def]; assumption }}\n  \
         unfold [meets_def]\n  intro\n  \
         have fn \"fine r h\" {{ assumption }}\n  unfold_at fn [fine_def]\n  \
         have sp \"{name}_spec (safe R r n) (safe W r n) r h Q\" {{ assumption }}\n  \
         unfold_at sp [{name}_spec_def, {name}_call_def, contract_def, contract2_def, reads_def, safe_def]\n  \
         have cq \"{cq}\" {{ assumption }}\n  \
         obtain \"?k z1 c1 p1 h1. reaches f R W (Mach r z c q h) (Mach k z1 c1 p1 h1) /\\ {fin_body}\"\n    \
         {{ apply {name}_runs {given_all} >> {{ assumption | auto }} }}\n  \
         exists \"k\" \"z1\" \"c1\" \"h1\"\n  \
         have pe \"p1 = r 30\" {{ assumption }}\n  \
         conjs >> {{ {{ have e \"r 30 = p1\" {{ rewrite [pe] }}; rewrite [e]; assumption }}\n    \
         | {{ {use_q} }}\n    | {{ unfold [abi_def]; intro1; intro; auto }}\n    | {frame_proof} }}\nqed\n"
    );
    Ok(out)
}
