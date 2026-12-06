use crate::Res;

pub struct Callee {
    pub name: String,
    pub event: bool,
    pub may: Option<(Vec<String>, String, String)>,
}

pub fn may_of(face: &str, name: &str) -> Option<(Vec<String>, String, String)> {
    let head = format!("define pel_{name}_may");
    let at = face.find(&head)? + head.len();
    let rest = &face[at..];
    let end = rest.find(" (t:elog)")?;
    let params: Vec<String> = rest[..end]
        .split(") (")
        .map(|p| p.trim().trim_start_matches('(').trim_end_matches(')').split(':').next().unwrap_or_default().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    let body = rest[rest.find("rd_ok ")? + 6..].to_string();
    let parts = tops(&body);
    Some((params, parts.first()?.clone(), parts.get(1)?.clone()))
}

fn tops(s: &str) -> Vec<String> {
    let mut out = vec![];
    let mut depth = 0i32;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' => {
                depth += 1;
                cur.push(c);
            }
            ')' => {
                depth -= 1;
                cur.push(c);
            }
            ' ' | '\n' if depth == 0 => {
                if !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            ';' if depth == 0 => break,
            _ => cur.push(c),
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn subst(text: &str, from: &[String], to: &[String]) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        match from.iter().position(|f| f == word) {
            Some(i) => out.push_str(&format!("({})", to[i])),
            None => out.push_str(word),
        }
        word.clear();
    };
    for c in text.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

fn once(s: &mut String, from: &str, to: &str) -> Res<()> {
    match s.find(from) {
        Some(i) => {
            s.replace_range(i..i + from.len(), to);
            Ok(())
        }
        None => Err(format!("the generated proof has no `{}`", from.lines().next().unwrap_or_default())),
    }
}

fn line_at(s: &str, start: &str) -> Option<(usize, usize)> {
    let i = s.find(start)?;
    let j = s[i..].find('\n').map(|j| i + j).unwrap_or(s.len());
    Some((i, j))
}

fn z3(z: &str, callees: &[Callee]) -> String {
    let mut out = z.replace("(pick ", "(pick2 ");
    for c in callees.iter().filter(|c| !c.event) {
        out = subst(&out, &[format!("pel_{}_spec", c.name)], &[format!("liftq pel_{}_spec", c.name)]);
    }
    out
}

fn ensures_app(body: &str, name: &str) -> Option<(usize, usize)> {
    let head = format!("pel_{name}_ensures ");
    let i = body.find(&head)?;
    let mut depth = 0i32;
    let b = body.as_bytes();
    let mut j = i;
    while j < b.len() {
        match b[j] {
            b'(' => depth += 1,
            b')' => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            b'/' if depth == 0 && body[j..].starts_with("/\\") => {
                j -= 1;
                break;
            }
            _ => {}
        }
        j += 1;
    }
    Some((i, j))
}

fn block_end(s: &str, start: usize) -> usize {
    let mut depth = 0i32;
    let mut quoted = false;
    for (i, c) in s[start..].char_indices() {
        match c {
            '"' => quoted = !quoted,
            '{' if !quoted => depth += 1,
            '}' if !quoted => {
                depth -= 1;
                if depth == 0 {
                    return start + i;
                }
            }
            _ => {}
        }
    }
    s.len()
}

fn spans(s: &str, count: usize, mark: &dyn Fn(usize) -> String) -> Vec<(usize, usize)> {
    (1..=count)
        .map(|n| match s.find(&mark(n)) {
            Some(i) => (i, block_end(s, i)),
            None => (0, 0),
        })
        .collect()
}

pub fn convert(text: &str, me: &str, own: (&str, &str), callees: &[Callee]) -> Res<String> {
    let mut s = text.to_string();
    let head = format!(
        "theorem pel_{me}_contract: !f q n. (!p. tame (f p)) /\\ installed pel_{me}_code f q /\\ q + pel_{me}_size < WORD /\\\n  meets f (q + pel_{me}_size) n "
    );
    let at = s.find(&head).ok_or("the generated proof has no contract")? + head.len();
    let tail = format!(" ==> meets f q (n + 96) pel_{me}_writes pel_{me}_spec");
    let end = at + s[at..].find(&tail).ok_or("the generated proof has an unusual contract")?;
    let mz = s[at..end].to_string();
    let parts = tops(&mz);
    let (m, z) = match parts.as_slice() {
        [m, z] => (m.clone(), z.clone()),
        _ => return Err("the generated proof has an unusual contract".into()),
    };
    let zz = z3(&z, callees);
    let start = s.find(&head).unwrap_or(0);
    s.replace_range(
        start..end + tail.len(),
        &format!(
            "theorem pel_{me}_contract: !m0 lo hi q n. installed pel_{me}_code (within lo hi (fetch m0)) q /\\ q + pel_{me}_size < WORD /\\\n  meets2 tlog (sys_conv lo hi m0) n {m} anyl {zz} (q + pel_{me}_size) ==> meets2 tlog (sys_conv lo hi m0) (n + 96) pel_{me}_writes anyl pel_{me}_spec q"
        ),
    );
    let (i, j) = line_at(&s, "  have ic \"installed ").ok_or("no ic")?;
    let line = s[i..j].replace(" f q\"", " (within lo hi (fetch m0)) q\"");
    s.replace_range(i..j, &line);
    let (i, j) = line_at(&s, "  have mz \"meets f (").ok_or("no mz")?;
    let mut line = s[i..j].to_string();
    while let Some(k) = line.find("meets f (") {
        let open = k + "meets f ".len();
        let close = open + tops(&line[open..]).first().map(|t| t.len()).unwrap_or(0);
        let x = line[open..close].to_string();
        let rest = format!(" n {m} {z}\"");
        if !line[close..].starts_with(&rest) {
            return Err("the generated proof has an unusual mz".into());
        }
        line.replace_range(k..close + rest.len(), &format!("meets2 tlog (sys_conv lo hi m0) n {m} anyl {zz} {x}\""));
    }
    s.replace_range(i..j, &line);
    let fd = format!("apply func_direct_g \"pel_{me}_frame\" \"");
    let i = s.find(&fd).ok_or("no func_direct_g")?;
    let k = i + fd.len() + s[i + fd.len()..].find('"').ok_or("fc")?;
    let fc = s[i + fd.len()..k].to_string();
    once(&mut s, &format!("{fd}{fc}\" \"f\" \"q\""), &format!("apply func_direct_t \"pel_{me}_frame\" \"{fc}\" \"lo\" \"hi\" \"m0\" \"q\""))?;
    once(&mut s, "  { simp }\n  { assumption }\n  { assumption }\n", "  { simp }\n  { assumption }\n")?;
    once(
        &mut s,
        &format!("  {{ intro1; intro1; intro1; intro1; intro1; intro\n    have sp \"pel_{me}_spec U V r h Q\" {{ assumption }}"),
        &format!("  {{ intro1; intro1; intro1; intro1; intro1; intro1; intro\n    have sp \"pel_{me}_spec U V r h t Q\" {{ assumption }}"),
    )?;
    once(
        &mut s,
        &format!(
            "  {{ intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro\n    have hs \"pel_{me}_spec (safe R r (n + 96)) (safe W r (n + 96)) r h Q\" {{ assumption }}\n    unfold_at hs [pel_{me}_spec_def, pel_{me}_call_def, contract_def, contract_sq_def, contract_sqn_def,"
        ),
        &format!(
            "  {{ apply pel_{me}_spec_log }}\n  {{ intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro1; intro\n    have hs \"pel_{me}_spec (safe R r (n + 96)) (safe W r (n + 96)) r h (elog_of t) Q\" {{ assumption }}\n    unfold_at hs [pel_{me}_spec_def, pel_{me}_call_def, contract_def, contract_sq_def, contract_sqn_def, contract_ev_def, contract_evn_def,"
        ),
    )?;
    let (k, n) = own;
    let bnd = format!("reads_only e /\\ ecount e <= {k} /\\ elen e <= {n}");
    for mark in ["    have cq \"!", "have cq0 \"!"] {
        let Some(i) = s.find(mark) else { continue };
        let b = i + mark.len();
        let dot = b + s[b..].find(". ").ok_or("cq")?;
        let binders = s[b..dot].to_string();
        let ens = format!("pel_{me}_ensures ");
        if !s[dot + 2..].starts_with(&ens) {
            return Err("the generated proof has an unusual cq".into());
        }
        let imp = dot + s[dot..].find(" ==>").ok_or("cq")?;
        let app = s[dot + 2..imp].to_string();
        s.replace_range(b..imp, &format!("e {binders}. {bnd} /\\ {app} (gread e)"));
    }
    s = s.replace("(Q:num -> (num -> num) -> bool) v h1)", "(Q:num -> (num -> num) -> elog -> bool) v h1 (eapp e (elog_of t)))");
    s = s.replace("intro; apply cq0 ", "intro; apply cq0 \"e\" ");
    let i = s.find("    obtain \"?u. reaches f R W (Mach ").ok_or("no obtain")?;
    let k = i + s[i..].find("      { have pc0").ok_or("no pc0")?;
    s.replace_range(i..k, &format!("    rewrite [pel_{me}_inner_size]\n"));
    let i = s.find("    obtain \"?k z1 c1 p1 h1. reaches f R W").ok_or("no obtain")?;
    let j = i + s[i..].find("\nqed").ok_or("no qed")?;
    let kept = s[..i].trim_end().to_string();
    s = format!("{kept} }}{}", &s[j..]);
    let call = format!("apply call_into \"pel_{me}_frame\" \"f\" \"R\" \"W\" \"n\" \"{m}\" \"{z}\" ");
    let mut sites: Vec<usize> = vec![];
    let mut from = 0;
    while let Some(i) = s[from..].find(&call) {
        sites.push(from + i);
        from += i + call.len();
    }
    let mut kinds: Vec<bool> = vec![];
    let mut out = String::new();
    let mut last = 0;
    let before = spans(&s, sites.len(), &|n| format!("{{ intro_as \"k{n}\" \"z{n}\" \"c{n}\" \"h{n}\" \"g{n}\"; intro\n"));
    for (n0, &at) in sites.iter().enumerate() {
        let n = n0 + 1;
        let next = sites.get(n0 + 1).copied().unwrap_or(s.len());
        let log = match (1..n).rev().find(|m| before[m - 1].0 < at && at < before[m - 1].1) {
            Some(m) => format!("lg{m}"),
            None => "t".to_string(),
        };
        let mut seg = s[at..next].to_string();
        let h = seg.find("\"$H\" \"").ok_or("no $H")? + 6;
        let g = h + seg[h..].find("\" \"$G\"").ok_or("no $G")?;
        let qf = seg[h..g].to_string();
        let body = qf.strip_prefix("\\g v h2. ").ok_or("qf")?.to_string();
        let callee = callees
            .iter()
            .filter_map(|c| body.find(&format!("pel_{}_ensures ", c.name)).map(|p| (p, c)))
            .min_by_key(|(p, _)| *p)
            .map(|(_, c)| c)
            .ok_or("the generated proof has a call with no ensures")?;
        let cn = &callee.name;
        let qf3 = if callee.event {
            let (b0, rest) = match body.strip_prefix('?') {
                Some(r) => {
                    let d = r.find(". ").ok_or("qf")?;
                    (format!("?{} e{n}. ", &r[..d]), r[d + 2..].to_string())
                }
                None => (format!("?e{n}. "), body.clone()),
            };
            let (ai, aj) = ensures_app(&rest, cn).ok_or("qf")?;
            let app = rest[ai..aj].to_string();
            let args = tops(&app[format!("pel_{cn}_ensures ").len()..]);
            let (params, kk, nn) = callee.may.clone().ok_or_else(|| format!("no may for {cn}"))?;
            let actual: Vec<String> = args.iter().take(params.len()).cloned().collect();
            let (kk, nn) = (subst(&kk, &params, &actual), subst(&nn, &params, &actual));
            format!(
                "\\g v h2 x. {b0}{}{app} (gread e{n}){} /\\ eapp e{n} (elog_of {log}) = x /\\ reads_only e{n} /\\ ecount e{n} <= {kk} /\\ elen e{n} <= {nn}",
                &rest[..ai],
                &rest[aj..]
            )
        } else {
            format!("\\g v h2 x. {body} /\\ eapp Enil (elog_of {log}) = x")
        };
        kinds.push(callee.event);
        let args_end = h - 6;
        let mid = seg[call.len()..args_end].to_string();
        seg.replace_range(
            0..g + "\" \"$G\"".len(),
            &format!("apply call_t \"pel_{me}_frame\" \"lo\" \"hi\" \"m0\" \"f\" \"R\" \"W\" \"n\" \"{m}\" \"{zz}\" {mid}\"$H\" \"{qf3}\""),
        );
        seg = seg.replace("apply pick_at \"", "apply pick2_at \"").replace("apply pick_first", "apply pick2_first");
        let un = format!("unfold [pel_{cn}_spec_def, pel_{cn}_call_def, ");
        let (ui, uj) = line_at(&seg, &un).ok_or("no spec unfold")?;
        if callee.event {
            let line = seg[ui..uj].replacen(&un, &format!("{un}contract_ev_def, contract_evn_def, "), 1);
            let ind = " ".repeat(seg[..ui].len() - seg[..ui].trim_end_matches(' ').len());
            seg.replace_range(
                ui..uj,
                &format!("{line}\n{ind}split {{ {{ exists \"{log}\"; simp [] }} | {{ unfold [evlog_def]; exists \"{log}\"; simp [] }} }}"),
            );
            for tail in ["; split >> { assumption | { intro; simp [] } | { intro; assumption } } }", "; conjs >> { assumption | { intro; simp [] } | { intro; assumption } } }"] {
                let mut from = 0;
                while let Some(p) = seg[from..].find(tail) {
                    let p = from + p;
                    let open = seg[..p].rfind("{ intro; exists ").ok_or("exists")?;
                    let wits = seg[open + "{ intro; exists ".len()..p].to_string();
                    let new = format!("{{ intro; exists {wits} \"e\"; conjs >> {{ assumption | {{ intro; simp [] }} | {{ intro; assumption }} | simp }} }}");
                    seg.replace_range(open..p + tail.len(), &new);
                    from = open + new.len();
                }
            }
        } else {
            seg.replace_range(ui..ui, &format!("unfold [liftq_def]; split {{ exists \"{log}\"; simp [] }}\n{}", " ".repeat(10)));
            seg = seg.replacen("| { intro; assumption } |", "| { intro; assumption } | { intro; split { assumption } { simp [eapp_def] } } | { intro; conjs >> { assumption | simp [eapp_def] } } |", 1);
        }
        let cont = format!("{{ intro_as \"k{n}\" \"z{n}\" \"c{n}\" \"h{n}\" \"g{n}\"; intro\n");
        let fact = match callee.event {
            true => format!("          have le{n} \"eapp e{n} (elog_of {log}) = elog_of lg{n}\" {{ assumption }}\n"),
            false => format!("          have lq{n} \"elog_of {log} = elog_of lg{n}\" {{ apply nil_step; assumption }}\n"),
        };
        once(&mut seg, &cont, &format!("{{ assumption }}\n      {{ intro_as \"k{n}\" \"z{n}\" \"c{n}\" \"h{n}\" \"g{n}\" \"lg{n}\"; intro\n{fact}"))?;
        if callee.event {
            let qh = format!("have qe{n} \"pel_{cn}_ensures ");
            let (qi, _) = line_at(&seg, &qh).ok_or("no qe")?;
            let si = qi + format!("have qe{n} \"").len();
            let se = si + seg[si..].find("\" {").ok_or("qe")?;
            let stmt = seg[si..se].to_string();
            let ind = " ".repeat(10);
            seg.replace_range(
                qi..se,
                &format!("have gq{n} \"{stmt} (gread e{n})\" {{ assumption }}\n{ind}unfold_at gq{n} [pel_{cn}_ensures_def, gread_len]\n{ind}have qe{n} \"{stmt} (gread e{n})"),
            );
        }
        out += &s[last..at];
        out += &seg;
        last = next;
    }
    out += &s[last..];
    s = out;
    let here = "apply reach_here; unfold [at_def];";
    let positions: Vec<usize> = s.match_indices(here).map(|(i, _)| i).collect();
    let after = spans(&s, sites.len(), &|n| format!("{{ intro_as \"k{n}\" \"z{n}\" \"c{n}\" \"h{n}\" \"g{n}\" \"lg{n}\"; intro\n"));
    let mut res = String::new();
    let mut pos = 0;
    for (idx, &p) in positions.iter().enumerate() {
        let lim = positions.get(idx + 1).copied().unwrap_or(s.len());
        res += &s[pos..p];
        let path: Vec<usize> = (1..=sites.len()).filter(|m| after[m - 1].0 < p && p < after[m - 1].1).collect();
        let events: Vec<usize> = path.iter().copied().filter(|j| kinds[j - 1]).collect();
        if events.is_empty() {
            return Err(format!("{me} may return before it reads; every return of a compiled function with events comes after a call that reads, for now"));
        }
        let comp = events.iter().skip(1).fold(format!("e{}", events[0]), |a, j| format!("(eapp e{j} {a})"));
        let comp = match events.len() {
            1 => comp,
            _ => comp[1..comp.len() - 1].to_string(),
        };
        let mut chain: Vec<String> = vec![];
        if events.len() > 1 {
            chain.push("eapp_assoc".into());
        }
        for &j in &path {
            chain.push(if kinds[j - 1] { format!("le{j}") } else { format!("lq{j}") });
        }
        let lastlog = format!("lg{}", path.last().copied().unwrap_or(0));
        let mut part = s[p..lim].to_string();
        part = part.replacen(here, "apply reach_here; apply evg_here; unfold [at_def];", 1);
        part = part.replacen("conjs >> { simp |", "conjs >> { simp | arith |", 1);
        let unf = format!(" >> {{ {{ unfold [pel_{me}_ensures_def];");
        let mut from = 0;
        while let Some(c) = part[from..].find("apply cq") {
            let c = from + c;
            let gt = c + part[c..].find(&unf).ok_or("the generated proof has an unusual exit")?;
            let args = part[c + "apply cq".len()..gt].to_string();
            let new = format!(
                "have lx \"elog_of {lastlog} = eapp ({comp}) (elog_of t)\" {{ rewrite [{}] }}; rewrite [lx]; apply cq \"{comp}\"{args} >> {{ {{ apply ro_app >> assumption }} | {{ rewrite [ecount_app]; arith }} | {{ rewrite [elen_app]; arith }} | {{ unfold [pel_{me}_ensures_def, gread_len, elen_app];",
                chain.join(", ")
            );
            part.replace_range(c..gt + unf.len(), &new);
            from = c + new.len();
        }
        res += &part;
        pos = lim;
    }
    res += &s[pos..];
    Ok(res)
}
