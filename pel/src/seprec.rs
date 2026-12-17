use std::path::Path;

type Res<T> = Result<T, String>;

fn tok(text: &str, from: &str, to: &str) -> String {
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

fn cycle_of(head: &str) -> Vec<String> {
    let mut xs = vec![];
    for seg in head.split("(pel_").skip(1) {
        if let Some((x, _)) = seg.split_once("_specd d)") {
            if x.chars().all(|c| c.is_alphanumeric() || c == '_') && !xs.contains(&x.to_string()) {
                xs.push(x.to_string());
            }
        }
    }
    xs
}

fn block<'a>(text: &'a str, start: &str, end: &str) -> Res<&'a str> {
    let at = text.find(start).ok_or_else(|| format!("sep: no {start}"))?;
    let rest = &text[at..];
    let k = rest.find(end).ok_or_else(|| format!("sep: no end of {start}"))?;
    Ok(&rest[..k + end.len()])
}

fn dspec(out: &Path, name: &str, x: &str) -> Res<String> {
    let shape = std::fs::read_to_string(out.join(format!("{x}_shape.thy"))).map_err(|e| e.to_string())?;
    let def = block(&shape, &format!("define pel_{x}_spec2 "), ";\n")?;
    let eq = block(&shape, &format!("theorem pel_{x}_spec2_eq:"), "\nqed")?;
    let nm = format!("pel_{name}_{x}_dspec2");
    let def = def.replacen(&format!("define pel_{x}_spec2 "), &format!("define {nm} (d:num) "), 1);
    let def = tok(&def, &format!("pel_{x}_call"), &format!("pel_{x}_calld d"));
    let eq = eq.replacen(
        &format!("theorem pel_{x}_spec2_eq: !U V r h Q. pel_{x}_spec U V r h Q <=> pel_{x}_spec2 U V r h Q"),
        &format!("theorem {nm}_eq: !d U V r h Q. pel_{x}_specd d U V r h Q <=> {nm} d U V r h Q"),
        1,
    );
    if !eq.contains(&format!("{nm}_eq:")) {
        return Err(format!("sep: the product form of {x}"));
    }
    let eq = tok(&eq, &format!("pel_{x}_spec_def"), &format!("pel_{x}_specd_def"));
    let eq = tok(&eq, &format!("pel_{x}_spec2_def"), &format!("{nm}_def"));
    Ok(format!("{def}\n\n{eq}\n\n"))
}

fn bind_d(t: &str) -> String {
    match t.find(": !").and_then(|a| t[a..].find('.').map(|b| a + b)) {
        Some(k) => format!("{} d{}", &t[..k], &t[k..]),
        None => t.to_string(),
    }
}

fn redo(name: &str, cyc: &[String], text: &str) -> String {
    let mut starts: Vec<usize> = text.match_indices("theorem ").map(|(k, _)| k).filter(|k| *k == 0 || text[..*k].ends_with('\n')).collect();
    if starts.first() != Some(&0) {
        starts.insert(0, 0);
    }
    starts.push(text.len());
    let mut out = String::new();
    for w in starts.windows(2) {
        let mut t = text[w[0]..w[1]].to_string();
        let own = t.starts_with(&format!("theorem pel_{name}_contract:"));
        let callee = t.starts_with(&format!("theorem pel_{name}_use"));
        let tri = t.starts_with(&format!("theorem pel_{name}_tri:"));
        for x in cyc {
            t = tok(&t, &format!("pel_{x}_spec2_eq"), &format!("pel_{name}_{x}_dspec2_eq"));
            t = tok(&t, &format!("pel_{x}_spec2_def"), &format!("pel_{name}_{x}_dspec2_def"));
            t = tok(&t, &format!("pel_{x}_call_def"), &format!("pel_{x}_calld_def"));
            t = tok(&t, &format!("pel_{x}_requires_def"), &format!("pel_{x}_requiresd_def"));
            if callee || tri {
                t = tok(&t, &format!("pel_{x}_spec"), &format!("(pel_{x}_specd d)"));
            }
            if callee {
                t = tok(&t, &format!("pel_{x}_requires"), &format!("pel_{x}_requiresd d"));
            }
        }
        if tri || own {
            t = tok(&t, &format!("pel_{name}_requires"), &format!("pel_{name}_requiresd (1 + d)"));
        }
        if own {
            t = tok(&t, &format!("pel_{name}_spec"), &format!("(pel_{name}_specd (1 + d))"));
        }
        if callee && (t.contains("specd d") || t.contains("requiresd d")) {
            t = bind_d(&t);
        }
        if tri {
            t = t.replacen(&format!("theorem pel_{name}_tri: !"), &format!("theorem pel_{name}_tri: !d "), 1);
        }
        if own {
            t = t.replace(&format!("apply pel_{name}_tri >>"), &format!("apply pel_{name}_tri \"d\" >>"));
            t = t.replace("obtain \"?d. p = r ", "obtain \"?dw. p = r ").replace(" + d\" { exists \"DIFF p", " + dw\" { exists \"DIFF p").replace("\" \"d\"; simp [UPDATE_def]", "\" \"dw\"; simp [UPDATE_def]");
        }
        out += &t;
    }
    out
}

pub fn caller(out: &Path, name: &str, printed: &str, old: &str) -> Res<(String, crate::sepgen::Retries)> {
    let ht = format!("theorem pel_{name}_contract: ");
    let at = old.find(&ht).ok_or("sep: no contract")?;
    let head = old[at..].split("\nproof").next().unwrap_or_default().to_string();
    let own = format!("(pel_{name}_specd (1 + d))");
    if !head.starts_with(&format!("{ht}!d f q n.")) || !head.contains(&own) {
        return Err("sep: recursion without a measure".into());
    }
    let mut cyc = cycle_of(&head);
    if !cyc.contains(&name.to_string()) {
        cyc.push(name.to_string());
    }
    let mut plain = head.replacen(&format!("{ht}!d f q n."), &format!("{ht}!f q n."), 1).replace(&own, &format!("pel_{name}_spec"));
    for x in &cyc {
        plain = plain.replace(&format!("(pel_{x}_specd d)"), &format!("pel_{x}_spec"));
    }
    if plain.contains("specd") {
        return Err("sep: a callee contract at another depth".into());
    }
    let (text, mut retries) = crate::sepgen::caller(out, name, printed, &format!("{plain}\nproof"))?;
    let mut defs = String::new();
    for x in &cyc {
        defs += &dspec(out, name, x)?;
    }
    let tail = old[at..].split_once("\nqed\n").map(|(_, t)| t.trim_start()).unwrap_or_default().to_string();
    if !retries.rules.is_empty() {
        retries.rules = format!("{defs}{}", redo(name, &cyc, &retries.rules));
    }
    let name = name.to_string();
    let fix = move |t: String| {
        format!("{defs}{}\n\n{tail}", redo(&name, &cyc, &t.replacen(&plain, &head, 1)).trim_end())
    };
    Ok((fix(text), retries.map(fix)))
}

pub(crate) fn byte(start: &[crate::sepgen::Pt], a: &[u64], regs: &[crate::sepgen::Val]) -> crate::sepgen::Val {
    use crate::sepgen::Val;
    let (Some(Val::Orig(b)), Some(i)) = (regs.get(a[1] as usize), regs.get(a[2] as usize).and_then(|v| v.text())) else { return Val::Unk };
    match start.iter().find(|p| p.kind == "Ro" && p.base == format!("r {b}")) {
        Some(p) if !p.seq.contains(' ') => Val::T(format!("sq_at {} ({i})", p.seq)),
        _ => Val::Unk,
    }
}
