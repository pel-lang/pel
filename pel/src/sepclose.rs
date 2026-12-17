pub(super) fn points(n: &str) -> String {
    let byte = "{ intro; { alike_num | { apply transfer_byte { assumption }; alike_num } } }";
    let outside = "{ repeat { apply transfer_other { arith } }; simp [] }";
    let gap = "{ repeat { apply transfer_gap { arith } }; simp [] }";
    format!(
        "{{ unfold [pel_{n}_ensures_def, diff_cancel]; simp [UPDATE_def, sq_at_put_if, sq_len_put]; \
         conjs >> {{ assumption | arith | {{ intro; repeat {{ apply transfer_point {{ arith }} {{ arith }} {byte}; intro }}; arith }} | \
         {{ intro; repeat {{ apply transfer_equal {{ arith }} {byte}; intro }}; arith }} | \
         {{ intro1; intro1; take \"gap\"; cases gap >> {{ {outside} | {gap} }} }} | \
         {{ intro; {{ {outside} | {gap} }} }} }} }} | "
    )
}

pub fn ens(n: &str, sp: &str, upd: &str) -> String {
    let defs = sp.trim_end().trim_end_matches(',').trim();
    let ad = match defs.is_empty() {
        true => String::new(),
        false => format!(" [{defs}]"),
    };
    let folded = format!("{{ unfold [pel_{n}_ensures_def, diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ focus [h]; auto [sq_at_put_if] }} }} }} | ");
    let updates = if crate::lower::COMPACT_UPDATES.load(std::sync::atomic::Ordering::Relaxed) {
        format!("{{ unfold [pel_{n}_ensures_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ ifs >> {{ simp | arith | alike_num }} }} }} }} | ")
    } else {
        String::new()
    };
    let more = witness(&format!(" [{sp}pel_{n}_ensures_def]"));
    format!(
        "{{ unfold [pel_{n}_ensures_def]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ intro1; {{ assumption | {{ simp_all []; assumption }} }} }} }} }} | \
         {updates}{folded}{{ unfold [pel_{n}_ensures_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ intro; arith }} | {{ diffs; arith }} | {{ wordsr []; {{ arith | {{ diffs; arith }} }} }} | {{ intro; ifs; {{ assumption | arith | {{ seqs; {{ assumption | arith | simp [] }} }} | {{ focus [h]; auto{ad} }} }} }} | {{ focus [h]; auto{ad} }} | {more} }} }} | \
         {{ unfold [pel_{n}_ensures_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; words []; {{ auto | {{ diffs; auto }} }} }} | \
         {{ unfold [pel_{n}_ensures_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; {{ auto | {{ diffs; auto }} }} }} | \
         {{ unfold [pel_{n}_ensures_def, {sp}sq_put_def]; simp [{upd}]; {{ auto | {{ diffs; auto }} }} }} | \
         {} | \
         {{ substs; simp [{upd}, sq_at_put_if, sq_len_put]; unfold [pel_{n}_ensures_def, {sp}diff_cancel]; conjs >> {{ assumption | arith | {{ intro; brief {{ auto [sq_at_put_if, sq_len_put] }} }} }} }}",
        opened(n, sp, upd)
    )
}

pub fn words(act: &str, regs: &[usize]) -> String {
    let mut ks: Vec<usize> = regs.to_vec();
    let mut rest = act;
    while let Some(i) = rest.find("(r ") {
        let d: String = rest[i + 3..].chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(k) = d.parse::<usize>() {
            ks.push(k);
        }
        rest = &rest[i + 3..];
    }
    ks.sort();
    ks.dedup();
    let haves: String = ks.iter().map(|k| format!("have rw{k} \"r {k} < WORD\" {{ apply rw }}\n  ")).collect();
    format!("apply cs_words; take \"rw\"\n  {haves}")
}

pub fn cond(n: &str, sp: &str, upd: &str) -> String {
    let x = format!("{{ assumption | arith | {{ diffs; arith }} | {{ wordsr []; {{ arith | {{ diffs; arith }} }} }} | {{ intro; ifs; {{ assumption | arith | {{ seqs; {{ assumption | arith | simp [] }} }} | {{ focus [h]; auto [{sp}pel_{n}_ensures_def] }} }} }} | {{ focus [h]; auto [{sp}pel_{n}_ensures_def] }} | {} }}", witness(&format!(" [{sp}pel_{n}_ensures_def]")));
    format!("{{ simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {x} }} | {{ conjs >> {x} }}")
}

fn asserts(com: &str) -> Vec<String> {
    let open = "(Assert (\\s l a. ";
    let mut out = vec![];
    let mut rest = com;
    while let Some(i) = rest.find(open) {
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
        out.push(inner[..end].to_string());
        rest = &inner[end..];
    }
    out
}

pub fn facts(out: &std::path::Path, name: &str, scalars: &[(String, String)], sp: &str) -> String {
    let Some(com) = [format!("{name}_code.thy"), format!("{name}_draft.thy")]
        .iter()
        .find_map(|f| std::fs::read_to_string(out.join(f)).ok().filter(|t| t.contains(&format!("define pel_{name}_com "))))
    else {
        return String::new();
    };
    let start = com.find(&format!("define pel_{name}_com ")).unwrap_or(0);
    let end = com[start..].find("\n\n").map(|e| start + e).unwrap_or(com.len());
    let defs = sp.trim_end().trim_end_matches(',').trim();
    let mut tries = vec![];
    for l in crate::lower::lemmas_called(name) {
        match l.strip_prefix('=') {
            Some(d) => tries.push(format!("{{ simp [spec_{d}_def] }} | {{ unfold [spec_{d}_def]; decide }}")),
            None => tries.push(format!("{{ apply lemma_{l} }} | {{ intro; apply lemma_{l} >> {{ assumption | arith | {{ simp [] }} }} }}")),
        }
    }
    let lemmas = tries.iter().map(|t| format!("{t} | ")).collect::<String>();
    let mut text = String::new();
    for (k, p) in asserts(&com[start..end]).iter().enumerate() {
        if ["(s ", "(l ", "(a "].iter().any(|v| p.contains(v)) {
            continue;
        }
        let mut p = p.clone();
        for (n, a) in scalars {
            p = crate::direct::ident_replace(&p, n, &format!("({a})"));
        }
        text += &format!("have hf{k} \"{p}\" {{ conjs >> {{ {{ simp [] }} | arith | {lemmas}close | decide | {{ focus [h]; auto [{defs}] }} }} }}\n  ");
    }
    text
}

pub fn dead(writes: &str, upd: &str) -> String {
    format!("{{ intro1; take \"wq\"; simp_at wq [pickm_def, {writes}owned_def, lens_def, {upd}] }}")
}

pub fn select(i: usize, m: usize, inner: &str, upd: &str) -> String {
    match (m, i) {
        (1, _) => inner.to_string(),
        (_, 0) => format!("left; split {{ simp [{upd}] }} {{ {inner} }}"),
        _ => format!("right; split {{ simp [{upd}] }} {{ {} }}", select(i - 1, m - 1, inner, upd)),
    }
}

pub fn loop_words(text: &str) -> String {
    let mut ks: Vec<usize> = vec![];
    let mut rest = text;
    while let Some(i) = rest.find("r1 ") {
        let d: String = rest[i + 3..].chars().take_while(|c| c.is_ascii_digit()).collect();
        if let Ok(k) = d.parse::<usize>() {
            if k != 30 && k != 31 {
                ks.push(k);
            }
        }
        rest = &rest[i + 3..];
    }
    ks.sort();
    ks.dedup();
    let haves: String = ks.iter().map(|k| format!("have lw{k} \"r1 {k} < WORD\" {{ apply lw }}\n    ")).collect();
    format!("apply cs_words; take \"lw\"\n    {haves}")
}

pub fn spec_copy(out: &std::path::Path, c: &str, et: &str, site: usize, sp: &str) -> String {
    let face = std::fs::read_to_string(out.join(format!("{c}_face.thy"))).unwrap_or_default();
    let def = face.split("\n\n").find(|d| d.starts_with(&format!("define pel_{c}_ensures "))).unwrap_or("");
    let mut names: Vec<String> = def.split("(spec_").skip(1).map(|t| format!("spec_{}_def", t.split(|ch: char| !ch.is_alphanumeric() && ch != '_').next().unwrap_or(""))).filter(|d| sp.contains(d.as_str())).collect();
    names.sort();
    names.dedup();
    if names.is_empty() {
        return String::new();
    }
    format!("have eu{site} \"{et}\" {{ assumption }}\n        unfold_at eu{site} [pel_{c}_ensures_def, {}]\n        ", names.join(", "))
}

pub fn witness(ad: &str) -> String {
    format!("exreads | {{ ifs; {{ assumption | arith | exreads }} }} | {{ prune; {{ assumption | arith | {{ diffs; arith }} | exreads | {{ ifs; {{ assumption | arith | exreads }} }} | {{ focus [h]; auto{ad} }} }} }}")
}

pub fn post(n: &str, sp: &str) -> String {
    let defs = sp.trim_end().trim_end_matches(',').trim();
    let ad = match defs.is_empty() {
        true => String::new(),
        false => format!(" [{defs}]"),
    };
    format!("{{ simp [UPDATE_def, sq_put_def]; unfold [pel_{n}_ensures_def, {sp}diff_cancel]; simp [sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} | {} | {{ focus [h]; auto{ad} }} }} }}", witness(&format!(" [{sp}pel_{n}_ensures_def]")))
}

pub fn opened(n: &str, sp: &str, upd: &str) -> String {
    let mut laws = vec![format!("pel_{n}_ensures_def")];
    for d in sp.split(',').map(|d| d.trim()).filter(|d| !d.is_empty()) {
        laws.push(d.to_string());
    }
    laws.push("spec_pos".to_string());
    for l in crate::lower::lemmas_called(n) {
        if !l.starts_with('=') {
            laws.push(format!("lemma_{l}"));
        }
    }
    laws.push("wadd_plus".to_string());
    format!("{{ repeat {{ prune }}; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ opens [{}]; {{ assumption | arith | simp [] }} }} }} }}", laws.join(", "))
}

pub fn req_specs(c: &str, sp: &str, upd: &str) -> String {
    match sp.trim().is_empty() {
        true => String::new(),
        false => {
            let each = "assumption | hfrw | { hfrw; arith } | arith";
            format!("{{ unfold [pel_{c}_requires_def, {sp}diff_cancel]; conjs >> {{ {each} | {{ conjs >> {{ {each} }} }} }} }} | {{ unfold [pel_{c}_requires_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} | {{ focus [h]; auto [sq_at_put_if] }} }} }} | ")
        }
    }
}
