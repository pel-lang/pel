fn contracts(text: &str) -> Vec<String> {
    let mut out: Vec<String> = vec![];
    for part in text.split("words [").skip(1) {
        let list = part.split(']').next().unwrap_or("");
        for name in list.split(", ") {
            if name.starts_with("pel_") && name.ends_with("_ensures_def") && !out.iter().any(|n| n == name) {
                out.push(name.to_string());
            }
        }
    }
    out
}

fn block(s: &str, at: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut quoted = false;
    for (i, c) in s[at..].char_indices() {
        match c {
            '"' => quoted = !quoted,
            '{' if !quoted => depth += 1,
            '}' if !quoted => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(at + i + 1);
                }
            }
            _ => {}
        }
    }
    None
}

fn rewrite(text: &str, head: &str, edit: impl Fn(&str) -> String) -> String {
    let at = head.rfind('{').unwrap_or(0);
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(head) {
        match block(rest, i + at) {
            Some(end) => {
                out.push_str(&rest[..i]);
                out.push_str(&edit(&rest[i..end]));
                rest = &rest[end..];
            }
            None => {
                out.push_str(&rest[..i + head.len()]);
                rest = &rest[i + head.len()..];
            }
        }
    }
    out.push_str(rest);
    out
}

fn numbered(text: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(from) {
        let tail = &rest[i + from.len()..];
        let digits = tail.len() - tail.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        out.push_str(&rest[..i]);
        if digits > 0 && tail[digits..].starts_with(to) {
            rest = &tail[digits + to.len()..];
        } else {
            out.push_str(from);
            rest = tail;
        }
    }
    out.push_str(rest);
    out
}

pub fn scripts(text: &str) -> String {
    let d = format!("direct [{}]", contracts(text).join(", "));
    let memo = "{ intro; decide \"memo\" }";
    let places = [
        ("{ { close } | { each iv inv asw asv asm; intro; close } |", format!("{{ {{ close }} | {{ {d} }} | {{ each iv inv asw asv asm; intro; close }} |")),
        ("]; conjs >> { assumption | arith | { diffs; arith } | ", format!("]; conjs >> {{ assumption | arith | {{ diffs; arith }} | {d} | ")),
        ("{ intro; close } | { intro; decide \"memo\" }", format!("{{ intro; close }} | {d} | {memo}")),
        ("| arith | { unfold [WORD_def]; arith } | { { focus []; auto 300 [", format!("| arith | {{ unfold [WORD_def]; arith }} | {d} | {{ {{ focus []; auto 300 [")),
        ("| { simp [] } | close | decide }", format!("| {{ simp [] }} | close | {d} | decide }}")),
        ("; { { focus []; paths 300 [", format!("; {{ {{ {d} }} | {{ focus []; paths 300 [")),
        (" | { intro; focus []; auto 50 [] }", String::new()),
    ];
    let mut out = text.to_string();
    for (from, to) in places {
        out = out.replace(from, &to);
    }
    out = rewrite(&out, " | { intro; have gd \"", |_| String::new());
    out = out.replace(&format!("{memo} | {{ focus [ap, as]; intro; meson 20000 }}"), "{ focus [ap, as]; intro; meson 20000 }");
    out = rewrite(&out, &format!("{memo} | brief {{"), |m| format!("{} | {memo}", &m[memo.len() + 3..]));
    out = numbered(&out, "{ apply rinlh", " } | ");
    numbered(&out, "apply rinlh", " | ")
}
