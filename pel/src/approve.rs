use crate::Res;
use std::collections::HashMap;
use std::path::Path;

pub const LOCK: &str = "approved.lock";
pub const TEXT: &str = "approved.text";
const HEADS: [&str; 8] = ["define", "theorem", "specify", "datatype", "primrec", "inductive", "typedef", "evaluate"];
const SMALL: &str = "# pel approve: main and every trust fn";
const ALL: &str = "# pel approve: every function";

pub struct Root {
    pub name: String,
    pub kind: &'static str,
    pub scope: Vec<usize>,
    pub extra: Vec<(String, String)>,
}

pub struct Entry {
    pub key: String,
    pub hash: String,
    pub text: String,
    pub by: Vec<String>,
}

struct Def {
    names: Vec<String>,
    text: String,
}

fn tokens(s: &str) -> Vec<&str> {
    let class = |c: char| match c {
        c if c.is_whitespace() => 0,
        c if c.is_alphanumeric() || c == '_' || c == '\'' => 1,
        '(' | ')' | '[' | ']' | '{' | '}' | ',' | ';' | '"' => 2,
        _ => 3,
    };
    let (mut out, mut start, mut last) = (vec![], 0, 0);
    for (i, c) in s.char_indices() {
        let k = class(c);
        if k != last || k == 2 {
            if last != 0 {
                out.push(&s[start..i]);
            }
            start = i;
        }
        last = k;
    }
    if last != 0 {
        out.push(&s[start..]);
    }
    out
}

fn flat(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn defs(text: &str, thms: &mut HashMap<String, String>) -> Vec<Def> {
    let mut chunks: Vec<String> = vec![];
    for line in text.lines() {
        if line.trim_start().starts_with("--") {
            continue;
        }
        let head = line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).next().unwrap_or("");
        if HEADS.contains(&head) {
            chunks.push(String::new());
        }
        if let Some(c) = chunks.last_mut() {
            c.push_str(line);
            c.push('\n');
        }
    }
    let mut out = vec![];
    for c in chunks {
        let t = tokens(&c);
        let word = |i: usize| t.get(i).map(|s| s.to_string()).unwrap_or_default();
        let (names, text) = match t[0] {
            "theorem" => {
                let stated: Vec<&str> = c.split_whitespace().take_while(|w| *w != "proof").collect();
                thms.insert(word(1), stated.join(" "));
                continue;
            }
            "specify" => (vec![word(2)], format!("{} {}", flat(&c), thms.get(&word(3)).cloned().unwrap_or_default())),
            "typedef" => (vec![word(1), word(2), word(3)], format!("{} {}", flat(&c), thms.get(&word(4)).cloned().unwrap_or_default())),
            "datatype" => {
                let at = t.iter().position(|w| *w == "=").unwrap_or(t.len());
                let mut names = vec![word(at.saturating_sub(1))];
                if let Some(first) = t.get(at + 1) {
                    names.push(first.to_string());
                }
                let mut depth = 0i32;
                for (i, w) in t.iter().enumerate().skip(at + 1) {
                    match *w {
                        "(" => depth += 1,
                        ")" => depth -= 1,
                        "|" if depth == 0 => names.push(word(i + 1)),
                        _ => {}
                    }
                }
                (names, flat(&c))
            }
            _ => (vec![word(1)], flat(&c)),
        };
        out.push(Def { names, text: text.trim().to_string() });
    }
    out
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn hash(text: &str) -> String {
    hex(&crate::exe::sha256(text.as_bytes()))
}

pub fn entries(texts: &[(String, String)], roots: &[Root]) -> Vec<Entry> {
    let mut thms = HashMap::new();
    let parsed: Vec<Vec<Def>> = texts.iter().map(|(_, t)| defs(t, &mut thms)).collect();
    let mut own: Vec<Entry> = vec![];
    let mut found: Vec<((usize, usize), Vec<String>)> = vec![];
    for r in roots {
        let mut look: HashMap<&str, (usize, usize)> = HashMap::new();
        for &ti in &r.scope {
            for (di, d) in parsed[ti].iter().enumerate() {
                for n in &d.names {
                    look.entry(n.as_str()).or_insert((ti, di));
                }
            }
        }
        let parts: [(&str, &str); 13] = [("requires", "requires"), ("ensures", "ensures"), ("may", "reads"), ("allowed", "layout.allowed"), ("call", "layout.call"), ("spec", "layout.spec"), ("writes", "layout.writes"), ("pieces", "layout.pieces"), ("layout", "layout.layout"), ("spec2", "layout.spec2"), ("vrequires", "value.requires"), ("vensures", "value.ensures"), ("vspec", "value.spec")];
        let mut seen: Vec<(usize, usize)> = vec![];
        let mut todo: Vec<(usize, usize)> = vec![];
        for (suffix, part) in parts {
            if let Some(&at) = look.get(format!("pel_{}_{suffix}", r.name).as_str()) {
                let text = parsed[at.0][at.1].text.clone();
                own.push(Entry { key: format!("{}.{part}", r.name), hash: hash(&text), text, by: vec![r.kind.to_string()] });
                seen.push(at);
                todo.push(at);
            }
        }
        for (part, text) in &r.extra {
            own.push(Entry { key: format!("{}.{part}", r.name), hash: hash(text), text: text.clone(), by: vec![r.kind.to_string()] });
        }
        while let Some(at) = todo.pop() {
            for w in tokens(&parsed[at.0][at.1].text) {
                if let Some(&next) = look.get(w) {
                    if !seen.contains(&next) {
                        seen.push(next);
                        todo.push(next);
                        match found.iter_mut().find(|(k, _)| *k == next) {
                            Some((_, by)) if !by.contains(&r.name) => by.push(r.name.clone()),
                            Some(_) => {}
                            None => found.push((next, vec![r.name.clone()])),
                        }
                    }
                }
            }
        }
    }
    found.sort_by_key(|(k, _)| *k);
    for ((ti, di), by) in found {
        let d = &parsed[ti][di];
        let n = &d.names[0];
        let (label, kind) = (&texts[ti].0, d.text.split_whitespace().next().unwrap_or(""));
        let key = match (label.strip_prefix("base:"), n.strip_prefix("spec_")) {
            (Some(th), _) => format!("base.{th}.{n}"),
            (None, _) if label == "vocab:values" => format!("value.{n}"),
            (None, Some(rest)) if kind == "datatype" => format!("type.{rest}"),
            (None, Some(rest)) if kind == "primrec" && rest.ends_with("_case") => format!("type.{}.case", &rest[..rest.len() - 5]),
            (None, Some(rest)) if (kind == "specify" || kind == "primrec") && rest.ends_with("_raw") => format!("spec.{}.raw", &rest[..rest.len() - 4]),
            (None, Some(rest)) => format!("spec.{rest}"),
            _ => format!("def.{n}"),
        };
        own.push(Entry { key, hash: hash(&d.text), text: d.text.clone(), by });
    }
    own
}

pub fn describe(key: &str) -> String {
    let parts: Vec<&str> = key.splitn(3, '.').collect();
    match parts.as_slice() {
        ["spec", n] => format!("spec fn {n} (spec_{n})"),
        ["spec", n, "raw"] => format!("spec fn {n}, its defining equations (spec_{n}_raw)"),
        ["type", n] => format!("spec type {n} (spec_{n})"),
        ["type", n, "case"] => format!("spec type {n}, its match (spec_{n}_case)"),
        ["def", n] => format!("definition {n}"),
        ["base", th, n] => format!("definition {n} in prover/theories/{th}.thy"),
        [f, "requires"] => format!("{f}: requires (pel_{f}_requires)"),
        [f, "ensures"] => format!("{f}: ensures (pel_{f}_ensures)"),
        [f, "reads"] => format!("{f}: reads (pel_{f}_may)"),
        [f, "layout", w] => format!("{f}: layout (pel_{f}_{w})"),
        ["value", n] => format!("value or layout of a struct or enum ({n})"),
        [f, "value", w] => format!("{f}: contract over values (pel_{f}_v{w})"),
        [f, "within"] => format!("{f}: within bound"),
        [f, "stack"] => format!("{f}: stack"),
        [f, "free"] => format!("{f}: the parts marked free"),
        [f, "owner"] => format!("{f}: the owner record and its spare capacity (owner spare)"),
        [f, "exact", x] => format!("{f}: proved fact, is {x} fixed by the contract"),
        [f, "proved", x] => format!("{f}: proved fact, {x}"),
        _ => key.to_string(),
    }
}

pub fn is_fact(key: &str) -> bool {
    let parts: Vec<&str> = key.split('.').collect();
    parts.len() == 3 && (parts[1] == "exact" || parts[1] == "proved") && !["spec", "type", "def", "base", "value"].contains(&parts[0])
}

pub fn pinned(dir: &Path) -> Res<Option<Vec<(String, String, Option<String>)>>> {
    let Some((_, old)) = read_lock(dir)? else { return Ok(None) };
    let texts = read_text(dir);
    Ok(Some(
        old.into_iter()
            .filter(|(k, _)| is_fact(k))
            .map(|(k, h)| {
                let t = texts.get(&k).filter(|(h2, t)| *h2 == h && hash(t) == h).map(|(_, t)| t.clone());
                (k, h, t)
            })
            .collect(),
    ))
}

pub fn fact(key: &str, text: &str) -> Entry {
    Entry { key: key.to_string(), hash: hash(text), text: text.to_string(), by: vec!["proved fact".to_string()] }
}

pub fn updated(dir: &Path, facts: &[(String, String)]) -> Res<(String, String)> {
    let lock = std::fs::read_to_string(dir.join(LOCK)).map_err(|e| format!("{LOCK}: {e}"))?;
    let text = std::fs::read_to_string(dir.join(TEXT)).unwrap_or_default();
    let mut lines: Vec<String> = lock.lines().map(|l| l.to_string()).collect();
    let mut blocks: Vec<String> = text.split("\n\n").filter(|b| !b.trim().is_empty()).map(|b| b.to_string()).collect();
    for (k, t) in facts {
        let line = format!("{k} {}", hash(t));
        match lines.iter().position(|l| l.split_whitespace().next() == Some(k.as_str())) {
            Some(i) => lines[i] = line.clone(),
            None => lines.push(line.clone()),
        }
        let block = format!("{line}\n{t}");
        match blocks.iter().position(|b| b.split_whitespace().next() == Some(k.as_str())) {
            Some(i) => blocks[i] = block,
            None => blocks.push(block),
        }
    }
    Ok((lines.join("\n") + "\n", blocks.iter().map(|b| format!("{}\n\n", b.trim_end())).collect()))
}

fn whose(e: &Entry) -> String {
    if is_fact(&e.key) {
        return String::new();
    }
    match e.key.splitn(2, '.').next() {
        Some("spec" | "type" | "def" | "base" | "value") => format!(", reached by the contract of {}", e.by.join(", ")),
        _ => match e.by.first().map(String::as_str) {
            Some("trust fn") => "; a trust fn, so its contract is an assumption of the final theorem".to_string(),
            Some("main") | None => String::new(),
            Some(k) => format!("; a {k}, under approval because {LOCK} was made with --all"),
        },
    }
}

fn read_lock(dir: &Path) -> Res<Option<(bool, Vec<(String, String)>)>> {
    let path = dir.join(LOCK);
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut all = false;
    let mut out = vec![];
    for (n, line) in text.lines().enumerate() {
        let line = line.trim();
        if line == ALL {
            all = true;
        }
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        match line.split_whitespace().collect::<Vec<_>>().as_slice() {
            [k, h] if h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()) => {
                if out.iter().any(|(key, _)| key == k) {
                    return Err(format!("{}: line {}: duplicate entry {k}", path.display(), n + 1));
                }
                out.push((k.to_string(), h.to_string()));
            }
            _ => return Err(format!("{}: line {}: should be a name and a hash", path.display(), n + 1)),
        }
    }
    Ok(Some((all, out)))
}

fn read_text(dir: &Path) -> HashMap<String, (String, String)> {
    let mut out = HashMap::new();
    let text = std::fs::read_to_string(dir.join(TEXT)).unwrap_or_default();
    let mut lines = text.lines();
    while let Some(head) = lines.next() {
        let mut w = head.split_whitespace();
        if let (Some(k), Some(h)) = (w.next(), w.next()) {
            out.insert(k.to_string(), (h.to_string(), lines.next().unwrap_or_default().trim().to_string()));
        }
    }
    out
}

pub fn mode(dir: &Path) -> Res<Option<bool>> {
    Ok(read_lock(dir)?.map(|(all, _)| all))
}

fn agree(dir: &Path, lock: &[(String, String)]) -> Res<()> {
    let path = dir.join(TEXT);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut lines = text.lines().filter(|l| !l.trim().is_empty());
    for (k, h) in lock {
        let header = lines.next().unwrap_or_default().trim();
        if header != format!("{k} {h}") || lines.next().is_none_or(|t| hash(t.trim()) != *h) {
            return Err(format!("{TEXT} does not agree with {LOCK} for {}", describe(k)));
        }
    }
    if lines.next().is_some() {
        return Err(format!("{TEXT} has entries missing from {LOCK}"));
    }
    Ok(())
}

pub fn check(dir: &Path, now: &[Entry]) -> Res<Option<usize>> {
    let Some((_, old)) = read_lock(dir)? else { return Ok(None) };
    agree(dir, &old)?;
    let old: Vec<(String, String)> = old.into_iter().filter(|(k, _)| !is_fact(k)).collect();
    let mut problems = vec![];
    for (k, h) in &old {
        match now.iter().find(|e| e.key == *k) {
            None => problems.push(format!("{} is in {LOCK} but not in the program", describe(k))),
            Some(e) if e.hash != *h => problems.push(format!("{} changed{}", describe(k), whose(e))),
            Some(_) => {}
        }
    }
    for e in now.iter().filter(|e| !is_fact(&e.key) && !old.iter().any(|(k, _)| *k == e.key)) {
        problems.push(format!("{} is new, not in {LOCK}{}", describe(&e.key), whose(e)));
    }
    match problems.is_empty() {
        true => Ok(Some(old.len())),
        false => Err(format!(
            "the contracts differ from {}:\n  {}\n  hint: read the change, then run `pel approve {}`",
            dir.join(LOCK).display(),
            problems.join("\n  "),
            dir.display()
        )),
    }
}

fn excerpt(a: &str, b: &str) -> (String, String) {
    if a.len() + b.len() < 400 {
        return (a.to_string(), b.to_string());
    }
    let (x, y): (Vec<&str>, Vec<&str>) = (a.split(' ').collect(), b.split(' ').collect());
    let pre = x.iter().zip(&y).take_while(|(p, q)| p == q).count();
    let post = x.iter().rev().zip(y.iter().rev()).take_while(|(p, q)| p == q).count().min(x.len() - pre).min(y.len() - pre);
    let cut = |v: &[&str]| {
        let from = pre.saturating_sub(8);
        let to = (v.len() - post + 8).min(v.len());
        format!("{}{}{}", if from > 0 { "... " } else { "" }, v[from..to].join(" "), if to < v.len() { " ..." } else { "" })
    };
    (cut(&x), cut(&y))
}

#[derive(Clone, Copy)]
pub enum Decision<'a> {
    Preview(bool),
    Record(Option<&'a str>),
}

fn render(now: &[Entry], all: bool) -> (String, String) {
    let mut lock = format!("{}\n", if all { ALL } else { SMALL });
    let mut text = String::new();
    for e in now {
        lock += &format!("{} {}\n", e.key, e.hash);
        text += &format!("{} {}\n{}\n\n", e.key, e.hash, e.text);
    }
    (lock, text)
}

fn category(key: &str) -> &'static str {
    if is_fact(key) {
        "fact"
    } else if key.starts_with("base.") {
        "model"
    } else if ["spec.", "def.", "type.", "value."].iter().any(|p| key.starts_with(p)) {
        "contract"
    } else if key.contains(".layout.") {
        "layout"
    } else if key.ends_with(".assumption") {
        "assumption"
    } else if key.ends_with(".exact_mode") || key.ends_with(".constant_time") || key.ends_with(".step_limit") {
        "setting"
    } else {
        "contract"
    }
}

fn preview(dir: &Path, now: &[Entry], all: bool, missing: &[String], proposed: &str, json: bool) -> Res<()> {
    use crate::project::quoted as q;
    let previous = read_lock(dir)?;
    let mut old = HashMap::new();
    let mut keys: Vec<_> = now.iter().map(|e| e.key.as_str()).collect();
    let mut prior_hash = None;
    if let Some((_, entries)) = &previous {
        agree(dir, entries)?;
        prior_hash = Some(hash(&std::fs::read_to_string(dir.join(LOCK)).map_err(|e| e.to_string())?));
        old = read_text(dir);
        for (key, _) in entries {
            if !now.iter().any(|e| e.key == *key) {
                keys.push(key);
            }
        }
    }
    let mode = |all| if all { "all" } else { "main-and-trusted" };
    let prior_mode = previous.as_ref().map(|(all, _)| mode(*all));
    let assumptions: Vec<_> = now.iter().filter_map(|e| e.text.strip_prefix("trust fn ")).collect();
    let mut rows = vec![];
    let mut changes = 0;
    let mut hidden = 0;
    let optional = |v: Option<&str>| v.map(q).unwrap_or_else(|| "null".to_string());
    if !json {
        println!("Proposed approval   {}   {} items", mode(all), now.len());
        if let Some(was) = prior_mode.filter(|m| *m != mode(all)) {
            println!("Previous scope   {was}");
        }
        println!("Assumed functions   {assumptions:?}");
        if !missing.is_empty() {
            println!("No saved facts for the current interface   {missing:?}");
        }
    }
    for key in keys {
        let previous = old.get(key);
        let entry = now.iter().find(|e| e.key == key);
        let status = match (previous, entry) {
            (None, _) => "added",
            (_, None) => "removed",
            (Some((h, _)), Some(e)) if *h == e.hash => "same",
            _ => "changed",
        };
        let kind = category(key);
        let before = previous.map(|(_, text)| text.as_str());
        let after = entry.map(|e| e.text.as_str());
        if status != "same" {
            changes += 1;
        }
        if json {
            rows.push(format!(
                r#"    {{"key": {}, "kind": {}, "change": {}, "sha256": {}, "text": {}, "previous": {}}}"#,
                q(key), q(kind), q(status), optional(entry.map(|e| e.hash.as_str())), optional(after),
                optional(before.filter(|_| status != "same"))
            ));
        } else if matches!(kind, "model" | "layout") && (prior_hash.is_none() || status == "same") {
            hidden += 1;
        } else {
            println!("  {status:7} {key}");
            if let Some(t) = before.filter(|_| status != "same") {
                println!("    - {t}");
            }
            if let Some(t) = after {
                let summary = if kind == "fact" { t.split(" (pel_").next().unwrap_or(t) } else { t };
                let mark = if status == "same" { " " } else { "+" };
                println!("    {mark} {summary}");
            }
        }
    }
    if json {
        let array = |v: &[&str]| v.iter().map(|x| q(x)).collect::<Vec<_>>().join(", ");
        let names: Vec<_> = missing.iter().map(String::as_str).collect();
        println!(
            concat!(
                "{{\n  \"schema\": \"pel-review-1\", \"mode\": {}, \"previous_mode\": {},\n",
                "  \"proposed_lock_sha256\": {}, \"previous_lock_sha256\": {},\n",
                "  \"assumptions\": [{}], \"missing_facts\": [{}], \"changes\": {},\n",
                "  \"items\": [\n{}\n  ]\n}}"
            ),
            q(mode(all)), optional(prior_mode), q(proposed), optional(prior_hash.as_deref()),
            array(&assumptions), array(&names), changes, rows.join(",\n")
        );
    } else {
        println!("Changed items   {changes}   Model and layout items omitted   {hidden}");
        println!("Full entries and saved proof facts are available with --json.");
        println!("Proposed lock SHA256   {proposed}");
        println!("This preview does not record approval or prove the program.");
    }
    Ok(())
}

pub fn decide(dir: &Path, now: &[Entry], all: bool, decision: Decision<'_>, missing: &[String]) -> Res<()> {
    let (lock, text) = render(now, all);
    match decision {
        Decision::Preview(json) => return preview(dir, now, all, missing, &hash(&lock), json),
        Decision::Record(Some(expected)) => {
            if !hash(&lock).eq_ignore_ascii_case(expected) {
                return Err("the proposed approval differs from the reviewed hash. Run pel review again".into());
            }
            if let Some((_, previous)) = read_lock(dir)? {
                agree(dir, &previous)?;
            }
        }
        Decision::Record(None) => {}
    }
    let old = read_lock(dir)?;
    let texts = read_text(dir);
    let mut said = 0;
    match &old {
        None => println!("{LOCK} is new: {} items; read {TEXT}, it holds what you approve", now.len()),
        Some((_, old)) => {
            for (k, h) in old {
                match now.iter().find(|e| e.key == *k) {
                    None => {
                        println!("removed: {}", describe(k));
                        said += 1;
                    }
                    Some(e) if e.hash != *h => {
                        println!("changed: {}{}", describe(k), whose(e));
                        match texts.get(k).filter(|(h2, _)| h2 == h) {
                            Some((_, t)) => {
                                let (a, b) = excerpt(t, &e.text);
                                println!("    old: {a}\n    new: {b}");
                            }
                            None => println!("    new: {}\n    (the old text is not in {TEXT})", e.text),
                        }
                        said += 1;
                    }
                    Some(_) => {}
                }
            }
            for e in now.iter().filter(|e| !old.iter().any(|(k, _)| *k == e.key)) {
                println!("new: {}{}\n    {}", describe(&e.key), whose(e), e.text);
                said += 1;
            }
            if said == 0 {
                println!("{LOCK}: no change");
            }
        }
    }
    crate::evidence::write_approval(dir, lock, text)?;
    println!("wrote {} and {} ({} items, {})", dir.join(LOCK).display(), dir.join(TEXT).display(), now.len(), if all { "every function" } else { "main and every trust fn" });
    Ok(())
}
