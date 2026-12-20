use crate::lower::Place;
use crate::proof_cache::{Key, Products};
use crate::Res;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

type Places = Vec<(u32, Vec<(String, Place)>)>;

#[derive(Default, Clone, Debug)]
struct Info {
    heads: Places,
    points: Places,
    linked: Vec<(u32, String, String, Vec<(String, String)>)>,
}

thread_local! {
    static NOW: std::cell::RefCell<Info> = Default::default();
}

static DONE: std::sync::Mutex<Option<HashMap<String, Info>>> = std::sync::Mutex::new(None);

pub(crate) fn new_request() {
    *DONE.lock().unwrap_or_else(|e| e.into_inner()) = None;
}

pub(crate) fn points(v: &Places) {
    if !v.is_empty() {
        NOW.with(|n| n.borrow_mut().points = v.clone());
    }
}

pub(crate) fn heads(v: &Places) {
    if !v.is_empty() {
        NOW.with(|n| n.borrow_mut().heads = v.clone());
    }
}

pub(crate) fn linked(line: u32, whats: &[&str], theorem: &str, binders: &[(String, crate::oblige::Origin)], values: &str) {
    let vals: Vec<String> = values.trim().trim_matches('"').split("\" \"").map(String::from).collect();
    let pairs = binders.iter().map(|b| b.0.clone()).zip(vals).collect();
    let what = whats.first().copied().unwrap_or_default().to_string();
    NOW.with(|n| n.borrow_mut().linked.push((line, what, theorem.to_string(), pairs)));
}

pub fn generated(unit: &str) {
    let mut info = NOW.with(|n| std::mem::take(&mut *n.borrow_mut()));
    for (_, vars) in info.points.iter_mut().chain(&mut info.heads) {
        vars.sort_by(|a, b| a.0.cmp(&b.0));
    }
    if let Ok(mut d) = DONE.lock() {
        d.get_or_insert_with(HashMap::new).insert(unit.to_string(), info);
    }
}

fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    let mut start = 0;
    for (i, byte) in s.bytes().enumerate() {
        if byte >= 32 && byte != b'"' && byte != b'\\' {
            continue;
        }
        out.push_str(&s[start..i]);
        match byte {
            b'"' => out += "\\\"",
            b'\\' => out += "\\\\",
            b'\n' => out += "\\n",
            b'\t' => out += "\\t",
            c => out += &format!("\\u{c:04x}"),
        }
        start = i + 1;
    }
    out.push_str(&s[start..]);
    out.push('"');
    out
}

fn unesc(s: &str) -> String {
    if !s.contains('\\') {
        return s.to_owned();
    }
    let mut out = String::with_capacity(s.len());
    let mut it = s.chars();
    while let Some(c) = it.next() {
        match (c, c == '\\') {
            (_, true) => match it.next() {
                Some('t') => out.push('\t'),
                Some('n') => out.push('\n'),
                Some(o) => out.push(o),
                None => {}
            },
            (c, false) => out.push(c),
        }
    }
    out
}

#[derive(Clone, Default)]
pub struct Row {
    pub seq: usize,
    pub name: String,
    pub text: String,
    pub line: Option<u32>,
    pub kind: String,
    pub parent: String,
    pub hash: String,
    pub status: String,
    pub ms: u64,
    pub msg: String,
    pub file: String,
    pub regs: String,
    pub heap: String,
    pub goal: String,
    pub hyps: Vec<(String, String)>,
}

pub fn rows(out: &Path, unit: &str) -> Vec<Row> {
    let text = std::fs::read_to_string(out.join(format!("{unit}_body.labels.tsv"))).unwrap_or_default();
    let mut order = HashMap::new();
    let mut records = vec![];
    for l in text.lines() {
        let mut fields = l.split('\t');
        let Some(name) = fields.nth(1) else { continue };
        if fields.nth(12).is_none() {
            continue;
        }
        let i = *order.entry(name).or_insert(records.len());
        if i == records.len() {
            records.push(l);
        } else {
            records[i] = l;
        }
    }
    let mut all = Vec::with_capacity(records.len());
    for l in records {
        let f: Vec<String> = l.split('\t').take(15).map(unesc).collect();
        let r = Row {
            seq: f[0].parse().unwrap_or(0),
            name: f[1].clone(),
            text: f[2].clone(),
            line: f[3].parse().ok(),
            kind: f[4].clone(),
            parent: f[5].clone(),
            hash: f[6].clone(),
            status: f[7].clone(),
            ms: f[8].parse().unwrap_or(0),
            msg: f[9].clone(),
            file: f[10].clone(),
            regs: f[11].clone(),
            heap: f[12].clone(),
            goal: f[13].clone(),
            hyps: f[14].split('\u{1e}').filter(|h| !h.is_empty()).map(|h| h.split_once('\u{1f}').map(|(a, b)| (a.to_string(), b.to_string())).unwrap_or((h.to_string(), String::new()))).collect(),
        };
        all.push(r);
    }
    all.sort_by_key(|r| r.seq);
    all
}

pub fn summary(out: &Path, name: &str) -> Option<String> {
    let unit = name.strip_suffix("_body")?;
    let rows = rows(out, unit);
    if rows.is_empty() {
        return None;
    }
    let replayed = rows.iter().filter(|r| r.status == "replayed").count();
    let searched = rows.iter().filter(|r| !matches!(r.status.as_str(), "replayed" | "given")).count();
    Some(format!("searched: {searched} labels, replayed: {replayed}"))
}

fn prune(out: &Path, unit: &str) {
    let path = out.join(format!("{unit}.cert"));
    let run = out.join(format!("{unit}.cert.run"));
    if run.exists() {
        let _ = std::fs::rename(&run, &path);
    }
}

fn place(p: &Place) -> (String, String) {
    match p {
        Place::Param(n) => (format!("r {n}"), format!("the parameter, in register {n} at entry")),
        Place::Copy(n, x) => (format!("r {n}"), format!("the entry value of {x} in register {n}")),
        Place::Literal(n) => (n.to_string(), format!("the constant {n}")),
        Place::Local(n) => (format!("$R {n}"), format!("register {n}")),
        Place::Truth(n) => (format!("$R {n}"), format!("register {n}, 0 or 1")),
        Place::TruthCell(b, j) => (format!("load 8 $H ($R {b} + {})", 8 * j), format!("stack cell {j}, 0 or 1")),
        Place::Cell(b, j) => (format!("load 8 $H ($R {b} + {})", 8 * j), format!("stack cell {j}: 8 bytes at register {b} + {}", 8 * j)),
        Place::Slice(n, _) | Place::Unique(n, _) => (format!("r {n}"), format!("a slice: address r {n}, length r {}, byte i at $H (r {n} + i)", n + 1)),
        Place::Value(v) | Place::Chain(v) => (v.clone(), "a value known at this point".to_string()),
        Place::Logic => (String::new(), "a value of the logic only".to_string()),
    }
}

fn whats(kind: &str) -> &'static [&'static str] {
    match kind {
        "entry" => &["this invariant on entry"],
        "after_body" => &["this invariant after the body", "the measure of this loop gets smaller"],
        "assert" => &["this assert"],
        "return" => &["return"],
        _ => &[],
    }
}

fn binders(info: &Info, r: &Row) -> (String, String) {
    let Some(line) = r.line else { return ("[]".into(), "[]".into()) };
    let heads = info.heads.iter().find(|p| p.0 == line);
    let points = info.points.iter().find(|p| p.0 == line);
    let scope = match r.kind.as_str() {
        "entry" | "after_body" => heads.or(points),
        _ => points.or(heads),
    };
    let vars = scope.map(|s| s.1.as_slice()).unwrap_or_default();
    let src: Vec<String> = vars
        .iter()
        .map(|(x, p)| {
            let (term, at) = place(p);
            format!("{{ \"name\": {}, \"place\": {}, \"term\": {} }}", quoted(x), quoted(&at), quoted(&term))
        })
        .collect();
    let logic: Vec<String> = info
        .linked
        .iter()
        .filter(|(l, w, _, _)| *l == line && whats(&r.kind).iter().any(|k| w.starts_with(k) || (*k == "return" && w.ends_with("at this return"))))
        .map(|(_, w, th, pairs)| {
            let b: Vec<String> = pairs.iter().map(|(x, v)| format!("{{ \"name\": {}, \"term\": {} }}", quoted(x), quoted(v))).collect();
            format!("{{ \"theorem\": {}, \"kind\": {}, \"binders\": [{}] }}", quoted(th), quoted(w), b.join(", "))
        })
        .collect();
    (format!("[{}]", src.join(", ")), format!("[{}]", logic.join(", ")))
}

pub fn link(root: &Path, out: &Path, unit: &str, file: &str, ok: bool) -> Res<()> {
    let info = DONE.lock().ok().and_then(|d| d.as_ref().and_then(|m| m.get(unit).cloned())).unwrap_or_default();
    let id = crate::evidence::build_id();
    let cached = ok && !root.join(format!("{unit}.labels")).try_exists().unwrap_or(true);
    let saved = cached.then(|| {
        static FORMAT: std::sync::LazyLock<[u8; 32]> = std::sync::LazyLock::new(|| crate::digest::sha256(include_bytes!("label.rs")));
        let key = Key::generated(&[&*FORMAT, unit.as_bytes(), file.as_bytes(), id.as_bytes(), format!("{info:?}").as_bytes()]);
        let mut files = vec![format!("{unit}.link.json")];
        let labels = format!("{unit}_body.labels.tsv");
        if out.join(&labels).try_exists().unwrap_or(true) {
            files.push(labels);
        }
        (Products::group(format!("{unit}.link"), files), key)
    });
    if let Some((files, key)) = &saved {
        if !std::env::var("PEL_FRESH").is_ok_and(|v| v == "1") && files.valid(out, key, true) {
            prune(out, unit);
            return Ok(());
        }
    }
    let rows = rows(out, unit);
    let mut items = vec![];
    for r in &rows {
        let (src, logic) = binders(&info, r);
        let hyps: Vec<String> = r.hyps.iter().map(|(n, t)| format!("{{ \"name\": {}, \"text\": {} }}", quoted(n), quoted(t))).collect();
        let status = match r.status.as_str() {
            "running" => "unfinished",
            s => s,
        };
        let what = r.text.split_once(": ").filter(|_| r.line.is_some()).map_or(r.text.as_str(), |x| x.1);
        items.push(format!(
            "  {{ \"label\": {}, \"text\": {}, \"kind\": {}, \"source\": {{ \"file\": {}, \"line\": {}, \"what\": {} }},\n    \"inside\": {},\n    \"status\": {}, \"ms\": {}, \"message\": {}, \"proof_file\": {},\n    \"hash\": {},\n    \"binders\": {src},\n    \"logic\": {logic},\n    \"state\": {{ \"R\": {}, \"H\": {} }},\n    \"hyps\": [{}],\n    \"goal\": {} }}",
            quoted(&r.name),
            quoted(&r.text),
            quoted(&r.kind),
            quoted(file),
            r.line.map_or("null".to_string(), |n| n.to_string()),
            quoted(what),
            match r.parent.is_empty() {
                true => "null".to_string(),
                false => quoted(&r.parent),
            },
            quoted(status),
            r.ms,
            quoted(&r.msg),
            match r.file.is_empty() {
                true => "null".to_string(),
                false => quoted(&r.file),
            },
            quoted(&r.hash),
            quoted(&r.regs),
            quoted(&r.heap),
            hyps.join(", "),
            quoted(&r.goal)
        ));
    }
    let path = out.join(format!("{unit}.link.json"));
    let text = format!(
        "{{ \"schema\": \"pel-link-1\", \"build_id\": {}, \"function\": {}, \"file\": {}, \"proved\": {ok}, \"labels\": [\n{}\n] }}\n",
        id,
        quoted(unit),
        quoted(file),
        items.join(",\n")
    );
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    if let Some((files, key)) = saved {
        let _ = files.seal(out, &key);
    }
    if ok {
        prune(out, unit);
        for (n, line, proof, _) in entries(root, unit)? {
            if !rows.iter().any(|r| r.name == n || (r.status == "given" && Path::new(&r.file) == proof && stem(&r.name) == stem(&n))) {
                let names: Vec<&str> = rows.iter().map(|r| r.name.as_str()).collect();
                return Err(format!(
                    "{}: line {line}: {unit} has no label {n}; its labels are: {}",
                    root.join(format!("{unit}.labels")).display(),
                    names.join(", ")
                ));
            }
        }
    }
    Ok(())
}

fn stem(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some((b, n)) if !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()) && !b.chars().all(|c| c.is_ascii_digit()) => b,
        _ => name,
    }
}

pub(crate) fn entries(root: &Path, unit: &str) -> Res<Vec<(String, usize, PathBuf, PathBuf)>> {
    let path = root.join(format!("{unit}.labels"));
    let Ok(text) = std::fs::read_to_string(&path) else { return Ok(vec![]) };
    let mut out = vec![];
    for (i, l) in text.lines().enumerate() {
        let l = l.trim();
        if l.is_empty() || l.starts_with("--") {
            continue;
        }
        let bad = || format!("{}: line {}: write LABEL = \"FILE.proof\" or LABEL = \"FILE.proof\" for \"GOAL.thy\"", path.display(), i + 1);
        let (name, rest) = l.split_once('=').ok_or_else(bad)?;
        let parts: Vec<&str> = rest.split('"').collect();
        let (proof, goal) = match parts.as_slice() {
            [a, p, b] if a.trim().is_empty() && b.trim().is_empty() => (p.to_string(), format!("{unit}.{}.goal.thy", name.trim())),
            [a, p, f, g, b] if a.trim().is_empty() && f.trim() == "for" && b.trim().is_empty() => (p.to_string(), g.to_string()),
            _ => return Err(bad()),
        };
        let name = name.trim().to_string();
        if name.is_empty() || name.contains(char::is_whitespace) {
            return Err(bad());
        }
        out.push((name, i + 1, root.join(proof), root.join(goal)));
    }
    Ok(out)
}

pub fn given(root: &Path, out: &Path, unit: &str) -> Res<()> {
    let target = out.join(format!("{unit}_body.given"));
    let list = entries(root, unit)?;
    if list.is_empty() {
        let _ = crate::pool::remove_if_present(&target);
        return Ok(());
    }
    let labels = root.join(format!("{unit}.labels"));
    let mut text = String::new();
    for (name, line, proof, goal) in list {
        let body = std::fs::read_to_string(&proof).map_err(|e| format!("{}: line {line}: {}: {e}", labels.display(), proof.display()))?;
        let stated = std::fs::read_to_string(&goal).map_err(|_| {
            format!(
                "{}: line {line}: there is no goal file {}; write it with `pel goal {} {unit} {name}`",
                labels.display(),
                goal.display(),
                root.display()
            )
        })?;
        let hash = stated
            .lines()
            .find_map(|l| l.strip_prefix("-- hash: "))
            .ok_or_else(|| format!("{}: there is no `-- hash:` line; write the file again with `pel goal`", goal.display()))?;
        if body.lines().any(|l| l.starts_with('@')) {
            return Err(format!("{}: a line may not start with @", proof.display()));
        }
        text += &format!("@label {name}\n@file {}\n@hash {}\n@old {}\n{body}\n@end\n", proof.display(), hash.trim(), goal.display());
    }
    std::fs::write(&target, text).map_err(|e| format!("{}: {e}", target.display()))
}

pub fn failure(root: &Path, out: &Path, unit: &str, file: &str, e: &str) -> Option<String> {
    let rows = rows(out, unit);
    if let Some((_, rest)) = e.split_once("[given: ") {
        let name = rest.split(']').next().unwrap_or("");
        let why: Vec<String> = rest.split_once("] ").map_or("", |x| x.1).lines().filter(|l| !l.trim().is_empty()).take(40).map(|l| format!("  {}", l.chars().take(1500).collect::<String>())).collect();
        let stale = rows.iter().any(|r| r.name == name && r.status == "stale");
        let head = match stale {
            true => format!("{}: the proof of label {name} of {unit} is stale: the goal changed since it was written", root.join(format!("{unit}.labels")).display()),
            false => format!("{}: the proof of label {name} of {unit} does not pass", root.join(format!("{unit}.labels")).display()),
        };
        return Some(format!("{head}\n{}", why.join("\n")));
    }
    let unknown: Vec<String> = entries(root, unit).unwrap_or_default().into_iter().filter(|e| !rows.iter().any(|r| r.name == e.0)).map(|e| e.0).collect();
    let note = match unknown.is_empty() {
        true => String::new(),
        false => format!("\n  note: {unit}.labels names {}, which the proof did not reach", unknown.join(", ")),
    };
    let last = rows.iter().rev().find(|r| matches!(r.status.as_str(), "failed" | "timeout" | "running"))?;
    let hint = match last.status.as_str() {
        "timeout" => format!("the generator's script for label {} did not finish in its budget", last.name),
        "running" => format!("the proof stopped inside label {}", last.name),
        _ => format!("the generator's script for label {} failed", last.name),
    };
    Some(format!("  {hint}; to give its proof: `pel goal {} {unit} {}`, then a line in {unit}.labels (see build/{unit}.link.json; {file}){note}", root.display(), last.name))
}

fn kept(root: &Path, unit: &str, label: &str) -> Option<(String, String)> {
    let text = std::fs::read_to_string(root.join(format!("{unit}.{label}.goal.thy"))).ok()?;
    let lines: Vec<&str> = text.lines().collect();
    let start = lines.iter().position(|l| *l == "proof")?;
    let end = start + lines[start + 1..].iter().take_while(|l| l.starts_with("intro_as") || l.starts_with("take \"")).count();
    let uses: Vec<&str> = text.lines().find_map(|l| l.strip_prefix("-- Check this file:  "))?.split_whitespace().collect();
    let uses: Vec<&str> = uses.windows(2).filter(|w| w[0] == "--use").map(|w| w[1]).collect();
    Some((lines[..=end].join("\n") + "\n", uses.join("\n")))
}

pub fn goal(dir: &str, unit: &str, label: &str, proof: Option<&str>) -> Res<()> {
    let root = Path::new(dir);
    let out = root.join("build");
    if let (Some(p), Some((before, uses))) = (proof, kept(root, unit, label)) {
        return check(root, &out, unit, label, &before, &uses, p);
    }
    let rows = rows(&out, unit);
    if rows.is_empty() {
        return Err(format!("{dir}: no labels of {unit} were recorded; run `pel build {dir}` first"));
    }
    let r = rows.iter().find(|r| r.name == label).or_else(|| rows.iter().find(|r| r.text == label)).ok_or_else(|| {
        let names: Vec<&str> = rows.iter().map(|r| r.name.as_str()).collect();
        format!("{unit} has no label {label} in the last build; its labels are: {}", names.join(", "))
    })?;
    let goals = out.join(format!("{unit}_body.goals"));
    let stated = std::fs::read_to_string(goals.join(format!("{}.thy", r.name))).map_err(|e| format!("{}: {e}", goals.display()))?;
    let script = std::fs::read_to_string(goals.join(format!("{}.script", r.name))).unwrap_or_default();
    let body = std::fs::read_to_string(out.join(format!("{unit}_body.thy"))).map_err(|e| format!("{}: {e}", out.display()))?;
    let defs = match body.find("\ntheorem ") {
        _ if body.starts_with("theorem ") => "",
        Some(i) => &body[..i],
        None => "",
    };
    let uses = std::fs::read_to_string(out.join(format!("{unit}_body.uses"))).unwrap_or_default();
    let exe = std::env::current_exe().map_err(|e| e.to_string())?.with_file_name("pel-prover");
    let file = root.join(format!("{unit}.{}.goal.thy", r.name));
    let record = out.join(format!("{unit}.{}.holproof", r.name));
    let command = format!("{} {} {} --export {}", exe.display(), uses.split_whitespace().map(|u| format!("--use {}", crate::project::here(&out, u).display())).collect::<Vec<_>>().join(" "), file.display(), record.display());
    let head = format!(
        "-- The goal at label {} of {unit}: {}\n-- hash: {}\n-- Status in the last build: {} ({} ms)\n-- The assumptions carry the names of the generated proof (after --).\n-- Below `proof`, after the lines that name the assumptions, stands the generator's own script.\n-- Put yours in a file and add to {unit}.labels:  {} = \"{unit}.{}.proof\"\n-- Check a proof alone:  pel goal {dir} {unit} {} {unit}.{}.proof\n-- Check this file:  {command}\n",
        r.name, r.text, r.hash, r.status, r.ms, r.name, r.name, r.name, r.name
    );
    let text = format!("{head}{defs}\n\n{stated}{script}qed\n");
    match proof {
        None => {
            std::fs::write(&file, &text).map_err(|e| format!("{}: {e}", file.display()))?;
            println!("wrote {}", file.display());
            println!("check it: {command}");
            Ok(())
        }
        Some(p) => check(root, &out, unit, &r.name, &format!("{head}{defs}\n\n{stated}"), &uses, p),
    }
}

fn check(root: &Path, out: &Path, unit: &str, name: &str, before: &str, uses: &str, p: &str) -> Res<()> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?.with_file_name("pel-prover");
    let record = out.join(format!("{unit}.{name}.holproof"));
    let path = root.join(p);
    let mine = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let scratch = out.join(format!("{unit}.{name}.check.thy"));
    let offset = before.lines().count();
    std::fs::write(&scratch, format!("{before}{mine}\nqed\n")).map_err(|e| e.to_string())?;
    let got = std::process::Command::new(&exe)
        .env("PEL_GIVEN_CHECK", "1")
        .args(uses.split_whitespace().flat_map(|u| ["--use".to_string(), u.to_string()]))
        .arg(&scratch)
        .arg("--export")
        .arg(&record)
        .output()
        .map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
    if got.status.success() {
        println!("{}: the proof of label {name} of {unit} passes", path.display());
        return Ok(());
    }
    let text = String::from_utf8_lossy(&got.stderr).to_string() + &String::from_utf8_lossy(&got.stdout);
    let mut shown = String::new();
    let mut rest = text.as_str();
    while let Some(i) = rest.find("line ") {
        let after = &rest[i + 5..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        shown += &rest[..i];
        match digits.parse::<usize>() {
            Ok(n) if n > offset => shown += &format!("{} line {}", path.display(), n - offset),
            _ => shown += &format!("line {digits}"),
        }
        rest = &after[digits.len()..];
    }
    shown += rest;
    let all: Vec<&str> = shown.lines().filter(|l| !l.trim().is_empty()).collect();
    let mut lines: Vec<String> = all.iter().filter(|l| !l.starts_with("    ")).take(12).map(|l| l.to_string()).collect();
    lines.extend(all.iter().filter(|l| l.starts_with("    |- ")).map(|l| l.to_string()));
    lines.extend(all.iter().filter(|l| l.starts_with("    ") && !l.starts_with("    |- ") && !l.contains(": f (q")).take(80).map(|l| l.to_string()));
    let lines: Vec<String> = lines.iter().map(|l| l.chars().take(1500).collect()).collect();
    Err(format!("{}: the proof of label {name} of {unit} does not pass\n{}", path.display(), lines.join("\n")))
}
