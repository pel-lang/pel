use crate::syntax::{show, show_type};
use crate::tactic::{written, Cmd, Goal};
use crate::Res;
use pel_hol::thm::Thm;
use std::cell::RefCell;
use std::collections::HashMap;

pub struct Given {
    pub name: String,
    pub file: String,
    pub hash: String,
    pub old: String,
    pub body: String,
}

#[derive(Default)]
struct State {
    count: HashMap<String, usize>,
    stack: Vec<String>,
    pass: bool,
    seq: usize,
    refused: Option<String>,
    given: Option<Vec<Given>>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State::default());
    static GIVING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub fn giving() -> bool {
    GIVING.with(|g| g.get()) || std::env::var("PEL_GIVEN_CHECK").is_ok()
}

pub fn given_steps() -> u64 {
    std::env::var("PEL_GIVEN_STEPS").ok().and_then(|v| v.parse().ok()).unwrap_or(20_000_000)
}

pub fn given_secs() -> Option<u64> {
    std::env::var("PEL_GIVEN_SECS").ok().and_then(|v| v.parse().ok())
}

pub fn kind(text: &str) -> (Option<u32>, String) {
    let (line, rest) = match text.strip_prefix("line ").and_then(|t| t.split_once(": ")) {
        Some((n, r)) if n.parse::<u32>().is_ok() => (n.parse().ok(), r),
        _ => (None, text),
    };
    let word = if rest == "the loop invariant on entry" {
        "entry".to_string()
    } else if rest.starts_with("the loop invariant after the body") {
        "after_body".to_string()
    } else if rest == "this assert" {
        "assert".to_string()
    } else if let Some(l) = rest.strip_prefix("this call of ") {
        format!("lemma.{l}")
    } else if let Some(g) = rest.strip_prefix("the requires of ").and_then(|r| r.strip_suffix(" at this call")) {
        format!("call.{g}")
    } else if rest.starts_with("the ensures of ") && (rest.ends_with(" at this return") || rest.ends_with(" at a return")) {
        "return".to_string()
    } else {
        let w: String = rest.chars().map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '_' }).collect();
        w.split('_').filter(|s| !s.is_empty()).collect::<Vec<_>>().join("_").chars().take(40).collect()
    };
    (line, word)
}

fn stem(name: &str) -> &str {
    match name.rsplit_once('.') {
        Some((b, n)) if !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()) && !b.chars().all(|c| c.is_ascii_digit()) => b,
        _ => name,
    }
}

pub fn slug(text: &str) -> String {
    match kind(text) {
        (Some(n), w) => format!("{n}.{w}"),
        (None, w) => w,
    }
}

fn consts(t: &pel_hol::term::Term, out: &mut Vec<String>) {
    use pel_hol::term::Kind;
    match t.kind() {
        Kind::Const(n) if (n.starts_with("pel_") || n.starts_with("spec_")) && !out.iter().any(|x| **x == **n) => out.push(n.to_string()),
        Kind::App(a, b) => {
            consts(a, out);
            consts(b, out);
        }
        Kind::Abs(_, b) => consts(b, out),
        _ => {}
    }
}

pub fn defs(g: &Goal, thms: &std::collections::BTreeMap<String, Thm>) -> Vec<String> {
    let mut names = vec![];
    for t in g.asms.iter().map(|a| &a.1).chain([&g.concl]) {
        consts(t, &mut names);
    }
    let mut out = vec![];
    let mut i = 0;
    while i < names.len() {
        if let Some(th) = thms.get(&format!("{}_def", names[i])) {
            out.push(format!("-- def {}_def: {}", names[i], show(th.concl())));
            consts(th.concl(), &mut names);
        }
        i += 1;
    }
    out.sort();
    out
}

pub fn hash(g: &Goal, defs: &[String]) -> String {
    let mut lines: Vec<String> = g.asms.iter().map(|(n, t)| format!("{n}: {}", show(t))).collect();
    lines.sort();
    lines.push(show(&g.concl));
    lines.extend(defs.iter().cloned());
    let mut h: u64 = 0xcbf29ce484222325;
    for b in lines.join("\n").bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

pub fn statement(g: &Goal, defs: &[String]) -> String {
    let mut vars = vec![];
    g.concl.free_vars(&mut vars);
    for (_, t) in &g.asms {
        t.free_vars(&mut vars);
    }
    vars.sort_by_key(show);
    vars.dedup();
    let mut out = String::new();
    for d in defs {
        out += d;
        out.push('\n');
    }
    out += "theorem goal: ";
    let mut script = String::from("proof\n");
    if !vars.is_empty() {
        out += "!";
        script += "intro_as";
        for v in &vars {
            out += &format!("({}:{}) ", show(v), show_type(v.ty()));
            script += &format!(" \"{}\"", show(v));
        }
        out += ".";
        script += "\n";
    }
    out += "\n";
    for (name, t) in &g.asms {
        out += &format!("  ({}) ==>   -- {name}\n", show(t));
        script += &format!("take \"{name}\"\n");
    }
    out + &format!("  ({})\n{script}", show(&g.concl))
}

fn esc(s: &str) -> String {
    s.replace('\\', "\\\\").replace('\t', "\\t").replace('\n', "\\n")
}

fn cut(s: &str, n: usize) -> String {
    match s.chars().count() > n {
        true => s.chars().take(n).collect::<String>() + " ...",
        false => s.to_string(),
    }
}

fn record() -> Option<String> {
    std::env::var("PEL_LABEL_RECORD").ok()
}

fn row(fields: &[String]) {
    use std::io::Write;
    let Some(prefix) = record() else { return };
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{prefix}.labels.tsv")) {
        let _ = writeln!(f, "{}", fields.iter().map(|s| esc(s)).collect::<Vec<_>>().join("\t"));
    }
}

fn load() -> Vec<Given> {
    let Ok(path) = std::env::var("PEL_LABEL_GIVEN") else { return vec![] };
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let mut out = vec![];
    let mut cur: Option<Given> = None;
    for line in text.lines() {
        match (line.split_once(' '), &mut cur) {
            (Some(("@label", n)), _) => cur = Some(Given { name: n.into(), file: String::new(), hash: String::new(), old: String::new(), body: String::new() }),
            (Some(("@file", f)), Some(g)) if g.body.is_empty() => g.file = f.into(),
            (Some(("@hash", h)), Some(g)) if g.body.is_empty() => g.hash = h.into(),
            (Some(("@old", o)), Some(g)) if g.body.is_empty() => g.old = o.into(),
            _ if line == "@end" => out.extend(cur.take()),
            (_, Some(g)) => {
                g.body += line;
                g.body.push('\n');
            }
            _ => {}
        }
    }
    out
}

pub fn refused() -> Res<()> {
    match STATE.with(|s| s.borrow_mut().refused.take()) {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

pub fn pass() -> bool {
    STATE.with(|s| std::mem::replace(&mut s.borrow_mut().pass, false))
}

pub fn on() -> bool {
    record().is_some() || std::env::var("PEL_LABEL_GIVEN").is_ok()
}

fn hyps(old: &str) -> (HashMap<String, String>, String) {
    let mut map = HashMap::new();
    let mut concl = String::new();
    let mut prev = "";
    for line in old.lines() {
        if let Some((n, t)) = line.strip_prefix("-- def ").and_then(|l| l.split_once(": ")) {
            map.insert(n.to_string(), t.to_string());
        }
        if let Some((t, n)) = line.rsplit_once(" ==>   -- ") {
            map.insert(n.trim().to_string(), t.trim().to_string());
        }
        if line == "proof" {
            concl = prev.trim().to_string();
        }
        prev = line;
    }
    (map, concl)
}

fn around(n: &str, a: &str, b: &str) -> [String; 2] {
    let (x, y): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let same = x.iter().zip(&y).take_while(|(p, q)| p == q).count();
    let from = same.saturating_sub(80);
    let show = |v: &[char]| {
        let to = (same + 220).min(v.len());
        let head = if from > 0 { "..." } else { "" };
        let tail = if to < v.len() { " ..." } else { "" };
        format!("{head}{}{tail}", v[from.min(v.len())..to].iter().collect::<String>())
    };
    [format!("- {n}: {}", show(&x)), format!("+ {n}: {}", show(&y))]
}

fn changes(old: &str, g: &Goal, defs: &[String]) -> Vec<String> {
    let (was, concl) = hyps(old);
    let mut now: HashMap<String, String> = g.asms.iter().map(|(n, t)| (n.clone(), format!("({})", show(t)))).collect();
    now.extend(defs.iter().filter_map(|d| d.strip_prefix("-- def ").and_then(|l| l.split_once(": ")).map(|(n, t)| (n.to_string(), t.to_string()))));
    let mut out = vec![];
    let mut names: Vec<&String> = was.keys().chain(now.keys()).collect();
    names.sort();
    names.dedup();
    for n in names {
        match (was.get(n), now.get(n)) {
            (Some(a), Some(b)) if a != b => out.extend(around(n, a, b)),
            (Some(a), None) => out.push(format!("- {n}: {}", cut(a, 300))),
            (None, Some(b)) => out.push(format!("+ {n}: {}", cut(b, 300))),
            _ => {}
        }
    }
    let c = format!("({})", show(&g.concl));
    if concl != c {
        out.extend(around("goal", &concl, &c));
    }
    out
}

fn located(e: &str, file: &str) -> String {
    let mut out = String::new();
    let mut rest = e;
    while let Some(i) = rest.find("line ") {
        let after = &rest[i + 5..];
        let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
        let starts = i == 0 || !rest[..i].ends_with(|c: char| c.is_alphanumeric());
        out += &rest[..i];
        match !digits.is_empty() && starts && after[digits.len()..].starts_with(':') {
            true => out += &format!("{file} line {digits}"),
            false => out += &format!("line {digits}"),
        }
        rest = &after[digits.len()..];
    }
    out + rest
}

pub fn visit(text: &str, g: &Goal, b: &[Cmd], thms: &std::collections::BTreeMap<String, Thm>, run: &mut dyn FnMut(Option<&[Cmd]>) -> Res<Thm>) -> Res<Thm> {
    let (name, parent, seq) = STATE.with(|s| {
        let mut s = s.borrow_mut();
        let base = slug(text);
        let n = s.count.entry(base.clone()).or_insert(0);
        *n += 1;
        let name = match *n {
            1 => base,
            k => format!("{base}.{k}"),
        };
        let parent = s.stack.last().cloned().unwrap_or_default();
        s.stack.push(name.clone());
        s.seq += 1;
        if s.given.is_none() {
            s.given = Some(load());
        }
        (name, parent, s.seq)
    });
    let admit = g.asms.iter().find(|a| a.0 == "admit%all").map(|a| a.1.clone());
    let shown = Goal { asms: g.asms.iter().filter(|a| a.0 != "admit%all").cloned().collect(), concl: g.concl.clone() };
    let g = &shown;
    let uses = defs(g, thms);
    let key = hash(g, &uses);
    let (line, what) = kind(text);
    let statement = statement(g, &uses);
    if let Some(prefix) = record() {
        let dir = format!("{prefix}.goals");
        let _ = std::fs::create_dir_all(&dir);
        let _ = std::fs::write(format!("{dir}/{name}.thy"), &statement);
        let _ = std::fs::write(format!("{dir}/{name}.script"), written(b) + "\n");
    }
    let (r, h) = match crate::tactic::mach_state(&g.concl).map(|t| crate::syntax::strip_app(&t)) {
        Some((_, parts)) if parts.len() == 5 => (show(&parts[0]), show(&parts[4])),
        _ => (String::new(), String::new()),
    };
    let hyps: Vec<String> = g.asms.iter().map(|(n, t)| format!("{n}\u{1f}{}", cut(&show(t), 400))).collect();
    let base = |status: &str, ms: u128, msg: &str, file: &str| {
        vec![
            seq.to_string(),
            name.clone(),
            text.to_string(),
            line.map(|n| n.to_string()).unwrap_or_default(),
            what.clone(),
            parent.clone(),
            key.clone(),
            status.to_string(),
            ms.to_string(),
            cut(msg, 1500),
            file.to_string(),
            r.clone(),
            h.clone(),
            cut(&show(&g.concl), 600),
            hyps.join("\u{1e}"),
        ]
    };
    row(&base("running", 0, "", ""));
    let given = STATE.with(|s| {
        let s = s.borrow();
        let l = s.given.as_ref()?;
        l.iter().position(|x| x.hash == key && stem(&x.name) == stem(&name)).or_else(|| l.iter().position(|x| x.name == name))
    });
    let start = std::time::Instant::now();
    let (got, status, file) = match given {
        Some(i) => {
            let (file, want, old, body) = STATE.with(|s| {
                let s = s.borrow();
                let x = &s.given.as_ref().expect("given")[i];
                (x.file.clone(), x.hash.clone(), x.old.clone(), x.body.clone())
            });
            if want != key {
                let old_text = std::fs::read_to_string(&old).unwrap_or_default();
                let mut lines = vec![format!(
                    "[given: {name}] the proof in {file} was written for another goal at label {name} ({text}): the goal in {old} has hash {want}, the goal now has hash {key}"
                )];
                let diff = changes(&old_text, g, &uses);
                lines.push(format!("  what changed ({} lines; - before, + now):", diff.len()));
                lines.extend(diff.iter().take(24).map(|l| format!("    {l}")));
                (Err(lines.join("\n")), "stale", file)
            } else {
                let parsed = crate::syntax::lex(&format!("{body}\nqed")).and_then(|toks| crate::tactic::parse_cmds(&mut crate::syntax::Parser { toks: &toks, pos: 0 }, "qed"));
                let got = match parsed {
                    Err(e) => Err(format!("[given: {name}] {}", located(&e, &file))),
                    Ok(cmds) => {
                        let free = (crate::auto::deadline(None), crate::auto::step_limit(None));
                        crate::cert::enter(None);
                        let was = GIVING.with(|g| g.replace(true));
                        let got = run(Some(&cmds));
                        GIVING.with(|g| g.set(was));
                        crate::cert::leave();
                        crate::auto::deadline(free.0);
                        crate::auto::step_limit(free.1);
                        got.map_err(|e| format!("[given: {name}] {}", located(&e, &file)))
                    }
                };
                let status = if got.is_ok() { "given" } else { "given_failed" };
                (got, status, file)
            }
        }
        None => {
            let cert = crate::cert::key(&hash(g, &[]), &written(b));
            let kept = crate::cert::find(&cert).and_then(|tape| {
                STATE.with(|s| s.borrow_mut().pass = true);
                crate::cert::enter(Some(tape.clone()));
                let got = run(None);
                crate::cert::leave();
                if let (Err(e), true) = (&got, std::env::var("PEL_CERT_DEBUG").is_ok()) {
                    eprintln!("CERT {name}: {}", e.lines().take(3).collect::<Vec<_>>().join(" | "));
                }
                if got.is_err() && crate::auto::late() {
                    crate::auto::revive();
                }
                got.ok().map(|th| (th, tape))
            });
            match kept {
                Some((th, tape)) => {
                    crate::cert::keep(&cert, tape);
                    (Ok(th), "replayed", String::new())
                }
                None => {
                    STATE.with(|s| s.borrow_mut().pass = true);
                    crate::cert::enter(None);
                    let got = run(None);
                    let tape = crate::cert::leave();
                    let status = match &got {
                        Ok(th) if admit.as_ref().is_some_and(|a| th.hyps().contains(a)) => "admitted",
                        Ok(_) => "proved",
                        Err(_) if crate::auto::late() => "timeout",
                        Err(_) => "failed",
                    };
                    if status == "proved" {
                        crate::cert::keep(&cert, tape);
                    }
                    (got, status, String::new())
                }
            }
        }
    };
    let msg = match &got {
        Err(e) => e.lines().filter(|l| !l.trim().is_empty()).take(6).collect::<Vec<_>>().join("\n"),
        Ok(_) => String::new(),
    };
    row(&base(status, start.elapsed().as_millis(), &msg, &file));
    if let Err(e) = &got {
        if !file.is_empty() {
            STATE.with(|s| s.borrow_mut().refused.get_or_insert_with(|| e.clone()).clone());
        }
    }
    STATE.with(|s| s.borrow_mut().stack.pop());
    got
}
