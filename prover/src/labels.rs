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
    GIVING.with(|g| g.get()) || crate::request::var("PEL_GIVEN_CHECK").is_ok()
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

thread_local! {
    static SHOWN: RefCell<pel_hol::term::FxMap<pel_hol::term::Term, String>> = RefCell::new(Default::default());
}

pub fn forget() {
    SHOWN.with(|m| *m.borrow_mut() = Default::default());
}

fn shown(t: &pel_hol::term::Term) -> String {
    if let Some(s) = SHOWN.with(|m| m.borrow().get(t).cloned()) {
        return s;
    }
    let s = show(t);
    SHOWN.with(|m| {
        let mut m = m.borrow_mut();
        if m.len() > 20_000 {
            m.clear();
        }
        m.insert(t.clone(), s.clone());
    });
    s
}

pub fn fnv(s: &str) -> u64 {
    s.bytes().fold(0xcbf29ce484222325, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3))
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
            out.push(format!("-- def {}_def: {}", names[i], shown(th.concl())));
            consts(th.concl(), &mut names);
        }
        i += 1;
    }
    out.sort();
    out
}

pub fn hash(g: &Goal, defs: &[String]) -> String {
    let texts: Vec<String> = g.asms.iter().map(|(_, t)| shown(t)).collect();
    hash_of(g, &texts, &show(&g.concl), defs)
}

fn hash_of(g: &Goal, shown: &[String], concl: &str, defs: &[String]) -> String {
    let mut lines: Vec<String> = g.asms.iter().zip(shown).map(|((n, _), t)| format!("{n}: {t}")).collect();
    lines.sort();
    lines.push(concl.to_string());
    lines.extend(defs.iter().cloned());
    let mut h: u64 = 0xcbf29ce484222325;
    for b in lines.join("\n").bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

pub fn statement(g: &Goal, defs: &[String]) -> String {
    let shown: Vec<String> = g.asms.iter().map(|(_, t)| show(t)).collect();
    statement_of(g, &shown, &show(&g.concl), defs)
}

fn statement_of(g: &Goal, shown: &[String], concl: &str, defs: &[String]) -> String {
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
    for ((name, _), t) in g.asms.iter().zip(shown) {
        out += &format!("  ({t}) ==>   -- {name}\n");
        script += &format!("take \"{name}\"\n");
    }
    out + &format!("  ({concl})\n{script}")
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
    crate::request::var("PEL_LABEL_RECORD").ok()
}

fn row(fields: &[String]) {
    use std::io::Write;
    let Some(prefix) = record() else { return };
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(format!("{prefix}.labels.tsv")) {
        let _ = writeln!(f, "{}", fields.iter().map(|s| esc(s)).collect::<Vec<_>>().join("\t"));
    }
}

fn load() -> Vec<Given> {
    let Ok(path) = crate::request::var("PEL_LABEL_GIVEN") else { return vec![] };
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
    record().is_some() || crate::request::var("PEL_LABEL_GIVEN").is_ok()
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
    let mut now: HashMap<String, String> = g.asms.iter().map(|(n, t)| (n.to_string(), format!("({})", show(t)))).collect();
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

pub(crate) struct SavedScript {
    hash: u64,
    file: Option<std::path::PathBuf>,
}

type ScriptCell = std::cell::OnceCell<SavedScript>;

fn save_script(b: &[Cmd], cache: Option<&ScriptCell>, path: Option<std::path::PathBuf>) -> u64 {
    use std::io::Write;
    let saved = cache.and_then(ScriptCell::get);
    if let Some(dest) = &path {
        let _ = std::fs::remove_file(dest);
        if let Some(s) = saved {
            if let Some(src) = &s.file {
                if src.parent() == dest.parent() && std::fs::hard_link(src, dest).is_ok() {
                    return s.hash;
                }
            }
        }
    } else if let Some(s) = saved {
        return s.hash;
    }
    let mut script = written(b);
    let hash = crate::cert::script_hash(&script);
    script.push('\n');
    let file = path.filter(|p| std::fs::File::create_new(p).and_then(|mut f| f.write_all(script.as_bytes())).is_ok());
    if let Some(cell) = cache {
        let _ = cell.set(SavedScript { hash, file });
    }
    hash
}

#[test]
fn saved_goals_are_replaced_individually() {
    use std::fs;
    let dir = std::env::temp_dir().join(format!("pel-goals-{}-{}", std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
    fs::create_dir(&dir).unwrap();
    let a = dir.join("a.script");
    let b = dir.join("b.script");
    let c = dir.join("c.script");
    let cmds = [Cmd::Tac("assumption".into(), vec![], 1)];
    let cache = ScriptCell::new();
    let hash = crate::cert::script_hash("assumption");
    for path in [&a, &b] {
        assert_eq!(save_script(&cmds, Some(&cache), Some(path.clone())), hash);
        assert_eq!(fs::read_to_string(path).unwrap(), "assumption\n");
    }
    assert_eq!(save_script(&cmds, Some(&cache), None), hash);
    save_script(&[], None, Some(b.clone()));
    assert_eq!(fs::read_to_string(&b).unwrap(), "\n");
    assert_eq!(fs::read_to_string(&a).unwrap(), "assumption\n");
    fs::remove_file(a).unwrap();
    assert_eq!(save_script(&cmds, Some(&cache), Some(c.clone())), hash);
    assert_eq!(fs::read_to_string(c).unwrap(), "assumption\n");
    fs::remove_dir_all(dir).unwrap();
}

pub(crate) fn visit(text: &str, g: &Goal, b: &[Cmd], cache: Option<&ScriptCell>, thms: &std::collections::BTreeMap<String, Thm>, run: &mut dyn FnMut(Option<&[Cmd]>) -> Res<Thm>) -> Res<Thm> {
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
    let filtered = admit.as_ref().map(|_| Goal { asms: g.asms.iter().filter(|a| a.0 != "admit%all").cloned().collect(), concl: g.concl.clone() });
    let g = filtered.as_ref().unwrap_or(g);
    let compact = crate::request::compact_labels() && admit.is_none() && crate::quick::focus().is_none()
        && crate::request::var("PEL_LABEL_GIVEN").is_err() && !giving();
    let (uses, key, path, details) = if compact {
        (vec![], String::new(), None, None)
    } else {
        let uses = defs(g, thms);
        let shown: Vec<String> = g.asms.iter().map(|(_, t)| self::shown(t)).collect();
        let concl = show(&g.concl);
        let key = hash_of(g, &shown, &concl, &uses);
        let path = record().map(|prefix| {
            let dir = format!("{prefix}.goals");
            let _ = std::fs::create_dir_all(&dir);
            let _ = std::fs::write(format!("{dir}/{name}.thy"), statement_of(g, &shown, &concl, &uses));
            std::path::PathBuf::from(format!("{dir}/{name}.script"))
        });
        let (r, h) = match crate::tactic::mach_state(&g.concl).map(|t| crate::syntax::strip_app(&t)) {
            Some((_, parts)) if parts.len() == 7 => (show(&parts[0]), show(&parts[4])),
            _ => (String::new(), String::new()),
        };
        let hyps: Vec<String> = g.asms.iter().zip(&shown).map(|((n, _), t)| format!("{n}\u{1f}{}", cut(t, 400))).collect();
        (uses, key, path, Some((r, h, cut(&concl, 600), hyps.join("\u{1e}"))))
    };
    let script = save_script(b, cache, path);
    let emit = |status: &str, ms: u128, msg: &str, file: &str| {
        let Some((r, h, concl, hyps)) = &details else { return };
        let (line, what) = kind(text);
        row(&[
            seq.to_string(),
            name.clone(),
            text.to_string(),
            line.map(|n| n.to_string()).unwrap_or_default(),
            what,
            parent.clone(),
            key.clone(),
            status.to_string(),
            ms.to_string(),
            cut(msg, 1500),
            file.to_string(),
            r.clone(),
            h.clone(),
            concl.clone(),
            hyps.clone(),
        ]);
    };
    if crate::quick::focus().is_some_and(|f| f != name) {
        STATE.with(|s| s.borrow_mut().stack.pop());
        emit("admitted", 0, "", "");
        return crate::quick::admit(&g.concl);
    }
    emit("running", 0, "", "");
    let given = STATE.with(|s| {
        let s = s.borrow();
        let l = s.given.as_ref()?;
        l.iter().position(|x| x.hash == key && stem(&x.name) == stem(&name)).or_else(|| l.iter().position(|x| x.name == name))
    });
    let start = std::time::Instant::now();
    let generated = (cache.is_some() || b.is_empty()) && !b.iter().any(crate::tactic::nested);
    let mut fragment = crate::fragments::begin(g, script, generated && given.is_none() && admit.is_none() && parent.is_empty());
    let (got, status, file) = match (given, fragment.reuse(g, thms)) {
        (None, Some(proof)) => (Ok(proof), "replayed", String::new()),
        (Some(i), _) => {
            let (file, want, old, body) = STATE.with(|s| {
                let s = s.borrow();
                let x = &s.given.as_ref().expect("given")[i];
                (x.file.clone(), x.hash.clone(), x.old.clone(), x.body.clone())
            });
            if want != key && std::env::var("PEL_GIVEN_REUSE").is_err() {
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
        (None, None) => {
            let (cert, shape) = crate::cert::label_key(g, script);
            let kept = crate::cert::find(&cert).or_else(|| crate::cert::near(&cert, &shape).inspect(|_| crate::stats::count("cert near"))).and_then(|tape| {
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
                    crate::cert::keep_shaped(&cert, tape, Some(&shape));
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
                        crate::cert::keep_shaped(&cert, tape, Some(&shape));
                    }
                    (got, status, String::new())
                }
            }
        }
    };
    fragment.finish(g, &got);
    let msg = match &got {
        Err(e) => e.lines().filter(|l| !l.trim().is_empty()).take(6).collect::<Vec<_>>().join("\n"),
        Ok(_) => String::new(),
    };
    emit(status, start.elapsed().as_millis(), &msg, &file);
    if let Err(e) = &got {
        if !file.is_empty() {
            STATE.with(|s| s.borrow_mut().refused.get_or_insert_with(|| e.clone()).clone());
        }
    }
    STATE.with(|s| s.borrow_mut().stack.pop());
    if crate::quick::focus().is_some() {
        let ms = start.elapsed().as_millis();
        let said = match &got {
            Ok(_) => format!("[focus] label {name} ({text}): {status} in {ms} ms"),
            Err(e) => format!("[focus] label {name} ({text}): {status} in {ms} ms\n{e}"),
        };
        crate::quick::stop(&said);
        return Err(said);
    }
    got
}

pub fn line_of(pc: u128, kind: char, occurrence: usize) -> Option<u32> {
    thread_local! {
        static PLACES: Vec<(u128, u32, char)> = crate::request::var("PEL_PLACES").ok().and_then(|p| std::fs::read_to_string(p).ok()).map(|t| t.lines().filter_map(|l| {
            let mut w = l.split(' ');
            Some((w.next()?.parse().ok()?, w.next()?.parse().ok()?, w.next().and_then(|k| k.chars().next()).unwrap_or(' ')))
        }).collect()).unwrap_or_default();
    }
    PLACES.with(|p| p.iter().filter(|x| x.0 == pc && x.2 == kind).nth(occurrence).or_else(|| p.iter().find(|x| x.0 == pc)).map(|x| x.1))
}

#[test]
fn compact_worker_goals_still_run_the_proof() -> Res<()> {
    let _ = crate::tactic::Context::new()?;
    let t = crate::syntax::term("T")?;
    let goal = Goal { asms: vec![("h".into(), t.clone())].into(), concl: t.clone() };
    let file = std::env::temp_dir().join(format!("pel-labels-{}-{}", std::process::id(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()));
    let path = file.to_str().unwrap().to_owned();
    for mode in ["1", "0"] {
        crate::request::begin(HashMap::from([
            ("PEL_LABEL_RECORD".into(), Some(path.clone())),
            ("PEL_LABEL_COMPACT".into(), Some(mode.into())),
        ]));
        let got = visit("closed", &goal, &[], None, &Default::default(), &mut |other| {
            assert!(other.is_none());
            Thm::assume(&t)
        })?;
        assert_eq!(got.hyps(), std::slice::from_ref(&t));
        let err = visit("open", &goal, &[], None, &Default::default(), &mut |_| Err("unproved".into())).err();
        assert_eq!(err.as_deref(), Some("unproved"));
        crate::request::finish();
        assert!(!crate::request::compact_labels());
        assert_eq!(file.with_extension("goals").is_dir(), mode == "0");
        assert_eq!(file.with_extension("labels.tsv").is_file(), mode == "0");
    }
    let log = std::fs::read_to_string(file.with_extension("labels.tsv")).unwrap();
    assert!(log.contains("proved") && log.contains("unproved"));
    std::fs::remove_dir_all(file.with_extension("goals")).unwrap();
    std::fs::remove_file(file.with_extension("labels.tsv")).unwrap();
    Ok(())
}
