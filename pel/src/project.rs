use crate::modular;
use crate::syntax::{self, Expr, ExprKind, FnDef, Item, Stmt, StmtKind, Type};
use crate::Res;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const MODEL: [(&str, &str); 16] = [
    ("bool", include_str!("../../prover/theories/bool.thy")),
    ("num", include_str!("../../prover/theories/num.thy")),
    ("tree", include_str!("../../prover/theories/tree.thy")),
    ("arith", include_str!("../../prover/theories/arith.thy")),
    ("pel", include_str!("../../prover/theories/pel.thy")),
    ("borrow", include_str!("../../prover/theories/borrow.thy")),
    ("arm", include_str!("../../prover/theories/arm.thy")),
    ("machine", include_str!("../../prover/theories/machine.thy")),
    ("decoding", include_str!("../../prover/theories/decoding.thy")),
    ("link", include_str!("../../prover/theories/link.thy")),
    ("modular", include_str!("../../prover/theories/modular.thy")),
    ("calls", include_str!("../../prover/theories/calls.thy")),
    ("program", include_str!("../../prover/theories/program.thy")),
    ("function", include_str!("../../prover/theories/function.thy")),
    ("image", include_str!("../../prover/theories/image.thy")),
    ("direct", include_str!("../../prover/theories/direct.thy")),
];

const STD: [(&str, &str); 7] = [
    ("digits.peli", include_str!("../../lib/digits.peli")),
    ("span_digits.peli", include_str!("../../lib/span_digits.peli")),
    ("span_digits.pel", include_str!("../../lib/span_digits.pel")),
    ("parse_dec.peli", include_str!("../../lib/parse_dec.peli")),
    ("parse_dec.pel", include_str!("../../lib/parse_dec.pel")),
    ("put_dec.peli", include_str!("../../lib/put_dec.peli")),
    ("put_dec.pel", include_str!("../../lib/put_dec.pel")),
];

struct Unit {
    name: String,
    file: String,
    contract: String,
    face: Vec<Item>,
    items: Vec<Item>,
    calls: Vec<String>,
}

struct Prover {
    exe: PathBuf,
    out: PathBuf,
    quiet: bool,
}

impl Prover {
    fn run(&self, name: &str, uses: &[PathBuf], thy: &Path, extra: &[String], what: &str) -> Res<PathBuf> {
        self.run_limited(name, uses, thy, extra, what, None)
    }

    fn run_limited(&self, name: &str, uses: &[PathBuf], thy: &Path, extra: &[String], what: &str, limit: Option<u64>) -> Res<PathBuf> {
        let lib = self.out.join(format!("{name}.lib"));
        let mut seed = std::fs::read(thy).map_err(|e| format!("{}: {e}", thy.display()))?;
        for u in uses {
            seed.extend(std::fs::read(u).map_err(|e| format!("{}: {e}", u.display()))?);
        }
        seed.extend(extra.join(" ").as_bytes());
        seed.extend(b"pel-proof-1");
        let key = hex(&crate::exe::sha256(&seed));
        let stamp = self.out.join(format!("{name}.key"));
        let outputs_exist = extra.windows(3).all(|w| w[0] != "--bytes" || Path::new(&w[2]).exists());
        let fresh = std::env::var("PEL_FRESH").is_ok_and(|v| v == "1");
        if !fresh && lib.exists() && outputs_exist && std::fs::read_to_string(&stamp).is_ok_and(|k| k == key) {
            if !self.quiet {
                println!("  {what} (unchanged)");
            }
            return Ok(lib);
        }
        let _ = std::fs::remove_file(&stamp);
        let mut cmd = Command::new(&self.exe);
        for u in uses {
            cmd.arg("--use").arg(u);
        }
        cmd.arg("--save").arg(&lib).arg(thy).args(extra);
        cmd.arg("--export").arg(self.out.join(format!("{name}.holproof")));
        if !self.quiet {
            println!("  proving {what}");
        }
        let (out_path, err_path) = (self.out.join(format!("{name}.out")), self.out.join(format!("{name}.err")));
        let out_file = std::fs::File::create(&out_path).map_err(|e| e.to_string())?;
        let err_file = std::fs::File::create(&err_path).map_err(|e| e.to_string())?;
        cmd.stdout(out_file).stderr(err_file);
        let mut child = cmd.spawn().map_err(|e| format!("cannot run {}: {e}", self.exe.display()))?;
        let start = std::time::Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
                break status;
            }
            if limit.is_some_and(|l| start.elapsed().as_secs() >= l) {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("the proof took longer than {} seconds", limit.unwrap_or(0)));
            }
            std::thread::sleep(std::time::Duration::from_millis(50));
        };
        let stdout = std::fs::read(&out_path).unwrap_or_default();
        let stderr = std::fs::read(&err_path).unwrap_or_default();
        let _ = std::fs::remove_file(&err_path);
        if !status.success() {
            let text = String::from_utf8_lossy(&stderr).to_string() + &String::from_utf8_lossy(&stdout);
            return Err(text);
        }
        std::fs::write(&stamp, key).map_err(|e| e.to_string())?;
        Ok(lib)
    }
}

fn read(path: &Path) -> Res<String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn parse(file: &str, text: &str) -> Res<Vec<Item>> {
    syntax::parse(text).map_err(|e| format!("{file}: {e}"))
}

fn public(items: &[Item]) -> Vec<&FnDef> {
    items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None }).collect()
}

fn walk_expr(e: &Expr, out: &mut Vec<String>) {
    match &e.kind {
        ExprKind::Call(f, args) => {
            out.push(f.clone());
            args.iter().for_each(|a| walk_expr(a, out));
        }
        ExprKind::Len(x) | ExprKind::Not(x) | ExprKind::Neg(x) | ExprKind::Cast(x, _) => walk_expr(x, out),
        ExprKind::Index(x, i) | ExprKind::Bin(_, x, i) => {
            walk_expr(x, out);
            walk_expr(i, out);
        }
        _ => {}
    }
}

fn walk_body(body: &[Stmt], out: &mut Vec<String>) {
    for s in body {
        match &s.kind {
            StmtKind::Let(_, _, _, e) | StmtKind::Assign(_, e) | StmtKind::Return(e) => walk_expr(e, out),
            StmtKind::If(c, a, b) => {
                walk_expr(c, out);
                walk_body(a, out);
                walk_body(b, out);
            }
            StmtKind::While(c, _, _, b) => {
                walk_expr(c, out);
                walk_body(b, out);
            }
            _ => {}
        }
    }
}

fn header(items: &[Item], f: &FnDef) -> Vec<Item> {
    let mut face: Vec<Item> = items.iter().filter(|i| matches!(i, Item::Spec(_))).cloned().collect();
    face.push(Item::Fn(FnDef { body: None, ..f.clone() }));
    face
}

fn unit(
    name: &str,
    file: &str,
    text: &str,
    face_text: Option<(&str, &str)>,
    hints: Option<(&str, &str)>,
    specs: &[String],
) -> Res<Unit> {
    let mut items = parse(file, text)?;
    let found = match hints {
        Some((path, text)) => syntax::hints(text).map_err(|e| format!("{path}: {e}"))?,
        None => vec![],
    };
    let where_ = hints.map(|(p, _)| p).unwrap_or(file);
    syntax::with_hints(&mut items, &found).map_err(|e| format!("{where_}: {e}"))?;
    let fns = public(&items);
    let f = match fns.as_slice() {
        [f] if f.name == name && f.body.is_some() => *f,
        _ => return Err(format!("{file}: the file should hold exactly one fn, named {name}, with a body")),
    };
    let face = match face_text {
        Some((path, text)) => parse(path, text)?,
        None => header(&items, f),
    };
    let mut calls = vec![];
    walk_body(f.body.as_deref().unwrap_or_default(), &mut calls);
    calls.retain(|c| !specs.contains(c));
    calls.sort();
    calls.dedup();
    let contract = face_text.map(|(p, _)| p).unwrap_or(file).to_string();
    Ok(Unit { name: name.into(), file: file.into(), contract, face, items, calls })
}

fn typed(sets: &[&[Item]], file: &str) -> Res<()> {
    let mut items: Vec<Item> = vec![];
    for item in sets.iter().flat_map(|s| s.iter()) {
        let same = |old: &Item| match (old, item) {
            (Item::Spec(a), Item::Spec(b)) => a.name == b.name,
            (Item::Fn(a), Item::Fn(b)) => a.name == b.name,
            _ => false,
        };
        if !items.iter().any(same) {
            items.push(item.clone());
        }
    }
    crate::elab::check("module", &items, &pel_kernel::package::modules(&[])).map_err(|e| format!("{file}: {e}"))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn cache_root() -> PathBuf {
    if let Ok(dir) = std::env::var("PEL_CACHE") {
        return PathBuf::from(dir);
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| ".".into());
    Path::new(&home).join(".cache").join("pel")
}

fn model(prover: &Prover) -> Res<Vec<PathBuf>> {
    let names = ["base", "arm", "machine", "decoding", "link", "modular", "calls", "program", "function", "image", "direct"];
    if let Ok(dir) = std::env::var("PEL_MODEL") {
        let libs: Vec<PathBuf> = names.iter().map(|n| Path::new(&dir).join(format!("{n}.lib"))).collect();
        if libs.iter().all(|l| l.exists()) {
            return Ok(libs);
        }
    }
    let mut all = String::new();
    for (_, text) in MODEL {
        all += text;
    }
    let dir = cache_root().join(format!("model-{}", &hex(&crate::exe::sha256(all.as_bytes()))[..16]));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if names.iter().all(|n| dir.join(format!("{n}.lib")).exists()) {
        return Ok(names.iter().map(|n| dir.join(format!("{n}.lib"))).collect());
    }
    println!("building the machine model once (a few minutes) in {}", dir.display());
    for (name, text) in MODEL {
        std::fs::write(dir.join(format!("{name}.thy")), text).map_err(|e| e.to_string())?;
    }
    let p = Prover { exe: prover.exe.clone(), out: dir.clone(), quiet: false };
    let base: Vec<String> = ["bool", "num", "tree", "arith", "pel", "borrow"].iter().map(|n| format!("{n}.thy")).collect();
    let mut cmd = Command::new(&p.exe);
    cmd.current_dir(&dir).arg("--save").arg("base.lib").args(&base).arg("--export").arg("base.holproof");
    println!("  proving the base logic");
    let got = cmd.output().map_err(|e| e.to_string())?;
    if !got.status.success() {
        return Err(String::from_utf8_lossy(&got.stderr).to_string());
    }
    let mut uses = vec![dir.join("base.lib")];
    for name in &names[1..] {
        let lib = p.run(name, &uses, &dir.join(format!("{name}.thy")), &[], &format!("the {name} theory"))?;
        uses.push(lib);
    }
    Ok(uses)
}

fn rename(text: &str, names: &HashMap<usize, String>) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find('%') {
        out += &rest[..i];
        let tail = &rest[i + 1..];
        let digits = tail.find(|c: char| !c.is_ascii_digit()).unwrap_or(tail.len());
        rest = &tail[digits..];
    }
    out += rest;
    let mut fixed = String::new();
    let words: Vec<&str> = out.split(' ').collect();
    let mut i = 0;
    while i < words.len() {
        let w = words[i];
        let (open, core) = w.split_at(w.len() - w.trim_start_matches(['(', '~']).len());
        if matches!(core, "s" | "a" | "l") && i + 1 < words.len() {
            let n = words[i + 1];
            let k = n.trim_end_matches(')');
            if let Some(name) = k.parse::<usize>().ok().and_then(|k| names.get(&k)) {
                let shown = match core {
                    "s" => name.clone(),
                    "a" => name.trim_end_matches(".ptr").to_string(),
                    _ => format!("{}.len()", name.trim_end_matches(".ptr")),
                };
                fixed += &format!("{open}{shown}{} ", &n[k.len()..]);
                i += 2;
                continue;
            }
        }
        let core = if let Some(x) = core.strip_prefix("len_") {
            let name = x.trim_end_matches(')');
            format!("{name}.len(){}", &x[name.len()..])
        } else if let Some(x) = core.strip_prefix("v_") {
            x.to_string()
        } else {
            core.to_string()
        };
        fixed += &format!("{open}{core} ");
        i += 1;
    }
    fixed.trim_end().to_string()
}

fn machine(text: &str, names: &HashMap<usize, String>) -> String {
    let words: Vec<&str> = text.split(' ').collect();
    let mut out: Vec<String> = vec![];
    let mut i = 0;
    while i < words.len() {
        let w = words[i];
        let (open, core) = w.split_at(w.len() - w.trim_start_matches(['(', '~']).len());
        let reg = core == "r" || core.strip_prefix('k').is_some_and(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()));
        if reg && i + 1 < words.len() {
            let n = words[i + 1];
            let k = n.trim_end_matches(')');
            if let Some(name) = k.parse::<usize>().ok().and_then(|k| names.get(&k)) {
                out.push(format!("{open}{name}{}", &n[k.len()..]));
                i += 2;
                continue;
            }
        }
        out.push(w.to_string());
        i += 1;
    }
    let mut text = String::new();
    let joined = out.join(" ");
    let mut rest = joined.as_str();
    while let Some(i) = rest.find('%') {
        text += &rest[..i];
        let tail = &rest[i + 1..];
        rest = &tail[tail.find(|c: char| !c.is_ascii_digit()).unwrap_or(tail.len())..];
    }
    text += rest;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut clean = String::new();
    let mut rest = text.as_str();
    while let Some(i) = rest.find("v_") {
        clean += &rest[..i];
        if !rest[..i].chars().last().is_some_and(word) {
            rest = &rest[i + 2..];
        } else {
            clean += "v_";
            rest = &rest[i + 2..];
        }
    }
    let mut text = clean + rest;
    for name in names.values() {
        let Some(x) = name.strip_suffix(".ptr") else { continue };
        let key = format!("({name} + ");
        while let Some(at) = text.find(&key) {
            let head = text[..at].trim_end();
            let start = head.rfind(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(0, |p| p + 1);
            let h = &head[start..];
            let heap = h.starts_with('h') && h[1..].chars().all(|c| c.is_ascii_digit());
            let inner = &text[at + key.len()..];
            let mut depth = 0usize;
            let end = inner.char_indices().find_map(|(j, c)| match c {
                '(' => {
                    depth += 1;
                    None
                }
                ')' if depth == 0 => Some(j),
                ')' => {
                    depth -= 1;
                    None
                }
                _ => None,
            });
            let Some(end) = end else { break };
            let index = &inner[..end];
            let rest = &inner[end + 1..];
            text = match heap {
                true => format!("{}{x}[{index}]{rest}", &text[..start]),
                false => format!("{}({x}.at + {index}){rest}", &text[..at]),
            };
        }
    }
    text
}

fn explain(unit: &str, file: &str, step: &str, text: &str, names: &HashMap<usize, String>) -> String {
    let what = match step {
        "face" => format!("{file}: the interface of {unit} could not be set up"),
        "leaf" => format!("{file}: pel could not prove that {unit} meets its contract"),
        "direct" => format!("{file}: pel could not prove that {unit} meets its contract"),
        "caller" => format!("{file}: pel could not prove that {unit} meets its contract, using only the contracts of the functions it calls"),
        _ => format!("{file}: linking failed (this is a bug in pel)"),
    };
    if step == "direct" {
        if let Some((_, tail)) = text.split_once("[source: ") {
            let label = tail.split(']').next().unwrap_or("");
            let mut lines = vec![what, format!("  where: {label}")];
            if let Some((_, goal)) = tail.split_once("while proving ") {
                lines.push(format!("  could not show: {}", machine(goal.lines().next().unwrap_or("").trim(), names)));
            }
            lines.push("  hint: add a requires clause or a loop invariant that states the missing fact, or an assert to find where the proof breaks".into());
            return lines.join("\n");
        }
    }
    let mut lines = vec![what];
    let mut shown = 0;
    let mut case = false;
    for line in text.lines() {
        let t = line.trim_start();
        if t == "in the case" {
            case = true;
            lines.push("  in the case:".into());
            continue;
        }
        if t.starts_with("most used facts:") || t.starts_with("facts never used:") {
            lines.push(format!("  {}", rename(t, names)));
            continue;
        }
        if t.starts_with("unused: ") {
            lines.push(format!("    {}", rename(t, names)));
            continue;
        }
        if t.contains(" times: ") && t.split(' ').next().is_some_and(|n| n.chars().all(|c| c.is_ascii_digit())) {
            lines.push(format!("    {}", rename(t, names)));
            continue;
        }
        let hyp = t.starts_with("h") && t.contains(": ") && t.split(':').next().is_some_and(|h| h[1..].chars().all(|c| c.is_ascii_digit()));
        if hyp && case {
            if shown < 30 {
                lines.push(format!("    known: {}", rename(t.split_once(": ").map_or(t, |p| p.1), names)));
                shown += 1;
            }
            continue;
        }
        if hyp {
            continue;
        }
        if t.starts_with("|-") && case {
            lines.push(format!("  goal: {}", rename(t.trim_start_matches("|- "), names)));
            case = false;
            continue;
        }
        if t.starts_with("|-") {
            break;
        }
        if line.contains(".thy: line") {
            let parts: Vec<&str> = line.split(": ").collect();
            let reason = parts.iter().skip(3).filter(|p| !p.starts_with("line ")).cloned().collect::<Vec<_>>().join(": ");
            lines.push(format!("  reason: {}", rename(&reason, names)));
            continue;
        }
        if t.starts_with("while proving") {
            lines.push(format!("  goal: {}", rename(t.trim_start_matches("while proving "), names)));
            continue;
        }
        if shown < 30 && !t.is_empty() && !t.starts_with("guard") {
            lines.push(format!("    known: {}", rename(t, names)));
            shown += 1;
        }
    }
    lines.push("  hint: add a requires clause or a loop invariant that states the missing fact, or an assert to find where the proof breaks".into());
    lines.join("\n")
}

fn registers(f: &FnDef) -> HashMap<usize, String> {
    let mut names = HashMap::new();
    let mut n = 0;
    for (x, ty) in &f.params {
        match ty {
            Type::Slice(..) => {
                names.insert(n, format!("{x}.ptr"));
                names.insert(n + 1, format!("{x}.len()"));
                n += 2;
            }
            _ => {
                names.insert(n, x.clone());
                n += 1;
            }
        }
    }
    if let Some((r, _)) = &f.result {
        names.insert(n, r.clone());
    }
    for (k, x) in crate::lower::take_names() {
        names.insert(k, x);
    }
    names
}

pub fn build(dir: &str) -> Res<()> {
    let root = Path::new(dir);
    let out = root.join("build");
    std::fs::create_dir_all(&out).map_err(|e| format!("{}: {e}", out.display()))?;
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    let exe = me.with_file_name("pel-prover");
    if !exe.exists() {
        return Err(format!("pel-prover should sit next to pel at {}", exe.display()));
    }
    let prover = Prover { exe, out: out.clone(), quiet: false };
    let mut sources: HashMap<String, (String, String)> = HashMap::new();
    for (name, text) in STD {
        sources.insert(name.to_string(), (format!("std/{name}"), text.to_string()));
    }
    let entries = std::fs::read_dir(root).map_err(|e| format!("{dir}: {e}"))?;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default().to_string();
        if name.ends_with(".pel") || name.ends_with(".peli") || name.ends_with(".hints") || name.ends_with(".tests") {
            sources.insert(name.clone(), (path.display().to_string(), read(&path)?));
        }
    }
    if !sources.contains_key("main.pel") {
        return Err(format!("{dir} has no main.pel"));
    }
    let mut vocab_items: Vec<Item> = vec![];
    let mut vocab_files = vec![];
    let mut keys: Vec<&String> = sources.keys().collect();
    keys.sort();
    for key in keys {
        let (path, text) = &sources[key];
        if key.ends_with(".peli") && !sources.contains_key(&key[..key.len() - 1]) {
            let items = parse(path, text)?;
            if items.iter().all(|i| matches!(i, Item::Spec(_))) {
                vocab_files.push((key.trim_end_matches(".peli").to_string(), path.clone(), items.clone()));
                vocab_items.extend(items);
            }
        }
    }
    let spec_names: Vec<String> = vocab_items
        .iter()
        .filter_map(|i| if let Item::Spec(d) = i { Some(d.name.clone()) } else { None })
        .collect();
    let mut units: Vec<Unit> = vec![];
    let mut order: Vec<String> = vec![];
    fn visit(
        name: &str,
        sources: &HashMap<String, (String, String)>,
        spec_names: &[String],
        units: &mut Vec<Unit>,
        order: &mut Vec<String>,
        open: &mut Vec<String>,
    ) -> Res<()> {
        if order.iter().any(|n| n == name) {
            return Ok(());
        }
        if open.iter().any(|n| n == name) {
            return Err(format!("{name} calls itself through other functions"));
        }
        let Some((file, text)) = sources.get(&format!("{name}.pel")) else {
            return Err(format!("there is no {name}.pel in the project or in the standard library"));
        };
        let face = sources.get(&format!("{name}.peli")).map(|(p, t)| (p.as_str(), t.as_str()));
        let mut local = spec_names.to_vec();
        if let Ok(items) = syntax::parse(text) {
            for i in &items {
                if let Item::Spec(d) = i {
                    local.push(d.name.clone());
                }
            }
        }
        let hints = sources.get(&format!("{name}.hints")).map(|(p, t)| (p.as_str(), t.as_str()));
        let u = unit(name, file, text, face, hints, &local)?;
        open.push(name.into());
        for c in u.calls.clone() {
            visit(&c, sources, spec_names, units, order, open)?;
        }
        open.pop();
        order.push(name.into());
        units.push(u);
        Ok(())
    }
    visit("main", &sources, &spec_names, &mut units, &mut order, &mut vec![])?;
    if let Some((path, text)) = sources.get("main.tests") {
        let found = crate::contract::cases(text).map_err(|e| format!("{path}: {e}"))?;
        let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
        let f = public(&main.face)[0];
        let mut items = vocab_items.clone();
        items.extend(main.face.iter().cloned());
        items.extend(main.items.iter().cloned());
        let problems = crate::contract::check(f, &items, &found).map_err(|e| format!("{path}: {e}"))?;
        if !problems.is_empty() {
            return Err(format!("{path}: the contract of main fails its tests\n  {}", problems.join("\n  ")));
        }
        println!("contract tests: {} passed", found.len());
    }
    let uses = model(&prover)?;
    println!("checking {} function(s): {}", units.len(), order.join(", "));
    let mut vocab_libs = vec![];
    for (name, path, items) in &vocab_files {
        let thy = out.join(format!("vocab_{name}.thy"));
        std::fs::write(&thy, modular::interface(items, &[]).map_err(|e| format!("{path}: {e}"))?).map_err(|e| e.to_string())?;
        let all: Vec<PathBuf> = uses.iter().chain(&vocab_libs).cloned().collect();
        let lib = prover.run(&format!("vocab_{name}"), &all, &thy, &[], &format!("the definitions in {path}"))?;
        vocab_libs.push(lib);
    }
    let mut faces: HashMap<String, PathBuf> = HashMap::new();
    let mut bodies: HashMap<String, PathBuf> = HashMap::new();
    let mut codes: HashMap<String, PathBuf> = HashMap::new();
    let mode = std::env::var("PEL_DIRECT").unwrap_or_default();
    let only = mode != "0" && mode != "1";
    let direct = mode != "0";
    let mut fallbacks: HashMap<String, (String, Vec<PathBuf>, &str)> = HashMap::new();
    let mut jobs = vec![];
    let base: Vec<PathBuf> = uses.iter().chain(&vocab_libs).cloned().collect();
    for u in &units {
        let mut known = vocab_items.clone();
        let mut deps = base.clone();
        let callees: Vec<&Unit> = u.calls.iter().filter_map(|c| units.iter().find(|x| x.name == *c)).collect();
        let mut below: Vec<String> = vec![];
        let mut todo: Vec<String> = u.calls.clone();
        while let Some(c) = todo.pop() {
            if !below.contains(&c) {
                if let Some(x) = units.iter().find(|x| x.name == c) {
                    todo.extend(x.calls.iter().cloned());
                }
                below.push(c);
            }
        }
        for name in order.iter().filter(|n| below.contains(n)) {
            if let Some(c) = units.iter().find(|x| x.name == *name) {
                known.extend(c.face.iter().filter(|i| matches!(i, Item::Spec(_))).cloned());
            }
            deps.push(faces[name].clone());
        }
        let mut sets: Vec<&[Item]> = vec![&vocab_items];
        sets.extend(callees.iter().map(|c| c.face.as_slice()));
        sets.push(&u.items);
        typed(&sets, &u.file)?;
        let text = modular::interface(&u.face, &known).map_err(|e| format!("{}: {e}", u.file))?;
        let thy = out.join(format!("{}_face.thy", u.name));
        if std::fs::read_to_string(&thy).is_ok_and(|old| old != text) {
            println!("note: the contract of {} changed since the last build; read {} again before you trust it", u.name, u.contract);
        }
        std::fs::write(&thy, text).map_err(|e| e.to_string())?;
        let lib = prover
            .run(&format!("{}_face", u.name), &deps, &thy, &[], &format!("the contract of {}", u.name))
            .map_err(|e| explain(&u.name, &u.file, "face", &e, &HashMap::new()))?;
        faces.insert(u.name.clone(), lib.clone());
        let f = public(&u.items)[0];
        let mut deps2 = deps.clone();
        deps2.push(lib);
        let _ = crate::lower::take_names();
        let (text, step) = if u.calls.is_empty() && direct && crate::direct::supported(&u.face, &u.items, &vocab_items) {
            let code = crate::direct::code(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
            let thy = out.join(format!("{}_code.thy", u.name));
            std::fs::write(&thy, code).map_err(|e| e.to_string())?;
            let lib = prover
                .run(&format!("{}_code", u.name), &deps2, &thy, &[], &format!("the machine code of {}", u.name))
                .map_err(|e| explain(&u.name, &u.file, "leaf", &e, &HashMap::new()))?;
            let printed = read(&out.join(format!("{}_code.out", u.name)))?;
            let old = modular::leaf(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
            if !only {
                fallbacks.insert(u.name.clone(), (old, deps2.clone(), "leaf"));
            }
            deps2.push(lib.clone());
            codes.insert(u.name.clone(), lib);
            (crate::direct::proof(&u.face, &u.items, &vocab_items, &printed), "direct")
        } else if only && u.calls.is_empty() {
            modular::leaf(&u.face, &u.items, &vocab_items).map_err(|e| format!("{}: {e}", u.file))?;
            return Err(format!("{}: the machine-level proof cannot handle {} yet", u.file, u.name));
        } else if u.calls.is_empty() {
            (modular::leaf(&u.face, &u.items, &vocab_items), "leaf")
        } else {
            let mut theirs: Vec<Vec<Item>> = vec![vocab_items.clone()];
            theirs.extend(callees.iter().map(|c| c.face.clone()));
            if direct && crate::caller::supported(&u.face, &theirs, &u.items) {
                let code = crate::caller::code(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
                let thy = out.join(format!("{}_code.thy", u.name));
                std::fs::write(&thy, code).map_err(|e| e.to_string())?;
                let lib = prover
                    .run(&format!("{}_code", u.name), &deps2, &thy, &[], &format!("the machine code of {}", u.name))
                    .map_err(|e| explain(&u.name, &u.file, "caller", &e, &HashMap::new()))?;
                let printed = read(&out.join(format!("{}_code.out", u.name)))?;
                let old = modular::caller(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
                if !only {
                    fallbacks.insert(u.name.clone(), (old, deps2.clone(), "caller"));
                }
                deps2.push(lib.clone());
                codes.insert(u.name.clone(), lib);
                (crate::caller::proof(&u.face, &theirs, &u.items, &vocab_items, &printed), "direct")
            } else if only {
                modular::caller(&u.face, &theirs, &u.items).map_err(|e| format!("{}: {e}", u.file))?;
                return Err(format!("{}: the machine-level proof cannot handle {} yet", u.file, u.name));
            } else {
                (modular::caller(&u.face, &theirs, &u.items), "caller")
            }
        };
        let names = registers(f);
        let (text, step) = match (text, fallbacks.get(&u.name)) {
            (Err(e), Some((old, deps, back))) if step == "direct" => {
                println!("  the machine-level proof of {} could not be set up ({e}); proving it through the compiler instead", u.name);
                let (old, back) = (old.clone(), *back);
                deps2 = deps.clone();
                codes.remove(&u.name);
                fallbacks.remove(&u.name);
                (Ok(old), back)
            }
            (text, _) => (text, step),
        };
        let text = text.map_err(|e| format!("{}: {e}", u.file))?;
        let thy = out.join(format!("{}_body.thy", u.name));
        std::fs::write(&thy, text).map_err(|e| e.to_string())?;
        jobs.push((u.name.clone(), u.file.clone(), step, names, deps2, thy));
    }
    let results: Vec<Res<PathBuf>> = std::thread::scope(|scope| {
        let mut out = vec![];
        for chunk in jobs.chunks(4) {
            let handles: Vec<_> = chunk
                .iter()
                .map(|(name, _, _, _, deps, thy)| {
                    let prover = &prover;
                    let limit = fallbacks.contains_key(name).then(|| {
                        std::env::var("PEL_DIRECT_LIMIT").ok().and_then(|v| v.parse().ok()).unwrap_or(240)
                    });
                    scope.spawn(move || {
                        prover.run_limited(&format!("{name}_body"), deps, thy, &[], &format!("{name} meets its contract"), limit)
                    })
                })
                .collect();
            for h in handles {
                out.push(h.join().unwrap_or_else(|_| Err("a proof thread failed".into())));
            }
        }
        out
    });
    for ((name, file, step, names, _, thy), got) in jobs.iter().zip(results) {
        let got = match (got, fallbacks.get(name)) {
            (Err(_), Some((old, deps, _))) => {
                println!("  the machine-level proof of {name} failed; proving it through the compiler instead");
                codes.remove(name);
                let _ = std::fs::copy(thy, out.join(format!("{name}_direct.thy")));
                std::fs::write(thy, old).map_err(|e| e.to_string())?;
                prover.run(&format!("{name}_body"), deps, thy, &[], &format!("{name} meets its contract"))
            }
            (got, _) => got,
        };
        let step = match fallbacks.get(name) {
            Some((_, _, back)) if !codes.contains_key(name) => back,
            _ => step,
        };
        let lib = got.map_err(|e| explain(name, file, step, &e, names))?;
        bodies.insert(name.clone(), lib);
    }
    fn tree(name: &str, units: &[Unit]) -> String {
        let u = units.iter().find(|u| u.name == name).map(|u| u.calls.clone()).unwrap_or_default();
        match u.is_empty() {
            true => format!("pel_{name}:{name}"),
            false => format!("pel_{name}:{name}({})", u.iter().map(|c| tree(c, units)).collect::<Vec<_>>().join(",")),
        }
    }
    let main = units.iter().find(|u| u.name == "main").ok_or("no main")?;
    let shape = tree("main", &units);
    let text = modular::link(&main.face, "program", &[shape.as_str()]).map_err(|e| format!("main.pel: {e}"))?;
    let thy = out.join("program.thy");
    std::fs::write(&thy, text).map_err(|e| e.to_string())?;
    let mut all = base.clone();
    for name in &order {
        all.push(faces[name].clone());
        if let Some(code) = codes.get(name) {
            all.push(code.clone());
        }
        all.push(bodies[name].clone());
    }
    let bin = out.join("program.bin");
    let extra = vec!["--bytes".to_string(), "program_machine".to_string(), bin.display().to_string()];
    prover
        .run("program", &all, &thy, &extra, "the linked machine code")
        .map_err(|e| explain("main", "main.pel", "link", &e, &HashMap::new()))?;
    let f = public(&main.items)[0];
    let split = match f.params.as_slice() {
        [(_, Type::Slice(false, ..)), (_, Type::Slice(true, ..))] => true,
        [(_, Type::Slice(true, ..)), (_, Type::Name(..))] => false,
        _ => return Err("main.pel: main should be fn main(input: &[u8], out: &mut [u8]) -> (r: usize)".into()),
    };
    let code = std::fs::read(&bin).map_err(|e| e.to_string())?;
    let file = crate::exe::executable(&code, split)?;
    let name = root
        .canonicalize()
        .ok()
        .and_then(|p| p.file_name().map(|n| n.to_string_lossy().to_string()))
        .unwrap_or_else(|| "program".into());
    let target = out.join(&name);
    std::fs::write(&target, file).map_err(|e| e.to_string())?;
    set_mode(&target)?;
    println!("proved and linked {} bytes of ARM64 code", code.len());
    println!("wrote {}", target.display());
    println!("theorem: program_machine_code in {}", out.join("program.thy").display());
    Ok(())
}

fn set_mode(path: &Path) -> Res<()> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("{}: {e}", path.display()))
}
