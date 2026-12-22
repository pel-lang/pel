use crate::Res;
use crate::project::reading::Window;
use std::path::Path;
use std::sync::Arc;
#[path = "flowgen.rs"]
pub mod flowgen;
#[path = "sepev.rs"]
pub mod sepev;
#[path = "sepfacts.rs"]
pub mod sepfacts;

pub fn chosen() -> bool {
    std::env::var("PEL_LOGIC").is_ok_and(|v| v == "sep") || old_off()
}

pub fn old_off() -> bool {
    std::env::var("PEL_OLD").is_ok_and(|v| v == "0")
}

static REFUSED: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(vec![]);

static LEFT: std::sync::Mutex<Vec<(String, String)>> = std::sync::Mutex::new(vec![]);

pub fn left(name: &str) -> Option<String> {
    let l = LEFT.lock().ok()?;
    l.iter().rev().find(|x| x.0 == name).map(|x| x.1.clone())
}

pub fn refuse(name: &str, why: &str) {
    if let Ok(mut l) = LEFT.lock() {
        match l.iter_mut().find(|x| x.0 == name) {
            Some(x) if x.1.split("; ").any(|w| w == why) => {}
            Some(x) => x.1 = format!("{}; {why}", x.1),
            None => l.push((name.to_string(), why.to_string())),
        }
    }
    match old_off() {
        true => {
            println!("  {name}: error: no proof on the new path ({why})");
            if let Ok(mut r) = REFUSED.lock() {
                if !r.iter().any(|x| x.starts_with(&format!("{name}: "))) {
                    r.push(format!("{name}: {why}"));
                }
            }
        }
        false => println!("  {name}: old path ({why})"),
    }
}

#[derive(Default)]
struct Specs {
    all: String,
    abstract_specs: bool,
    rules: Vec<String>,
    lemmas: Vec<(String, String)>,
    uses: std::collections::HashMap<String, Vec<String>>,
    checked: std::collections::HashSet<String>,
}

thread_local! {
    static SPECS: std::cell::RefCell<Arc<Specs>> = std::cell::RefCell::default();
}

pub(crate) fn join_rules() -> Vec<String> {
    SPECS.with(|s| s.borrow().rules.clone())
}

pub fn set_specs(sets: &[&[crate::syntax::Item]]) {
    SPECS.with(|s| *s.borrow_mut() = Arc::new(collect_specs(sets)));
}

fn collect_specs(sets: &[&[crate::syntax::Item]]) -> Specs {
    use crate::syntax::{ExprKind, Item};
    let scope = crate::modular::proof_scope(sets);
    let mut specs = Specs { all: crate::modular::unfolds(sets), rules: crate::lower::join_rules(sets), ..Specs::default() };
    if let Some(names) = scope {
        specs.rules.retain(|r| names.iter().any(|n| r.strip_prefix("rule_") == Some(n)));
    }
    for item in sets.iter().flat_map(|s| s.iter()) {
        if let Item::Fn(f) = item {
            if !f.checks.is_empty() {
                specs.checked.insert(f.name.clone());
            }
            if f.ghost && f.ensures.len() == 1 && scope.is_none_or(|names| names.contains(&f.name)) {
                if let ExprKind::Call(head, _) = &f.ensures[0].kind {
                    let entry = (head.clone(), format!("lemma_{}", f.name));
                    if !specs.lemmas.contains(&entry) {
                        specs.lemmas.push(entry);
                    }
                }
            }
        }
        let Item::Spec(d) = item else { continue };
        if scope.is_some_and(|names| !names.contains(&d.name)) {
            specs.abstract_specs = true;
            continue;
        }
        if d.measure.is_some() || d.opaque {
            continue;
        }
        let calls = std::cell::RefCell::new(Vec::new());
        crate::lower::rebuild(&d.body, &|x| {
            if let ExprKind::Call(name, _) = &x.kind {
                calls.borrow_mut().push(format!("spec_{name}"));
            }
            None
        });
        specs.uses.insert(format!("spec_{}", d.name), calls.into_inner());
    }
    specs
}

fn specs() -> String { SPECS.with(|s| s.borrow().all.clone()) }

fn has_specs() -> bool {
    SPECS.with_borrow(|s| s.abstract_specs || !s.all.is_empty())
}

pub(crate) fn plain_heads(callee: &str) -> String {
    SPECS.with(|s| {
        let s = s.borrow();
        let heads = crate::carry::heads(callee);
        heads.iter().filter(|h| s.uses.get(*h).is_some_and(|calls| !calls.contains(h))).map(|h| format!(", {h}_def")).collect()
    })
}

impl Specs {
    fn requires_defs(&self, req: &str) -> String {
        let mut needed = std::collections::HashSet::new();
        let mut pending: Vec<_> = req.split(|c: char| !c.is_alphanumeric() && c != '_')
            .filter(|w| w.starts_with("spec_")).collect();
        while let Some(name) = pending.pop() {
            if needed.insert(name) {
                if let Some(calls) = self.uses.get(name) {
                    pending.extend(calls.iter().map(String::as_str));
                }
            }
        }
        self.all.split(',').map(str::trim).filter(|d| d.strip_suffix("_def").is_some_and(|n| needed.contains(n)))
            .map(|d| format!(", {d}")).collect()
    }
}

pub fn contract_specs(sets: &[&[crate::syntax::Item]], face: &str, name: &str) -> String {
    let Ok(req) = line(face, &format!("define pel_{name}_requires ")) else { return String::new() };
    if !req.contains("spec_") {
        return String::new();
    }
    collect_specs(sets).requires_defs(req)
}

pub(crate) fn new_request() {
    REFUSED.lock().unwrap_or_else(|e| e.into_inner()).clear();
    LEFT.lock().unwrap_or_else(|e| e.into_inner()).clear();
    PLACES.lock().unwrap_or_else(|e| e.into_inner()).clear();
}

pub fn refused() -> Vec<String> {
    REFUSED.lock().map(|mut r| std::mem::take(&mut *r)).unwrap_or_default()
}

#[derive(Clone, Debug)]
pub struct Piece {
    pub mutable: bool,
    pub wide: bool,
    pub base: usize,
    pub len: usize,
    pub seq: String,
}

pub struct Shape {
    pub(crate) observation: crate::observation::Observation,
    pub params: Vec<String>,
    pub pieces: Vec<Piece>,
    pub bounds: String,
    pub outs: Vec<(String, usize)>,
    pub value: bool,
    pub body: String,
    pub actual: String,
    pub scalars: Vec<(String, String)>,
    pub vb: String,
    pub vt: String,
    pub reqdefs: String,
}

impl Shape {
    fn name_arguments(&self, regs: &mut [Val], site: usize) -> Vec<String> {
        let positions: Vec<_> = self.scalars.iter().filter_map(|(_, a)| reg_of(a)).collect();
        crate::sepsub::name_args(regs, &positions, site)
    }
}

fn line<'a>(text: &'a str, head: &str) -> Res<&'a str> {
    let at = text.find(head).ok_or_else(|| format!("sep: no `{head}`"))?;
    let rest = &text[at..];
    let end = rest.find(";\n").unwrap_or(rest.len());
    Ok(&rest[..end])
}

fn seq_params(header: &str) -> Vec<String> {
    header.split('(').filter_map(|p| p.strip_suffix(":seq) ").or_else(|| p.strip_suffix(":seq)")).map(String::from)).collect()
}

fn num_after(s: &str) -> Option<(usize, &str)> {
    let d: String = s.chars().take_while(|c| c.is_ascii_digit()).collect();
    Some((d.parse().ok()?, &s[d.len()..]))
}

pub fn shape(out: &Path, name: &str) -> Res<Shape> {
    let read = |f: &str| std::fs::read_to_string(out.join(f)).map_err(|e| format!("sep: {f}: {e}"));
    let shape = read(&format!("{name}_shape.thy"))?;
    let face = read(&format!("{name}_face.thy"))?;
    let def = line(&shape, &format!("define pel_{name}_pieces "))?;
    let (header, body) = def.split_once(" = ").ok_or("sep: pieces")?;
    let params = seq_params(header);
    let mut pieces = vec![];
    for (tag, mutable, wide) in [("(Mu (r ", true, false), ("(Ro (r ", false, false), ("(Wmu (r ", true, true), ("(Wro (r ", false, true)] {
        let mut rest = body;
        while let Some(at) = rest.find(tag) {
            let s = &rest[at + tag.len()..];
            let (base, s) = num_after(s).ok_or("sep: piece base")?;
            let s = s.strip_prefix(") (r ").ok_or("sep: piece length")?;
            let (len, s) = num_after(s).ok_or("sep: piece length")?;
            let s = s.strip_prefix(") ").ok_or("sep: piece seq")?;
            let seq: String = s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            pieces.push((at + body.len() - rest.len(), Piece { mutable, wide, base, len, seq }));
            rest = &rest[at + tag.len()..];
        }
    }
    pieces.sort_by_key(|p| p.0);
    let pieces: Vec<Piece> = pieces.into_iter().map(|p| p.1).collect();
    let spec2 = line(&shape, &format!("define pel_{name}_spec2 "))?;
    let lay = format!("pel_{name}_layout U V r h {} /\\ ", params.join(" "));
    let from = spec2.find(&lay).ok_or("sep: spec2 layout")? + lay.len();
    let call = format!("pel_{name}_call ");
    let to = spec2.find(&call).ok_or("sep: spec2 call")?;
    let bounds = spec2[from..to].trim_end().trim_end_matches("/\\").trim().to_string();
    let after = &spec2[to + call.len()..];
    let open = after.find(" (\\v").ok_or("sep: spec2 continuation")?;
    let actual = after[..open].trim_end_matches(" t").to_string();
    let cont = after[open..].trim_start_matches(" (\\v w. !h1. ").trim_start_matches(" (\\v. !h1. ").trim_start_matches(" (\\v w t1. !h1. ").trim_start_matches(" (\\v t1. !h1. ");
    let ens = line(&face, &format!("define pel_{name}_ensures "))?;
    let (eh, _) = ens.split_once(" =").ok_or("sep: ensures")?;
    let observation = crate::observation::Observation::from_header(eh);
    let all = seq_params(eh);
    let ts: Vec<String> = all.iter().filter(|t| t.starts_with("t_")).cloned().collect();
    let value = eh.contains("(v_");
    let cd = line(&face, &format!("define pel_{name}_call"))?;
    let lam = cd.split_once(". pel_").map(|x| x.1).unwrap_or_default();
    let lam = lam.rsplit_once(") Q").or_else(|| lam.rsplit_once(") t Q")).map(|x| x.0).unwrap_or(lam);
    let lam = lam.strip_suffix(" g").unwrap_or(lam);
    let (head, vb) = match top(lam, " /\\ ") {
        Some(i) => (&lam[..i], lam[i..].to_string()),
        None => (lam, String::new()),
    };
    let mut head = head;
    while let Some((rest, last)) = head.rsplit_once(' ') {
        match last.strip_prefix('g') {
            Some(d) if d.chars().all(|c| c.is_ascii_digit()) => head = rest,
            _ => break,
        }
    }
    let vt = match value {
        true => last_arg(head).ok_or("sep: result")?,
        false => String::new(),
    };
    let mut outs = vec![];
    for (k, t) in ts.iter().enumerate() {
        let w = match ts.len() {
            1 => "w".to_string(),
            _ => format!("(w {k})"),
        };
        let key = format!("sq_len {w} = r ");
        let at = cont.find(&key).ok_or("sep: output length")?;
        let (len, _) = num_after(&cont[at + key.len()..]).ok_or("sep: output length")?;
        let p = pieces.iter().find(|p| p.mutable && p.len == len).ok_or("sep: output piece")?;
        outs.push((t.clone(), p.base));
    }
    if outs.len() != pieces.iter().filter(|p| p.mutable).count() {
        return Err("sep: outputs and mutable pieces differ".into());
    }
    let body = match outs.is_empty() {
        true => String::new(),
        false => cont.split(" ==> Q v h1").next().unwrap_or_default().to_string(),
    };
    let req = line(&face, &format!("define pel_{name}_requires "))?;
    let names: Vec<String> = req.split_once(" =").map(|x| x.0).unwrap_or("").split('(').skip(1).filter_map(|p| p.split(':').next().map(String::from)).collect();
    let mut args = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for c in actual.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if c == ' ' && depth == 0 {
            if !cur.is_empty() {
                args.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        args.push(cur);
    }
    let scalars = names.into_iter().zip(args).filter(|(n, _)| !params.contains(n)).collect();
    let reqdefs = SPECS.with(|s| s.borrow().requires_defs(req));
    Ok(Shape { observation, params, pieces, bounds, outs, value, body, actual, scalars, vb, vt, reqdefs })
}

fn top(text: &str, pat: &str) -> Option<usize> {
    let mut depth = 0i32;
    for (i, c) in text.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ if depth == 0 && text[i..].starts_with(pat) => return Some(i),
            _ => {}
        }
    }
    None
}

fn last_arg(text: &str) -> Option<String> {
    let t = text.trim_end();
    if !t.ends_with(')') {
        return t.rsplit(' ').next().map(String::from);
    }
    let mut depth = 0i32;
    for (i, c) in t.char_indices().rev() {
        match c {
            ')' => depth += 1,
            '(' => {
                depth -= 1;
                if depth == 0 {
                    return Some(t[i..].to_string());
                }
            }
            _ => {}
        }
    }
    None
}

fn piece_of(s: &Shape, base: usize) -> &Piece {
    s.pieces.iter().find(|p| p.base == base).expect("piece")
}

fn clauses(s: &Shape) -> String {
    s.outs
        .iter()
        .map(|(t, b)| {
            let p = piece_of(s, *b);
            match p.wide {
                false => format!("sq_len {t} = r {} /\\ (!i. i < r {} ==> h1 (r {} + i) = sq_at {t} i)", p.len, p.len, p.base),
                true => format!("sq_len {t} = r {} /\\ (!i. i < r {} ==> load 8 h1 (r {} + 8 * i) = sq_at {t} i)", p.len, p.len, p.base),
            }
        })
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn lens(s: &Shape, args: &[String]) -> String {
    s.pieces
        .iter()
        .map(|p| {
            let k = s.params.iter().position(|x| *x == p.seq).unwrap_or(0);
            format!("sq_len {} = r {}", args[k], p.len)
        })
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

fn actual_of(s: &Shape, args: &[String]) -> String {
    let mut a = s.actual.clone();
    for (p, x) in s.params.iter().zip(args) {
        a = rename(&a, p, &format!("%{x}%"));
    }
    a.replace('%', "")
}

fn post_of(name: &str, s: &Shape, args: &[String]) -> String {
    let ts: Vec<String> = s.outs.iter().map(|o| format!(" {}", o.0)).collect();
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let cl = match s.outs.is_empty() {
        true => String::new(),
        false => format!("{} ==> ", clauses(s)),
    };
    format!("(!{} v h1. {cl}pel_{name}_ensures {}{}{v}{} ==> G v h1)", ts.concat().trim_start(), actual_of(s, args), ts.concat(), s.vb.replacen(" /\\ ", " ==> ", 1))
}

fn heads(printed: &str) -> Res<Vec<usize>> {
    if let Some(loop_body) = crate::opt::rotated(&crate::caller::instrs(printed)) {
        return Ok(vec![4 * loop_body.check]);
    }
    let mut out = vec![];
    let first = printed.lines().find(|l| l.contains("Cons ")).unwrap_or_default();
    let branches: &[&str] = if first.contains("Vstore ") { &["(Branch ", "(Blo ", "(Bhs "] } else { &["(Branch "] };
    for (i, ins) in first.split("Cons ").skip(1).enumerate() {
        if let Some(rest) = branches.iter().find_map(|prefix| ins.strip_prefix(prefix)) {
            let (off, _) = num_after(rest).ok_or("sep: branch")?;
            if off >= 1 << 63 {
                let back = (1usize << 63) - (off - (1 << 63));
                let head = (4 * i).checked_sub(back).ok_or("sep: a jump before the code")?;
                if !out.contains(&head) {
                    out.push(head);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn group(text: &str, from: usize) -> Option<(usize, usize)> {
    let start = from + text[from..].find('(')?;
    let mut depth = 0;
    for (i, c) in text[start..].char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((start, start + i + 1));
                }
            }
            _ => {}
        }
    }
    None
}

fn loops(com: &str) -> Res<Vec<(String, String)>> {
    let mut out = vec![];
    let mut at = 0;
    while let Some(k) = com[at..].find("(While ") {
        let w = at + k;
        let (_, b) = group(com, w + 7).ok_or("sep: loop test")?;
        let (i0, i1) = group(com, b).ok_or("sep: loop invariant")?;
        let (m0, m1) = group(com, i1).ok_or("sep: loop measure")?;
        let inv = com[i0 + 1..i1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: invariant form")?.trim().to_string();
        let mes = com[m0 + 1..m1 - 1].trim().strip_prefix("\\s l a.").ok_or("sep: measure form")?.trim().to_string();
        group(com, m1).ok_or("sep: loop body")?;
        let flat = |t: &str| t.split_whitespace().collect::<Vec<_>>().join(" ");
        out.push((flat(&inv), flat(&mes)));
        at = w + 7;
    }
    Ok(out)
}

fn words(text: &str, f: &dyn Fn(char, usize) -> Option<String>) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        let before = i == 0 || !(b[i - 1].is_alphanumeric() || b[i - 1] == '_');
        if before && "sla".contains(c) && i + 2 < b.len() && b[i + 1] == ' ' && b[i + 2].is_ascii_digit() {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            let after = j == b.len() || !(b[j].is_alphanumeric() || b[j] == '_');
            let n: usize = b[i + 2..j].iter().collect::<String>().parse().unwrap_or(0);
            if after {
                if let Some(t) = f(c, n) {
                    out += &t;
                    i = j;
                    continue;
                }
            }
        }
        out.push(c);
        i += 1;
    }
    out
}

pub(crate) fn rename(text: &str, from: &str, to: &str) -> String {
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

mod maps;

struct Cut {
    transit: bool,
    lanes: Option<maps::Lemma>,
    pc: usize,
    j: String,
    mes: String,
    goal: String,
    ts: String,
}

fn vector_limits(s: &Shape, code: &[(String, Vec<u64>)]) -> Res<Vec<String>> {
    let Some((op, operands)) = code.first() else { return Err("sep: no vector header".into()) };
    let [bound, index] = operands.as_slice() else { return Err("sep: bad vector limit".into()) };
    if op != "Cmp" {
        return Err("sep: no vector bound".into());
    }
    let mut limits = vec![];
    for (_, a) in code.iter().filter(|(op, _)| op == "Vldr") {
        let [16, _, base, k] = a.as_slice() else { return Err("sep: unexpected vector load".into()) };
        if k != index || !s.pieces.iter().any(|p| p.base == *base as usize && p.len == p.base + 1) {
            return Err("sep: vector loop uses a different index or base".into());
        }
        limits.push(format!("r1 {bound} + 16 <= r {}", base + 1));
    }
    if limits.is_empty() {
        return Err("sep: no vector load in the first loop".into());
    }
    Ok(limits)
}

type Exited<'a> = Option<(u16, &'a [Option<crate::lower::LoopPlan>])>;

fn cuts(out: &Path, name: &str, s: &Shape, printed: &str, exited: Exited<'_>) -> Res<Vec<Cut>> {
    let hs = heads(printed)?;
    if hs.is_empty() {
        return Ok(vec![]);
    }
    let com = [format!("{name}_code.thy"), format!("{name}_draft.thy")]
        .iter()
        .find_map(|f| std::fs::read_to_string(out.join(f)).ok().filter(|t| t.contains(&format!("define pel_{name}_com "))))
        .ok_or("sep: no structured program")?;
    let start = com.find(&format!("define pel_{name}_com ")).unwrap_or(0);
    let end = com[start..].find("\n\n").map(|e| start + e).unwrap_or(com.len());
    let mut ls = loops(&com[start..end])?;
    let maps = printed.contains("Vstore ");
    let split = ls.len() == 1 && (hs.len() == 2 || maps && hs.len() > 2) && printed.contains("Vector (Vldr 16 ");
    if split {
        ls.resize(hs.len(), ls[0].clone());
    }
    let code = if split { instrs(printed, name)? } else { vec![] };
    if ls.len() != hs.len() {
        return Err(format!("sep: {} loops in the source and {} in the code", ls.len(), hs.len()));
    }
    let shape = std::fs::read_to_string(out.join(format!("{name}_shape.thy"))).map_err(|e| e.to_string())?;
    let def = line(&shape, &format!("define pel_{name}_pieces "))?;
    let mut pieces = def.split_once(" = ").ok_or("sep: pieces")?.1.trim().to_string();
    let seq_of = |p: &Piece| s.outs.iter().find(|o| o.1 == p.base).map(|o| o.0.clone()).unwrap_or(p.seq.clone());
    for p in s.pieces.iter().filter(|p| p.mutable) {
        pieces = rename(&pieces, &p.seq, &seq_of(p));
    }
    let ts: Vec<String> = s.outs.iter().map(|o| o.0.clone()).collect();
    let mut out = vec![];
    let source_loops = if split { 1 } else { ls.len() };
    if exited.is_some_and(|(_, plans)| plans.len() != source_loops) {
        return Err("sep: loop metadata differs from the structured program".into());
    }
    for (i, (pc, (inv, mes))) in hs.iter().zip(ls).enumerate() {
        let plan = exited.and_then(|(mask, plans)| plans[if split { 0 } else { i }].as_ref().map(|p| (mask, p)));
        let inv = match plan {
            Some((mask, p)) if mask & p.mask() != 0 => p.formula(mask).split_whitespace().collect::<Vec<_>>().join(" "),
            _ => inv,
        };
        let mes = plan.and_then(|(mask, p)| p.measure(mask)).unwrap_or(&mes);
        let tr = |t: &str, part: Option<&maps::Chunk>| {
            let mut t = t.to_string();
            for (n, a) in &s.scalars {
                t = rename(&t, n, &format!("({a})"));
            }
            words(&t, &|c, n| match c {
                's' if exited.is_some_and(|(mask, _)| mask & crate::lower::flag(n) != 0) => Some("0".to_string()),
                's' => Some(match part {
                    Some(p) if p.index == n as u64 && p.offset > 0 => format!("(r1 {n} + {})", p.offset),
                    _ => format!("r1 {n}"),
                }),
                'l' => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_len {}", p.seq)),
                _ => s.pieces.iter().find(|p| p.base == n).map(|p| format!("sq_at {}", seq_of(p))),
            })
        };
        let mut j = vec![];
        let vector = if split && i + 1 < hs.len() {
            Some(code.get(*pc / 4..hs[i + 1] / 4).ok_or("sep: vector loop range")?)
        } else {
            None
        };
        if let Some(block) = vector.filter(|_| !maps) {
            j.extend(vector_limits(s, block)?);
        }
        for p in &s.pieces {
            j.push(format!("r1 {b} = r {b} /\\ r1 {l} = r {l}", b = p.base, l = p.len));
        }
        j.push("r1 30 = r 30 /\\ abi r1 r".to_string());
        for p in s.pieces.iter().filter(|p| p.mutable) {
            j.push(format!("sq_len {} = r {}", seq_of(p), p.len));
        }
        let goal = |pos: usize| format!("tri f (cst (q + {pos}) r1 z1 c1 (stars {pieces} U V)) (fpost r G)");
        if let Some(block) = vector.filter(|_| maps) {
            for part in maps::chunks(*pc, block)? {
                let mut facts = vec![];
                let proof = maps::proof(s, &code, block, &mut facts, &part)?;
                facts.extend_from_slice(&j);
                facts.push(format!("({})", tr(&inv, Some(&part))));
                out.push(Cut {
                    transit: part.offset != 0,
                    lanes: Some(proof),
                    pc: part.pc,
                    j: facts.join(" /\\ "),
                    mes: tr(mes, None),
                    goal: goal(part.pc),
                    ts: ts.join(" "),
                });
            }
            continue;
        }
        j.push(format!("({})", tr(&inv, None)));
        let exit = if split && maps && i + 1 == hs.len() {
            let (end, index, count) = maps::tail(&code, *pc)?;
            let claim = format!("r1 {index} = r {count} /\\ {}", j.join(" /\\ "));
            j.insert(0, format!("r1 {index} < r {count}"));
            Some(Cut {
                transit: true,
                lanes: None,
                pc: end,
                j: claim,
                mes: String::new(),
                goal: goal(end),
                ts: ts.join(" "),
            })
        } else {
            None
        };
        out.push(Cut {
            transit: false,
            lanes: None,
            pc: *pc,
            j: j.join(" /\\ "),
            mes: tr(mes, None),
            goal: goal(*pc),
            ts: ts.join(" "),
        });
        out.extend(exit);
    }
    Ok(out)
}

fn loop_text(cs: &[Cut], close: &str, ends: &[usize]) -> String {
    flowgen::nested(cs, close, ends)
}

pub(crate) fn reflects(printed: &str, name: &str) -> Res<bool> {
    Ok(crate::reflectgen::on() && !printed.contains("Vstore ") && instrs(printed, name)?.len() >= crate::reflectgen::min())
}

pub fn proof(out: &Path, name: &str, printed: &str) -> Res<String> {
    leaf_proof(out, name, printed, &[], false)
}

pub(crate) fn leaf_proof(out: &Path, name: &str, printed: &str, plans: &[Option<crate::lower::LoopPlan>], transfer: bool) -> Res<String> {
    let flags = plans.iter().flatten().fold(0, |mask, p| mask | p.mask());
    let exited = (flags != 0).then(|| crate::opt::registers(&crate::caller::instrs(printed))).flatten()
        .map(|used| flags & !(used as u16)).filter(|mask| *mask != 0).map(|mask| (mask, plans));
    if let (Ok(code), Ok(hs)) = (instrs(printed, name), heads(printed)) {
        let marks: Vec<usize> = sepfacts::marks(out, name, printed).map(|m| m.iter().map(|x| x.1).collect()).unwrap_or_default();
        note_places(name, &code, &hs, &marks);
    }
    build(out, name, printed, None, exited, None, transfer).map(|t| flowgen::budget(&sepfacts::leaf(out, name, printed, &t)))
}

struct Fr {
    words: usize,
    bytes: usize,
    head: String,
    m: String,
    z: String,
    alts: String,
    cuts: String,
    carve: Vec<String>,
    tac: Option<String>,
}

fn build(out: &Path, name: &str, printed: &str, fr: Option<Fr>, exited: Exited<'_>, window: Option<&Window>, transfer: bool) -> Res<String> {
    let s = shape(out, name)?;
    let cs = match fr {
        Some(_) => vec![],
        None => cuts(out, name, &s, printed, exited)?,
    };
    let params = s.params.join(" ");
    let typed: String = s.params.iter().map(|p| format!(" ({p}:seq)")).collect();
    let xs: Vec<String> = (0..s.params.len()).map(|k| format!("(x {k})")).collect();
    let bounds = match s.bounds.is_empty() {
        true => "T".to_string(),
        false => s.bounds.clone(),
    };
    let lens_p = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &s.params),
    };
    let lens_x = match s.pieces.is_empty() {
        true => "T".to_string(),
        false => lens(&s, &xs),
    };
    let post_p = post_of(name, &s, &s.params);
    let post_x = post_of(name, &s, &xs);
    let n = name;
    let close = closer(n, printed.contains("Vector ("), transfer);
    let rf = fr.is_none() && reflects(printed, n)?;
    let (rdefs, ck, tac) = match rf {
        _ if fr.as_ref().is_some_and(|f| f.tac.is_some()) => (String::new(), String::new(), fr.as_ref().and_then(|f| f.tac.clone()).unwrap_or_default()),
        true => (
            crate::reflectgen::defs(n, &instrs(printed, n)?, &cs.iter().map(|c| c.pc).collect::<Vec<_>>())?,
            format!("have ck \"cok f q pel_{n}_cd\" {{ apply pel_{n}_cok >> assumption }}\n  "),
            format!("reflect [pel_{n}]"),
        ),
        false => (String::new(), String::new(), "symex".to_string()),
    };
    let lt = match &fr {
        Some(f) => f.cuts.clone(),
        None => loop_text(&cs, &close, &flowgen::ends(&instrs(printed, n)?, &cs.iter().map(|c| c.pc).collect::<Vec<_>>())).replace("symex >> {", &format!("{tac} >> {{")),
    };
    let act = actual_of(&s, &s.params);
    let act_x = actual_of(&s, &xs);
    let rd = s.reqdefs.clone();
    let rqf = match fr.as_ref().is_some_and(|f| f.tac.is_some()) && !rd.is_empty() {
        true => format!("have rqf \"pel_{name}_requires {act}\" {{ assumption }}\n  unfold_at rqf [pel_{name}_requires_def]\n  "),
        false => String::new(),
    };
    let (fvars, fprem, state, fhave, alts) = match &fr {
        None => (String::new(), String::new(), format!("stars (pel_{name}_pieces r {params}) U V"), String::new(), close.clone()),
        Some(f) => (
            " n b cs fr".to_string(),
            format!("{tame}meets f (q + pel_{name}_size) n {} {} ==> r 31 = b + n + 8 * {w} ==> MOD (r 31) 16 = 0 ==> r 31 < WORD ==> sq_len cs = n ==> sq_len fr = {w} ==>\n  ", f.m, f.z, w = f.words, tame = if f.bytes == 0 { "" } else { "(!p. tame (f p)) ==> " }),
            format!("stars (Pcons (Mu b n cs) (Pcons (Wmu (b + n) {} fr) (pel_{name}_pieces r {params}))) U V", f.words),
            format!(
                "have sp0 \"DIFF (r 31) {} = b + n\" {{ diffs; arith }}\n  have md \"MOD (b + n) 16 = 0\" {{ arith }}\n  have mt \"meets f (q + pel_{name}_size) n {} {}\" {{ assumption }}\n  unfold_at mt [pel_{name}_size_def]\n  ",
                f.bytes, f.m, f.z
            ),
            f.alts.clone(),
        ),
    };
    let wd = crate::sepclose::facts(out, n, &s.scalars, &specs()) + &crate::sepclose::words(&act, &s.pieces.iter().flat_map(|p| [p.base, p.len]).collect::<Vec<_>>());
    let start = crate::sepsub::wrap_all(fr.as_ref().map(|f| f.carve.as_slice()).unwrap_or_default(), &format!("{tac} >> {{ {alts} }}"));
    let (triple, rule, setup) = if let Some(w) = window {
        let words = fr.as_ref().ok_or("read_windows: missing frame")?.words;
        (w.frame(words), format!("tri_fn_r \"pel_{name}_window\""), w.setup(name, &s.pieces, &xs.join(" "), &act_x)?)
    } else {
        ("tri f".to_owned(), "tri_fn".to_owned(), "intro; ".to_owned())
    };
    let tri = format!(
        "theorem pel_{n}_tri: !f q (r:num -> num) z c (U:num -> bool) (V:num -> bool) (G:num -> (num -> num) -> bool){typed}{fvars}.\n  \
         {fprem}installed pel_{n}_code f q ==> q + pel_{n}_size < WORD ==> {lens_p} ==> {bounds} ==>\n  \
         pel_{n}_requires {act} ==>\n  \
         {post_p} ==>\n  \
         {triple} (cst q r z c ({state})) (fpost r G)\n\
         proof\n  \
         intro\n  \
         have t \"installed pel_{n}_code f q\" {{ assumption }}\n  \
         unfold_at t [pel_{n}_code_def, installed_def, add_assoc]\n  \
         have sz \"q + pel_{n}_size < WORD\" {{ assumption }}\n  \
         unfold_at sz [pel_{n}_size_def]\n  \
         {ck}{rqf}have rq \"pel_{n}_requires {act}\" {{ assumption }}\n  \
         unfold_at rq [pel_{n}_requires_def{rd}]\n  \
         have cq \"{post_p}\" {{ assumption }}\n  \
         {fhave}{wd}rewrite [pel_{n}_pieces_def]\n  \
         {lt}{start}\n\
         qed\n"
    );
    let w = match s.outs.len() {
        1 => s.outs[0].0.clone(),
        _ => {
            let mut w = s.outs.last().map(|o| o.0.clone()).unwrap_or_default();
            for (k, o) in s.outs.iter().enumerate().rev().skip(1) {
                w = format!("if j = {k} then {} else {w}", o.0);
            }
            format!("\\j. {w}")
        }
    };
    let x = {
        let mut x = s.params.last().cloned().unwrap_or_default();
        for (k, p) in s.params.iter().enumerate().rev().skip(1) {
            x = format!("if j = {k} then {p} else {x}");
        }
        match s.params.is_empty() {
            true => "@y:'a. T".to_string(),
            false => format!("\\j. {x}"),
        }
    };
    let feet = feet(n, &s, &xs.join(" "));
    let ensw = match s.outs.len() {
        1 => "w".to_string(),
        k => (0..k).map(|i| format!("(w {i})")).collect::<Vec<_>>().join(" "),
    };
    let v = match s.value {
        true => format!(" {}", s.vt),
        false => String::new(),
    };
    let (cw, wv) = match s.outs.is_empty() {
        true => (format!("!v. pel_{n}_ensures {act}{v}{} ==> (!h1. G v h1)", s.vb), "\"v\"".to_string()),
        false => (format!("!w v. pel_{n}_ensures {act} {ensw}{v}{} ==> (!h1. {} ==> G v h1)", s.vb, s.body), format!("\"{w}\" \"v\"")),
    };
    let (chead, capply, cend) = match &fr {
        None => (
            format!("theorem pel_{n}_contract: !f q n. installed pel_{n}_code f q /\\ q + pel_{n}_size < WORD ==>\n  meets f q n pel_{n}_writes pel_{n}_spec"),
            "apply tri_leaf \"f\" \"q\" \"n\"".to_string(),
            String::new(),
        ),
        Some(f) => (
            f.head.clone(),
            format!("apply meets_eq \"f\" \"q\" \"n + 8 * {w}\" >> {{ {{ arith }} | {{\n  apply {rule} \"f\" \"q\" \"n\" \"{w}\"", w = f.words),
            " } }".to_string(),
        ),
    };
    let contract = format!(
        "{chead}\n\
         proof\n  \
         intro\n  \
         {capply} \"pel_{n}_writes\" \"pel_{n}_spec\" \"\\r x. pel_{n}_pieces r {xsj}\" \"\\r x G. {lens_x} /\\ {bounds} /\\ pel_{n}_requires {act_x} /\\ {post_x}\"\n  \
         {{ {setup}apply pel_{n}_tri >> {{ assumption | simp [] }} }}\n  \
         {{ intro\n    \
         have sp \"pel_{n}_spec U V r h G\" {{ assumption }}\n    \
         unfold_at sp [pel_{n}_spec2_eq, pel_{n}_spec2_def, pel_{n}_layout_def, pel_{n}_call_def, contract_def, contract_sq_def, contract_sqn_def]\n    \
         have hl \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption | {{ unfold [holds_stars, pel_{n}_pieces_def, all_ok_def, spread_def]; simp [] }} }}\n    \
         have ln \"{lens_p}\" {{ {{ have y \"holds (stars (pel_{n}_pieces r {params}) U V) h\" {{ assumption }}; unfold_at y [holds_stars, pel_{n}_pieces_def, all_ok_def, pok_def, spread_def]; conjs >> assumption }} | simp [] }}\n    \
         have cw \"{cw}\" {{ assumption }}\n    \
         exists \"{x}\"\n    \
         simp []\n    \
         conjs >> {{ assumption | {{ intro; apply cw {wv} >> {{ assumption | {{ conjs >> assumption }} | {{ simp []; assumption }} | {{ intro; simp []; auto }} | auto }} }} }} }}\n  \
         {{ {feet} }}{cend}\n\
         qed\n",
        xsj = xs.join(" "),
    );
    let bytes = format!("theorem pel_{n}_bytes: blen pel_{n}_machine = pel_{n}_size\nproof simp [blen_block, pel_{n}_machine_def, pel_{n}_size_def] qed\n");
    Ok(format!("{rdefs}{tri}\n{bytes}\n{contract}"))
}

fn closer(n: &str, vector: bool, transfer: bool) -> String {
    let points = if transfer { crate::sepclose::points(n) } else { String::new() };
    let step = match vector {
        true => "repeat { repeat { apply abi_low { arith } }; apply abi_lane { arith } }; repeat { apply abi_low { arith } }",
        false => "repeat { apply abi_low { arith } }",
    };
    let sp = specs();
    let fin = "assumption | arith | { ifs; arith } | { ifs >> { arith | simp } }";
    let plain = format!("assumption | hfrw | {{ hfrw; assumption }} | arith | {{ hfrw; arith }} | {{ intro; absurd }} | {{ intro; clash }} | {{ intro; arith }} | {{ hfrw; simp [sq_at_put_if, sq_len_put]; {{ {fin} }} }} | {{ simp [sq_at_put_if, sq_len_put]; {{ {fin} }} }} | insts");
    let folded = format!("{{ once {{ unfold [pel_{n}_ensures_def] }}; regs; conjs >> {{ {plain} | {{ intro; conjs >> {{ {plain} }} }} }} }}");
    format!(
        "{}{{ intro1; intro1; intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n    \
         unfold_at st [emp_def, stars_iff, all_ok_def, pok_def, reads_def, readq_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n    \
         unfold [fpost_def, mpc_def, regs_def, memory_def]\n    \
         conjs\n    \
         {{ simp [UPDATE_def] }}\n    \
         {{ {step}; {{ apply abi_same | assumption }} }}\n    \
         {{ apply_some cq >> {{ assumption | {{ apply rb }} | {{ intro; simp [] }} | {points}{} | {FOLDED} | {{ intro; auto }} }} }} }} | \
         {{ {step}; {{ apply abi_same | assumption }} }} | arith | {{ diffs; arith }} | {} | {{ simp [UPDATE_def, sq_put_def]; {{ assumption | arith | {{ diffs; arith }} | auto }} }} | {} | {{ have ab0 \"1 <= 0\" {{ arith }}; have ab1 \"~(1 <= 0)\" {{ arith }}; absurd }}",
        match crate::opt::sep_within() {
            true => "{ rewrite [put8_off, put8_at]; simp [UPDATE_def, sq_len_put]; intro; apply if_eq_cases >> { intro; { insts | { diffs; insts } | { prune; insts } | { prune; diffs; insts } | arith | { diffs; arith } | { apply if_eq_cases >> { intro; { insts | { diffs; insts } | { prune; insts } | { prune; diffs; insts } | arith | { diffs; arith } | { apply if_eq_cases >> { intro; { insts | { diffs; insts } | { prune; insts } | { prune; diffs; insts } | arith | { diffs; arith } | { apply if_eq_cases >> { intro; { insts | { diffs; insts } | { prune; insts } | { prune; diffs; insts } | arith | { diffs; arith } } } } } } } } } } } } } | ",
            false => "",
        },
        crate::sepclose::ens(n, &sp, "UPDATE_def"),
        crate::sepclose::cond(n, &sp, "UPDATE_def"),
        crate::sepclose::post(n, &sp),
        FOLDED = folded
    )
}

fn feet(n: &str, s: &Shape, xs: &str) -> String {
    let mut alts = vec![];
    let mut ranges = vec![];
    for p in s.pieces.iter().filter(|p| p.mutable) {
        let w = if p.wide { "8 * " } else { "" };
        ranges.push(format!("(r {b} <= p /\\ p < r {b} + {w}r {l})", b = p.base, l = p.len));
        alts.push(format!(
            "{{ obtain \"?d. p = r {b} + d\" {{ exists \"DIFF p (r {b})\"; apply diff_spec; assumption }}; exists \"{b}\" \"d\"; simp [UPDATE_def]; conjs >> arith }}",
            b = p.base
        ));
    }
    if ranges.is_empty() {
        return format!(
            "intro; have w0 \"feet_d (pel_{n}_pieces r {xs}) p\" {{ assumption }}; simp_at w0 [pel_{n}_pieces_def, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto"
        );
    }
    format!(
        "intro\n    \
         have w \"{}\" {{ have w0 \"feet_d (pel_{n}_pieces r {xs}) p\" {{ assumption }}; simp_at w0 [pel_{n}_pieces_def, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto }}\n    \
         unfold [pel_{n}_writes_def, owned_def, lens_def]\n    \
         {{ assumption | {{ simp []; assumption }} | {{ cases w >> {{ {} {} }} }} }}",
        ranges.join(" \\/ "),
        alts.join(" | "),
        if s.pieces.iter().any(|p| p.wide) { "| { left; assumption } | { right; assumption } | { right; right; assumption } | { right; left; assumption }" } else { "" }
    )
}

#[derive(Clone, PartialEq)]
pub(crate) enum Val {
    Orig(usize),
    Num(u64),
    T(String),
    Unk,
}

impl Val {
    pub(crate) fn text(&self) -> Option<String> {
        match self {
            Val::Orig(j) => Some(format!("r {j}")),
            Val::Num(v) => Some(v.to_string()),
            Val::T(t) => Some(t.clone()),
            Val::Unk => None,
        }
    }
}

#[derive(Clone)]
pub(crate) struct Pt {
    pub(crate) kind: String,
    pub(crate) base: String,
    pub(crate) len: String,
    pub(crate) seq: String,
    pub(crate) regs: Option<(usize, usize)>,
}

impl Pt {
    pub(crate) fn text(&self) -> String {
        let wrap = |t: &str| if t.contains(' ') { format!("({t})") } else { t.to_string() };
        format!("{} {} {} {}", self.kind, wrap(&self.base), wrap(&self.len), wrap(&self.seq))
    }
}

pub(crate) fn list_text(xs: &[Pt]) -> String {
    xs.iter().rev().fold("Pend".to_string(), |acc, p| format!("Pcons ({}) {}", p.text(), if acc == "Pend" { acc.clone() } else { format!("({acc})") }))
}

fn instrs(printed: &str, name: &str) -> Res<Vec<(String, Vec<u64>)>> {
    let head = format!("print pel_{name}_code = ");
    let line = printed.lines().find(|l| l.starts_with(&head)).ok_or("sep: no code")?;
    crate::caller::instrs(line)
        .into_iter()
        .map(|ins| {
            if ins.starts_with("Ext ") || ins.starts_with("Vector ") {
                return crate::opt::decode_extended(&ins).ok_or_else(|| format!("sep: instruction {ins}"));
            }
            let mut it = ins.split_whitespace();
            let op = it.next().ok_or("sep: code")?.to_string();
            let args = it.map(|a| a.parse::<u64>().map_err(|_| format!("sep: operand {a}"))).collect::<Res<Vec<u64>>>()?;
            Ok((op, args))
        })
        .collect()
}

fn reg_of(t: &str) -> Option<usize> {
    t.trim_start_matches('(').trim_end_matches(')').strip_prefix("r ").and_then(|x| x.parse().ok())
}

fn subst_r(text: &str, f: &dyn Fn(usize) -> Option<String>) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < b.len() {
        let before = i == 0 || !(b[i - 1].is_alphanumeric() || b[i - 1] == '_');
        if before && b[i] == 'r' && i + 2 < b.len() && b[i + 1] == ' ' && b[i + 2].is_ascii_digit() {
            let mut j = i + 2;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            let n: usize = b[i + 2..j].iter().collect::<String>().parse().unwrap_or(0);
            if let Some(t) = f(n) {
                out += &t;
                i = j;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    out
}

const DEST: [&str; 32] = ["Sxt", "Addiw", "Subiw", "Madd", "Movwide", "Movnot", "Csel", "Csinc", "Fmx", "Movz", "Mov", "Add", "Sub", "Mul", "Udiv", "Andx", "Orr", "Eor", "Lsr8", "Addi", "Subi", "Spadd", "Adr", "CsetEq", "CsetLo", "Ldrb", "Ldrq", "Ldrx", "Lsli", "Lsri", "Low", "Addw"];

struct Ctx<'a> {
    n: &'a str,
    out: &'a Path,
    code: Vec<(String, Vec<u64>)>,
    callees: Vec<String>,
    m: String,
    z: String,
    size: usize,
    sites: std::cell::Cell<usize>,
    close: String,
    writes: String,
    uses: std::cell::RefCell<String>,
    joins: Vec<usize>,
    arrivals: std::cell::RefCell<std::collections::BTreeMap<usize, Vec<(Vec<Val>, Vec<Pt>)>>>,
    canon: Vec<String>,
    jalts: String,
    fl: flowgen::Flow,
}

type Site = (usize, Vec<Val>, Vec<crate::sepsub::St>);

fn reach(cx: &Ctx, pc: usize, regs: Vec<Val>, list: &[Pt]) -> Res<(Vec<Site>, bool, Vec<Site>)> {
    let start = pc;
    let mut todo = vec![(pc, regs, vec![], false, crate::sepsub::take_carry())];
    let mut sites = vec![];
    let mut ret = false;
    let mut meets = vec![];
    let mut steps = 0;
    while let Some((mut pc, mut regs, mut st, mut moved, mut facts)) = todo.pop() {
        let mut cmp: Option<(Val, Val)> = None;
        loop {
            if (pc != start || moved) && (cx.joins.contains(&pc) || cx.fl.heads.contains(&pc)) {
                crate::sepsub::note_facts(pc, &facts);
                meets.push((pc, regs.clone(), st.clone()));
                break;
            }
            moved = true;
            steps += 1;
            if steps > 100000 {
                return Err("sep: too many paths".into());
            }
            let (op, a) = cx.code.get(pc / 4).ok_or("sep: the code runs off its end")?;
            let op = op.as_str();
            if op == "Blr" {
                crate::sepsub::note_site(&facts);
                sites.push((pc, regs.clone(), st.clone()));
                break;
            }
            if op == "Ret" {
                ret = true;
                break;
            }
            if op == "Strb" || op == "Strq" {
                st.push(crate::sepsub::St::of(a, &regs, op == "Strq"));
            }
            if op == "Cmp" {
                cmp = Some((regs.get(a[0] as usize).cloned().unwrap_or(Val::Unk), regs.get(a[1] as usize).cloned().unwrap_or(Val::Unk)));
            }
            if op == "Subsp" && regs.len() > 31 {
                regs[31] = Val::T(format!("DIFF (r 31) {}", a[0]));
            }
            if DEST.contains(&op) {
                let d = a[0] as usize;
                let v = match op {
                    "Movz" => Val::Num(a[1]),
                    "Mov" => regs.get(a[1] as usize).cloned().unwrap_or(Val::Unk),
                    "Adr" => Val::T(format!("q + {}", pc as u64 + a[1])),
                    "Ldrq" | "Ldrb" => crate::separgs::loaded(list, a, &regs, &st, op == "Ldrq"),
                    "CsetEq" | "CsetLo" => match crate::sepsub::decided(op, a, &regs, &cmp) {
                        Some(yes) => Val::Num(yes as u64),
                        None => crate::sepsub::fold(op, a, &regs),
                    },
                    _ => crate::sepsub::fold(op, a, &regs),
                };
                if d < regs.len() {
                    regs[d] = v;
                }
            }
            let k = a.last().copied().unwrap_or(0) as usize;
            match op {
                "Branch" => {
                    if k == 0 || k >= 1 << 40 && !cx.fl.heads.contains(&flowgen::target(pc, k as u64)) {
                        return Err("sep: a branch goes back".into());
                    }
                    pc = flowgen::target(pc, k as u64);
                }
                "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                    if k == 0 || k >= 1 << 40 && !cx.fl.heads.contains(&flowgen::target(pc, k as u64)) {
                        return Err("sep: a branch goes back".into());
                    }
                    match crate::sepsub::decided(op, a, &regs, &cmp) {
                        Some(true) => pc = flowgen::target(pc, k as u64),
                        Some(false) => pc += 4,
                        None => {
                            let (yes, no) = crate::sepsub::branch_facts(op, a, &regs, &cmp);
                            let mut fy = facts.clone();
                            fy.extend(yes);
                            facts.extend(no);
                            todo.push((flowgen::target(pc, k as u64), regs.clone(), st.clone(), true, fy));
                            pc += 4;
                        }
                    }
                }
                _ => pc += 4,
            }
        }
    }
    Ok((sites, ret, meets))
}

fn alts(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
    let (sites, ret, meets) = reach(cx, pc, regs, &list)?;
    let sf = crate::sepsub::take_sites();
    let mut out = vec![];
    for (i, (p, r, st)) in sites.into_iter().enumerate() {
        crate::sepsub::carry(sf.get(i).cloned().unwrap_or_default());
        let made = crate::sepsub::put(&list, &st).and_then(|l| call(cx, p, r, l));
        crate::sepsub::carry(vec![]);
        out.push(made?);
    }
    if ret {
        out.push(sepev::close(flowgen::close(cx)));
    }
    if !meets.is_empty() {
        let head = meets.iter().any(|(p, _, _)| cx.fl.heads.contains(p));
        for (p, r, st) in meets {
            cx.arrivals.borrow_mut().entry(p).or_default().push((r, crate::separgs::put_meet(&list, &st)?));
        }
        out.push(match head {
            true => sepev::witness().map(|w| format!("{w} | ")).unwrap_or_default() + &sepev::progress().map(|w| format!("{w} | ")).unwrap_or_default() + &flowgen::lalts_at(cx),
            false => flowgen::jalts_at(cx),
        });
    }
    Ok(out.join(" | "))
}

fn pulls_to(list: &[Pt], canon: &[String], inner: &str) -> (String, Vec<Pt>) {
    let mut l = list.to_vec();
    let mut steps = vec![];
    for b in canon.iter().rev() {
        let Some(k) = l.iter().position(|x| &x.base == b) else { continue };
        let t = l.remove(k);
        steps.push((k, t.text(), list_text(&l)));
        l.insert(0, t);
    }
    let mut text = inner.to_string();
    for (k, y, rest) in steps.iter().rev() {
        if *k == 0 {
            continue;
        }
        text = format!("{{ apply cs_pull \"{k}\" \"{y}\" \"{rest}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def, pdel_def] }} | {text} }} }}");
    }
    (text, l)
}

fn join_cut(cx: &Ctx, pc: usize, ins: &[(Vec<Val>, Vec<Pt>)], saved: &str) -> Res<String> {
    let (r0, l0) = &ins[0];
    let mut regs: Vec<Val> = vec![Val::Unk; r0.len()];
    for x in 0..r0.len() {
        if x != 30 && x != 31 && ins.iter().all(|(r, _)| r[x] == r0[x]) && crate::sepsub::portable(&r0[x]) && !matches!(&r0[x], Val::T(t) if t.starts_with("r1 ")) {
            regs[x] = r0[x].clone();
        }
    }
    let mut list = vec![];
    let mut vars = vec![];
    for (i, p) in l0.iter().enumerate() {
        if ins.iter().any(|(_, l)| l.len() != l0.len() || l[i].base != p.base || l[i].len != p.len || l[i].kind != p.kind) {
            return Err(format!("sep: the pieces differ where paths meet at q + {pc}"));
        }
        match ins.iter().all(|(_, l)| l[i].seq == p.seq) && !crate::sepsub::unknown(p) {
            true => list.push(p.clone()),
            false => {
                let v = format!("t{pc}_{i}");
                vars.push(v.clone());
                list.push(Pt { seq: v, ..p.clone() });
            }
        }
    }
    let mut prem = vec![format!("sq_len sk{pc} = n"), "r1 31 = b + n".to_string()];
    for (x, v) in regs.iter().enumerate() {
        if let Some(t) = v.text() {
            if x < 31 {
                prem.push(format!("r1 {x} = {t}"));
            }
        }
    }
    let regs = crate::sepsub::own(regs);
    prem.push(format!("abi_on ({saved}) r1 r"));
    let goal = format!("tri f (cst (q + {pc}) r1 z1 c1 (stars (Pcons (Mu b n sk{pc}) {}) U V)) (fpost r G)", match list_text(&list).as_str() {
        "Pend" => "Pend".to_string(),
        t => format!("({t})"),
    });
    let d = cx.fl.depth.replace(0);
    let body = alts(cx, pc, regs, list);
    cx.fl.depth.set(d);
    let body = body?;
    Ok(format!(
        "have cutj{pc} \"!(r1:num -> num) z1 c1 sk{pc}{}. {} ==> {goal}\" {{\n    intro\n    symex [kregs_def, clob_def] >> {{ {body} }} }}\n  ",
        vars.iter().map(|v| format!(" {v}")).collect::<String>(),
        prem.join(" ==> ")
    ))
}

#[derive(Default)]
struct Joins {
    shared: Vec<String>,
    all: Vec<String>,
}

impl Joins {
    fn scripts(&self, text: &str) -> Vec<String> {
        let mut out = vec![];
        let current = format!(" \"join={}\"", self.shared.join(","));
        if self.shared.len() < self.all.len() {
            out.push(text.replacen(&current, &format!(" \"join={}\"", self.all.join(",")), 1));
        }
        if !self.shared.is_empty() {
            out.push(text.replacen(&current, " \"join=\"", 1));
        }
        out
    }
}

fn join_doms(code: &[(String, Vec<u64>)], heads: &[usize], guarded: bool) -> Joins {
    let mode = std::env::var("PEL_JOIN").unwrap_or_default();
    if mode == "0" {
        return Joins::default();
    }
    let mut joins = if guarded { bounded_joins(code, heads, return_paths_with(code, false)) } else { plan_joins(code, heads) };
    if mode == "all" {
        joins.shared.clone_from(&joins.all);
    }
    joins
}

fn return_paths(code: &[(String, Vec<u64>)]) -> Vec<u8> {
    return_paths_with(code, true)
}

fn return_paths_with(code: &[(String, Vec<u64>)], share_calls: bool) -> Vec<u8> {
    let mut paths = vec![u8::MAX; code.len() + 1];
    for (i, (op, args)) in code.iter().enumerate().rev() {
        let target = || match args.last().copied() {
            Some(k @ 4..=0xffff_ffff) if k % 4 == 0 => paths.get(i + k as usize / 4).copied().unwrap_or(u8::MAX),
            _ => u8::MAX,
        };
        paths[i] = match op.as_str() {
            "Ret" => 1,
            "Blr" if share_calls => u8::MAX,
            "Branch" => target(),
            "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => paths[i + 1].saturating_add(target()),
            _ => paths[i + 1],
        };
    }
    paths
}

fn plan_joins(code: &[(String, Vec<u64>)], heads: &[usize]) -> Joins {
    bounded_joins(code, heads, return_paths(code))
}

fn bounded_joins(code: &[(String, Vec<u64>)], heads: &[usize], paths: Vec<u8>) -> Joins {
    let n = code.len();
    let mut preds: Vec<Vec<usize>> = vec![vec![]; n + 1];
    for (i, (op, a)) in code.iter().enumerate() {
        let k = a.last().copied().unwrap_or(0) as usize;
        let mut to = vec![];
        match op.as_str() {
            "Ret" => {}
            "Branch" if k < 1 << 40 => to.push(i + k / 4),
            "Branch" => {}
            "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                to.push(i + 1);
                if k < 1 << 40 {
                    to.push(i + k / 4);
                }
            }
            _ => to.push(i + 1),
        }
        for t in to.into_iter().filter(|t| *t <= n) {
            preds[t].push(i);
        }
    }
    let mut idom: Vec<Option<usize>> = vec![None; n + 1];
    let mut depth: Vec<usize> = vec![0; n + 1];
    let mut out = Joins::default();
    for i in 1..=n {
        let mut ps = preds[i].iter().copied().filter(|p| *p == 0 || idom[*p].is_some());
        let Some(mut d) = ps.next() else { continue };
        for mut p in ps {
            while d != p {
                match depth[d] >= depth[p] {
                    true => d = idom[d].unwrap_or(0),
                    false => p = idom[p].unwrap_or(0),
                }
            }
        }
        idom[i] = Some(d);
        depth[i] = depth[d] + 1;
        if preds[i].len() < 2 || i == n || heads.contains(&(4 * i)) {
            continue;
        }
        let mut at = i;
        while let Some((op, a)) = code.get(at) {
            let delta = a.last().copied().unwrap_or(0) as usize;
            match op.as_str() {
                "Ret" => break,
                "Branch" if (4..1 << 40).contains(&delta) => at += delta / 4,
                "Branch" | "Blr" | "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                    let join = format!("{}@{}", 4 * i, 4 * d);
                    let back = op == "Branch" && heads.contains(&(4 * at).wrapping_add(delta));
                    if paths[i] > 8 && !back {
                        out.shared.push(join.clone());
                    }
                    out.all.push(join);
                    break;
                }
                _ => at += 1,
            }
        }
    }
    out
}

#[cfg(test)]
mod join_tests {
    use super::plan_joins;

    #[test]
    fn caller_rules_split_only_at_the_complete_transformed_prefix() {
        let old = "theorem forward\n";
        let prefix = format!("def depth\n∀ fuel. {old}");
        let text = format!("{prefix}body\n");
        let retry = |rules: &str| super::Retries { rules: rules.into(), ..Default::default() };
        assert_eq!(retry(&prefix).separate(&text), Some((prefix.clone(), "body\n")));
        assert!(retry(old).separate(&text).is_none());
        assert!(retry(&prefix).separate(old).is_none());
        assert!(retry(&prefix).separate(&format!("{prefix} \n")).is_none());
        assert!(retry("").separate(&text).is_none());
    }

    fn jump(op: &str, offset: i64) -> (String, Vec<u64>) {
        (op.to_string(), vec![offset as u64])
    }

    #[test]
    fn only_saved_nonoverlapping_locations_change_private_loop_references() {
        let saved = [("Strx".into(), vec![19, 0]), ("Strx".into(), vec![27, 8]), ("Strx".into(), vec![29, 16])];
        let source = [("((a 40) 1) = ((a 40) 12)".to_string(), "((a 40) 3) + ((a 42) 1)".to_string())];
        for homes in [vec![(1, 20)], vec![(1, 29)], vec![(380, 27)], vec![(1, 19), (3, 19)], vec![(1, 27), (1, 19)]] {
            let mut loops = source.clone();
            let locations = pel_optimizer::Homes { parameters: 0, cells: homes };
            assert!(super::place_cells(&mut loops, &locations, &saved).is_err());
            assert_eq!(loops, source);
        }
        let mut loops = source;
        let mut locations = pel_optimizer::Homes { parameters: 1, cells: vec![(1, 27), (3, 19)] };
        assert!(super::place_cells(&mut loops, &locations, &saved).is_err());
        locations.parameters = 0;
        super::place_cells(&mut loops, &locations, &saved).unwrap();
        assert_eq!(loops[0].0, "(s 27) = ((a 40) 12)");
        assert_eq!(loops[0].1, "(s 19) + ((a 42) 1)");
        let mut cut = [(r"s 0 = s 10 /\ xs 0 = l 0".to_string(), "s 0 + a 0".to_string())];
        let mut places = pel_optimizer::Homes { parameters: 2, cells: vec![] };
        assert!(super::place_cells(&mut cut, &places, &saved).is_err());
        places.parameters = 1;
        super::place_cells(&mut cut, &places, &saved).unwrap();
        assert_eq!(cut[0].0, r"s 19 = s 10 /\ xs 0 = l 0");
        assert_eq!(cut[0].1, "s 19 + a 0");
    }

    #[test]
    fn close_each_path_at_the_loop_head() {
        let code = [jump("Beq", 8), jump("Mov", 1), jump("Branch", 8), jump("Ret", 0), jump("Branch", -16)];
        let joins = plan_joins(&code, &[0]);
        assert!(joins.shared.is_empty());
        assert_eq!(joins.scripts("drive [f] \"join=\""), ["drive [f] \"join=8@0\""]);
        assert_eq!(plan_joins(&code, &[]).shared, ["8@0"]);
    }

    #[test]
    fn share_the_call_and_keep_both_retries() {
        let code = [jump("Beq", 8), jump("Mov", 1), jump("Blr", 29), jump("Bne", 8), jump("Mov", 2), jump("Branch", -20)];
        let joins = plan_joins(&code, &[0]);
        assert_eq!(joins.shared, ["8@0"]);
        assert_eq!(joins.scripts("drive [f] \"join=8@0\""), ["drive [f] \"join=8@0,20@12\"", "drive [f] \"join=\""]);
    }

    #[test]
    fn avoid_shared_state_on_small_return_trees() {
        let mut code = vec![jump("Beq", 8), jump("Mov", 1), jump("Bne", 8), jump("Strq", 2), jump("Ret", 0)];
        let joins = plan_joins(&code, &[]);
        assert!(joins.shared.is_empty());
        assert_eq!(joins.all, ["8@0"]);
        assert_eq!(joins.scripts("drive [f] \"join=\""), ["drive [f] \"join=8@0\""]);
        code[3] = jump("Blr", 29);
        assert_eq!(plan_joins(&code, &[]).shared, ["8@0"]);
    }

    #[test]
    fn share_long_chains_before_paths_multiply() {
        let mut code = vec![];
        for i in 0..12 {
            code.extend([jump("Beq", 8), jump("Mov", i)]);
        }
        code.push(jump("Ret", 0));
        let plan = plan_joins(&code, &[]);
        assert_eq!(plan.shared.len(), 8);
        assert_eq!(plan.all.len(), 11);
        assert_eq!(super::return_paths(&code)[0], u8::MAX);
    }

    #[test]
    fn no_cut_for_a_straight_return() {
        let code = [jump("Beq", 8), jump("Mov", 1), jump("Ret", 0)];
        let joins = plan_joins(&code, &[]);
        assert!(joins.all.is_empty());
        assert!(joins.scripts("drive [f] \"join=\"").is_empty());
    }
}

fn join_points(code: &[(String, Vec<u64>)]) -> Vec<usize> {
    let mut preds: std::collections::BTreeMap<usize, usize> = Default::default();
    for (i, (op, a)) in code.iter().enumerate() {
        let pc = 4 * i;
        let k = a.last().copied().unwrap_or(0) as usize;
        let mut to = vec![];
        match op.as_str() {
            "Ret" => {}
            "Branch" if k < 1 << 40 => to.push(pc + k),
            "Branch" => {}
            "Bne" | "Beq" | "Blo" | "Bhs" | "Bhi" | "Bls" | "Cbz" | "Cbnz" => {
                to.push(pc + 4);
                if k < 1 << 40 {
                    to.push(pc + k);
                }
            }
            _ => to.push(pc + 4),
        }
        for t in to {
            *preds.entry(t).or_default() += 1;
        }
    }
    match std::env::var("PEL_JOIN").is_ok_and(|v| v == "0") {
        true => vec![],
        false => preds.into_iter().filter(|(p, n)| *n >= 2 && code.iter().skip(p / 4).any(|(o, _)| o == "Blr")).map(|(p, _)| p).collect(),
    }
}

fn select(i: usize, m: usize, inner: &str, upd: &str) -> String {
    match m {
        1 => inner.to_string(),
        _ => format!("unfold [pick_def]; {}", crate::sepclose::select(i, m, inner, upd)),
    }
}

fn selector(z: &str) -> usize {
    if z.starts_with("(pick8 ") || z.starts_with("(pick2_8 ") { 8 } else { 7 }
}

fn call(cx: &Ctx, pc: usize, regs: Vec<Val>, list: Vec<Pt>) -> Res<String> {
    if sepev::on() {
        return sepev::call(cx, pc, regs, list);
    }
    let site = cx.sites.get();
    cx.sites.set(site + 1);
    let selector = selector(&cx.z);
    let idx = match cx.callees.len() {
        1 => 0,
        _ => match regs[selector] {
            Val::Num(k) => k as usize,
            _ => return Err("sep: cannot tell which function is called".into()),
        },
    };
    let c = cx.callees.get(idx).ok_or("sep: callee index")?.clone();
    let cs = shape(cx.out, &c)?;
    if cs.outs.len() != cs.pieces.iter().filter(|p| p.mutable).count() {
        return Err(format!("sep: the outputs of {c} are not its mutable pieces"));
    }
    let mut regs = regs;
    let named_args = cs.name_arguments(&mut regs, site);
    let val = |k: usize| {
        regs.get(k).and_then(Val::text).ok_or_else(|| format!("sep: argument register {k} of {c} is not known"))
    };
    let mut list = list;
    let named = crate::sepsub::name_seqs(&mut list, site);
    let (mut pre, mut splits) = (vec![], vec![]);
    let mine = crate::sepsub::select(&mut list, &cs.pieces, &regs, &c, &mut pre, &mut splits, true)?;
    let order: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).chain((0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable)).filter(|j| crate::separgs::alias(&cs, &mine, *j) == *j).collect();
    let nm = cs.outs.len();
    let mut l = list.clone();
    let mut pulls = vec![];
    for j in order.iter().rev() {
        let y = &mine[*j];
        let k = l.iter().position(|x| x.text() == y.text()).unwrap_or(0);
        let t = l.remove(k);
        pulls.push((k, t.text(), list_text(&l)));
        l.insert(0, t);
    }
    let ys: Vec<Pt> = l[..nm].to_vec();
    let ws: Vec<Pt> = l[nm..].to_vec();
    let rest: Vec<Pt> = l[order.len()..].to_vec();
    let os: Vec<String> = (0..nm).map(|j| format!("o{site}_{j}")).collect();
    let zs: Vec<Pt> = ys.iter().zip(&os).map(|(y, o)| Pt { seq: o.clone(), ..y.clone() }).collect();
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("SEQ{j}Q"));
    }
    let mut act = subst_r(&act, &|k| val(k).ok().map(|t| format!("({t})")));
    for j in 0..cs.pieces.len() {
        act = act.replace(&format!("SEQ{j}Q"), &crate::sepsub::wrap(&mine[j].seq));
    }
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs_o: String = ord.iter().map(|j| format!(" {}", os[*j])).collect();
    let vt = |v: &str| if cs.value { format!(" {}", rename(&cs.vt, "v", v)) } else { String::new() };
    let ex = match os.is_empty() {
        true => String::new(),
        false => format!("?{}. ", os.join(" ")),
    };
    let post = format!("\\v zs. {ex}zs = {} /\\ pel_{c}_ensures {act}{outs_o}{}{}", list_text(&zs), vt("v"), cs.vb);
    let upd = "UPDATE_def, kregs_def, clob_def";
    let mut args = vec![];
    for (j, y) in mine.iter().enumerate() {
        if crate::separgs::alias(&cs, &mine, j) != j {
            continue;
        }
        args.push(format!("\"{}\" \"{}\" \"{}\"", y.base, y.len, y.seq));
    }
    args.push(format!("\"{}\" \"U\" \"V\"", list_text(&rest)));
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        args.push(format!("\"{}\"", val(k)?));
    }
    let lemma = format!("pel_{}_use{site}_{c}", cx.n);
    cx.uses.borrow_mut().push_str(&use_lemma(cx.out, &lemma, &c, &cs, &mine, &order)?);
    let wz: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let wsn: Vec<String> = (0..nm).map(|j| format!("\"w{j}\"")).collect();
    let post_ex = match nm {
        0 => "conjs >> { simp [] | assumption }".to_string(),
        _ => format!("exists {}; conjs >> {{ simp [] | assumption }}", wsn.join(" ")),
    };
    let use_ = format!(
        "apply {lemma} {} >> {{ assumption | arith | {{ diffs; arith }} | {{ simp [{upd}]; {{ assumption | arith | {{ diffs; arith }} }} }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}]; auto }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put] }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put]; auto }} | {{ unfold [pel_{c}_requires_def]; simp_all [holds_stars, all_ok_def, pok_def, {upd}]; parts }} | {{ unfold [pel_{c}_requires_def, {sp}diff_cancel]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ assumption | arith | {{ diffs; arith }} }} }} | {{ unfold [pel_{c}_requires_def]; simp [{upd}, sq_at_put_if, sq_len_put]; conjs >> {{ arith | {{ focus [h]; auto [sq_at_put_if] }} }} }} | {}{{ unfold [pel_{c}_requires_def]; simp_all [holds_stars, all_ok_def, pok_def, {upd}]; auto }} | {{ intro; exists \"{}\"; split {{ {post_ex} }} {{ assumption }} }} }}",
        args.join(" "),
        crate::sepclose::req_specs(&c, &specs(), upd),
        list_text(&wz),
        sp = specs(),
    );
    let zalt = format!("{{ repeat {{ rewrite [pcat_def] }}; intro; {} }}", select(idx, cx.callees.len(), &use_, upd));
    let mut rest_regs: Vec<Val> = (0..regs.len()).map(|y| if (16..64).contains(&y) && y != 30 { regs[y].clone() } else { Val::Unk }).collect();
    rest_regs[0] = Val::T(format!("k{site} 0"));
    let mut after_list = zs.clone();
    after_list.extend(ws.iter().cloned());
    let mut joins = crate::sepsub::outs(&after_list, zs.len());
    joins.extend(crate::sepsub::unsplit(&mut after_list, &splits)?);
    let (back, after_list) = pulls_to(&after_list, &cx.canon, "%NEXT%");
    cx.fl.depth.set(cx.fl.depth.get() + 1);
    let next = alts(cx, pc + 4, rest_regs, after_list);
    cx.fl.depth.set(cx.fl.depth.get() - 1);
    let next = next?;
    let next_sx = crate::sepsub::wrap_all(&joins, &back.replace("%NEXT%", &format!("symex [kregs_def, clob_def] >> {{ {next} }}")));
    let et = format!("pel_{c}_ensures {act}{outs_o}{}", vt(&format!("(k{site} 0)")));
    let cont = format!(
        "{{ intro_as \"k{site}\" \"zf{site}\" \"cf{site}\" \"zs{site}\" \"s{site}\"; intro\n        \
         have ez{site} \"zs{site} = {}\" {{ assumption }}\n        \
         have et{site} \"{et}\" {{ assumption }}\n        \
         unfold_at et{site} [pel_{c}_ensures_def]\n        \
         {}rewrite [ez{site}, pcat_def]\n        \
         {next_sx} }}",
        list_text(&zs),
        crate::sepclose::spec_copy(cx.out, &c, &et, site, &specs())
    );
    let std = [
        "{ simp [pcat_def] }".to_string(),
        "assumption".to_string(),
        format!("{{ simp [{upd}]; {{ arith | {{ diffs; arith }} }} }}"),
        "{ apply wadd_small; arith }".to_string(),
        format!("{{ simp [pickm_def, {}{upd}, feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; auto }}", cx.writes),
    ];
    let mut std = std.to_vec();
    if !cs.pieces.iter().any(|p| p.mutable) {
        std.insert(2, format!("{{ simp [pickm_def, {}owned_def] }}", cx.writes));
    }
    let heavy = std.iter().position(|s| s.ends_with("; auto }")).unwrap_or(std.len());
    std.insert(heavy, crate::sepclose::dead(&cx.writes, upd));
    if cs.pieces.is_empty() {
        std.insert(heavy, flowgen::no_writes(&cx.writes, upd));
    }
    if let Some(w) = wcases(cx.out, &c, upd, &cx.writes) {
        std.push(w);
    }
    let x = cx.code[pc / 4].1.first().copied().unwrap_or(29);
    let mut text = format!(
        "{{ apply cs_callp \"{}\" \"{}\" \"{post}\" \"q + {}\" \"n\" \"{}\" \"{}\" \"q + {}\" \"{x}\"\n      >> {{ {zalt} | {cont} | {} }} }}",
        list_text(&ys),
        list_text(&ws),
        cx.size,
        cx.m,
        cx.z,
        pc + 4,
        std.join(" | ")
    );
    for (k, y, rest) in pulls.iter().rev() {
        text = format!("{{ apply cs_pull \"{k}\" \"{y}\" \"{rest}\" >> {{ {{ simp [pcount_def] }} | {{ simp [pnth_def, pdel_def] }} | {text} }} }}");
    }
    if selector == 8 {
        text = text.replace("pick_def", "pick8_def").replace("pickm_def", "pickm8_def");
    }
    Ok(crate::sepsub::wrap_all(&named_args, &crate::sepsub::wrap_all(&named, &crate::sepsub::wrap_all(&pre, &text))))
}

fn wcases(out: &Path, c: &str, upd: &str, writes: &str) -> Option<String> {
    let face = std::fs::read_to_string(out.join(format!("{c}_face.thy"))).ok()?;
    let def = line(&face, &format!("define pel_{c}_writes ")).ok()?;
    let at = def.find("owned (")? + 7;
    let inner = &def[at..def.find(" (lens r)")?];
    let mut pairs = vec![];
    let mut rest = inner;
    while let Some(i) = rest.find(") ") {
        let mut it = rest[i + 2..].split(|ch: char| ch == ' ' || ch == ')');
        let (Some(k), Some(t)) = (it.next(), it.next()) else { break };
        if let Ok(k) = k.parse::<usize>() {
            pairs.push((k, t.to_string()));
        }
        rest = &rest[i + 2..];
    }
    let base = if inner.contains("(\\y. Dead)") { "Dead" } else { return None };
    let mut text = base.to_string();
    for (k, t) in &pairs {
        text = format!("if x = {k} then {t} else {}", if text.starts_with("if") { text.clone() } else { text.clone() });
    }
    let mut body = format!("have u \"({text}) = Unique\" {{ assumption }}; simp_at u []");
    for (k, t) in pairs.iter() {
        let case = match t.as_str() {
            "Unique" => format!("have xk \"x = {k}\" {{ assumption }}; {{ {{ simp_on \"x\" [xk]; rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} }} }} | {{ simp_all [xk]; {{ arith | {{ simp []; {{ arith | {{ diffs; arith }} }} }} }} }} | {{ subst_at xk; rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} | auto }} }} | {{ rewrite [xk]; simp []; {{ arith | {{ diffs; arith }} | auto }} }} }}"),
            _ => format!("have xk \"x = {k}\" {{ assumption }}; have u \"({text}) = Unique\" {{ assumption }}; simp_at u [xk]"),
        };
        body = format!("cases \"x = {k}\" {{ {case} }} {{ {body} }}");
    }
    Some(format!(
        "{{ intro1; take \"wq\"; simp_at wq [pickm_def, {writes}owned_def, lens_def, {upd}]; simp [feet_d_def, foot_d_def, mutable_def, pbase_def, plen_def, rng_def, cup_def, nob_def]; {body} }}"
    ))
}

fn use_lemma(_out: &Path, lemma: &str, c: &str, cs: &Shape, mine: &[Pt], order: &[usize]) -> Res<String> {
    let mut vars = vec![];
    let mut eqs = vec![];
    let mut map = std::collections::HashMap::new();
    for (j, p) in cs.pieces.iter().enumerate() {
        let i = crate::separgs::alias(cs, mine, j);
        if i == j {
            vars.push(format!("a{j} l{j} s{j}"));
        }
        eqs.push(format!("r {} = a{i}", p.base));
        eqs.push(format!("r {} = l{i}", p.len));
        map.insert(p.base, format!("a{i}"));
        map.insert(p.len, format!("l{i}"));
    }
    vars.push("ws U V".to_string());
    for (_, a) in &cs.scalars {
        let k = reg_of(a).ok_or("sep: scalar argument")?;
        vars.push(format!("x{k}"));
        eqs.push(format!("r {k} = x{k}"));
        map.insert(k, format!("x{k}"));
    }
    let sub = |t: &str| subst_r(t, &|k| map.get(&k).cloned());
    let held: Vec<Pt> = order.iter().map(|j| Pt { base: format!("a{j}"), len: format!("l{j}"), seq: format!("s{j}"), regs: None, ..mine[*j].clone() }).collect();
    let nm = cs.outs.len();
    let ys: Vec<Pt> = held[..nm].to_vec();
    let zs: Vec<Pt> = ys.iter().enumerate().map(|(j, y)| Pt { seq: format!("w{j}"), ..y.clone() }).collect();
    let yt = list_text(&ys);
    let hr = list_text(&held);
    let chain = held.iter().rev().fold("ws".to_string(), |acc, p| format!("Pcons ({}) ({acc})", p.text()));
    let mut act = cs.actual.clone();
    for (j, p) in cs.pieces.iter().enumerate() {
        act = rename(&act, &p.seq, &format!("s{}", crate::separgs::alias(cs, mine, j)));
    }
    let act = sub(&act);
    let mpos: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).collect();
    let ord: Vec<usize> = cs.outs.iter().map(|o| mpos.iter().position(|j| cs.pieces[*j].base == o.1).unwrap_or(0)).collect();
    let outs: String = ord.iter().map(|j| format!(" w{j}")).collect();
    let vt = if cs.value { format!(" {}", cs.vt) } else { String::new() };
    let vb = cs.vb.replacen(" /\\ ", " ==> ", 1);
    let bounds = match cs.bounds.is_empty() {
        true => "T".to_string(),
        false => sub(&cs.bounds),
    };
    let ws: Vec<String> = (0..nm).map(|j| format!("w{j}")).collect();
    let cont = format!("!{} v h1. pel_{c}_ensures {act}{outs}{vt}{vb} ==> stars ({}) U V (feet_d ({yt})) (feet_e ({yt})) h1 ==> (Q:num -> (num -> num) -> bool) v h1", ws.join(" "), list_text(&zs)).replace("!  v h1", "!v h1").replace("! v h1", "!v h1");
    let mut ex = vec![];
    for p in &cs.params {
        let j = cs.pieces.iter().position(|x| x.seq == *p).ok_or("sep: param")?;
        ex.push(format!("\"s{}\"", crate::separgs::alias(cs, mine, j)));
    }
    let names: Vec<String> = (0..eqs.len()).map(|i| format!("e{i}")).collect();
    let haves: String = eqs.iter().zip(&names).map(|(e, k)| format!("have {k} \"{e}\" {{ assumption }}\n  ")).collect();
    let apply_k = match nm {
        0 => "apply kq \"v\"".to_string(),
        1 => "apply kq \"w\" \"v\"".to_string(),
        _ => format!("apply kq {}", (0..nm).map(|i| format!("\"w {i}\"")).collect::<Vec<_>>().join(" ") + " \"v\""),
    };
    let lay = "holds_stars, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, afar_def, cond_true, cond_false";
    Ok(format!(
        "theorem {lemma}: !{} r U1 V1 h (Q:num -> (num -> num) -> bool). {} ==>\n  \
         holds (stars ({chain}) U V) h ==>\n  \
         (!q. feet_d ({chain}) q ==> U1 q /\\ V1 q) ==> (!q. feet_e ({chain}) q ==> U1 q) ==>\n  \
         {bounds} ==> pel_{c}_requires {act} ==>\n  \
         ({cont}) ==>\n  \
         pel_{c}_spec U1 V1 r h Q\n\
         proof\n  \
         intro\n  \
         have ho \"holds (stars ({hr}) U V) h\" {{ apply holds_lhs \"{hr}\" \"ws\"; rewrite [pcat_def]; assumption }}\n  \
         have hs \"holds (stars ({hr}) U1 V1) h\" {{ apply holds_sub \"{hr}\" \"ws\" \"U\" \"V\" >> {{ {{ rewrite [pcat_def]; assumption }} | {{ intro; rewrite [pcat_def]; assumption }} | {{ rewrite [pcat_def]; assumption }} }} }}\n  \
         {haves}have kq \"{cont}\" {{ assumption }}\n  \
         unfold_at ho [{lay}]\n  \
         unfold_at hs [{lay}]\n  \
         rewrite [pel_{c}_spec2_eq, pel_{c}_spec2_def, pel_{c}_layout_def, pel_{c}_pieces_def, pel_{c}_call_def, contract_def, contract_sq_def, contract_sqn_def, {lay}, {}]\n  \
         exists {}\n  \
         conjs >> {{ assumption | {{ simp [] }} | {{ intro; {apply_k} >> {{ assumption | {{ simp []; assumption }} | {{ conjs >> assumption }} | {{ rewrite [stars_iff, all_ok_def, pok_def, readq_def, reads_def, spread_def, sunders_def, sunder_def, afar_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def, mutable_def, pbase_def, plen_def]; conjs >> {{ assumption | simp [] | auto }} }} }} }} }}\n\
         qed\n\n",
        vars.join(" "),
        eqs.join(" ==> "),
        names.join(", "),
        ex.join(" ")
    ))
}

fn walks(k: usize, saved: &str, start: &str) -> Vec<String> {
    let put = "repeat { repeat { apply abi_on_put { { simp [clob_def, sq_at_put_if, sq_len_put] } | { right; left; diffs; arith } } }; apply abi_on_fclob }; repeat { apply abi_on_put { { simp [clob_def, sq_at_put_if, sq_len_put] } | { right; left; diffs; arith } } }";
    let mut out: Vec<String> = (0..=k.min(1)).map(|j| format!("{{ {start}{put}; {}apply abi_on_end }}", format!("apply abi_on_kregs; {put}; ").repeat(j))).collect();
    if !saved.is_empty() {
        out.extend((0..=k.min(1)).map(|j| format!("{{ {start}{put}; {}apply abi_on_mono \"{saved}\" >> {{ assumption | {{ alone; intro; simp []; auto }} | {{ intro; simp []; auto }} }} }}", format!("apply abi_on_kregs; {put}; ").repeat(j))));
    }
    out
}

fn ccloser(n: &str, k: usize, saved: &str) -> String {
    ccloser_walks(n, &walks(k, saved, "apply abi_start; "))
}

fn ccloser_walks(n: &str, abi: &[String]) -> String {
    let sp = specs();
    let last = if sepev::counted() {
        "{ simp [] }".to_string()
    } else {
        let ens = crate::sepclose::ens(n, &sp, "UPDATE_def, kregs_def, clob_def");
        format!("{ens} | {{ intro; auto }}")
    };
    format!(
        "{{ intro1; intro1; intro1; intro1; intro1; take \"hb\"; take \"rb\"; take \"st\"\n    \
         unfold_at st [emp_def, stars_iff, all_ok_def, pok_def, reads_def, readq_def, spread_def, sunders_def, sunder_def, mutable_def, pbase_def, plen_def, feet_d_def, feet_e_def, foot_d_def, foot_e_def]\n    \
         unfold [fpost_def, mpc_def, regs_def, memory_def]\n    \
         conjs\n    \
         {{ simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put] }}\n    \
         {{ {} }}\n    \
         {{ apply_some cq >> {{ assumption | {{ apply rb }} | {{ intro; simp [] }} | {{ simp [UPDATE_def, kregs_def, clob_def] }} | {last} | {{ simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put]; {{ assumption | arith }} }} }} }} }} | {{ have ab0 \"1 <= 0\" {{ arith }}; have ab1 \"~(1 <= 0)\" {{ arith }}; absurd }}",
        abi.join(" | ")
    )
}

pub(crate) struct Retries {
    pub driven: bool,
    pub rules: String,
    pub scripts: Box<dyn Iterator<Item = String> + Send>,
}

impl Default for Retries {
    fn default() -> Self {
        Self { driven: false, rules: String::new(), scripts: Box::new(std::iter::empty()) }
    }
}

impl Retries {
    pub fn separate<'a>(&mut self, text: &'a str) -> Option<(String, &'a str)> {
        let prefix = std::mem::take(&mut self.rules);
        let rest = text.strip_prefix(&prefix)?;
        (!prefix.is_empty() && !rest.trim().is_empty()).then_some((prefix, rest))
    }

    pub fn map(self, f: impl Fn(String) -> String + Send + 'static) -> Self {
        Self { scripts: Box::new(self.scripts.map(f)), ..self }
    }
}

type Places = Vec<(usize, char, u32)>;
static PLACES: std::sync::Mutex<Vec<(String, Places)>> = std::sync::Mutex::new(vec![]);

fn note_places(name: &str, code: &[(String, Vec<u64>)], heads: &[usize], marks: &[usize]) {
    let lines = crate::lower::seen_lines();
    let of = |k: char| -> Vec<u32> { lines.iter().filter(|l| l.0 == k).map(|l| l.1).collect() };
    let mut out: Places = vec![];
    let calls: Vec<usize> = code.iter().enumerate().filter(|(_, (o, _))| o == "Blr").map(|(i, _)| 4 * i).collect();
    for (kind, pcs) in [('c', &calls[..]), ('l', heads), ('a', marks)] {
        let ls = of(kind);
        if ls.len() == pcs.len() {
            out.extend(pcs.iter().zip(ls).map(|(p, l)| (*p, kind, l)));
        }
    }
    let rets = of('r');
    let sites = return_sites(code);
    match sites.len() == rets.len() {
        true => out.extend(sites.iter().zip(&rets).map(|(p, l)| (*p, 'r', *l))),
        false => out.extend(rets.iter().map(|l| (usize::MAX, 'r', *l))),
    }
    out.sort_by_key(|p| (p.0, p.1));
    if let Ok(mut p) = PLACES.lock() {
        p.retain(|x| x.0 != name);
        p.push((name.to_string(), out));
    }
}

fn return_sites(code: &[(String, Vec<u64>)]) -> Vec<usize> {
    let mut e = code.len();
    while e > 0 && ["Ret", "Addsp", "Ldrx"].contains(&code[e - 1].0.as_str()) {
        e -= 1;
    }
    if e == 0 || e == code.len() || code[e - 1].0 != "Mov" || code[e - 1].1.first() != Some(&0) {
        return vec![];
    }
    let end = e - 1;
    let mut out = vec![];
    for (i, (op, a)) in code.iter().enumerate().take(end) {
        if op == "Branch" && a.first().is_some_and(|off| *off < 1 << 63 && i + (*off / 4) as usize == end) {
            out.push(4 * i);
        }
    }
    if end > 0 && code[end - 1].0 != "Branch" {
        out.push(4 * (end - 1));
    }
    out
}

pub fn line_at(name: &str, pc: usize) -> Option<(u32, bool)> {
    let p = PLACES.lock().ok()?;
    let places = &p.iter().find(|x| x.0 == name)?.1;
    if let Some(x) = places.iter().find(|x| x.0 == pc) {
        return Some((x.2, true));
    }
    places.iter().filter(|x| x.0 < pc).last().map(|x| (x.2, false))
}

pub fn place_list(name: &str) -> String {
    let Ok(p) = PLACES.lock() else { return String::new() };
    p.iter().find(|x| x.0 == name).map(|x| x.1.iter().filter(|y| y.0 != usize::MAX).map(|y| format!("{} {} {}\n", y.0, y.2, y.1)).collect()).unwrap_or_default()
}

pub fn return_pcs(name: &str) -> Vec<usize> {
    let Ok(p) = PLACES.lock() else { return vec![] };
    match p.iter().find(|x| x.0 == name) {
        Some(x) => x.1.iter().filter(|x| x.1 == 'r' && x.0 != usize::MAX).map(|x| x.0).collect(),
        None => vec![],
    }
}

pub fn refused_why(name: &str) -> Option<String> {
    let r = REFUSED.lock().ok()?;
    r.iter().find_map(|x| x.strip_prefix(&format!("{name}: ")).map(String::from))
}

pub fn return_line(name: &str) -> Option<u32> {
    let p = PLACES.lock().ok()?;
    let rs: Vec<u32> = p.iter().find(|x| x.0 == name)?.1.iter().filter(|x| x.1 == 'r').map(|x| x.2).collect();
    match rs.as_slice() {
        [one] => Some(*one),
        _ => None,
    }
}

fn wro_helpers(out: &Path, name: &str, s: &Shape) -> String {
    crate::sepsub::set_wro(&format!("pel_{name}_"));
    let code = std::fs::read_to_string(out.join(format!("{name}_code.thy"))).unwrap_or_default();
    let prog = code.split("\ndefine ").next().unwrap_or_default();
    match s.pieces.iter().any(|p| p.wide && !p.mutable && prog.contains(&format!("(\\i. a {} (", p.base))) {
        true => format!("{}\n", include_str!("wro.thy").replace("@F@", &format!("pel_{name}_"))),
        false => String::new(),
    }
}

pub fn drive_on() -> bool {
    std::env::var("PEL_DRIVE").as_deref() != Ok("0")
}

fn deferred(out: &Path, name: &str, printed: &str, old: &str) -> impl Iterator<Item = String> + Send + 'static {
    let out = out.to_path_buf();
    let name = name.to_string();
    let printed = printed.to_string();
    let key = format!("theorem pel_{name}_contract: ");
    let head = old[old.find(&key).unwrap_or(0)..].split("\nproof").next().unwrap_or_default().to_string();
    let specs = SPECS.with(|s| s.borrow().clone());
    let arrays = crate::sepsub::arrays();
    let mut next = Some(true);
    std::iter::from_fn(move || {
        let join = next.take()?;
        SPECS.with(|s| *s.borrow_mut() = specs.clone());
        crate::sepsub::set_arrays(arrays.clone());
        let text = caller_with(&out, &name, &printed, &head, join).ok()?;
        if join && text.contains("have cutj") {
            next = Some(false);
        }
        Some(text)
    })
}

pub(crate) fn caller(out: &Path, name: &str, printed: &str, old: &str) -> Res<(String, Retries)> {
    allocated_caller(out, name, printed, old, &pel_optimizer::Homes::default())
}

pub(crate) fn allocated_caller(out: &Path, name: &str, printed: &str, old: &str, homes: &pel_optimizer::Homes) -> Res<(String, Retries)> {
    let checked = SPECS.with(|s| s.borrow().checked.contains(name));
    if drive_on() || checked {
        match caller_drive(out, name, printed, old, None, homes) {
            Ok((text, joins, rules)) => {
                let legacy = (!checked).then(|| deferred(out, name, printed, old));
                let scripts = Box::new(joins.scripts(&text).into_iter().chain(legacy.into_iter().flatten()));
                return Ok((text, Retries { driven: true, rules, scripts }));
            }
            Err(e) if (checked && e != "drive: events") || std::env::var("PEL_DRIVE").as_deref() == Ok("only") => return Err(e),
            Err(_) => {}
        }
    }
    let text = match caller_with(out, name, printed, old, true) {
        Ok(t) => t,
        Err(e) => return caller_with(out, name, printed, old, false).map(|t| (t, Retries::default())).map_err(|_| e),
    };
    let mut retries = Retries::default();
    if text.contains("have cutj") {
        if let Ok(plain) = caller_with(out, name, printed, old, false) {
            retries.scripts = Box::new(std::iter::once(plain));
        }
    }
    Ok((text, retries))
}

fn callee_names(selection: &str) -> Vec<String> {
    selection.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter_map(|id| id.strip_prefix("pel_")?.strip_suffix("_spec").map(str::to_owned))
        .collect()
}

fn caller_with(out: &Path, name: &str, printed: &str, old: &str, join: bool) -> Res<String> {
    let code = instrs(printed, name)?;
    let Some(("Subsp", [bytes])) = code.first().map(|(o, a)| (o.as_str(), a.as_slice())) else { return Err("sep: no frame".into()) };
    let bytes = *bytes as usize;
    if bytes % 16 != 0 {
        return Err("sep: frame size".into());
    }
    let words = bytes / 8;
    let mut fr = "fr".to_string();
    let mut k = 1;
    let mut kept = vec![];
    while let Some(("Strx", [t, o])) = code.get(k).map(|(o, a)| (o.as_str(), a.as_slice())) {
        kept.push(format!("y = {t}"));
        fr = format!("sq_put ({fr}) {} (r {t})", o / 8);
        k += 1;
    }
    let fr = fr.replacen("sq_put (fr)", "sq_put fr", 1);
    if code.iter().skip(k).any(|(o, _)| o == "Subsp") {
        return Err("sep: a second frame".into());
    }
    let ht = format!("theorem pel_{name}_contract: ");
    let at = old.find(&ht).ok_or("sep: no contract")?;
    let head = old[at..].split("\nproof").next().unwrap_or_default().to_string();
    let key = format!("meets f (q + pel_{name}_size) n ");
    let hq = sepev::quiet_head(&head, name);
    let mz = hq.split_once(&key).ok_or("sep: no callee contract")?.1;
    let mz = mz.split(" ==> meets f q ").next().unwrap_or_default();
    let mut toks = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for ch in mz.chars() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if ch == ' ' && depth == 0 {
            if !cur.is_empty() {
                toks.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        toks.push(cur);
    }
    let [m, z] = toks.as_slice() else { return Err("sep: callee contract".into()) };
    let callees = callee_names(z);
    let writes: String = callees.iter().map(|c| format!("pel_{c}_writes_def, ")).collect();
    let s = shape(out, name)?;
    let wro = wro_helpers(out, name, &s);
    let mut list: Vec<Pt> = std::iter::once(Pt { kind: "Wmu".into(), base: "b + n".into(), len: words.to_string(), seq: "fr".into(), regs: None })
        .chain(s.pieces.iter().map(|p| Pt {
            kind: match (p.wide, p.mutable) {
                (true, true) => "Wmu",
                (true, false) => "Wro",
                (false, true) => "Mu",
                (false, false) => "Ro",
            }
            .into(),
            base: format!("r {}", p.base),
            len: format!("r {}", p.len),
            seq: p.seq.clone(),
            regs: Some((p.base, p.len)),
        }))
        .collect();
    let uses = |regs: &[Val]| -> Vec<(Val, Val, bool)> {
        let idx = match (callees.len(), &regs[selector(z)]) {
            (1, _) => 0,
            (_, Val::Num(k)) => *k as usize,
            _ => return vec![],
        };
        match callees.get(idx).map(|c| shape(out, c)) {
            Some(Ok(cs)) => cs.pieces.iter().map(|p| (regs[p.base].clone(), regs[p.len].clone(), p.wide)).collect(),
            _ => vec![],
        }
    };
    let locs = crate::sepsub::locals(&code, bytes, 8 * (k - 1), &uses)?;
    let mut carve = crate::sepsub::bounds(&list);
    crate::sepsub::carve(&mut list, &locs, bytes, &mut carve);
    if let Some(p) = list.iter_mut().find(|p| p.base == "b + n" && fr != "fr") {
        p.seq = fr.replacen("sq_put fr ", &format!("sq_put {} ", crate::sepsub::wrap(&p.seq)), 1);
    }
    let ncalls = code.iter().filter(|(o, _)| o == "Blr").count();
    let joins = match join && !sepev::on() {
        true => join_points(&code),
        false => vec![],
    };
    let mut fl = flowgen::flow(out, name, printed, &code)?;
    let saved = match joins.is_empty() && fl.heads.is_empty() || kept.is_empty() {
        true => String::new(),
        false => format!("\\y. {} \\/ y = 31", kept.join(" \\/ ")),
    };
    let upd = "UPDATE_def, kregs_def, clob_def";
    let mut jalts = vec!["assumption".to_string(), format!("{{ simp [{upd}]; {{ assumption | arith | {{ diffs; arith }} }} }}"), format!("{{ unfold [pel_{name}_ensures_def]; simp [{upd}]; {{ assumption | arith | {{ diffs; arith }} }} }}")];
    if flowgen::exact_on() {
        fl.exact = Some((name.to_string(), saved.clone(), jalts.clone()));
    }
    jalts.extend(walks(ncalls, &saved, ""));
    jalts.push(crate::sepclose::opened(name, &specs(), upd));
    fl.lalts = flowgen::lalts(&jalts);
    fl.start = list.clone();
    let canon: Vec<String> = list.iter().map(|p| p.base.clone()).collect();
    let cx = Ctx {
        n: name,
        out,
        code,
        callees: callees.clone(),
        m: m.clone(),
        z: z.clone(),
        size: 0,
        sites: std::cell::Cell::new(1),
        close: ccloser(name, ncalls, &saved),
        writes,
        uses: std::cell::RefCell::new(String::new()),
        joins,
        arrivals: Default::default(),
        canon,
        jalts: jalts.join(" | "),
        fl,
    };
    let size = 4 * cx.code.len();
    let cx = Ctx { size, ..cx };
    let regs: Vec<Val> = (0..64).map(Val::Orig).collect();
    let alts = alts(&cx, 0, regs, list)?;
    let mut cuts = vec![];
    loop {
        let next = cx.arrivals.borrow().iter().next().map(|(p, v)| (*p, v.clone()));
        let Some((p, ins)) = next else { break };
        cx.arrivals.borrow_mut().remove(&p);
        match cx.fl.heads.contains(&p) {
            true if cx.fl.done.borrow().contains(&p) => {}
            true => cuts.push(flowgen::loop_cut(&cx, &s, p, &ins, &saved)?),
            false => cuts.push(join_cut(&cx, p, &ins, &saved)?),
        }
    }
    cuts.reverse();
    let cuts = cuts.concat();
    let uses = cx.uses.borrow().clone();
    let fr = Fr { words, bytes, head, m: m.clone(), z: z.clone(), alts, cuts, carve, tac: None };
    let body = match sepev::on() {
        true => sepev::xdeps(&sepev::build(out, name, fr)?, &sepev::opens()),
        false => build(out, name, printed, Some(fr), None, None, false)?,
    };
    Ok(flowgen::budget(&sepfacts::wire(out, name, printed, &format!("{wro}{uses}{body}"), &s, Some(&cx))))
}

pub(crate) fn guarded(out: &Path, name: &str, printed: &str, old: &str, window: &Window) -> Res<(String, Retries)> {
    let (text, _, _) = caller_drive(out, name, printed, old, Some(window), &pel_optimizer::Homes::default())?;
    let text = text.replace(&format!("unfold_at mt [pel_{name}_size_def]"), &format!("unfold_at mt [pel_{name}_size_def, rmask_pick]"));
    let mut guarded = String::with_capacity(text.len());
    let mut rule = false;
    for part in text.split_inclusive(|c: char| c != '_' && !c.is_ascii_alphanumeric()) {
        let word = part.trim_end_matches(|c: char| c != '_' && !c.is_ascii_alphanumeric());
        guarded.push_str(word);
        if rule && word.starts_with("cs_") {
            guarded.push_str("_r");
        }
        guarded.push_str(&part[word.len()..]);
        rule = word == "apply";
    }
    Ok((guarded, Retries { driven: true, ..Retries::default() }))
}

fn place_cells(loops: &mut [(String, String)], locations: &pel_optimizer::Homes, saved: &[(String, Vec<u64>)]) -> Res<()> {
    let homes = &locations.cells;
    let parameters = locations.parameters;
    let saved_reg = |reg: usize| saved.iter().any(|(op, a)| op == "Strx" && a.first() == Some(&(reg as u64)));
    if parameters > 255 || (0..8).any(|i| parameters & (1u16 << i) != 0 && !saved_reg(19 + i)) {
        return Err("sep: unsaved parameter register".into());
    }
    for (i, &(slot, reg)) in homes.iter().enumerate() {
        if slot >= 380 || !(19..29).contains(&reg)
            || homes[..i].iter().any(|&(k, r)| k == slot || r == reg)
            || !saved_reg(reg) || parameters & (1u16 << (reg - 19)) != 0
        {
            return Err("sep: invalid register assignment for a private stack cell".into());
        }
    }
    for (inv, measure) in loops {
        if parameters != 0 {
            let place = |c: char, n: usize| (c == 's' && n < 8 && parameters & (1u16 << n) != 0).then(|| format!("s {}", n + 19));
            *inv = words(inv, &place);
            *measure = words(measure, &place);
        }
        for (slot, reg) in homes {
            let old = format!("((a 40) {slot})");
            let new = format!("(s {reg})");
            *inv = inv.replace(&old, &new);
            *measure = measure.replace(&old, &new);
        }
    }
    Ok(())
}

fn caller_drive(out: &Path, name: &str, printed: &str, old: &str, window: Option<&Window>, homes: &pel_optimizer::Homes) -> Res<(String, Joins, String)> {
    let code = instrs(printed, name)?;
    let (bytes, start) = match code.first().map(|(o, a)| (o.as_str(), a.as_slice())) {
        Some(("Subsp", [bytes])) => (*bytes as usize, 1),
        Some(_) if matches!(std::env::var("PEL_OPT").as_deref(), Ok("lean" | "guided")) => (0, 0),
        _ => return Err("sep: no frame".into()),
    };
    if bytes % 16 != 0 {
        return Err("sep: frame size".into());
    }
    let words = bytes / 8;
    let mut k = start;
    let mut kept = vec![];
    while let Some(("Strx", [t, _])) = code.get(k).map(|(o, a)| (o.as_str(), a.as_slice())) {
        kept.push(format!("y = {t}"));
        k += 1;
    }
    if code.iter().skip(k).any(|(o, _)| o == "Subsp") {
        return Err("sep: a second frame".into());
    }
    if sepev::on() {
        return Err("drive: events".into());
    }
    let ht = format!("theorem pel_{name}_contract: ");
    let at = old.find(&ht).ok_or("sep: no contract")?;
    let head = old[at..].split("\nproof").next().unwrap_or_default().to_string();
    let key = format!("meets f (q + pel_{name}_size) n ");
    let mz = head.split_once(&key).ok_or("sep: no callee contract")?.1;
    let mz = mz.split(" ==> meets f q ").next().unwrap_or_default();
    let mut toks = vec![];
    let (mut depth, mut cur) = (0, String::new());
    for ch in mz.chars() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if ch == ' ' && depth == 0 {
            if !cur.is_empty() {
                toks.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        toks.push(cur);
    }
    let [m, z] = toks.as_slice() else { return Err("sep: callee contract".into()) };
    let head = if start == 0 {
        if m != "none_writes" || z != "none_spec" || code.iter().any(|(op, _)| matches!(op.as_str(), "Blr" | "Spadd" | "Addsp" | "Ldrx" | "Strx" | "Adr")) {
            return Err("sep: unexpected call or stack access in a leaf".into());
        }
        format!("{ht}!f q n. installed pel_{name}_code f q /\\ q + pel_{name}_size < WORD /\\\n  {key}{m} {z} ==> meets f q n pel_{name}_writes pel_{name}_spec")
    } else {
        head
    };
    let callees = callee_names(z);
    let s = shape(out, name)?;
    let wro = wro_helpers(out, name, &s);
    let mut list: Vec<Pt> = std::iter::once(Pt { kind: "Wmu".into(), base: "b + n".into(), len: words.to_string(), seq: "fr".into(), regs: None })
        .chain(s.pieces.iter().map(|p| Pt {
            kind: match (p.wide, p.mutable) {
                (true, true) => "Wmu",
                (true, false) => "Wro",
                (false, true) => "Mu",
                (false, false) => "Ro",
            }
            .into(),
            base: format!("r {}", p.base),
            len: format!("r {}", p.len),
            seq: p.seq.clone(),
            regs: Some((p.base, p.len)),
        }))
        .collect();
    let uses = |regs: &[Val]| -> Vec<(Val, Val, bool)> {
        let idx = match (callees.len(), &regs[selector(z)]) {
            (1, _) => 0,
            (_, Val::Num(k)) => *k as usize,
            _ => return vec![],
        };
        match callees.get(idx).map(|c| shape(out, c)) {
            Some(Ok(cs)) => cs.pieces.iter().map(|p| (regs[p.base].clone(), regs[p.len].clone(), p.wide)).collect(),
            _ => vec![],
        }
    };
    let locs = crate::sepsub::locals(&code, bytes, 8 * (k - start), &uses)?;
    let mut carve = crate::sepsub::bounds(&list);
    crate::sepsub::carve(&mut list, &locs, bytes, &mut carve);
    let mut fl = flowgen::flow(out, name, printed, &code)?;
    place_cells(&mut fl.loops, homes, &code[start..k])?;
    let lam = "\\(s:num -> num) (l:num -> num) (a:num -> num -> num).";
    let mut cuts = String::new();
    for (h, (inv, mes)) in fl.heads.iter().zip(&fl.loops) {
        let tr = |t: &str| s.scalars.iter().fold(t.to_string(), |t, (n, a)| rename(&t, n, &format!("({a})")));
        let (i, m) = (tr(inv), tr(mes));
        cuts += &format!("have li{h} \"({lam} {i}) = ({lam} {i})\" {{ simp [] }}\n  have lm{h} \"({lam} {m}) = ({lam} {m})\" {{ simp [] }}\n  ");
    }
    let jd = join_doms(&code, &fl.heads, window.is_some());
    let saved = match fl.heads.is_empty() && jd.all.is_empty() || kept.is_empty() {
        true => String::new(),
        false => format!("\\y. {} \\/ y = 31", kept.join(" \\/ ")),
    };
    if !saved.is_empty() {
        cuts += &format!("have sv \"({saved}) = ({saved})\" {{ simp [] }}\n  ");
    }
    let all_marks = sepfacts::marks(out, name, printed)?;
    let ends = sepfacts::arm_ends(printed, name, all_marks.len());
    for (j, (p, pc)) in all_marks.iter().enumerate() {
        let t = s.scalars.iter().fold(p.split_whitespace().collect::<Vec<_>>().join(" "), |t, (n, a)| rename(&t, n, &format!("({a})")));
        let e = if ends.get(j).copied().unwrap_or(false) { "e" } else { "" };
        cuts += &format!("have dm{pc}_{j}{e} \"({lam} {t}) = ({lam} {t})\" {{ simp [] }}\n  ");
        if t.contains("(aval ") {
            cuts += "unfold_last [aval_def]\n  ";
        }
    }
    let mark_pcs: Vec<usize> = sepfacts::marks(out, name, printed)?.iter().map(|m| m.1).collect();
    note_places(name, &code, &fl.heads, &mark_pcs);
    let lems = crate::lower::lemmas_marked(name).join(",");
    let arrs: Vec<String> = crate::sepsub::arrays().iter().map(|a| format!("{}:{}:{}", a.0, a.1, a.2)).collect();
    let mut uses_text = String::new();
    let mut seen: Vec<&String> = vec![];
    for c in &callees {
        if seen.contains(&c) {
            continue;
        }
        seen.push(c);
        let cs = shape(out, c)?;
        if cs.outs.len() != cs.pieces.iter().filter(|p| p.mutable).count() {
            return Err(format!("sep: the outputs of {c} are not its mutable pieces"));
        }
        let order: Vec<usize> = (0..cs.pieces.len()).filter(|j| cs.pieces[*j].mutable).chain((0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable)).collect();
        let ro: Vec<usize> = (0..cs.pieces.len()).filter(|j| !cs.pieces[*j].mutable).collect();
        let masks = if ro.len() <= 3 { 1usize << ro.len() } else { 1 };
        for mask in 0..masks {
            let mine: Vec<Pt> = cs
                .pieces
                .iter()
                .enumerate()
                .map(|(j, p)| {
                    let own = ro.iter().position(|x| *x == j).is_some_and(|b| mask >> b & 1 == 1);
                    Pt {
                        kind: match (p.wide, p.mutable || own) {
                            (true, true) => "Wmu",
                            (true, false) => "Wro",
                            (false, true) => "Mu",
                            (false, false) => "Ro",
                        }
                        .into(),
                        base: format!("b{j}"),
                        len: format!("n{j}"),
                        seq: format!("q{j}"),
                        regs: None,
                    }
                })
                .collect();
            let tag: String = (0..ro.len()).map(|b| if mask >> b & 1 == 1 { 'm' } else { 'r' }).collect();
            let lemma = match mask {
                0 => format!("pel_{name}_use_{c}"),
                _ => format!("pel_{name}_use_{c}_{tag}"),
            };
            uses_text += &use_lemma(out, &lemma, c, &cs, &mine, &order)?;
        }
    }
    let ncalls = code.iter().filter(|(o, _)| o == "Blr").count();
    let sp = specs();
    let list_sp: String = sp.split(',').map(|d| d.trim()).filter(|d| !d.is_empty()).map(|d| format!(", {d}")).collect();
    let each = "conjs >> { assumption | hfrw | arith | { hfrw; arith } }";
    let face = std::fs::read_to_string(out.join(format!("{name}_face.thy"))).map_err(|e| e.to_string())?;
    let ranged = line(&face, &format!("define pel_{name}_ensures "))?.contains("(!v_");
    let direct = if ncalls > 0 && ranged { " | shifted" } else { "" };
    let shifted = if ncalls > 0 && ranged { " | { simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put]; shifted }" } else { "" };
    let ens = format!("rewrite [pel_{name}_ensures_def]; conjs >> {{ assumption | hfrw | arith | {{ hfrw; arith }} | {{ {each} }}{shifted} }}");
    let close = ccloser(name, ncalls, &saved).replace("conjs >> { assumption | arith | ", &format!("conjs >> {{ assumption | hfrw | {{ hfrw; arith }} | arith{direct} | ")).replace("apply_some cq >> { ", &format!("apply_some cq >> {{ {{ {ens} }} | "));
    let alts = format!("{close} | arith | {{ diffs; arith }} | {{ simp [UPDATE_def, kregs_def, clob_def, sq_at_put_if, sq_len_put]; {{ assumption | arith | {{ diffs; arith }} }} }}");
    let checked = SPECS.with(|s| if s.borrow().checked.contains(name) { " \"check_asserts\"" } else { "" });
    let fr = Fr { words, bytes, head, m: m.clone(), z: z.clone(), alts, cuts, carve, tac: Some(format!("drive [pel_{name}{list_sp}]{checked} \"arr={}\" \"lem={lems}\" \"ret={}\" \"join={}\"", arrs.join(","), return_pcs(name).iter().map(|p| p.to_string()).collect::<Vec<_>>().join(","), jd.shared.join(","))) };
    let body = build(out, name, printed, Some(fr), None, window, false)?;
    let uses_text = format!("{wro}{uses_text}");
    let rules = flowgen::budget(&sepfacts::unwrapped(&uses_text));
    let text = flowgen::budget(&sepfacts::unwrapped(&format!("{uses_text}{body}")));
    Ok((text, jd, rules))
}
