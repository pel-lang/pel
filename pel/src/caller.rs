use crate::lower::{signature, take_loops, Place, Signature};
use crate::direct::ident_replace;
use crate::modular::{caller, clear, declared, given, perms_of, post, take_events, take_sites, unfolds, CallSite, Event};
use crate::syntax::{ExprKind, FnDef, Item, Stmt, StmtKind};
use crate::Res;

#[derive(Clone)]
pub struct Kid {
    pub(crate) observation: crate::observation::Observation,
    pub name: String,
    pub event: bool,
    pub may: Option<(Vec<String>, String, String)>,
}

#[derive(Clone)]
pub struct Reads {
    pub(crate) observation: crate::observation::Observation,
    pub own: (String, String),
    pub kids: Vec<Kid>,
    pub open: bool,
    pub xk: Vec<String>,
}

thread_local! {
    static READS: std::cell::RefCell<Option<Reads>> = const { std::cell::RefCell::new(None) };
}

pub fn set_reads(r: Option<Reads>) {
    READS.with(|c| *c.borrow_mut() = r);
}

fn reads_now() -> Option<Reads> {
    READS.with(|c| c.borrow().clone())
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
    if let Some(any) = rest.find("sys_any ").or_else(|| rest.find("io_any ")).filter(|a| rest[..*a].trim_end().ends_with('=')) {
        let _ = any;
        return Some((params, String::new(), String::new()));
    }
    let body = rest[rest.find("rd_ok ").or_else(|| rest.find("io_ok "))? + 6..].to_string();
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

fn z_lift(z: &str, kids: &[Kid]) -> String {
    if z == "none_spec" {
        return "(liftq none_spec)".into();
    }
    let mut out = z.replace("(pick ", "(pick2 ").replace("(pick8 ", "(pick2_8 ");
    for c in kids.iter().filter(|c| !c.event) {
        out = subst(&out, &[format!("pel_{}_spec", c.name)], &[format!("liftq pel_{}_spec", c.name)]);
    }
    out
}

fn fold_acc(steps: &[(Option<String>, String)]) -> String {
    steps.iter().filter_map(|s| s.0.clone()).fold(String::new(), |a, e| match a.is_empty() {
        true => e,
        false => format!("(eapp {e} {a})"),
    })
}

fn simple(body: &[Stmt]) -> bool {
    body.iter().all(|s| match &s.kind {
        StmtKind::Break | StmtKind::Match(..) => false,
        StmtKind::While(_, _, _, b) => simple(b),
        StmtKind::If(_, a, b) => simple(a) && simple(b),
        _ => true,
    })
}

fn body_of<'a>(f: &FnDef, items: &'a [Item]) -> Option<&'a [Stmt]> {
    items.iter().find_map(|i| match i {
        Item::Fn(d) if d.name == f.name => d.body.as_deref(),
        _ => None,
    })
}

pub fn supported(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> bool {
    let Ok(f) = declared(face) else { return false };
    let Some(body) = body_of(f, items) else { return false };
    if !simple(body) {
        return false;
    }
    let _ = take_sites();
    let ok = caller(face, theirs, items).is_ok();
    ok && !take_sites().is_empty()
}

pub fn framed(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> bool {
    let Ok(f) = declared(face) else { return false };
    let Some(body) = body_of(f, items) else { return false };
    if !simple(body) {
        return false;
    }
    let ok = caller(face, theirs, items).is_ok();
    let _ = take_sites();
    ok
}

pub fn code(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> Res<String> {
    let f = declared(face)?;
    let name = format!("pel_{}", f.name);
    let text = caller(face, theirs, items)?;
    let _ = take_sites();
    let installed = format!("theorem {name}_installed");
    let blocks: Vec<&str> = text
        .split("\n\n")
        .filter(|b| {
            let t = b.trim_start();
            !t.starts_with("theorem") || t.starts_with(&installed)
        })
        .collect();
    Ok(format!("{}\n\nprint {name}_code;\n{}", blocks.join("\n\n"), crate::direct::marked(&name, "prog", &blocks)))
}

pub fn hints(face: &[Item], theirs: &[Vec<Item>], items: &[Item]) -> Res<crate::opt::Hints> {
    let f = declared(face)?;
    let g = signature(f)?;
    let _ = (take_sites(), take_events(), take_loops(), crate::lower::take_lines());
    let text = caller(face, theirs, items)?;
    let sites = take_sites();
    let events = take_events();
    let loops = take_loops();
    let _ = crate::lower::take_lines();
    let tail = sites.len() == 1 && loops.is_empty()
        && matches!(events.as_slice(), [.., Event::Call, Event::Return])
        && !events.iter().any(|e| matches!(e, Event::Branch(_) | Event::Join));
    let mut params = 0u16;
    let mut add = |n: usize| {
        if n < 10 {
            params |= 1 << n;
        }
    };
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(n, _) | Place::Unique(n, _) if *n < 40 => {
                add(*n);
                add(n + 1);
            }
            Place::Param(n) => add(*n),
            _ => {}
        }
    }
    if let Some((fb, _)) = crate::lower::loose() {
        add(fb);
    }
    let mut plain = String::new();
    let mut rest = text.as_str();
    while let Some(at) = rest.find("(Invoke (") {
        if !tail {
            plain += &rest[..at];
        }
        let from = at + "(Invoke ".len();
        let mut depth = 0usize;
        let mut end = rest.len();
        for (i, c) in rest[from..].char_indices() {
            match c {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = from + i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        rest = &rest[end..];
    }
    plain += rest;
    let bytes = plain.as_bytes();
    let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'';
    let mut ghost = 0u16;
    for i in 0..bytes.len().saturating_sub(2) {
        if !matches!(bytes[i], b's' | b'a' | b'l') || bytes[i + 1] != b' ' || (i > 0 && word(bytes[i - 1])) {
            continue;
        }
        let mut j = i + 2;
        let mut n = 0usize;
        while j < bytes.len() && bytes[j].is_ascii_digit() && n < 100 {
            n = n * 10 + (bytes[j] - b'0') as usize;
            j += 1;
        }
        if j == i + 2 || (j < bytes.len() && word(bytes[j])) || n >= 10 {
            continue;
        }
        ghost |= 1 << n;
        if bytes[i] != b's' && n + 1 < 10 {
            ghost |= 1 << (n + 1);
        }
    }
    let args = sites.iter().map(|s| s.used.iter().filter(|j| **j < 8).fold(0u8, |m, j| m | 1 << j)).collect();
    if std::env::var("PEL_HINTS").is_ok() {
        eprintln!("hints {}: params {params:#b} ghost {ghost:#b} args {args:?}", f.name);
    }
    let selectors = if sites.iter().any(|s| s.extended) {
        sites.iter().map(|s| u16::try_from(s.k).map_err(|_| "too many library targets".to_string())).collect::<Res<Vec<_>>>()?
    } else {
        Vec::new()
    };
    let targets = if !sites.is_empty() && crate::opt::facts::Facts::read()?.exports() {
        sites.into_iter().map(|s| s.callee).collect()
    } else {
        Vec::new()
    };
    let call_mode = crate::opt::call_mode().unwrap_or_default();
    let cells = if call_mode == pel_optimizer::CallMode::Allocate {
        match (crate::lower::loose(), crate::lower::peek_array().as_slice()) {
            (Some((b, _)), [(40, n, x, true)]) if x == "pel__cells" => Some((b, *n)),
            _ => None,
        }
    } else {
        None
    };
    Ok(crate::opt::Hints { params, ghost, args, targets, call_mode, cells, selectors, ..Default::default() })
}

pub(crate) fn instrs(printed: &str) -> Vec<String> {
    printed
        .split("Cons ")
        .skip(1)
        .map(|p| {
            let p = p.trim();
            match p.strip_prefix('(') {
                Some(inner) => {
                    let mut depth = 0usize;
                    let mut end = inner.len();
                    for (i, ch) in inner.char_indices() {
                        match ch {
                            '(' => depth += 1,
                            ')' if depth == 0 => {
                                end = i;
                                break;
                            }
                            ')' => depth -= 1,
                            _ => {}
                        }
                    }
                    inner[..end].to_string()
                }
                None => p.split_whitespace().next().unwrap_or("").to_string(),
            }
        })
        .collect()
}

fn nums(ins: &str, head: &str) -> Option<Vec<u128>> {
    if head == "Beq" {
        let (op, args) = crate::opt::decode_extended(ins)?;
        return (op == head).then(|| args.into_iter().map(u128::from).collect());
    }
    let mut parts = ins.split_whitespace();
    if parts.next() != Some(head) {
        return None;
    }
    parts.map(|p| p.parse().ok()).collect()
}

fn fill(template: &str, pairs: &[(&str, String)]) -> String {
    fn append(out: &mut String, mut text: &str, pairs: &[(&str, String)]) {
        while let Some((before, rest)) = text.split_once('@') {
            out.push_str(before);
            if let Some((key, tail)) = rest.split_once('@') {
                if let Some(i) = pairs.iter().position(|(k, _)| *k == key) {
                    let val = &pairs[i].1;
                    if val.contains('@') {
                        append(out, val, &pairs[i + 1..]);
                    } else {
                        out.push_str(val);
                    }
                    text = tail;
                    continue;
                }
            }
            out.push('@');
            text = rest;
        }
        out.push_str(text);
    }

    let mut out = String::with_capacity(template.len());
    append(&mut out, template, pairs);
    out
}

struct Call {
    at: usize,
    len: usize,
    a: Vec<usize>,
    d: usize,
    saved: Vec<usize>,
    pre: String,
    post: String,
}

fn moves_term(list: &[(usize, usize)]) -> String {
    list.iter().rev().fold("Stay".to_string(), |t, (d, s)| format!("(Move {d} {s} {t})"))
}

fn mov(ins: &str) -> Option<(usize, usize)> {
    let v = nums(ins, "Mov")?;
    (v.len() == 2).then(|| (v[0] as usize, v[1] as usize))
}

fn call_at(instrs: &[String], blr: usize, targets: &[usize]) -> Res<(usize, usize, Call)> {
    let bad = || "direct: a call block".to_string();
    let mut start = blr;
    let mut low = 8;
    let mut saving = false;
    let mut low_save = 29;
    while start > 0 && !targets.contains(&start) {
        let Some((d, s)) = mov(&instrs[start - 1]) else { break };
        if !saving && d < low && (s < 10 || (19..29).contains(&s) || (12..16).contains(&s)) {
            low = d;
        } else if (19..29).contains(&d) && s + 19 == d && d < low_save {
            saving = true;
            low_save = d;
        } else {
            break;
        }
        start -= 1;
    }
    let pre: Vec<(usize, usize)> = instrs[start..blr].iter().filter_map(|i| mov(i)).collect();
    let mut end = blr + 1;
    let mut post = vec![];
    let through = instrs.get(end).map(|i| i == "Mov 10 0").unwrap_or(false);
    if through {
        post.push((10, 0));
        end += 1;
    }
    while let Some((d, s)) = instrs.get(end).and_then(|i| mov(i)) {
        if d < 10 && s == d + 19 && !targets.contains(&end) {
            post.push((d, s));
            end += 1;
        } else {
            break;
        }
    }
    let mut d = 0;
    if through {
        let (to, from) = instrs.get(end).and_then(|i| mov(i)).ok_or_else(bad)?;
        if from != 10 || to >= 10 {
            return Err(bad());
        }
        post.push((to, 10));
        d = to;
        end += 1;
    }
    let mut regs: Vec<Option<usize>> = (0..32).map(Some).collect();
    for (to, from) in &pre {
        regs[*to] = regs[*from];
    }
    let a: Vec<usize> = (0..8).map(|j| regs[j].filter(|v| *v < 10 || (12..16).contains(v)).ok_or_else(bad)).collect::<Res<_>>()?;
    let mut after: Vec<Option<usize>> = (0..32).map(|y| if (19..29).contains(&y) { regs[y] } else { None }).collect();
    after[0] = Some(100);
    for (to, from) in &post {
        after[*to] = after[*from];
    }
    if after[d] != Some(100) {
        return Err(bad());
    }
    let saved = (0..10).filter(|y| *y != d && after[*y] == Some(*y)).collect();
    Ok((start, end, Call { at: 0, len: 4 * (end - start), a, d, saved, pre: moves_term(&pre), post: moves_term(&post) }))
}

struct Body {
    instrs: Vec<String>,
    calls: Vec<Call>,
    rets: Vec<usize>,
    heads: Vec<usize>,
    starts: Vec<usize>,
    tails: Vec<usize>,
    v: usize,
    base: usize,
    spills: Vec<usize>,
}

fn parse_leaf(printed: &str) -> Res<Body> {
    let all = instrs(printed);
    let n = all.len();
    if n < 2 || all[n - 1] != "Ret" {
        return Err("direct: unexpected leaf code".into());
    }
    let instrs: Vec<String> = all[..n - 1].to_vec();
    let end = 4 * instrs.len();
    let (mut rets, mut heads, mut jumps) = (vec![], vec![], vec![]);
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(v) = nums(ins, "Branch") {
            let at = 4 * i;
            if v[0] < 1 << 63 && at + v[0] as usize == end {
                rets.push(at);
            }
            if v[0] >= 1 << 63 {
                let head = at.checked_sub(((1u128 << 64) - v[0]) as usize).ok_or("direct: a jump before the code")?;
                jumps.push((head, at));
                if !heads.contains(&head) {
                    heads.push(head);
                }
            }
        }
    }
    let rotation = crate::opt::rotated(&all);
    if let Some(r) = rotation {
        heads.push(4 * r.check);
        jumps.push((4 * r.check, 4 * r.tail));
    }
    heads.sort();
    let starts = heads.iter().map(|&head| rotation.filter(|r| head == 4 * r.check).map_or(head, |r| 4 * r.first)).collect();
    let tails = heads.iter().map(|h| jumps.iter().filter(|j| j.0 == *h).map(|j| j.1).max().unwrap_or(*h)).collect();
    Ok(Body { instrs, calls: vec![], rets, heads, starts, tails, v: 0, base: 0, spills: vec![] })
}

fn parse_body(printed: &str, elided: bool, direct: bool, exits: usize, outline: bool) -> Res<Body> {
    let all = instrs(printed);
    let n = all.len();
    let cnt = all.iter().skip(1).take_while(|i| i.starts_with("Strx ")).count();
    let (prefix, result) = if elided {
        if n == 0 || all[n - 1] != "Ret" || cnt != 0 {
            return Err("direct: unexpected leaf code".into());
        }
        let moved = n >= 2 && nums(&all[n - 2], "Mov").is_some_and(|a| a.len() == 2 && a[0] == 0);
        (0, n - 1 - usize::from(moved))
    } else {
        if n < 2 * cnt + 5 + usize::from(!direct) || !all[0].starts_with("Subsp ") || !all[cnt + 1].starts_with("Adr 29 ") || all[n - 1] != "Ret" || !all[n - 2].starts_with("Addsp ") {
            return Err("direct: unexpected caller frame".into());
        }
        let end = n - cnt - 2;
        let moved = !direct || nums(&all[end - 1], "Mov").is_some_and(|a| a.len() == 2 && a[0] == 0);
        (cnt + 2, end - usize::from(moved))
    };
    let mut spills = vec![];
    for k in 0..cnt {
        let (s, l) = (nums(&all[1 + k], "Strx"), nums(&all[n - 2 - cnt + k], "Ldrx"));
        match (s, l) {
            (Some(s), Some(l)) if s.len() == 2 && s == l && s[1] == 8 * k as u128 => spills.push(s[0] as usize),
            _ => return Err("direct: unexpected caller frame".into()),
        }
    }
    let base = 4 * prefix;
    let epilogue = if elided { n - 1 } else { n - cnt - 2 };
    let v = if result == epilogue {
        0
    } else {
        let mov0 = nums(&all[result], "Mov").ok_or("direct: no result move")?;
        if mov0.len() != 2 || mov0[0] != 0 {
            return Err("direct: no result move".into());
        }
        mov0[1] as usize
    };
    let instrs: Vec<String> = all[prefix..result].to_vec();
    let mut targets = vec![];
    for (i, ins) in instrs.iter().enumerate() {
        for head in ["Branch", "Cbz", "Beq", "Bne", "Blo", "Bhs"] {
            if let Some(v) = nums(ins, head) {
                let off = *v.last().unwrap_or(&0);
                let to = match off >= 1 << 63 {
                    true => (4 * i).checked_sub(((1u128 << 64) - off) as usize).ok_or("direct: a jump before the code")? / 4,
                    false => i + (off / 4) as usize,
                };
                targets.push(to);
            }
        }
    }
    let mut calls: Vec<Call> = vec![];
    let mut floor = 0;
    for i in 0..instrs.len() {
        if outline || instrs[i] != "Blr 29" {
            continue;
        }
        let (start, end, mut call) = call_at(&instrs, i, &targets)?;
        if start < floor {
            return Err("direct: a call block".into());
        }
        floor = end;
        call.at = base + 4 * start;
        calls.push(call);
    }
    let end = base + 4 * instrs.len();
    let mut rets = vec![];
    let mut heads = vec![];
    let mut jumps = vec![];
    for (i, ins) in instrs.iter().enumerate() {
        if let Some(v) = nums(ins, "Branch") {
            let at = base + 4 * i;
            if v[0] < 1 << 63 && at + v[0] as usize == end {
                rets.push(at);
            }
            if v[0] >= 1 << 63 {
                let back = ((1u128 << 64) - v[0]) as usize;
                let head = at.checked_sub(back).filter(|h| *h >= base).ok_or("direct: a jump before the code")?;
                jumps.push((head, at));
                if !heads.contains(&head) {
                    heads.push(head);
                }
            }
        }
    }
    heads.sort();
    let tails = heads.iter().map(|h| jumps.iter().filter(|j| j.0 == *h).map(|j| j.1).max().unwrap_or(*h)).collect();
    if elided && result < n - 1 && rets.len() + 1 > exits {
        return parse_leaf(printed);
    }
    Ok(Body { instrs, calls, rets, starts: heads.clone(), heads, tails, v, base, spills })
}

fn succs(b: &Body, at: usize) -> Res<Vec<usize>> {
    let i = (at - b.base) / 4;
    let ins = &b.instrs[i];
    let next = at + 4;
    let jump = |off: u128| -> Res<usize> {
        if off >= 1 << 63 {
            return at.checked_sub(((1u128 << 64) - off) as usize).ok_or_else(|| "direct: a jump before the code".to_string());
        }
        Ok(at + off as usize)
    };
    if let Some(v) = nums(ins, "Branch") {
        return Ok(vec![jump(v[0])?]);
    }
    for head in ["Cbz", "Beq", "Bne", "Blo", "Bhs"] {
        if let Some(v) = nums(ins, head) {
            return Ok(vec![next, jump(*v.last().unwrap())?]);
        }
    }
    Ok(vec![next])
}

fn reach(b: &Body, from: usize, targets: &[usize], end: usize) -> Res<Vec<usize>> {
    let mut seen = vec![];
    let mut found = vec![];
    let mut todo = vec![from];
    let mut first = true;
    while let Some(at) = todo.pop() {
        if !first && (targets.contains(&at) || at == end) {
            if !found.contains(&at) {
                found.push(at);
            }
            continue;
        }
        first = false;
        if seen.contains(&at) || at > end {
            continue;
        }
        seen.push(at);
        todo.extend(succs(b, at)?);
    }
    found.sort();
    Ok(found)
}

const MAIN: &str = r#"define @NAME@_inner = @BODY@;

define @NAME@_frame = @SPILLS@;

theorem @NAME@_shape: @NAME@_code = @CODE@
proof
  unfold [@NAME@_code_def, hfunc_def, @NAME@_inner_def]
  simp [@NAME@_frame_def, clen_def, slen_def]
qed

theorem @NAME@_inner_size: size @NAME@_inner = @SIZE@
proof simp [@NAME@_inner_def, size_def] qed

theorem @NAME@_bytes: blen @NAME@_machine = @NAME@_size
proof simp [blen_block, @NAME@_machine_def, @NAME@_size_def] qed

theorem @NAME@_contract: @HEAD@
proof
  intro
  have ic "installed @CODE@ @CF@ q" { have x "installed @NAME@_code @CF@ q" { assumption }; unfold_at x [@NAME@_shape]; assumption }
  have sz "@NAME@_size = size @CODE@" { unfold [@NAME@_size_def, hfunc_size, @NAME@_inner_size, @NAME@_frame_def]; simp [clen_def] }
  have mz "@MZ1@" { have m "@MZ2@" { assumption }; unfold_at m [sz]; assumption }
  unfold [@NAME@_writes_def]
  apply @FUNC@ "@NAME@_frame" "@FC@" @FW@"q" "n" "@FR@" "@NAME@_inner" "@PERMS@" "@V@" "@NAME@_spec"@FA@
  { simp [@NAME@_frame_def, clen_def] }
  { simp [@NAME@_frame_def, slen_def] }
  { simp [@NAME@_frame_def, has_def] }
  { simp [@NAME@_frame_def, has_def] }
  { simp [@NAME@_frame_def, has_def] }
  { simp [@NAME@_frame_def, has_def] }
  { simp }
@TAME@  { assumption }
  { have a "q + @NAME@_size < WORD" { assumption }; unfold_at a [sz]; assumption }
  { @OI@intro
    have sp "@NAME@_spec U V r h @TQ@" { assumption }
    unfold_at sp [@NAME@_spec_def]
@OWNED@ }
@SPECLOG@  { @HI@intro
    have hs "@NAME@_spec (safe R r (n + 96)) (safe W r (n + 96)) r h @HQ@" { assumption }
    unfold_at hs [@NAME@_spec_def, @NAME@_call_def, contract_def, contract_sq_def, contract_sqn_def, @EVDEFS@@NAME@_requires_def, reads_def, readq_def, safe_def]
    have ins "installed @NAME@_inner f (q + 4 + @FC@ + 4)" { assumption }
    unfold_at ins [@NAME@_inner_def, installed_def, add_assoc]
    have bnd "q + @END@ < WORD" { have b "q + 4 + @FC@ + 4 + size @NAME@_inner < WORD" { assumption }; unfold_at b [@NAME@_inner_size]; arith }
    have fk "fine @K0@ @H0@" { assumption }
    have rinbtop "!a. @H0@ a < 256" { intro; apply byte_small "@K0@"; assumption }
    have sk "stack R W @K0@ n" { assumption }
    have ox "!x. x < sp \/ sp + 96 <= x ==> @H0@ x = h x" { assumption }
    have cq "@CQ@" { assumption }
@SLICES@    obtain "?u. reaches f R W (Mach @K0@ z c (q + 4 + @FC@ + 4) @H0@ nf vf) u /\ @GOAL0@"
      { have pc0 "q + 4 + @FC@ + 4 = q + @BASE@" { arith }
        rewrite [pc0]
@REST@ }
@TAIL@qed
"#;

const QTAIL: &str = r#"    obtain "?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach @K0@ z c (q + 4 + @FC@ + 4) @H0@ nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\ @GB@"
      { apply at_reach "f" "R" "W" "Mach @K0@ z c (q + 4 + @FC@ + 4) @H0@ nf vf" "u" >> assumption }
    have pe "p1 = q + @END@" { assumption }
    have ep3 "q + 4 + @FC@ + 4 + @SIZE@ = p1" { rewrite [pe]; arith }
    exists "k" "z1" "c1" "h1" "nf1" "vf1"; conjs >> { { rewrite [@NAME@_inner_size, ep3]; assumption } | assumption@TALT@ } }
"#;

const LTAIL: &str = r#"    apply evg_reach_mono "f" "R" "W" "Mach @K0@ z c (q + 4 + @FC@ + 4) @H0@ nf vf" "lo" "hi" "m0" "evok" "\u1 lg. at u1 @G@" >> { { exists "u"; split >> assumption } | {
      intro_as "u2" "lg"; intro
      use mach_cases "u2"
      have ue "u2 = Mach x0 x1 x2 x3 x4 x5 x6" { assumption }
      rewrite [ue, at_def]
      have a1 "at u2 @G@" { assumption }
      unfold_at a1 [ue, at_def]
      conjs >> { { rewrite [@NAME@_inner_size]; arith } | assumption@TALT@ } } } }
"#;

const OWNED: &str = r#"    obtain "?i. i < lens r @U@ /\ q' = r @U@ + i" { apply owned_only "@PERMS@" "lens r" "r" "q'" "@U@" >> { assumption | { apply only_add; apply only_one } | apply only_one } }
    have li "i < lens r @U@" { assumption }
    unfold_at li [lens_def]
    have e "q' = r @U@ + i" { assumption }
    have vv "!i. i < r @U1@ ==> (V:num -> bool) (r @U@ + i)" { assumption }
    rewrite [e]; apply vv; assumption"#;

const SLICE: &str = r#"    have mm@B@ "!i. i < r @L@ ==> ((R:num -> bool) (r @B@ + i) /\ ~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)) /\ h (r @B@ + i) = @X@ i" { assumption }
    have lens@B@ "lens r @B@ = r @L@" { simp [lens_def] }
    have rr@B@ "!i. i < r @L@ ==> (R:num -> bool) (r @B@ + i)" { intro; use mm@B@ "i"; assumption }
    have ok@B@ "!i. i < r @L@ ==> ~(sp <= r @B@ + i + n /\ r @B@ + i < sp)"
      { intro1; intro; intro
        use mm@B@ "i"
        have no "~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }
        have yes "r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31" { split >> arith }
        absurd }
    have rrx@B@ "!x. r @B@ <= x /\ x < r @B@ + r @L@ ==> (R:num -> bool) x"
      { intro; have e0 "x = r @B@ + DIFF x (r @B@)" { apply diff_spec; assumption }
        obtain "?i. i < r @L@ /\ x = r @B@ + i" { exists "DIFF x (r @B@)"; split >> { arith | assumption } }
        { { have e "x = r @B@ + i" { assumption }; rewrite [e]; apply rr@B@; assumption } | { apply rr@B@; assumption } } }
    have okx@B@ "!x. r @B@ <= x /\ x < r @B@ + r @L@ ==> ~(sp <= x + n /\ x < sp)"
      { intro1; intro; intro; have e0 "x = r @B@ + DIFF x (r @B@)" { apply diff_spec; assumption }
        obtain "?i. i < r @L@ /\ x = r @B@ + i" { exists "DIFF x (r @B@)"; split >> { arith | assumption } }
        use ok@B@ "i"
        have yes "sp <= r @B@ + i + n /\ r @B@ + i < sp" { split >> arith }
        absurd }
    have rin@B@ "!i. i < r @L@ ==> @H0@ (r @B@ + i) = @X@ i"
      { intro
        use mm@B@ "i"
        have no "~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }
        have e1 "@H0@ (r @B@ + i) = h (r @B@ + i)"
          { apply ox; cases "r @B@ + i < sp" { left; assumption } { right; cases "sp + 96 <= r @B@ + i" { assumption } { have yes "r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31" { split >> arith }; absurd } } }
        rewrite [e1]; assumption }
"#;

const SLICEQ: &str = r#"    have tq@B@ "r @B@ + 8 * r @L@ < WORD" { assumption }
    have mm@B@ "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> (R:num -> bool) p /\ ~(r 31 <= p + (n + 96) /\ p < r 31)" { assumption }
    have hv@B@ "!i. i < r @L@ ==> load 8 h (r @B@ + 8 * i) = @X@ i" { assumption }
    have rr@B@ "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> (R:num -> bool) p" { intro; use mm@B@ "p"; assumption }
    have ok@B@ "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> ~(sp <= p + n /\ p < sp)"
      { intro1; intro; intro
        use mm@B@ "p"
        have no "~(r 31 <= p + (n + 96) /\ p < r 31)" { assumption }
        have yes "r 31 <= p + (n + 96) /\ p < r 31" { split >> arith }
        absurd }
    have rin@B@ "!i. i < r @L@ ==> load 8 @H0@ (r @B@ + 8 * i) = @X@ i"
      { intro
        have e1 "load 8 @H0@ (r @B@ + 8 * i) = load 8 h (r @B@ + 8 * i)"
          { apply load_same; intro
            have lo "r @B@ <= j" { arith }
            have hi "j < r @B@ + 8 * r @L@" { arith }
            use mm@B@ "j"
            have no "~(r 31 <= j + (n + 96) /\ j < r 31)" { assumption }
            apply ox; cases "j < sp" { left; assumption } { right; cases "sp + 96 <= j" { assumption } { have yes "r 31 <= j + (n + 96) /\ j < r 31" { split >> arith }; absurd } } }
        rewrite [e1]; apply hv@B@; assumption }
    have rinlp@B@ "!a. load 8 h a < WORD" { intro; apply loadq_word "r"; assumption }
    have rinlh@B@ "!a. load 8 @H0@ a < WORD" { intro; apply loadq_word "@K0@"; assumption }
    have rinbh@B@ "!a. @H0@ a < 256" { intro; apply byte_small "@K0@"; assumption }
    have rinw@B@ "!i. i < r @L@ ==> @X@ i < WORD" { intro; have e "load 8 h (r @B@ + 8 * i) = @X@ i" { apply hv@B@; assumption }; note lb rinlp@B@ "r @B@ + 8 * i"; simp_at lb [e]; assumption }
"#;

const WWQ: &str = r#"    have ww@B@ "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> (W:num -> bool) p"
      { intro; have m "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> (W:num -> bool) p /\ ~(r 31 <= p + (n + 96) /\ p < r 31)" { assumption }; use m "p"; assumption }
"#;

const APART: &str = r#"    have djq@B@ "!p. r @B@ <= p /\ p < r @B@ + 8 * r @L@ ==> ~(sp + 96 <= p /\ p < sp + 96 + @A@)"
      { intro1; intro; intro
        use mm@B@ "p"
        have no "~(r 31 <= p + (n + 96) /\ p < r 31)" { assumption }
        have yes "r 31 <= p + (n + 96) /\ p < r 31" { split >> arith }
        absurd }
    have apart@B@ "8 * r @L@ = 0 \/ r @B@ + 8 * r @L@ <= sp + 96 \/ sp + 96 + @A@ <= r @B@"
      { apply interval_apart >> { { apply djq@B@ } | arith } }
"#;

const ARR0: &str = r#"    have ar0 "!x. sp + 96 <= x /\ x < sp + 96 + @A@ ==> (R:num -> bool) x /\ (W:num -> bool) x" { assumption }
    have arr0 "!x. sp + 96 <= x /\ x < sp + 96 + @A@ ==> (R:num -> bool) x" { focus [ar]; auto 50 [] }
    have arw0 "!x. sp + 96 <= x /\ x < sp + 96 + @A@ ==> (W:num -> bool) x" { focus [ar]; auto 50 [] }
    have fr0 "fine r h" { assumption }
    have wd0 "!y. r y < WORD" { unfold_at fr0 [fine_def]; assumption }
    note top0 wd0 "31"
"#;

const ARR: &str = r#"    have rr@B@ "!i. i < @N@ ==> (R:num -> bool) (sp + @O@ + i)"
      { intro; have a1 "sp + 96 <= sp + @O@ + i" { arith }; have a2 "sp + @O@ + i < sp + 96 + @A@" { arith }; use ar0 "sp + @O@ + i"; assumption }
    have ww@B@ "!i. i < @N@ ==> (W:num -> bool) (sp + @O@ + i)"
      { intro; have a1 "sp + 96 <= sp + @O@ + i" { arith }; have a2 "sp + @O@ + i < sp + 96 + @A@" { arith }; use ar0 "sp + @O@ + i"; assumption }
    have ok@B@ "!i. i < @N@ ==> ~(sp <= sp + @O@ + i + n /\ sp + @O@ + i < sp)" { intro; intro; arith }
    have rrx@B@ "!x. sp + @O@ <= x /\ x < sp + @O@ + @N@ ==> (R:num -> bool) x"
      { intro; have a1 "sp + 96 <= x" { arith }; have a2 "x < sp + 96 + @A@" { arith }; use ar0 "x"; assumption }
    have wwx@B@ "!x. sp + @O@ <= x /\ x < sp + @O@ + @N@ ==> (W:num -> bool) x"
      { intro; have a1 "sp + 96 <= x" { arith }; have a2 "x < sp + 96 + @A@" { arith }; use ar0 "x"; assumption }
    have okx@B@ "!x. sp + @O@ <= x /\ x < sp + @O@ + @N@ ==> ~(sp <= x + n /\ x < sp)" { intro; intro; arith }
    have rin@B@ "!i. i < @N@ ==> @H0@ (sp + @O@ + i) = (\i. h (sp + @O@ + i)) i"
      { intro; have e1 "@H0@ (sp + @O@ + i) = h (sp + @O@ + i)" { apply ox; right; arith }; rewrite [e1]; simp [] }
"#;

const ARRQ: &str = r#"    have tq@B@ "sp + @O@ + 8 * @N@ < WORD" { arith }
    have rr@B@ "!p. sp + @O@ <= p /\ p < sp + @O@ + 8 * @N@ ==> (R:num -> bool) p"
      { intro; have a1 "sp + 96 <= p" { arith }; have a2 "p < sp + 96 + @A@" { arith }; use ar0 "p"; assumption }
    have ww@B@ "!p. sp + @O@ <= p /\ p < sp + @O@ + 8 * @N@ ==> (W:num -> bool) p"
      { intro; have a1 "sp + 96 <= p" { arith }; have a2 "p < sp + 96 + @A@" { arith }; use ar0 "p"; assumption }
    have ok@B@ "!p. sp + @O@ <= p /\ p < sp + @O@ + 8 * @N@ ==> ~(sp <= p + n /\ p < sp)" { intro; intro; arith }
    have rin@B@ "!i. i < @N@ ==> load 8 @H0@ (sp + @O@ + 8 * i) = (\i. load 8 h (sp + @O@ + 8 * i)) i"
      { intro; simp []; apply load_same; intro; apply ox; right; arith }
    have rinlp@B@ "!a. load 8 h a < WORD" { intro; apply loadq_word "r"; assumption }
    have rinlh@B@ "!a. load 8 @H0@ a < WORD" { intro; apply loadq_word "@K0@"; assumption }
    have rinbh@B@ "!a. @H0@ a < 256" { intro; apply byte_small "@K0@"; assumption }
"#;

fn frame(area: usize) -> String {
    match area {
        0 => "n + 96".into(),
        a => format!("n + 96 + {a}"),
    }
}

fn reg_replace(text: &str, reg: usize, with: &str) -> String {
    let pat = format!("r {reg}");
    let bytes = text.as_bytes();
    let mut out = String::new();
    let mut i = 0;
    while let Some(k) = text[i..].find(&pat) {
        let at = i + k;
        let end = at + pat.len();
        let before = at == 0 || !(bytes[at - 1].is_ascii_alphanumeric() || bytes[at - 1] == b'_' || bytes[at - 1] == b'\'');
        let after = end == bytes.len() || !bytes[end].is_ascii_digit();
        out.push_str(&text[i..at]);
        out.push_str(if before && after { with } else { &pat });
        i = end;
    }
    out.push_str(&text[i..]);
    out
}

const WW: &str = r#"    have ww@B@ "!i. i < r @L@ ==> (W:num -> bool) (r @B@ + i)" { intro; have m "!i. i < r @L@ ==> (W:num -> bool) (r @B@ + i) /\ ~(r 31 <= r @B@ + i + (n + 96) /\ r @B@ + i < r 31)" { assumption }; use m "i"; assumption }
    have wwx@B@ "!x. r @B@ <= x /\ x < r @B@ + r @L@ ==> (W:num -> bool) x"
      { intro; have e0 "x = r @B@ + DIFF x (r @B@)" { apply diff_spec; assumption }
        obtain "?i. i < r @L@ /\ x = r @B@ + i" { exists "DIFF x (r @B@)"; split >> { arith | assumption } }
        { { have e "x = r @B@ + i" { assumption }; rewrite [e]; apply ww@B@; assumption } | { apply ww@B@; assumption } } }
"#;

const PART_INDEX: &str = r#"          have ring@N@ "!a b. (!i. i < DIFF b a ==> u@N@ (a + i) = sq_at @W@ i) ==> (!i. a <= i ==> i < b ==> u@N@ i = sq_at @W@ (DIFF i a))"
            { intro
              have all "!i. i < DIFF b a ==> u@N@ (a + i) = sq_at @W@ i" { assumption }
              have pos "i = a + DIFF i a" { apply diff_spec; assumption }
              have eq "u@N@ (a + DIFF i a) = sq_at @W@ (DIFF i a)"
                { apply all; diffs; arith }
              focus [pos, eq]; auto 120 [] }
          have rinj@N@ "!i. (@LO@) <= i ==> i < (@HI@) ==> u@N@ i = sq_at @W@ (DIFF i (@LO@))"
            { apply ring@N@ "(@LO@)" "(@HI@)"; assumption }
          simp_keep rinj@N@ [@REDUCE@]
          simp_keep rinp@N@ [@REDUCE@]
"#;

const WORD_PART: &str = r#"          have span@N@ "!x. ~(sp <= x + n /\ x < sp) /\ ~(g@N@ @U@ <= x /\ x < g@N@ @U@ + 8 * g@N@ @V@) ==> h@N@ x = $H x"
            { intro1; intro
              apply hm@N@ { assumption }
              { intro
                have wr "@CALLEE@_writes g@N@ x" { assumption }
                simp_keep wr [@CALLEE@_writes_def]; absurd } }
          simp_keep span@N@ [c@U@_@N@, c@V@_@N@]
          obtain "?u@N@. !i. load 8 h@N@ (r @B@ + 8 * i) = u@N@ i" { exists "\i. load 8 h@N@ (r @B@ + 8 * i)"; simp }
          have uo@N@ "!i. load 8 h@N@ (r @B@ + 8 * i) = u@N@ i" { assumption }
          have rin@B@_@N@ "!i. i < r @L@ ==> load 8 h@N@ (r @B@ + 8 * i) = u@N@ i" { intro; apply uo@N@ }
          have rinw@B@_@N@ "!i. i < r @L@ ==> u@N@ i < WORD"
            { intro; have e "load 8 h@N@ (r @B@ + 8 * i) = u@N@ i" { apply uo@N@ }
              note lb rinl@N@ "r @B@ + 8 * i"; simp_at lb [e]; assumption }
          have rinp@N@ "!i. i < DIFF (@HI@) (@LO@) ==> u@N@ ((@LO@) + i) = sq_at @W@ i"
            { repeat { simp [@REDUCE@] }; intro; use hw@N@ "i"
              note e uo@N@ "(@LO@) + i"; simp_keep e [@REDUCE@]
              focus [e, hw@N@, h]; auto 300 [] }
@INDEX@          have rino@N@ "!i. i < r @L@ ==> ~((@LO@) <= i /\ i < (@HI@)) ==> u@N@ i = @OLD@ i"
            { intro
              have outside "~((@LO@) <= i /\ i < (@HI@))" { assumption }
              simp_keep outside [@REDUCE@]
              have a "load 8 h@N@ (r @B@ + 8 * i) = load 8 $H (r @B@ + 8 * i)"
                { apply load_same; intro; apply span@N@ >> { { apply ok@B@ >> arith } | { intro
                  have within "(@LO@) <= i /\ i < (@HI@)"
                    { repeat { simp [@REDUCE@] }; split >> { diffs; arith } }
                  absurd } } }
              have b "load 8 $H (r @B@ + 8 * i) = @OLD@ i" { apply @RIN@; assumption }
              have c "load 8 h@N@ (r @B@ + 8 * i) = u@N@ i" { apply uo@N@ }
              focus [a, b, c]; auto 50 [] }
          simp_keep rino@N@ [@REDUCE@]
"#;

const CALL: &str = r#"at_state {
      words [@ADEFS@]
@HAVES@      apply @CALLLEM@ "@FRAME@" @CALLW@"f" "R" "W" "n" "@M@" "@ZC@" "@PRE@" "@POST@" "@A@" "@S@" "@D@" "$R" "$Z" "$C" "$P" "$H" "@QF@"@CALLG@
      { simp [mcode_def, UPDATE_def]; unfold [installed_def, add_assoc]; conjs >> assumption }
      { simp [mlen_def]; arith }
      { assumption }
      { repeat { assumption@LOADW@ | apply fine_update | apply fine_byte | arith | apply div_word | {{ apply mod_byte }} | { unfold [WORD_def]; arith } | { unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less } | { apply byte_word "@BASE@"; assumption } | { unfold [fine_def]; conjs >> assumption } | { focus [kw, wd, rinl]; decide } | { focus [kw, wd, rinl]; meson 4000 } | { focus [kw, wd, rinb]; auto 100 [WORD_def] } } }
      { apply stack_same "@BASE@" >> { assumption | simp [update_at, update_same@PREV@] } }
      { have e "$R 29 = q + size @CODE@" { simp [update_at, update_same@PREV@] }; rewrite [e]; assumption }
      { simp [tucked_def, has_def, @FRAME@_def] }
      { simp [tucked_def, has_def, @FRAME@_def] }
      { intro1; apply below_eight; conjs >> simp [moved_def, UPDATE_def] }
      { intro1; intro1; intro; split { simp [moved_def, UPDATE_def] } { apply below_ten; conjs >> simp [moved_def, UPDATE_def] } }
      { label "@WHERE@" { intro_as "gz@N@"; intro
          have gj "!j. j < 8 ==> gz@N@ j = $R (@A@ j)" { assumption }
@TFACTS@@PICKS@          @SPECUNFOLD@
          repeat { simp [update_at, update_same] }
          exists @WIT@
          simp [t0, t1, t2, t3, t4, t5, t6, t7, update_at, update_same]
          conjs >> { assumption | @PARTALTS@{ intro; conjs >> { @SLICEALTS@ | assumption | simp [] | { simp []; { @SLICEALTS@ | assumption } } } } | { intro; assumption } |@QALT@ @WALT@ | arith | { unfold [WORD_def]; arith } | { { focus []; auto 300 [@DEFS@] } | { focus [iv]; auto 50 [@ADEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } } } } }
      @UNT@{ intro_as "k@N@" "z@N@" "c@N@" "h@N@" "g@N@"@LGN@; intro
@LFACT@@KR@          have kw@N@ "!y. k@N@ y < WORD" { have fk@N@ "fine k@N@ h@N@" { assumption }; unfold_at fk@N@ [fine_def]; { assumption | { intro; meson } } }
@KFACTS@          have k29_@N@ "k@N@ 29 = $R 29" { assumption }
          simp_keep k29_@N@ [update_at, update_same@PREV@]
          have k31_@N@ "k@N@ 31 = $R 31" { assumption }
          simp_keep k31_@N@ [update_at, update_same@PREV@]
          have gj@N@ "!j. j < 8 ==> g@N@ j = $R (@A@ j)" { assumption }
@CFACTS@          have mo@N@ "moves_out @FRAME@ n (@M@ g@N@) $R $H k@N@ h@N@" { assumption }
          unfold_at mo@N@ [moves_out_def]
          have hm@N@ "!x. ~($R 31 <= x + n /\ x < $R 31) /\ ~@M@ g@N@ x ==> h@N@ x = $H x" { assumption }
          simp_keep hm@N@ [update_at, update_same@PREV@]
          have kout@N@ "!y. outs @FRAME@ y ==> k@N@ y = $R y" { assumption }
          have kb@N@ "!y. outs @FRAME@ y ==> k@N@ y = @K0@ y" { apply outs_trans "$R" >> { { apply kout@N@ } | repeat { assumption | apply outs_refl | apply outs_upd | { apply outs_low; simp } } } }
@GQ@          have qe@N@ "@ENSG@" { assumption | { conjs >> assumption } | { rewrite []; { assumption | { conjs >> assumption } } } | { simp []; { assumption | { conjs >> assumption } } } }
          simp_keep qe@N@ [@CLIST@]
@RESULT@@LCNT@@HW@          have mem@N@ "!x. ~(sp <= x + n /\ x < sp)@OUT@ ==> h@N@ x = $H x"
            { intro1; intro
              apply hm@N@ { assumption }
              { intro
                have p0 "@M@ g@N@ x" { assumption }
@PICKM@@WRITES@ } }
          have memo@N@ "!x. ~(sp <= x + n /\ x < sp) /\ @OWN@ ==> h@N@ x = @H0@ x"
            { intro1; intro
@MEMOBODY@ }
@RINS@          have pc@N@ "q + @AT@ + mlen @PRE@ + 4 + mlen @POST@ = q + @NEXT@" { simp [mlen_def]; arith }
          rewrite [pc@N@]
@AFTER@ } }"#;

const EXIT: &str = r#"at_pc "q + @END@"; apply reach_here; @LEFT@unfold [at_def]; words [@ADEFS@]
            conjs >> { simp | { simp [update_at, update_same]; @LX@apply cq@CQE@@W@ >> { @CQB@{ unfold [@NAME@_ensures_def@GRL@]; conjs >> { assumption | arith | { diffs; arith } | { intro; decide "memo" } | { focus [ap, as]; intro; meson 20000 } | { { focus []; auto 300 [@DEFS@] } | { focus [iv]; auto 50 [@ADEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } | { focus [ap, as, iv, rin]; auto 300 [@ADEFS@, @NAME@_ensures_def] } | { focus [ap, as]; intro; meson } } } } | assumption | { apply sq_len_of } | { intro; simp [] } | { focus [rin]; intro; auto } | arith | { diffs; arith } | { diffs; unfold [WORD_def]; arith } | { focus [rinb]; auto 50 [WORD_def] } | { focus []; auto 300 [@DEFS@, WORD_def] } }@LXE@ } | { @LX@apply cq@CQE@@W@ >> { @CQB@{ unfold [@NAME@_ensures_def@GRL@]; conjs >> { assumption | arith | { diffs; arith } | { intro; decide "memo" } | { focus [ap, as]; intro; meson 20000 } | { { focus []; auto 300 [@DEFS@] } | { focus [iv]; auto 50 [@ADEFS@] } | { focus [ap, as]; auto 300 [@DEFS@] } | { focus [ap, as, rin]; auto 300 [@ADEFS@] } | { focus [ap, as, iv, rin]; auto 300 [@ADEFS@, @NAME@_ensures_def] } | { focus [ap, as]; intro; meson } } } } | assumption | { apply sq_len_of } | { intro; simp [] } | { focus [rin]; intro; auto } | arith | { diffs; arith } | { diffs; unfold [WORD_def]; arith } | { focus [rinb]; auto 50 [WORD_def] } | { focus []; auto 300 [@DEFS@, WORD_def] } }@LXE@ } | { apply outs_trans "@BASE@" >> { assumption | repeat { assumption | apply outs_refl | apply outs_upd | { apply outs_low; simp } } } } | { intro; apply @MEMO@ >> assumption } | { intro; simp [] } }"#;

pub(crate) struct Leaf {
    pub bulk: bool,
    pub repeated_byte: bool,
    pub update: Option<String>,
    pub ens: String,
    pub backs: Vec<String>,
    pub frame: String,
    pub written: String,
    pub actual: String,
    pub heads: Vec<(u32, Vec<(String, Place)>)>,
    pub points: Vec<(u32, Vec<(String, Place)>)>,
    pub link: Option<crate::oblige::Link>,
}

struct Ctx<'a> {
    name: String,
    body: &'a Body,
    sites: &'a [CallSite],
    callees: Vec<(&'a FnDef, Signature)>,
    m: String,
    z: String,
    k0: String,
    h0: String,
    code: String,
    frame: String,
    perms: String,
    own: String,
    owner: Option<usize>,
    area: usize,
    owns: String,
    arrays: usize,
    big: Vec<usize>,
    guards: Vec<(String, usize)>,
    cells: Option<(usize, usize)>,
    qidx: Vec<Option<usize>>,
    stores: Option<Vec<usize>>,
    fb: Option<usize>,
    end: usize,
    slots: Vec<(usize, bool, String)>,
    fields: Vec<(usize, usize)>,
    unique: Option<usize>,
    owners: Vec<usize>,
    defs: String,
    adefs: String,
    params: Vec<(String, Place)>,
    call_asserts: Vec<Vec<String>>,
    post_asserts: Vec<Vec<String>>,
    ret_asserts: Vec<(Option<usize>, Vec<String>, Vec<String>)>,
    leaf: Option<Leaf>,
    link: Option<crate::oblige::Link>,
    at_heads: Vec<(u32, Vec<(String, Place)>)>,
    at_points: Vec<(u32, Vec<(String, Place)>)>,
    stops: Vec<Option<usize>>,
    fin: String,
    marks: Vec<(usize, String, u32)>,
    lines: Vec<u32>,
    call_lines: Vec<u32>,
    ret_lines: Vec<u32>,
    wide: Vec<usize>,
    loops: Vec<(String, String, Option<(usize, String)>)>,
    counter: std::cell::Cell<usize>,
    ev: Option<Reads>,
    zz: String,
    evloop: Vec<bool>,
    ghosts: Vec<String>,
    kr: Vec<u64>,
    small: Vec<(usize, usize)>,
    lent: Option<usize>,
}

#[derive(Clone)]
struct Path {
    last: Option<usize>,
    base: String,
    prev: String,
    vals: Vec<String>,
    rins: Vec<String>,
    cellf: Vec<Option<String>>,
    writes: Vec<(usize, String)>,
    memo: Option<String>,
    heap: String,
    goal: String,
    inside: Vec<(usize, String)>,
    through: Vec<usize>,
    roles: Vec<(usize, String)>,
    asserted: Option<usize>,
    heads: Vec<(usize, usize)>,
    trail: Vec<u32>,
    log: String,
    steps: Vec<(Option<String>, String)>,
    pp: String,
    since: Vec<(usize, String, String, usize)>,
    cellq: Vec<String>,
}

fn bind_slice(t: &str, x: &str, len: &str, entry: bool, now: Option<&str>) -> String {
    match now {
        Some(value) if !entry => crate::lower::rebind(t, x, len, value),
        _ => t.replace(&crate::lower::sq_len(x), len),
    }
}

impl Ctx<'_> {
    fn targets(&self) -> Vec<usize> {
        let marks = self.marks.iter().map(|m| m.0);
        self.body.calls.iter().map(|c| c.at).chain(self.body.rets.iter().copied()).chain(self.body.heads.iter().copied()).chain(marks).chain(self.stores()).collect()
    }

    fn stores(&self) -> Vec<usize> {
        if self.leaf.is_some() {
            return vec![];
        }
        (0..self.body.instrs.len()).filter(|i| is_store(&self.body.instrs[*i])).map(|i| self.body.base + 4 * (i + 1)).collect()
    }

    fn stop(&self, t: usize, path: &Path) -> Res<String> {
        let back = path.inside.iter().any(|(l, _)| self.body.heads[*l] == t);
        if self.marks.iter().any(|m| m.0 == t) && path.asserted != Some(t) && !back {
            return self.after(t, path, "");
        }
        if let Some(ci) = self.body.calls.iter().position(|c| c.at == t) {
            return self.call(ci, path);
        }
        if let Some(l) = self.body.heads.iter().position(|h| *h == t) {
            return match path.inside.iter().position(|(i, _)| *i == l) {
                Some(level) => match self.stops.get(l).copied().flatten() {
                    Some(stop) if !path.through.contains(&l) => {
                        let mut on = path.clone();
                        on.through.push(l);
                        on.asserted = Some(t);
                        Ok(format!(
                            "{{ {{ {} }} | {{ at_state {{ have bk \"$R {stop} = 1\" {{ simp [update_at, update_same{}] }}\n{} }} }} }}",
                            self.back(l, level, path),
                            path.prev,
                            self.after(t, &on, "            ")?
                        ))
                    }
                    _ => Ok(self.back(l, level, path)),
                },
                None => self.enter(l, path),
            };
        }
        if self.stores().contains(&t) && !self.body.rets.contains(&t) && t != self.end {
            return self.after(t, path, "");
        }
        Ok(match self.body.rets.iter().position(|r| *r == t) {
            Some(ri) => self.exit(path, self.ret_list(ri), Some(t)),
            None => self.exit(path, self.ret_list(self.ret_asserts.len().saturating_sub(1)), None),
        })
    }

    fn loop_setup(&self, l: usize) -> Vec<(u128, String)> {
        if !self.leaf.as_ref().is_some_and(|leaf| leaf.bulk) {
            return vec![];
        }
        let end = (self.body.starts[l] - self.body.base) / 4;
        let [prefix @ .., width] = &self.body.instrs[..end] else { return vec![] };
        let Some(step) = nums(width, "Movz") else { return vec![] };
        let [stride, 8] = step[..] else { return vec![] };
        let mut regs = vec![(stride, "8".into())];
        if let Some(zero) = prefix.last().and_then(|ins| nums(ins, "Movz")) {
            if let [d, 0] = zero[..] {
                regs.push((d, "0".into()));
            }
            return regs;
        }
        let [.., input, mask, product] = prefix else { return regs };
        let Some(mul) = nums(product, "Mul") else { return regs };
        let [d, src, reg] = mul[..] else { return regs };
        if reg != stride || mask != &format!("Ext (LogI 1 1 {reg} 31 0 0 48)") {
            return regs;
        }
        let byte = if let Some(low) = nums(input, "Low") {
            let [tmp, value, 8] = low[..] else { return regs };
            if tmp != src {
                return regs;
            }
            format!("MOD (@K@ {value}) 256")
        } else if let Some(imm) = nums(input, "Movz") {
            let [tmp, v] = imm[..] else { return regs };
            if tmp != src || v >= 256 {
                return regs;
            }
            regs.push((tmp, v.to_string()));
            v.to_string()
        } else {
            return regs;
        };
        regs.push((d, format!("{byte} * 72340172838076673")));
        regs
    }

    fn claim(&self, l: usize) -> Vec<String> {
        if let Some(leaf) = &self.leaf {
            let mut out: Vec<String> = self.param_regs().iter().map(|y| format!("@K@ {y} = r {y}")).collect();
            out.push("(!y. 16 <= y ==> @K@ y = r y)".into());
            if leaf.bulk {
                out.push("(!v. @H@ v < 256)".into());
            }
            for (reg, value) in self.loop_setup(l) {
                out.push(format!("@K@ {reg} = {value}"));
            }
            out.push(leaf.frame.clone());
            for y in self.frozen(l) {
                out.push(format!("@K@ {y} = {}", self.pinned(l, y).unwrap_or(format!("fz{l}_{y}"))));
            }
            let own = self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@");
            out.push(match &self.loops[l].2 {
                Some((d, ens)) => format!("(({own}) \\/ (@K@ {d} = 1 /\\ {ens}))"),
                None => format!("({own})"),
            });
            return out;
        }
        let mut out = vec![
            "fine @K@ @H@".to_string(),
            "stack R W @K@ n".to_string(),
            format!("@K@ 29 = q + size {}", self.code),
            "@K@ 31 = sp".to_string(),
            format!("(!y. outs {} y ==> @K@ y = {} y)", self.frame, self.k0),
            format!("(!x. ~(sp <= x + n /\\ x < sp) /\\ {} ==> @H@ x = {} x)", self.own, self.h0),
        ];
        for y in self.param_regs() {
            out.push(format!("@K@ {y} = r {y}"));
        }
        for (b, uniq, x) in &self.slots {
            if !uniq {
                out.push(match self.wide.contains(b) {
                    true => format!("(!i. i < r {} ==> load 8 @H@ (r {b} + 8 * i) = {x} i)", b + 1),
                    false => format!("(!i. i < r {} ==> @H@ (r {b} + i) = {x} i)", b + 1),
                });
            }
        }
        for y in self.frozen(l) {
            out.push(format!("@K@ {y} = {}", self.pinned(l, y).unwrap_or(format!("fz{l}_{y}"))));
        }
        if let Some((cb, _)) = self.cells {
            for j in self.kept(l) {
                out.push(format!("load 8 @H@ ({}) = cz{l}_{j}", Self::cell_at(cb, j)));
            }
        }
        let mut own = self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@");
        for (b, c) in &self.small {
            for j in 0..*c {
                own = own.replace(&format!("{} {j})", self.view(*b, "@H@")), &format!("load 8 @H@ ({}))", Self::cell_at(*b, j)));
            }
        }
        out.push(match &self.loops[l].2 {
            Some((d, ens)) => format!("(({own}) \\/ (@K@ {d} = 1 /\\ {ens}))"),
            None => format!("({own})"),
        });
        out
    }

    fn written(&self, from: usize, to: usize) -> Vec<usize> {
        let mut out = vec![];
        for (i, ins) in self.body.instrs.iter().enumerate() {
            let at = self.body.base + 4 * i;
            if at < from || at > to {
                continue;
            }
            if let Some(c) = self.body.calls.iter().find(|c| c.at <= at && at < c.at + c.len) {
                out.push(c.d);
                out.extend((0..10).filter(|y| !c.saved.contains(y)));
                continue;
            }
            let mut words = ins.split_whitespace();
            let op = words.next().unwrap_or("");
            if ["Cmp", "Cbz", "Beq", "Bne", "Blo", "Bhs", "Branch", "Strx", "Strb", "Strq", "Blr", "Ret", "Subsp", "Addsp"].contains(&op) {
                continue;
            }
            if let Some(d) = words.next().and_then(|w| w.parse::<usize>().ok()) {
                out.push(d);
            }
        }
        out
    }

    fn kept(&self, l: usize) -> Vec<usize> {
        let Some((cb, cap)) = self.cells else { return vec![] };
        let (head, tail) = (self.body.starts[l], self.body.tails[l]);
        let mut written = vec![];
        for (i, ins) in self.body.instrs.iter().enumerate() {
            let at = self.body.base + 4 * i;
            if at < head || at > tail || !is_store(ins) {
                continue;
            }
            let slot = match &self.stores {
                Some(list) => list.get(self.body.instrs[..i].iter().filter(|x| is_store(x)).count()).copied(),
                None => ins.split_whitespace().nth(2).and_then(|w| w.parse::<usize>().ok()),
            };
            if slot != Some(cb) {
                continue;
            }
            let k = self.body.instrs[..i].iter().filter(|x| x.starts_with("Strq")).count();
            match self.qidx.get(k).copied().flatten() {
                Some(j) => written.push(j),
                None => return vec![],
            }
        }
        (0..cap).filter(|j| !written.contains(j)).collect()
    }

    fn frozen(&self, l: usize) -> Vec<usize> {
        let (head, tail) = (self.body.starts[l], self.body.tails[l]);
        let nested = (0..self.body.heads.len()).any(|o| o != l && self.body.heads[o] < head && tail < self.body.tails[o]);
        if !nested && self.leaf.is_some() {
            return vec![];
        }
        let inside = self.written(head, tail);
        let all = self.written(0, usize::MAX);
        let params = self.param_regs();
        (0..10).filter(|y| all.contains(y) && !inside.contains(y) && !params.contains(y)).collect()
    }

    fn pinned(&self, l: usize, y: usize) -> Option<String> {
        let head = self.body.starts[l];
        let set = |at: usize, y: usize| -> Option<Vec<String>> {
            let i = self.body.instrs.iter().enumerate().filter(|(i, ins)| self.body.base + 4 * i < at && ins.split_whitespace().nth(1) == Some(&y.to_string())).map(|(i, _)| i).last()?;
            Some(self.body.instrs[i].split_whitespace().map(String::from).collect())
        };
        let w = set(head, y)?;
        let fb = self.fb?;
        match w.iter().map(String::as_str).collect::<Vec<_>>()[..] {
            ["Addi", _, b, c] if b == fb.to_string() => {
                let f = set(head, fb)?;
                match f.iter().map(String::as_str).collect::<Vec<_>>()[..] {
                    ["Spadd", _, d] => Some(format!("sp + {}", d.parse::<usize>().ok()? + c.parse::<usize>().ok()?)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn param_regs(&self) -> Vec<usize> {
        let mut out = vec![];
        for (_, place) in &self.params {
            match place {
                Place::Slice(n, _) | Place::Unique(n, _) if *n < 40 => out.extend([*n, n + 1]),
                Place::Param(n) => out.push(*n),
                _ => {}
            }
        }
        out.extend(self.fb);
        out
    }

    fn cell_at(b: usize, j: usize) -> String {
        match j {
            0 => format!("r {b}"),
            _ => format!("r {b} + {}", 8 * j),
        }
    }

    fn inside_path(&self) -> Path {
        Path {
            last: None,
            base: "@K@".into(),
            prev: String::new(),
            vals: self.slots.iter().map(|(b, uniq, x)| if *uniq { self.view(*b, "@H@") } else { x.clone() }).collect(),
            rins: vec![],
            cellf: vec![],
            writes: vec![],
            memo: None,
            heap: "@H@".into(),
            goal: String::new(),
            inside: vec![],
            through: vec![],
            roles: vec![],
            asserted: None,
            heads: vec![],
            trail: vec![],
            log: "t".into(),
            steps: vec![],
            pp: String::new(),
            since: vec![],
            cellq: vec![],
        }
    }

    fn at(text: &str, k: &str, h: &str) -> String {
        text.replace("@K@", k).replace("@H@", h)
    }

    fn inv(&self, l: usize) -> String {
        let parts: Vec<String> = self.claim(l).iter().map(|c| Self::at(c, "k", "h1")).collect();
        format!("(\\k z1 c1 p1 h1. p1 = q + {} /\\ {})", self.body.heads[l], parts.join(" /\\ "))
    }

    fn measure(&self, l: usize, k: &str, h: &str) -> String {
        let m = Self::at(&self.translate_at(&self.loops[l].1, &self.inside_path(), "@K@"), k, h);
        match &self.loops[l].2 {
            Some((d, _)) => format!("(if {k} {d} = 1 then 0 else ({m}) + 1)"),
            None => m,
        }
    }

    fn holds(&self, l: usize, path: &Path, tag: usize) -> String {
        let claim = self.claim(l);
        let prev = &path.prev;
        let i = "            ";
        let mut out = String::new();
        let st = |j: usize| Self::at(&claim[j], "$R", "$H");
        out += &format!("{i}have e{tag}_0 \"{}\" {{ repeat {{ assumption | apply fine_update | arith | {{ unfold [WORD_def]; arith }} | {{ unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less }} | {{ focus [kw, iv]; auto 300 [] }} | {{ apply byte_word \"@K0@\"; assumption }} | {{ unfold [fine_def]; conjs >> assumption }} | {{ focus [kw, wd, rinl]; close }} | {{ focus [kw, wd, rinl]; decide }} | {{ focus [kw, wd, rinl]; meson 4000 }} | {{ focus [kw, wd, rinb]; auto 100 [WORD_def] }} }} }}\n", st(0)).replace("@K0@", &path.base);
        out += &format!("{i}have e{tag}_1 \"{}\" {{ {{ assumption }} | {{ apply stack_same \"{}\" >> {{ assumption | simp [update_at, update_same{prev}] }} }} }}\n", st(1), path.base);
        out += &format!("{i}have e{tag}_2 \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(2));
        out += &format!("{i}have e{tag}_3 \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(3));
        out += &format!(
            "{i}have e{tag}_4 \"{}\" {{ {{ assumption }} | {{ apply outs_trans \"{}\" >> {{ assumption | repeat {{ assumption | apply outs_refl | apply outs_upd | {{ apply outs_low; simp }} }} }} }} }}\n",
            st(4).trim_start_matches('(').trim_end_matches(')'),
            path.base
        );
        out += &format!(
            "{i}have e{tag}_5 \"{}\" {{ {{ assumption }} | {{ intro; apply {} >> assumption }} | {{ intro; simp [] }} }}\n",
            st(5).strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(""),
            path.memo.clone().unwrap_or_else(|| "memo_none".into())
        );
        let mut j = 6;
        for _ in self.param_regs() {
            out += &format!("{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} }}\n", st(j));
            j += 1;
        }
        for (idx, (_, uniq, _)) in self.slots.iter().enumerate() {
            if !uniq {
                out += &format!(
                    "{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ intro; apply {}; assumption }} }}\n",
                    st(j).strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(""),
                    path.rins[idx]
                );
                j += 1;
            }
        }
        for _ in self.frozen(l) {
            out += &format!("{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | {{ simp [update_at, update_same{prev}] }} | {{ repeat {{ simp [update_at, update_same{prev}] }}; arith }} | arith }}\n", st(j));
            j += 1;
        }
        for c in self.kept(l) {
            let via = match path.cellf.get(c).cloned().flatten() {
                Some(f) => format!(" | {{ rewrite [{f}]; arith }} | {{ simp [{f}]; arith }}"),
                None => String::new(),
            };
            out += &format!("{i}have e{tag}_{j} \"{}\" {{ {{ assumption }} | arith{via} }}\n", st(j));
            j += 1;
        }
        out
    }

    fn logic(&self, path: &Path) -> String {
        let base = format!(
            "arith | {{ diffs; arith }} | {{ apply diff_down; arith }} | {{ intro; close }} | {{ intro; decide \"memo\" }} | {cells}brief {{ focus [ap, as, iv]; paths 300 [{a}] }} | {{ focus [ap, as, iv, rin]; paths 300 [{a}] }}",
            a = self.adefs,
            cells = match self.body.heads.is_empty() || self.small.is_empty() || path.inside.is_empty() {
                true => String::new(),
                false => format!("{{ focus [{}]; paths 300 [{}] }} | ", self.since_head(path).join(", "), self.adefs),
            }
        );
        let returned = match self.loops.iter().any(|l| l.2.is_some()) {
            true => format!(
                "{{ apply done_lt0; {{ arith | {{ focus [ap, as, iv]; paths 300 [{a}] }} }} }} | \
                 {{ apply done_lt1 >> {{ arith | {{ diffs; arith }} | {{ apply diff_down; arith }} | {{ focus [ap, as, iv]; paths 300 [{a}] }} }} }} | \
                 {{ left; conjs >> {{ assumption | {base} }} }} | \
                 {{ right; conjs >> {{ assumption | arith | {{ focus [ap, as, iv, rin]; paths 300 [{a}, {n}_ensures_def] }} }} }} | \
                 {{ conjs >> {{ assumption | {base} | {{ focus [ap, as, iv, rin]; paths 300 [{a}, {n}_ensures_def] }} }} }} | ",
                a = self.adefs,
                n = self.name
            ),
            false => String::new(),
        };
        format!("{{ repeat {{ simp [regs_def, mheap_def, update_at, update_same{}] }}; {{ {returned}{base} }} }}", path.prev)
    }

    fn since_head(&self, path: &Path) -> Vec<String> {
        let from = path.heads.last().map_or(0, |h| h.1);
        let mut keep = vec!["iv".to_string(), "ap".to_string()];
        for c in from..=self.counter.get() {
            keep.extend([format!("as{c}_"), format!("asw{c}_"), format!("asv{c}_"), format!("asm{c}"), format!("wv{c}_"), format!("qe{c}")]);
            keep.extend(self.slots.iter().map(|(b, _, _)| format!("rinS{b}_{c}")));
        }
        keep
    }

    fn focused(text: &str, path: &Path) -> String {
        let roles: String = path.roles.iter().map(|(_, r)| format!("{r}, ")).collect();
        text.replace("focus [pre, inv, rd]", &format!("focus [pre, {roles}rd, asm]")).replace("focus [inv, cd]", &format!("focus [{roles}cd]"))
    }

    fn top(&self, l: usize) -> bool {
        let (head, tail) = (self.body.starts[l], self.body.tails[l]);
        !(0..self.body.heads.len()).any(|o| o != l && self.body.heads[o] < head && tail < self.body.tails[o])
    }

    fn linked(&self, line: u32, whats: &[&str], path: &Path) -> String {
        self.linked_at(line, whats, path, None)
    }

    fn linked_at(&self, line: u32, whats: &[&str], path: &Path, now: Option<&Path>) -> String {
        let Some(link) = &self.link else { return String::new() };
        let mut out = String::new();
        let fits = |o: usize, name: &String, at: &u32, what: &String| *at == line && whats.contains(&what.as_str()) && link.proved.contains(name) && link.trails[o] == path.trail;
        let narrow = std::env::var("PEL_LINK_WIDE").is_err() && link.obs.iter().enumerate().any(|(o, (name, at, what, _))| fits(o, name, at, what));
        if !narrow && std::env::var("PEL_LINK_DEBUG").is_ok() {
            let theirs: Vec<&Vec<u32>> = link.obs.iter().enumerate().filter(|(_, (_, at, what, _))| *at == line && whats.contains(&what.as_str())).map(|(o, _)| &link.trails[o]).collect();
            if !theirs.is_empty() {
                eprintln!("TRAIL line {line} {:?}: machine {:?} logic {:?}", whats.first(), path.trail, theirs);
            }
        }
        'obs: for (o, (name, at, what, vars)) in link.obs.iter().enumerate() {
            if *at != line || !whats.contains(&what.as_str()) || !link.proved.contains(name) {
                continue;
            }
            if narrow && link.trails[o] != path.trail {
                continue;
            }
            let mut values = String::new();
            for (b, (binder, origin)) in link.binders.iter().enumerate() {
                use crate::oblige::Origin;
                if !link.used[o][b] {
                    values += match link.types[b].trim() {
                        "num" => " \"0\"",
                        "bool" => " \"T\"",
                        _ => " \"(\\j. 0)\"",
                    };
                    continue;
                }
                let current = || -> Option<String> {
                    let now = now?;
                    let x = &link.lives[o].iter().find(|l| l.0 == *binder)?.1;
                    let places = match self.at_points.iter().find(|p| p.0 == line) {
                        Some(p) => &p.1,
                        None => &self.at_heads.iter().find(|p| p.0 == line)?.1,
                    };
                    let place = &places.iter().find(|p| p.0 == *x)?.1;
                    match place {
                        Place::Local(n) => Some(self.translate(&format!("(s {n})"), now)),
                        Place::Copy(n, _) => Some(format!("r {n}")),
                        Place::Literal(n) => Some(n.to_string()),
                        Place::Cell(b, j) => Some(self.translate(&format!("((a {b}) {j})"), now)),
                        Place::Unique(n, _) | Place::Slice(n, _) if !self.wide.contains(n) => Some(self.view(*n, &now.heap)),
                        _ => None,
                    }
                };
                let value = match origin {
                    Origin::Number(x) => match self.params.iter().find(|p| p.0 == *x) {
                        Some((_, Place::Param(n))) => format!("r {n}"),
                        _ => continue 'obs,
                    },
                    Origin::Length(x) => match self.params.iter().find(|p| p.0 == *x) {
                        Some((_, Place::Slice(n, _) | Place::Unique(n, _))) if !self.wide.contains(n) => format!("r {}", n + 1),
                        _ => continue 'obs,
                    },
                    Origin::View(x) => format!("s_{x}"),
                    Origin::Head(at, x) => {
                        let Some(l) = self.at_heads.iter().position(|h| h.0 == *at) else { continue 'obs };
                        let place = self.at_heads[l].1.iter().find(|p| p.0 == *x).map(|p| &p.1);
                        match (place, path.heads.iter().rev().find(|h| h.0 == l)) {
                            (Some(Place::Local(reg)), Some((_, n))) => {
                                let mut then = path.clone();
                                then.heap = format!("h{n}");
                                self.translate_at(&format!("(s {reg})"), &then, &format!("k{n}"))
                            }
                            (Some(Place::Cell(b, j)), Some((_, n))) => {
                                let mut then = path.clone();
                                then.heap = format!("h{n}");
                                self.translate_at(&format!("((a {b}) {j})"), &then, &format!("k{n}"))
                            }
                            (Some(Place::Unique(b, _)), Some((_, n))) if !self.wide.contains(b) => self.view(*b, &format!("h{n}")),
                            _ => match current() {
                                Some(v) => v,
                                None => continue 'obs,
                            },
                        }
                    }
                    Origin::Other => match current() {
                        Some(v) => v,
                        None => {
                            if std::env::var("PEL_LINK_DEBUG").is_ok() {
                                let x = link.lives[o].iter().find(|l| l.0 == *binder).map(|l| l.1.clone());
                                let place = x.as_ref().and_then(|x| self.at_points.iter().find(|p| p.0 == line).and_then(|p| p.1.iter().find(|q| q.0 == *x)).map(|q| format!("{:?}", q.1)));
                                eprintln!("LINK {name}: {binder} live={x:?} place={place:?} now={}", now.is_some());
                            }
                            continue 'obs;
                        }
                    },
                };
                values += &format!(" \"{value}\"");
            }
            crate::label::linked(line, whats, name, &link.binders, &values);
            let vars: String = vars.iter().map(|v| format!(" \"{v}\"")).collect();
            out += &match self.leaf.is_some() {
                true => format!("{{ intro; repeat {{ rewrite [{}_view] }}; reads rd rin lkb; use {name}{values}{vars}; close }} | ", self.name),
                false => format!(
                    "{{ intro; repeat {{ rewrite [{}_view] }}; use {name}{values}{vars}; once {{ unfold_last [UPDATE_def] }}; simp_all [{}]; reads_last rd rin lkb; simp_all [WORD_def]; reads_chase asw asv rinS iv; conclude; close }} | ",
                    self.name, self.defs
                ),
            };
        }
        out
    }

    fn enter_leaf(&self, l: usize, path: &Path, leaf: &Leaf, mode: u8) -> Res<String> {
        let back = Self::focused(&leaf.backs[l], path);
        let back = format!("{}{back}", self.linked(self.line(l), &["this invariant on entry"], path));
        let ens = Self::focused(&leaf.ens, path);
        let arrive = format!(
            "label \"line {}: the loop invariant on entry\" {{ {{ simp [at_def, UPDATE_def, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_k4, storeq_k5, storeq_k6, storeq_k7, storeq_k8, storeq_k9, storeq_k10, storeq_k11, storeq_k12, storeq_k13, storeq_k14, storeq_k15, storeq_at, kept_def, held_def, nnf_not_or]; {ens} }} | \
             {{ simp [at_def, regs_def, mheap_def, update_same]; {{ {{ diffs; conjs >> {{ {back} }} }} | {{ conjs >> {{ {back} }} }} }} }} }}",
            self.line(l)
        );
        let arrive = match self.leaf.is_some() && self.slots.iter().filter(|s| s.1).count() >= crate::modular::MANY {
            true => arrive,
            false => arrive.replace(", kept_def, held_def, nnf_not_or]", "]"),
        };
        if mode == 2 {
            let c = self.counter.get() + 1;
            self.counter.set(c);
            let left = "left; ".repeat(path.inside.len());
            return Ok(format!(
                "at_state {{\n            words [{a}]\n            \
                 obtain \"?w. reaches f R W (Mach $R $Z $C $P $H $N $V) w /\\ at w {fin}\" {{ apply lt{l}\n            {arrive} }}\n            \
                 have gw{c} \"at w {fin}\" {{ assumption }}\n            \
                 exists \"w\"; split {{ assumption }} {{ {{ {left}assumption }} | {{ {left}simp_at gw{c} []; assumption }} }} }}",
                a = self.adefs,
                fin = self.fin
            ));
        }
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let name = match mode {
            1 => format!("lt{l}"),
            _ => format!("lo{n}"),
        };
        let head = self.body.heads[l];
        let inv = self.inv(l);
        let mu = self.measure(l, "(regs u)", "(mheap u)");
        let mk = self.measure(l, &format!("k{n}"), &format!("h{n}"));
        let step = format!("(($G) u) \\/ at u {inv} /\\ (\\u. {mu}) u < {mk}");
        let (k, h) = (format!("k{n}"), format!("h{n}"));
        let mut names = String::new();
        let mut prev = String::new();
        for y in self.param_regs() {
            names += &format!("          have k{y}_{n} \"{k} {y} = r {y}\" {{ assumption }}\n");
            prev += &format!(", k{y}_{n}");
        }
        for (reg, value) in self.loop_setup(l) {
            let rhs = value.replace("@K@", &k);
            names += &format!("          have k{reg}_{n} \"{k} {reg} = {rhs}\" {{ assumption }}\n");
            prev += &format!(", k{reg}_{n}");
        }
        let mut inner = path.clone();
        inner.base = k.clone();
        inner.prev = prev;
        inner.heap = h.clone();
        inner.cellf.clear();
        inner.goal = step;
        inner.inside.push((l, mk.clone()));
        inner.asserted = Some(head);
        inner.trail.clear();
        let tail = self.body.tails[l];
        inner.roles.retain(|(o, _)| self.body.heads[*o] < head && tail <= self.body.tails[*o]);
        inner.roles.push((l, format!("inv{n}x")));
        inner.heads.push((l, n));
        for (idx, (b, uniq, x)) in self.slots.iter().enumerate() {
            let m = b + 1;
            if *uniq {
                inner.vals[idx] = self.view(*b, &h);
                continue;
            }
            let name = format!("rd{b}_{n}");
            if self.wide.contains(b) {
                let same = match self.unique {
                    Some(u) => {
                        let eu = match self.wide.contains(&u) {
                            true => format!("8 * r {}", u + 1),
                            false => format!("r {}", u + 1),
                        };
                        format!(
                            "{{ {{ have ap \"~(r {u} <= j /\\ j < r {u} + {eu})\" {{ apply wide_apart \"r {u}\" \"{eu}\" \"r {b}\" \"8 * r {m}\" \"i\" \"j\" >> {{ assumption | arith }} }}; have fr \"!p. ~(r {u} <= p /\\ p < r {u} + {eu}) ==> {h} p = h p\" {{ assumption }}; apply fr; assumption }} | auto }}"
                        )
                    }
                    None => "auto".to_string(),
                };
                names += &format!(
                    "          have {name} \"!i. i < r {m} ==> load 8 {h} (r {b} + 8 * i) = {x} i\" {{ intro; \
                     have e \"load 8 {h} (r {b} + 8 * i) = load 8 h (r {b} + 8 * i)\" {{ apply load_same; intro; {same} }}; rewrite [e]; apply rin{b}; assumption }}\n"
                );
                for j in 0..self.fields.iter().find(|(s, _)| s == b).map(|f| f.1).unwrap_or(0) {
                    names += &format!(
                        "          have {name}f{j} \"load 8 {h} ({a}) = {x} {j}\" {{ have e \"load 8 {h} (r {b} + 8 * {j}) = {x} {j}\" {{ apply {name}; arith }}; simp_at e []; assumption }}\n",
                        a = Self::cell_at(*b, j)
                    );
                }
                inner.vals[idx] = x.clone();
                inner.rins[idx] = name;
                continue;
            }
            let owned: Vec<usize> = self.slots.iter().filter(|s| s.1 && self.leaf.is_some()).map(|s| s.0).collect();
            names += &match self.unique {
                Some(_) if owned.len() >= crate::modular::MANY => {
                    let areas = owned.iter().rev().fold("Open".to_string(), |w, n| format!("(Span (r {n}) (r {}) {w})", n + 1));
                    let free = owned.iter().fold("apply free_open".to_string(), |p, _| {
                        format!("apply free_span >> {{ assumption | {{ {p} }} | {{ intro; auto }} }}")
                    });
                    format!(
                        "          have {name} \"!i. i < r {m} ==> {h} (r {b} + i) = {x} i\"\n            \
                         {{ apply kept_read \"{areas}\" \"{h}\" \"h\" \"r {b}\" \"r {m}\" \"{x}\" >> {{ assumption | {{ {free} }} | {{ intro; auto }} | auto }} }}\n"
                    )
                }
                Some(u) => format!(
                    "          have {name} \"!i. i < r {m} ==> {h} (r {b} + i) = {x} i\"\n            \
                     {{ apply frame_read \"{h}\" \"h\" \"r {u}\" \"{}r {}\" \"r {b}\" \"r {m}\" \"{x}\" >> {{ assumption | {{ intro; auto }} | auto }} }}\n",
                    if self.wide.contains(&u) { "8 * " } else { "" },
                    u + 1
                ),
                None => format!("          have {name} \"!i. i < r {m} ==> {h} (r {b} + i) = {x} i\" {{ intro; auto }}\n"),
            };
            inner.vals[idx] = x.clone();
            inner.rins[idx] = name;
        }
        let owned: Vec<usize> = self.slots.iter().filter(|s| s.1 && self.leaf.is_some()).map(|s| s.0).collect();
        if owned.len() >= crate::modular::MANY {
            let areas = owned.iter().rev().fold("Open".to_string(), |w, n| format!("(Span (r {n}) (r {}) {w})", n + 1));
            let flat = owned.iter().map(|n| format!("~(r {n} <= p /\\ p < r {n} + r {})", n + 1)).collect::<Vec<_>>().join(" /\\ ");
            names += &format!(
                "          have rdk_{n} \"!p. {flat} ==> {h} p = h p\"\n            \
                 {{ have kf \"!p. ~held {areas} p ==> {h} p = h p\" {{ have k0 \"kept {areas} {h} h\" {{ assumption }}; unfold_at k0 [kept_def]; assumption }}; intro; apply kf; simp [held_def, nnf_not_or]; conjs >> assumption }}\n"
            );
        }
        let body = match &self.loops[l].2 {
            Some((d, ens)) => {
                let own = Self::at(&self.translate_at(&self.loops[l].0, &self.inside_path(), "@K@"), &k, &h);
                let ens = Self::at(ens, &k, &h);
                let first = self.after(head, &inner, "            ")?;
                let second = self.after(head, &inner, "            ")?;
                let at = self.claim(l).len();
                format!(
                    "          cases inv{n}x_{at}\n          \
                     {{ have oo{n} \"{own}\" {{ conjs >> assumption }}\n            split_role oo{n} inv{n}xo\n{first} }}\n          \
                     {{ have rr{n} \"{k} {d} = 1 /\\ {ens}\" {{ conjs >> assumption }}\n            simp_at rr{n} []\n{second} }}"
                )
            }
            None => self.after(head, &inner, "          ")?,
        };
        let mut freeze = String::new();
        for y in self.frozen(l) {
            freeze += &format!(
                "obtain \"?fz{l}_{y}. fz{l}_{y} = $R {y}\" {{ exists \"$R {y}\"; simp [] }}\n            \
                 have fd{y}_{n} \"fz{l}_{y} = $R {y}\" {{ assumption }}\n            \
                 simp_keep fd{y}_{n} [update_at, update_same{}]\n            ",
                path.prev
            );
        }
        let theorem = format!(
            "have {name} \"!t. at t {inv} ==> ?u. reaches f R W t u /\\ (($G) u)\"\n            \
             {{ apply mloop \"f\" \"R\" \"W\" \"\\u. at u {inv}\" \"\\u. {mu}\" \"$G\"\n          \
             apply at_all\n          intro_as \"k{n}\" \"zz{n}\" \"cc{n}\" \"pp{n}\" \"h{n}\" \"nf{n}\" \"vf{n}\"\n          intro_role inv{n}x\n          \
             rewrite [inv{n}x_0]\n          repeat {{ unfold [regs_def] }}\n          repeat {{ unfold [mheap_def] }}\n          forget_since mk0\n{names}{body} }}\n"
        );
        if mode == 1 {
            return Ok(theorem);
        }
        Ok(format!(
            "at_state {{\n            words [{a}]\n            {freeze}{theorem}            apply {name}\n            {arrive} }}",
            a = self.adefs
        ))
    }

    fn ghost_at(&self, l: usize, log0: &str, parts0: &[String], t: &str, k: &str, h: &str) -> String {
        let acc0 = parts0.iter().fold(String::new(), |a, e| match a.is_empty() {
            true => e.clone(),
            false => format!("(eapp {e} {a})"),
        });
        let mut sum: Vec<String> = vec![format!("elen ev{l}")];
        sum.extend(parts0.iter().rev().map(|e| format!("elen {e}")));
        let sum = format!("({})", sum.join(" + "));
        let mu = self.measure(l, k, h);
        let kr = self.kr[l];
        let (lhs, rhs) = match kr {
            1 => (format!("ecount ev{l} + ({mu})"), format!("mz{l}")),
            _ => (format!("ecount ev{l} + {kr} * ({mu})"), format!("{kr} * mz{l}")),
        };
        let acc = match acc0.is_empty() {
            true => format!("ev{l}"),
            false => format!("(eapp ev{l} {acc0})"),
        };
        let g = match self.ghosts[l].as_str() {
            "T" | "" => String::new(),
            text => {
                let g = Self::at(&self.translate_at(text, &self.inside_path(), "@K@"), k, h);
                format!(" /\\ {}", crate::observation::instantiate(&g, &sum, &acc))
            }
        };
        format!("(?ev{l}. eapp ev{l} (elog_of {log0}) = elog_of {t} /\\ reads_only ev{l} /\\ {lhs} <= {rhs}{g})")
    }

    fn inv_ev(&self, l: usize, log0: &str, acc0: &[String], t: &str) -> String {
        let parts: Vec<String> = self.claim(l).iter().map(|c| Self::at(c, "k", "h1")).collect();
        format!("(\\k z1 c1 p1 h1. p1 = q + {} /\\ {} /\\ {})", self.body.heads[l], self.ghost_at(l, log0, acc0, t, "k", "h1"), parts.join(" /\\ "))
    }

    fn ghost_hold(&self, l: usize, path: &Path, tag: usize) -> (String, String) {
        let i = "            ";
        let prev = &path.prev;
        let mu = self.measure(l, "$R", "$H");
        let logic = self.logic(path);
        match path.since.iter().find(|x| x.0 == l) {
            None => (
                String::new(),
                format!(
                    "{{ exists \"Enil\"; conjs >> {{ {{ rewrite [eapp_def] }} | {{ simp [reads_only_def] }} | {{ rewrite [ecount_def]; arith }} | \
                     {{ simp [elen_def, eapp_def, update_at, update_same{prev}] }} | {{ simp [elen_def, eapp_def, update_at, update_same{prev}]; arith }} | \
                     {{ simp [update_same{prev}]; intro; arith }} | {logic} }} }} | "
                ),
            ),
            Some((_, _, _, si)) => {
                let mk = path.inside.iter().find(|x| x.0 == l).map(|x| x.1.clone()).unwrap_or_default();
                let evp = fold_acc(&path.steps[*si..]);
                let chain: String = path.steps[*si..].iter().map(|s| format!(", {}", s.1)).collect();
                (
                    format!("{i}have md{tag} \"({mu}) < {mk}\" {{ {{ assumption | alike | {logic} | simp }} }}\n"),
                    format!(
                        "{{ exists \"{evp}\"; conjs >> {{ {{ rewrite [eapp_assoc, eapp_def{chain}] }} | assumption | {{ simp [ro_app_eq, reads_only_def]; conjs >> assumption }} | {{ rewrite [ecount_app]; arith }} | \
                         {{ simp [elen_app, elen_def, eapp_def, update_at, update_same{prev}]; arith }} | {{ rewrite [elen_app]; arith }} | \
                         {{ simp [update_same{prev}]; intro_as \"j\"; intro; repeat {{ rewrite [gread_split] }}; paths 300 [] }} | {logic} }} }} | "
                    ),
                )
            }
        }
    }

    fn enter(&self, l: usize, path: &Path) -> Res<String> {
        if let Some(leaf) = &self.leaf {
            return self.enter_leaf(l, path, leaf, if self.top(l) { 2 } else { 0 });
        }
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let head = self.body.heads[l];
        let inv = self.inv(l);
        let mu = self.measure(l, "(regs u)", "(mheap u)");
        let mk = self.measure(l, &format!("k{n}"), &format!("h{n}"));
        let ev = self.evloop[l];
        let (log0, acc0) = (path.log.clone(), fold_acc(&path.steps));
        let parts0: Vec<String> = path.steps.iter().filter_map(|s| s.0.clone()).collect();
        let lz = format!("lz{n}");
        let inv_z = self.inv_ev(l, &log0, &parts0, &lz);
        let ppbody = path.pp.strip_prefix("(\\u1 lg. ").and_then(|x| x.strip_suffix(')')).unwrap_or(&path.pp).to_string();
        let mu1 = self.measure(l, "(regs u1)", "(mheap u1)");
        let steps_of = |m: &str| format!("(\\u1 lg. {ppbody} \\/ (?t1. lg = elog_of t1 /\\ at u1 {} /\\ {mu1} < {m}))", self.inv_ev(l, &log0, &parts0, "t1"));
        let step = match ev {
            false => format!("({}) \\/ at u {inv} /\\ (\\u. {mu}) u < {mk}", path.goal),
            true => format!("evg lo hi m0 R W evok {} u (elog_of lt{n})", steps_of(&mk)),
        };
        let (k, h) = (format!("k{n}"), format!("h{n}"));
        let mut names = String::new();
        let mut prev = String::new();
        let mut j = 7;
        names += &format!("          have k29_{n} \"{k} 29 = q + size {}\" {{ assumption }}\n", self.code);
        names += &format!("          have k31_{n} \"{k} 31 = sp\" {{ assumption }}\n");
        names += &format!("          have kw{n} \"!y. {k} y < WORD\" {{ have fk{n} \"fine {k} {h}\" {{ assumption }}; unfold_at fk{n} [fine_def]; {{ assumption | {{ intro; meson }} }} }}\n");
        names += &format!(
            "          have memo{n} \"!x. ~(sp <= x + n /\\ x < sp) /\\ {} ==> {h} x = {} x\" {{ assumption }}\n",
            self.own, self.h0
        );
        for y in self.param_regs() {
            names += &format!("          have k{y}_{n} \"{k} {y} = r {y}\" {{ assumption }}\n");
            prev += &format!(", k{y}_{n}");
            j += 1;
        }
        prev += &format!(", k29_{n}, k31_{n}");
        let mut inner = path.clone();
        inner.base = k.clone();
        inner.prev = prev;
        inner.memo = Some(format!("memo{n}"));
        inner.heap = h.clone();
        inner.cellf.clear();
        inner.heads.push((l, n));
        inner.goal = step.clone();
        inner.inside.push((l, mk.clone()));
        inner.asserted = Some(head);
        inner.trail.clear();
        if ev {
            inner.since.push((l, log0.clone(), acc0.clone(), path.steps.len()));
            inner.log = format!("lt{n}");
            inner.steps.push((Some(format!("ev{l}")), format!("lv{n}")));
            inner.pp = steps_of(&mk);
        }
        for (idx, (b, uniq, x)) in self.slots.iter().enumerate() {
            let name = format!("rin{b}_{n}");
            match uniq {
                true => {
                    let v = self.view(*b, &h);
                    let cell = match self.wide.contains(b) {
                        true => format!("load 8 {h} (r {b} + 8 * i)"),
                        false => format!("{h} (r {b} + i)"),
                    };
                    names += &format!("          have {name} \"!i. i < r {} ==> {cell} = {v} i\" {{ intro; simp [] }}\n", b + 1);
                    inner.vals[idx] = v;
                }
                false => {
                    let cell = match self.wide.contains(b) {
                        true => format!("load 8 {h} (r {b} + 8 * i)"),
                        false => format!("{h} (r {b} + i)"),
                    };
                    names += &format!("          have {name} \"!i. i < r {} ==> {cell} = {x} i\" {{ assumption }}\n", b + 1);
                    inner.vals[idx] = x.clone();
                    j += 1;
                }
            }
            inner.rins[idx] = name;
        }
        if !self.wide.is_empty() {
            names += &format!("          have rinl{n} \"!a. load 8 {h} a < WORD\" {{ intro; apply loadq_word \"{k}\"; assumption }}\n");
            names += &format!("          have rinb{n} \"!a. {h} a < 256\" {{ intro; apply byte_small \"{k}\"; assumption }}\n");
        }
        let _ = j;
        let mut freeze = String::new();
        if let Some((cb, cap)) = self.cells {
            inner.cellf.resize(cap, None);
            for c in self.kept(l) {
                let a = Self::cell_at(cb, c);
                names += &format!("          have cz{n}_{c} \"load 8 {h} ({a}) = cz{l}_{c}\" {{ assumption }}\n");
                inner.cellf[c] = Some(format!("cz{n}_{c}"));
                freeze += &format!(
                    "obtain cd{c}_{n} \"?cz{l}_{c}. cz{l}_{c} <= load 8 $H ({a}) /\\ load 8 $H ({a}) <= cz{l}_{c}\" {{ exists \"load 8 $H ({a})\"; split >> arith }}\n            "
                );
                if let Some(f) = path.cellf.get(c).cloned().flatten() {
                    freeze += &format!("simp_keep cd{c}_{n} [{f}]\n            ");
                }
            }
        }
        for (b, c) in &self.small {
            for j in 0..*c {
                names += &format!("          have lcq{n}_{b}_{j} \"load 8 {h} (r {b} + 8 * {j}) = load 8 {h} ({})\" {{ simp [] }}\n", Self::cell_at(*b, j));
            }
        }
        let body = self.after(head, &inner, "          ")?;
        let mut holds = self.holds(l, path, n);
        let mut galt = String::new();
        if ev {
            let (pre, alt) = self.ghost_hold(l, path, n);
            holds += &pre;
            galt = alt;
        }
        for y in self.frozen(l) {
            freeze += &format!(
                "obtain fd{y}_{n} \"?fz{l}_{y}. fz{l}_{y} <= $R {y} /\\ $R {y} <= fz{l}_{y}\" {{ exists \"$R {y}\"; split >> arith }}\n            \
                 simp_keep fd{y}_{n} [update_at, update_same{}]\n            ",
                path.prev
            );
        }
        if ev {
            let mz = self.measure(l, "$R", "$H");
            freeze += &format!(
                "obtain mr{n} \"?mz{l}. mz{l} <= {mz} /\\ {mz} <= mz{l}\" {{ exists \"{mz}\"; split >> arith }}\n            \
                 have ms{n} \"mz{l} <= {mz} /\\ {mz} <= mz{l}\" {{ assumption }}\n            \
                 simp_keep ms{n} [update_at, update_same{}]\n            ",
                path.prev
            );
            return Ok(format!(
                "at_state {{\n            words [{a}]\n            {freeze}\
                 have lo{n} \"!s9 {lz}. at s9 {inv_z} ==> ?u. reaches f R W s9 u /\\ evg lo hi m0 R W evok {pp} u (elog_of {lz})\"\n            \
                 {{ apply evloop \"lo\" \"hi\" \"m0\" \"f\" \"R\" \"W\" \"\\s9 {lz}. at s9 {inv_z}\" \"\\u. {mu}\" \"{pp}\" >> {{ assumption | assumption | {{\n          \
                 apply at_all3 \"\\s9 {lz}. ?u. reaches f R W s9 u /\\ evg lo hi m0 R W evok {st} u (elog_of {lz})\" \"\\{lz}. {inv_z}\"\n          \
                 intro_as \"lt{n}\" \"k{n}\" \"zz{n}\" \"cc{n}\" \"pp{n}\" \"h{n}\" \"nf{n}\" \"vf{n}\"\n          intro_role iv{n}\n          \
                 rewrite [iv{n}_0]\n          repeat {{ unfold [regs_def] }}\n          repeat {{ unfold [mheap_def] }}\n          \
                 choose iv{n}_1 \"ev{l}\"\n          split_role iv{n}_1_at gv{n}\n          have lv{n} \"eapp ev{l} (elog_of {log0}) = elog_of lt{n}\" {{ assumption }}\n{names}{body} }} }} }}\n\
                 {holds}            apply lo{n}; unfold [at_def]\n            \
                 conjs >> {{ {galt}assumption | {logic} | simp }} }}",
                a = self.adefs,
                pp = path.pp,
                st = steps_of(&self.measure(l, "(regs s9)", "(mheap s9)")),
                logic = self.logic(path)
            ));
        }
        Ok(format!(
            "at_state {{\n            words [{a}]\n            {freeze}\
             have lo{n} \"!t. at t {inv} ==> ?u. reaches f R W t u /\\ ({goal})\"\n            \
             {{ apply mloop \"f\" \"R\" \"W\" \"\\u. at u {inv}\" \"\\u. {mu}\" \"\\u. {goal}\"\n          \
             apply at_all\n          intro_as \"k{n}\" \"zz{n}\" \"cc{n}\" \"pp{n}\" \"h{n}\" \"nf{n}\" \"vf{n}\"\n          intro_role iv{n}\n          \
             rewrite [iv{n}_0]\n          repeat {{ unfold [regs_def] }}\n          repeat {{ unfold [mheap_def] }}\n{names}{body} }}\n\
             {holds}            apply lo{n} | {{ simp_hyp lo{n} []; apply lo{n}; unfold [at_def]; conjs >> {{ assumption | {logic} | simp }} }}; unfold [at_def]\n            \
             conjs >> {{ assumption | {logic} | simp }} }}",
            a = self.adefs,
            goal = path.goal,
            logic = self.logic(path)
        ))
    }

    fn line(&self, l: usize) -> u32 {
        self.lines.get(l).copied().unwrap_or(0)
    }

    fn back(&self, l: usize, level: usize, path: &Path) -> String {
        format!("label \"line {}: the loop invariant after the body, or the measure\" {{ {} }}", self.line(l), self.back_at(l, level, path))
    }

    fn back_at(&self, l: usize, level: usize, path: &Path) -> String {
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let nav = format!("{}right; ", "left; ".repeat(path.inside.len() - 1 - level));
        if let Some(leaf) = &self.leaf {
            let bulk = if leaf.repeated_byte {
                ", bulk_limit_8, bulk_cut, bulk_mod_word, bulk_repeat_value"
            } else if leaf.bulk {
                ", bulk_limit_8, bulk_cut, bulk_mod_word"
            } else {
                ""
            };
            let back = Self::focused(&leaf.backs[l], path);
            let back = format!("{}{back}", self.linked(self.line(l), &["this invariant after the body", "the measure of this loop gets smaller"], path));
            return format!(
                "at_state {{\n            words [{a}]\n            apply reach_here; {nav}simp [at_def, regs_def, mheap_def, update_same{bulk}]\n            \
                 {{ {{ diffs; conjs >> {{ {back} }} }} | {{ conjs >> {{ {back} }} }} }} }}",
                a = self.adefs
            );
        }
        let mut holds = self.holds(l, path, n);
        let mut nav = nav;
        let mut galt = String::new();
        if self.evloop[l] {
            let (pre, alt) = self.ghost_hold(l, path, n);
            holds += &pre;
            galt = alt;
            let idx = path.since.iter().position(|x| x.0 == l).unwrap_or(0);
            let nq = path.inside.len() - path.since.len();
            nav = format!("{}apply evg_here; {}right; exists \"{}\"; ", "left; ".repeat(nq), "left; ".repeat(path.since.len() - 1 - idx), path.log);
        }
        let links = self.linked_at(self.line(l), &["this invariant after the body", "the measure of this loop gets smaller"], path, Some(path));
        let links = match links.matches("use ob_").count() <= 8 {
            true => links,
            false => String::new(),
        };
        format!(
            "at_state {{\n            words [{a}]\n{holds}            apply reach_here; {nav}unfold [at_def]\n            \
             conjs >> {{ {galt}assumption | alike | {links}{logic} | simp }} }}",
            a = self.adefs,
            logic = self.logic(path)
        )
    }

    fn loadw(&self) -> String {
        match self.wide.first() {
            Some(b) => format!(" | apply rinlh{b}"),
            None => String::new(),
        }
    }

    fn seq_reads(&self, p: &str, now: &Path) -> String {
        let mut p = p.to_string();
        let mut back = vec![];
        for (i, (b, uniq, _)) in self.slots.iter().enumerate() {
            let f = match self.leaf {
                None => now.vals[i].clone(),
                Some(_) => self.view(*b, &now.heap),
            };
            let read = format!("(a {b})");
            if *uniq && f.starts_with("(\\") && p.contains(&read) {
                let mark = format!("seqmark_{b}");
                p = p.replace(&read, &format!("(sq_at {mark})"));
                back.push((mark, format!("(sq_of (r {}) {f})", b + 1)));
            }
        }
        let mut t = self.translate(&p, now);
        for (m, w) in back {
            t = ident_replace(&t, &m, &w);
        }
        t
    }

    fn view(&self, b: usize, h: &str) -> String {
        match self.wide.contains(&b) {
            true => format!("(\\i. load 8 {h} (r {b} + 8 * i))"),
            false => format!("(\\i. {h} (r {b} + i))"),
        }
    }

    fn ret_list(&self, i: usize) -> &[String] {
        self.ret_asserts.get(i).map(|r| r.2.as_slice()).unwrap_or(&[])
    }

    fn slot_index(&self, b: usize) -> Res<usize> {
        self.slots.iter().position(|(s, _, _)| *s == b).ok_or_else(|| "direct: a slice that is not a parameter".to_string())
    }

    fn after(&self, from: usize, path: &Path, indent: &str) -> Res<String> {
        if HEAD_ONLY.with(|h| h.get().is_some_and(|left| left == 0)) {
            return Ok(String::new());
        }
        let text = self.walk_from(from, path, indent)?;
        HEAD_ONLY.with(|h| {
            if let Some(left) = h.get() {
                h.set(Some(left.saturating_sub(text.len())));
            }
        });
        Ok(text)
    }

    fn walk_from(&self, from: usize, path: &Path, indent: &str) -> Res<String> {
        if path.asserted != Some(from) && self.marks.iter().any(|m| m.0 == from) {
            let mut on = path.clone();
            on.asserted = Some(from);
            let mut now = path.clone();
            now.heap = "$H".into();
            now.cellf.clear();
            let mut haves = String::new();
            let mut seen = path.clone();
            for (_, p, line) in self.marks.iter().filter(|m| m.0 == from) {
                let here = seen.clone();
                seen.trail.push(*line);
                on.trail.push(*line);
                let c = self.counter.get() + 1;
                self.counter.set(c);
                if let Some((lemma, needs, shape)) = crate::lower::called(self.name.trim_start_matches("pel_"), *line) {
                    let mut goal = self.seq_reads(p, &now);
                    let mut shape = shape;
                    if shape.last().is_some_and(|x| x.as_deref() == Some("+")) {
                        shape.pop();
                        for slot in shape.iter_mut().filter(|x| x.is_none()) {
                            let (a, rest) = peel(&goal).ok_or("direct: the arguments of a lemma call")?;
                            *slot = Some(format!("={a}"));
                            goal = rest;
                        }
                    }
                    let at: String = match shape.iter().any(|x| x.is_some()) {
                        true => shape.iter().map(|x| format!(" \"{}\"", x.as_ref().map_or("_".to_string(), |t| {
                            if let Some(done) = t.strip_prefix('=') {
                                return done.to_string();
                            }
                            if t == "?" {
                                return "_".to_string();
                            }
                            let own = self.params.iter().find_map(|(x, place)| match place {
                                Place::Unique(n, _) if *t == format!("s_{x}") => Some(crate::lower::whole(&format!("(r {})", n + 1), &match self.slots.iter().position(|(b, _, _)| b == n) {
                                    Some(i) if self.leaf.is_none() => now.vals[i].clone(),
                                    _ => self.view(*n, &now.heap),
                                })),
                                _ => None,
                            });
                            own.unwrap_or_else(|| self.translate(t, &now))
                        }))).collect(),
                        false => String::new(),
                    };
                    let lens: Vec<(String, usize)> = self.params[..self.params.len() - self.arrays].iter().filter_map(|(x, place)| match place {
                        Place::Slice(n, _) | Place::Unique(n, _) => Some((x.clone(), *n)),
                        _ => None,
                    }).collect();
                    let known: String = lens.iter().map(|(x, n)| format!("have sl{n} \"sq_len s_{x} = r {}\" {{ assumption }}; ", n + 1)).collect();
                    let facts: Vec<String> = lens.iter().map(|(_, n)| format!("sl{n}")).collect();
                    let noted = match !at.is_empty() && !at.contains("\"_\"") && !lens.is_empty() {
                        true => format!("{known}note lm lemma_{lemma}{at}; simp_at lm [update_at, update_same{}, {}]", path.prev, facts.join(", ")),
                        false => "fail".to_string(),
                    };
                    let by = match needs {
                        _ if lemma.starts_with('=') => format!("{{ simp [spec_{n}_def] }} | {{ unfold [spec_{n}_def]; decide }} | {{ unfold [spec_{n}_def]; intro; decide }}", n = &lemma[1..]),
                        true => format!("intro; {{ {{ apply_at lemma_{lemma}{at} >> {{ assumption | same | {{ apply sq_len_of }} | {{ simp [] }} | close | decide }} }} | {{ apply lemma_{lemma} >> {{ assumption | {{ apply sq_len_of }} | {{ simp [] }} | close | decide }} }} | {{ apply_given lemma_{lemma} >> {{ assumption | {{ apply sq_len_of }} | {{ simp [] }} | close | decide }} }} | {{ {noted}; apply lm >> {{ assumption | {{ apply sq_len_of }} | {{ simp [] }} | close | decide }} }} | {{ {noted}; seq_at; close }} }}"),
                        false => format!("{{ apply_at lemma_{lemma}{at} }} | {{ apply lemma_{lemma} }} | {{ {noted}; {{ assumption | {{ conjs >> assumption }} | {{ seq_at; close }} }} }}"),
                    };
                    haves += &format!(
                        "{indent}  have asm{c} \"{}\" {{ label \"line {line}: this call of {lemma}\" {{ repeat {{ simp [update_at, update_same{}] }}; {by} }} }}\n{indent}  simp_keep asm{c} [update_at, update_same{}{}]\n",
                        goal,
                        path.prev,
                        path.prev,
                        Self::cells(path)
                    );
                    continue;
                }
                if self.leaf.is_none() {
                    let text = self.haves(std::slice::from_ref(p), path, &format!("m{c}"), &format!("{indent}  "));
                    haves += &match text.split_once("\" { ") {
                        Some((a, b)) => match b.split_once(" }\n") {
                            Some((proof, rest)) => match self.linked_at(*line, &["this assert"], &here, Some(&now)) {
                                l if l.is_empty() || a.contains("aval (") => format!("{a}\" {{ label \"line {line}: this assert\" {{ {proof} }} }}\n{rest}"),
                                l => format!("{a}\" {{ label \"line {line}: this assert\" {{ {{ {l}fail }} | {{ {proof} }} }} }}\n{rest}"),
                            },
                            None => text.clone(),
                        },
                        None => text.clone(),
                    };
                    continue;
                }
                haves += &format!(
                    "{indent}  have asm{c} \"{}\" {{ label \"line {line}: this assert\" {{ {}{{ repeat {{ simp [update_at, update_same{}] }}; {} }} }} }}\n{indent}  simp_keep asm{c} [update_at, update_same{}]\n",
                    self.translate(p, &now),
                    match self.linked_at(*line, &["this assert"], &here, Some(&now)) {
                        l if l.is_empty() => l,
                        l => format!("{{ {l}fail }} | "),
                    },
                    path.prev,
                    Self::focused(&format!("{{ {{ close }} | {{ decide }} | {{ intro; close }} | {{ intro; decide }} | {{ focus [pre, inv, rd]; auto 300 [{a}] }} | auto 300 [{a}] }}", a = self.adefs), path),
                    path.prev
                );
            }
            return Ok(format!("{indent}at_state {{\n{haves}{} }}", self.after(from, &on, &format!("{indent}  "))?));
        }
        if from == self.end {
            let last = self.ret_asserts.len().saturating_sub(1);
            return Ok(format!("{indent}{}", self.exit(path, self.ret_list(last), None)));
        }
        if let Some(ci) = self.body.calls.iter().position(|c| c.at == from) {
            return Ok(format!("{indent}{}", self.call(ci, path)?));
        }
        if self.body.heads.contains(&from) && path.inside.last().map(|(l, _)| self.body.heads[*l]) != Some(from) {
            return Ok(format!("{indent}{}", self.stop(from, path)?));
        }
        let targets = self.targets();
        let next = reach(self.body, from, &targets, self.end)?;
        if next.is_empty() {
            return Err("direct: a path that does not reach the end".into());
        }
        let mut alts = vec![];
        let mut moved = path.clone();
        moved.asserted = None;
        for t in &next {
            let stored = self.leaf.is_none()
                && *t > from
                && from >= self.body.base
                && self.body.instrs[(from - self.body.base) / 4..((*t - self.body.base) / 4).min(self.body.instrs.len())].iter().any(|i| is_store(i));
            if !stored {
                alts.push(format!("{{ at_pc \"q + {t}\"; {} }}", self.stop(*t, &moved)?));
                continue;
            }
            let hi = ((*t - self.body.base) / 4).min(self.body.instrs.len());
            let last = (((from - self.body.base) / 4)..hi).rev().find(|i| is_store(&self.body.instrs[*i]));
            let wrote = match &self.stores {
                Some(list) => last.and_then(|i| list.get(self.body.instrs[..i].iter().filter(|x| is_store(x)).count()).copied()),
                None => last.and_then(|i| self.body.instrs[i].split_whitespace().nth(2).and_then(|w| w.parse::<usize>().ok())),
            };
            let word = last.filter(|i| self.body.instrs[*i].starts_with("Strq")).map(|i| {
                let k = self.body.instrs[..i].iter().filter(|x| x.starts_with("Strq")).count();
                self.qidx.get(k).copied().flatten()
            });
            let (facts, fresh) = self.refresh(&moved, wrote, word);
            let joined = (0..self.body.instrs.len()).any(|i| {
                let at = self.body.base + 4 * i;
                at + 4 != *t && succs(self.body, at).is_ok_and(|v| v.contains(t))
            });
            if last == Some(hi.wrapping_sub(1)) && !joined {
                alts.push(format!("{{ at_pc \"q + {t}\"; at_state {{\n{facts}{} }} }}", self.stop(*t, &fresh)?));
                continue;
            }
            alts.push(format!(
                "{{ at_pc \"q + {t}\"; {{ {{ at_state {{\n{facts}{} }} }} | {{ {} }} }} }}",
                self.stop(*t, &fresh)?,
                self.stop(*t, &moved)?
            ));
        }
        let quoted: Vec<String> = next.iter().map(|t| format!("\"q + {t}\"")).collect();
        Ok(format!("{indent}run_to {} [{}] >> {{\n{indent}{} }}", quoted.join(" "), self.adefs, alts.join(&format!("\n{indent}| "))))
    }

    fn translate(&self, p: &str, path: &Path) -> String {
        self.translate_at(p, path, "$R")
    }

    fn translate_at(&self, p: &str, path: &Path, regs: &str) -> String {
        let expanded = self.cells
            .filter(|_| self.leaf.is_none() && p.contains("(aval ") && p.contains("(Readq "))
            .and_then(|(base, count)| crate::modular::spill_values(p, base, count));
        let p = expanded.as_deref().unwrap_or(p);
        let with_lengths;
        let p = if p.contains("(aval ") && p.contains("(Len ") {
            with_lengths = p.replace(" s l a)", " s (\\x. r (x + 1)) a)");
            &with_lengths
        } else {
            p
        };
        if self.leaf.is_some() {
            let mut t = crate::direct::reads(p);
            for (b, uniq, _) in &self.slots {
                if *uniq {
                    t = t.replace(&format!("(a {b})"), &self.view(*b, "h1"));
                }
            }
            let mut t = ident_replace(&ident_replace(&t, "h1", &path.heap), "s", regs);
            for (x, place) in &self.params {
                match place {
                    Place::Slice(n, _) | Place::Unique(n, _) => t = t.replace(&crate::lower::sq_len(x), &format!("(r {})", n + 1)),
                    Place::Param(n) => t = ident_replace(&t, &format!("v_{x}"), &format!("(r {n})")),
                    _ => {}
                }
            }
            return t;
        }
        let mut t = ident_replace(p, "s", regs);
        let declared = self.params.len() - self.arrays;
        for (k, (x, place)) in self.params.iter().enumerate() {
            match place {
                Place::Slice(n, _) | Place::Unique(n, _) => {
                    let len = format!("(r {})", n + 1);
                    let entry = k < declared && matches!(place, Place::Unique(..));
                    let now = self.slots.iter().position(|(b, _, _)| b == n).map(|i| path.vals[i].as_str());
                    t = bind_slice(&t, x, &len, entry, now);
                }
                Place::Param(n) => t = ident_replace(&t, &format!("v_{x}"), &format!("(r {n})")),
                _ => {}
            }
        }
        if let Some((cb, cap)) = self.cells {
            for k in 0..cap {
                t = t.replace(&format!("((a {cb}) {k})"), &format!("(load 8 {} ({}))", path.heap, Self::cell_at(cb, k)));
            }
        }
        for (i, (b, uniq, _)) in self.slots.iter().enumerate() {
            if *uniq {
                t = t.replace(&format!("(a {b})"), &path.vals[i]).replace(&format!("(l {b})"), &format!("(r {})", b + 1));
            }
        }
        tidy(&t)
    }

    fn cells(path: &Path) -> String {
        path.cellf.iter().flatten().map(|n| format!(", {n}")).collect()
    }

    fn haves(&self, list: &[String], path: &Path, tag: &str, indent: &str) -> String {
        list.iter()
            .enumerate()
            .map(|(i, p)| {
                let name = format!("as{tag}_{i}");
                format!(
                    "{indent}have {name} \"{}\" {{ repeat {{ simp [update_at, update_same{}] }}; {{ {{ close }} | {{ each iv inv asw asv asm; intro; close }} | {{ each asw asv; close }} | {{ decide [{shut}] \"memo asw asv\" }} | {{ focus [ap, as]; paths 300 [{a}] }} | {{ focus [ap, as, rin]; paths 300 [{a}] }} | {{ focus [ap, as, iv, inv, rin]; paths 300 [{a}] }} }} }}\n{indent}simp_keep {name} [update_at, update_same{}{}]\n",
                    self.translate(p, path),
                    path.prev,
                    path.prev,
                    Self::cells(path),
                    a = self.adefs,
                    shut = self.adefs.split(", ").filter(|d| !d.is_empty() && !d.starts_with("spec_")).collect::<Vec<_>>().join(", ")
                )
            })
            .collect()
    }

    fn cellq(&self, path: &Path, on: &mut Path, heap: &str, tag: &str, extra: &str) -> String {
        if self.body.heads.is_empty() && self.lent.is_none() {
            return String::new();
        }
        let words: Vec<(usize, usize)> = self.small.iter().copied().chain(self.lent.map(|b| (b, 1))).collect();
        let live = |q: &String| words.iter().any(|(b, _)| self.slot_index(*b).is_ok_and(|i| q.strip_prefix("wq").is_some_and(|o| o.starts_with(&format!("{}_", on.vals[i].trim_start_matches("vw")))) && on.vals[i].starts_with("vw")));
        let keep: Vec<String> = path.cellq.iter().filter(|q| live(q)).cloned().collect();
        let mut out: String = path.cellq.iter().filter(|q| !keep.contains(q)).map(|q| format!("          clear {q}\n")).collect();
        for q in &path.cellq {
            on.prev = on.prev.replace(&format!(", {q}"), "");
        }
        on.cellq = keep;
        for (b, n) in &words {
            let Ok(idx) = self.slot_index(*b) else { continue };
            let (rin, val) = (&on.rins[idx], &on.vals[idx]);
            for j in 0..*n {
                let name = format!("rcq{tag}_{b}_{j}");
                out += &format!("          have {name} \"load 8 {heap} (r {b} + 8 * {j}) = {val} {j}\" {{ apply {rin}; arith }}\n          simp_keep {name} []\n");
                on.cellq.push(name);
                if extra.contains(&format!("have wq{tag}_{b}_{j} ")) {
                    on.cellq.push(format!("wq{tag}_{b}_{j}"));
                }
            }
        }
        for q in &on.cellq {
            on.prev += &format!(", {q}");
        }
        out
    }

    fn wsep(&self, from: usize, b: usize, l: usize) -> String {
        let mixed = self.owners.len() >= crate::modular::MANY && self.owners.iter().any(|o| self.wide.contains(o));
        let param = |x: usize| self.slots.iter().position(|s| s.0 == x).is_some_and(|i| i < self.slots.len() - self.arrays);
        match mixed && self.owners.contains(&from) && from != b && param(b) {
            true => format!(
                " | {{ apply wide_apart \"r {from}\" \"{}\" \"r {b}\" \"8 * r {l}\" \"i\" \"j\" >> {{ {{ apply wsep{from}_{b} }} | assumption | arith }} }}",
                if self.wide.contains(&from) { format!("8 * r {}", from + 1) } else { format!("r {}", from + 1) }
            ),
            false => String::new(),
        }
    }

    fn local(&self, b: usize) -> bool {
        self.slots.iter().position(|s| s.0 == b).is_some_and(|i| i >= self.slots.len() - self.arrays)
    }

    fn frame_apart(&self, kept: usize, written: usize) -> Option<String> {
        let outer = match (self.local(kept), self.local(written)) {
            (false, true) => kept,
            (true, false) => written,
            _ => return None,
        };
        (self.area > 0 && self.wide.contains(&outer)).then(|| format!(" | {{ intro; cases apart{outer} >> arith }}"))
    }

    fn pick_owner(&self, from: usize) -> String {
        match self.owners.iter().position(|o| *o == from) {
            Some(at) if self.owners.len() >= crate::modular::MANY && self.owners.iter().any(|o| self.wide.contains(o)) => {
                "right; ".repeat(at) + if at + 1 < self.owners.len() { "left; " } else { "" }
            }
            _ => String::new(),
        }
    }

    fn seq(&self, b: usize, path: &Path) -> String {
        crate::lower::whole(&format!("(r {})", b + 1), &path.vals[self.slot_index(b).unwrap_or(0)])
    }

    fn exit(&self, path: &Path, list: &[String], point: Option<usize>) -> String {
        let w = match self.owner {
            Some(u) => format!(" \"{}\"", self.seq(u, path)),
            None => String::new(),
        };
        let (w, exit) = match self.owners.len() >= crate::modular::MANY {
            true => (
                self.owners.iter().map(|u| format!(" \"{}\"", self.seq(*u, path))).collect(),
                EXIT.replace(
                    "| assumption | { intro; simp [] } |",
                    "| assumption | { intro; simp [] } | { conjs >> { assumption | { apply sq_len_of } | { intro; simp [] } | { focus [rin]; intro; auto } } } |",
                ),
            ),
            false => (w, EXIT.to_string()),
        };
        let (left, lx, cqe, cqb, grl, lxe) = match &self.ev {
            None => ("left; ".repeat(path.inside.len()), String::new(), String::new(), String::new(), String::new(), String::new()),
            Some(_) => {
                let ne = path.since.len();
                let nq = path.inside.len() - ne;
                let acc = match fold_acc(&path.steps) {
                    a if a.is_empty() => "Enil".to_string(),
                    a => a,
                };
                let chain: String = path.steps.iter().map(|s| format!(", {}", s.1)).collect();
                (
                    format!("{}apply evg_here; {}", "left; ".repeat(nq), "left; ".repeat(ne)),
                    format!("apply log_eq \"eapp ({acc}) (elog_of t)\" >> {{ {{ "),
                    format!(" \"{acc}\""),
                    "{ apply ro_app >> assumption } | { simp [ro_app_eq, reads_only_def]; conjs >> assumption } | { rewrite [ecount_app]; arith } | { rewrite [elen_app]; arith } | { simp [ecount_def, elen_def] } | { simp [ecount_app, elen_app]; diffs; arith } | ".to_string(),
                    ", gread_len, elen_app, elen_def, ecount_app, ecount_def".to_string(),
                    format!(" }} | {{ rewrite [eapp_assoc, eapp_def{chain}] }} }}"),
                )
            }
        };
        let inner = fill(
            &exit,
            &[
                ("END", self.end.to_string()),
                ("LEFT", left),
                ("LX", lx),
                ("CQE", cqe),
                ("CQB", cqb),
                ("GRL", grl),
                ("LXE", lxe),
                ("W", w),
                ("NAME", self.name.clone()),
                ("DEFS", self.defs.clone()),
                ("ADEFS", self.adefs.clone()),
                ("BASE", path.base.clone()),
                ("MEMO", path.memo.clone().unwrap_or_else(|| "memo_none".into())),
            ],
        );
        let bare: String = self
            .guards
            .iter()
            .map(|(q, b)| format!("{{ intro; have gd \"v_{q} < r {}\" {{ arith }}; simp [gd]; {{ assumption | {{ decide \"memo\" }} | {{ focus [ap, as]; meson 20000 }} }} }} | ", b + 1))
            .collect();
        let inner = inner.replace("| { intro; decide \"memo\" } |", &format!("| {bare}{{ intro; decide \"memo\" }} |"));
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let haves = self.haves(list, path, &n.to_string(), "            ");
        let at = match point {
            Some(t) => self.body.rets.iter().position(|r| *r == t),
            None => Some(self.body.rets.len()),
        };
        let line = at.filter(|_| self.ret_lines.len() == self.body.rets.len() + 1).and_then(|i| self.ret_lines.get(i));
        let what = match line {
            Some(line) => format!("line {line}: the ensures of {} at this return", self.name.trim_start_matches("pel_")),
            None => format!("the ensures of {} at a return", self.name.trim_start_matches("pel_")),
        };
        let inner = match (line, self.leaf.is_none()) {
            (Some(l), true) => {
                let fname = self.name.trim_start_matches("pel_");
                match self.linked_at(*l, &[&format!("the ensures of {fname} at this return")], path, Some(path)) {
                    links if links.is_empty() => inner,
                    links => inner.replace("_ensures_def]; conjs >> { assumption |", &format!("_ensures_def]; conjs >> {{ {links}assumption |")),
                }
            }
            _ => inner,
        };
        if let Some(leaf) = &self.leaf {
            let rest = format!("simp [at_def, UPDATE_def, storeq_read, storeq_k0, storeq_k1, storeq_k2, storeq_k3, storeq_k4, storeq_k5, storeq_k6, storeq_k7, storeq_k8, storeq_k9, storeq_k10, storeq_k11, storeq_k12, storeq_k13, storeq_k14, storeq_k15, storeq_at, kept_def, held_def, nnf_not_or]; {}", Self::focused(&leaf.ens, path));
            let rest = match self.slots.iter().filter(|s| s.1).count() >= crate::modular::MANY {
                true => rest,
                false => rest.replace(", kept_def, held_def, nnf_not_or]", "]"),
            };
            let left = "left; ".repeat(path.inside.len());
            let rest = match rest.strip_prefix("simp [at_def, ").and_then(|r| r.split_once("]; ")) {
                Some((list, tail)) if left.is_empty() => format!(
                    "{{ {{ simp [at_def]; conjs >> {{ {{ repeat {{ apply upd_low {{ arith }} }}; intro; simp }} | {{ simp [{list}]; {tail} }} | {tail} }} }} | {{ {rest} }} }}"
                ),
                _ => rest,
            };
            let close = match left.is_empty() {
                true => rest,
                false => format!("{{ {{ {left}{rest} }} | {{ {rest} }} }}"),
            };
            let close = match &leaf.update {
                Some(update) if left.is_empty() => format!("{{ {{ {update} }} | {close} }}"),
                _ => close,
            };
            let fname = self.name.trim_start_matches("pel_").to_string();
            let links = match line {
                Some(line) => self.linked_at(*line, &[&format!("the ensures of {fname} at this return")], path, Some(path)),
                None => String::new(),
            };
            let close = match links.is_empty() {
                true => close,
                false => format!(
                    "{{ {{ {left}simp [at_def]; conjs >> {{ {{ unfold [{}_ensures_def]; conjs >> {{ {links}fail }} }} | {{ repeat {{ apply upd_low {{ arith }} }}; intro; simp }} | assumption | {{ intro; simp }} | {{ intro; auto }} }} }} | {close} }}",
                    self.name
                ),
            };
            return format!(
                "at_state {{\n            words [{a}]\n{haves}            run_to \"r 30\" [{a}] >> {{ at_pc \"r 30\"; label \"{what}\" {{ apply reach_here; {close} }} }} }}",
                a = self.adefs
            );
        }
        let finish = match point {
            Some(_) => format!("run_to \"q + {}\" [{}] >> {{ label \"{what}\" {{ {inner} }} }}", self.end, self.adefs),
            None => format!("label \"{what}\" {{ {inner} }}"),
        };
        format!("at_state {{\n            words [{}]\n{haves}            {finish} }}", self.adefs)
    }

    fn refresh(&self, path: &Path, wrote: Option<usize>, word: Option<Option<usize>>) -> (String, Path) {
        let c = self.counter.get() + 1;
        self.counter.set(c);
        let mut on = path.clone();
        let hs = format!("hs{c}");
        on.heap = hs.clone();
        on.memo = Some(format!("memoS{c}"));
        let (own, h0) = (&self.own, &self.h0);
        let take_of = |u: usize| {
            let p = &self.perms;
            let by = format!(
                "apply owned_take \"{p}\" \"lens r\" \"r\" \"{u}\" \"$HA\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{u}]; arith }} | arith | {{ focus [ap, as]; close }} | {{ focus [ap, as]; decide }} | {{ focus [ap, as]; auto 50 [] }} }}"
            );
            match self.area {
                0 => format!(" | {{ intro; have ow \"owned {p} (lens r) r $HA\" {{ {by} }}; absurd }}"),
                a => format!(
                    " | {{ intro; have ow \"owned {p} (lens r) r $HA \\/ (sp + 96 <= $HA /\\ $HA < sp + 96 + {a})\" {{ left; {by} }}; absurd }}"
                ),
            }
        };
        let take = match (self.owner.filter(|u| !self.wide.contains(u)), wrote.filter(|w| self.owners.iter().skip(1).any(|o| o == w))) {
            (_, Some(u)) => take_of(u),
            (Some(u), _) => take_of(u),
            _ => String::new(),
        };
        let mut names = vec![format!("memoS{c}")];
        let mut late = String::new();
        let mut out = format!(
            "          have memoS{c} \"!x. ~(sp <= x + n /\\ x < sp) /\\ {own} ==> $H x = {h0} x\"\n            \
             {{ apply {} \"(\\x. ~(sp <= x + n /\\ x < sp) /\\ {own})\" \"{h0}\" >> {{ {{ assumption }}{} }} }}\n",
            if word.is_some() { "storeq_keep" } else { "store_frame" },
            if word.is_some() { format!(" | {{ focus []; intro; close }} | {{ focus []; intro; decide }} | {{ focus []; auto 50 [] }}{take}") } else { format!("{take} | {{ focus []; intro; close }} | {{ focus []; intro; decide }} | {{ focus []; auto 50 [] }}") }
        );
        for (idx, (b, uniq, x)) in self.slots.iter().enumerate() {
            let name = format!("rinS{b}_{c}");
            let l = b + 1;
            let stack = idx >= self.slots.len() - self.arrays;
            let sides = "{ { left; arith } | { right; arith } }";
            let old = &path.vals[idx];
            let was = &path.rins[idx];
            if let (Some(lit), true, true) = (word, self.wide.contains(b), wrote == Some(*b)) {
                let k = lit.map(|v| v.to_string()).unwrap_or("$HX".to_string());
                out += &format!(
                    "          have asw{c}_{b} \"!i. i < r {l} ==> ~(i = {k}) ==> load 8 $H (r {b} + 8 * i) = {old} i\"\n            \
                     {{ intro; have e \"load 8 $H (r {b} + 8 * i) = load 8 $HB (r {b} + 8 * i)\" {{ apply storeq_miss \"$HB\" \"$HA\" \"$HV\" \"r {b}\" \"{k}\" \"i\" >> {{ arith | assumption | {{ split >> {{ arith | assumption }} }} }} }}; rewrite [e]; apply {was} ; assumption }}\n          \
                     have wv{c}_{b} \"load 8 $H $HA = $HV\" {{ apply storeq_hit; {{ assumption | {{ apply rinlh{b} }} | arith | {{ unfold [WORD_def]; arith }} | {{ unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less }} | {{ apply byte_word \"@K0@\"; assumption }} | {{ unfold [fine_def]; conjs >> assumption }} | {{ focus [kw, wd, rinl]; close }} | {{ focus [kw, wd, rinl]; decide }} | {{ focus [kw, wd, rinl]; meson 4000 }} | {{ focus [kw, wd, rinb]; auto 100 [WORD_def] }} }} }}\n\
                     "
                ).replace("@K0@", &path.base);
                names.extend([format!("asw{c}_{b}"), format!("wv{c}_{b}")]);
                late += &format!(
                    "          obtain vx{c}_{b} \"?vw{c}_{b}. !i. load 8 {hs} (r {b} + 8 * i) = vw{c}_{b} i\" {{ exists \"(\\i. load 8 {hs} (r {b} + 8 * i))\"; intro; simp [] }}\n          \
                     have {name} \"!i. i < r {l} ==> load 8 {hs} (r {b} + 8 * i) = vw{c}_{b} i\" {{ intro; apply vx{c}_{b} }}\n          \
                     have rinwS{b}_{c} \"!i. vw{c}_{b} i < WORD\" {{ intro; have t \"load 8 {hs} (r {b} + 8 * i) < WORD\" {{ apply rinl{c} }}; simp_keep t [vx{c}_{b}]; assumption }}\n          clear vx{c}_{b}\n"
                );
                if let (Some(k), Some(&(_, cn)), false) = (lit, self.small.iter().find(|s| s.0 == *b), self.big.contains(b)) {
                    for j in (0..cn).filter(|j| *j != k) {
                        late += &format!(
                            "          have wq{c}_{b}_{j} \"vw{c}_{b} {j} = {old} {j}\" {{ have wa \"load 8 {hs} (r {b} + 8 * {j}) = vw{c}_{b} {j}\" {{ apply {name}; arith }}; have we \"load 8 {hs} (r {b} + 8 * {j}) = {old} {j}\" {{ apply asw{c}_{b} >> arith }}; arith }}\n"
                        );
                        if let Some(o) = old.strip_prefix("vw").map(|o| format!("wq{o}_{j}")).filter(|o| path.cellq.contains(o)) {
                            late += &format!("          simp_keep wq{c}_{b}_{j} [{o}]\n");
                        }
                    }
                    late += &format!(
                        "          have wq{c}_{b}_{k} \"vw{c}_{b} {k} = $HV\" {{ have wa \"load 8 {hs} (r {b} + 8 * {k}) = vw{c}_{b} {k}\" {{ apply {name}; arith }}; {{ arith | {{ simp_at wa []; arith }} }} }}\n"
                    );
                }
                if let (Some(k), true) = (lit, stack && self.big.contains(b)) {
                    let known: Vec<usize> = match old.strip_prefix("vw") {
                        Some(o) => path.writes.iter().filter(|w| w.0 == *b).filter_map(|w| w.1.strip_prefix(&format!("wq{o}_")).and_then(|j| j.parse().ok())).filter(|j| *j != k).collect(),
                        None => vec![],
                    };
                    let mut kept = vec![];
                    for j in known {
                        late += &format!(
                            "          have wq{c}_{b}_{j} \"vw{c}_{b} {j} = {old} {j}\" {{ have wa \"load 8 {hs} (r {b} + 8 * {j}) = vw{c}_{b} {j}\" {{ apply {name}; arith }}; have we \"load 8 {hs} (r {b} + 8 * {j}) = {old} {j}\" {{ apply asw{c}_{b} >> arith }}; arith }}\n          \
                             simp_keep wq{c}_{b}_{j} [wq{}_{j}]\n",
                            &old[2..]
                        );
                        kept.push((*b, format!("wq{c}_{b}_{j}")));
                    }
                    late += &format!(
                        "          have wq{c}_{b}_{k} \"vw{c}_{b} {k} = $HV\" {{ have wa \"load 8 {hs} (r {b} + 8 * {k}) = vw{c}_{b} {k}\" {{ apply {name}; arith }}; {{ arith | {{ simp_at wa []; arith }} }} }}\n"
                    );
                    kept.push((*b, format!("wq{c}_{b}_{k}")));
                    on.writes.retain(|w| w.0 != *b);
                    on.writes.extend(kept);
                }
                on.vals[idx] = format!("vw{c}_{b}");
                on.rins[idx] = name;
                continue;
            }
            if self.wide.contains(b) {
                let x = old;
                let by = match (word.is_some(), self.owner) {
                    (true, _) if !stack => "apply storeq_away; focus []; auto 50 []".to_string(),
                    (false, _) if !stack => "apply loadq_skip; intro; focus []; auto 50 []".to_string(),
                    (true, _) => format!("apply storeq_away; {sides}"),
                    (false, None) => "apply loadq_skip; intro; arith".to_string(),
                    (false, Some(u)) => format!(
                        "apply loadq_skip; intro; {{ {{ arith }} | {{ have bx \"$HX < r {ul}\" {{ {{ assumption }} | {{ arith }} | {{ focus [ap, as]; auto 50 [] }} }}; use dj{u} \"$HX\"; have yes \"sp + 96 <= r {u} + $HX /\\ r {u} + $HX < sp + 96 + {a}\" {{ split >> arith }}; absurd }} }}",
                        ul = u + 1,
                        a = self.area
                    ),
                };
                let wider = match word.is_some() {
                    true => "apply storeq_away; focus []; auto 50 []",
                    false => "apply loadq_skip; intro; focus []; auto 50 []",
                };
                out += &format!(
                    "          have {name} \"!i. i < r {l} ==> load 8 $H (r {b} + 8 * i) = {x} i\"\n            \
                     {{ intro; have e \"load 8 $H (r {b} + 8 * i) = load 8 $HB (r {b} + 8 * i)\" {{ {{ {by} }} | {{ {wider} }} }}; rewrite [e]; apply {was} ; assumption }}\n"
                );
                names.push(name.clone());
                on.rins[idx] = name;
                continue;
            }
            if word.is_some() {
                let x = if *uniq { old } else { x };
                let by = match stack {
                    true => format!("apply store_outside; {sides}"),
                    false => format!(
                        "apply store_outside; apply outside_area \"sp + 96\" \"sp + 96 + {a}\" >> {{ {{ apply dj{b}; assumption }} | arith }}",
                        a = self.area
                    ),
                };
                out += &format!(
                    "          have {name} \"!i. i < r {l} ==> $H (r {b} + i) = {x} i\"\n            \
                     {{ intro; have e \"$H (r {b} + i) = $HB (r {b} + i)\" {{ {{ {by} }} | {{ apply store_outside; focus []; auto 50 [] }} }}; rewrite [e]; apply {was} ; assumption }}\n"
                );
                names.push(name.clone());
                on.rins[idx] = name;
                continue;
            }
            let hit = wrote.is_none_or(|w| w == *b || !self.slots.iter().any(|s| s.0 == w));
            let x = if *uniq { &path.vals[idx] } else { x };
            if *uniq && hit {
                let v = format!("(\\i. {hs} (r {b} + i))");
                let old = &path.vals[idx];
                out += &format!(
                    "          have asw{c}_{b} \"!i. i < r {l} ==> ~(r {b} + i = $HA) ==> $H (r {b} + i) = {old} i\"\n            \
                     {{ intro; note e update_same \"$HB\" \"$HA\" \"$HV\" \"r {b} + i\"; rewrite [e]; apply {} ; assumption }}\n          \
                     have wv{c}_{b} \"$H $HA = $HV\" {{ rewrite [update_at] }}\n          \
                     have {name} \"!i. i < r {l} ==> $H (r {b} + i) = (\\i. $H (r {b} + i)) i\" {{ intro; simp [] }}\n",
                    path.rins[idx]
                );
                names.extend([format!("asw{c}_{b}"), format!("wv{c}_{b}")]);
                let mut kept = vec![];
                for (j, (slot, from)) in path.writes.iter().enumerate().filter(|(_, w)| w.0 == *b) {
                    late += &format!("          carry wk{c}_{j} {from} asw{c}_{b}\n");
                    kept.push((*slot, format!("wk{c}_{j}")));
                }
                kept.push((*b, format!("wv{c}_{b}")));
                let extra = kept.len().saturating_sub(8);
                on.writes = kept.split_off(extra);
                late += &format!(
                    "          have asv{c}_{b} \"!i. r {b} + i = $HA ==> {hs} (r {b} + i) = $HV\" {{ intro; have e \"r {b} + i = $HA\" {{ assumption }}; rewrite [e]; assumption }}\n"
                );
                on.vals[idx] = v;
            } else {
                out += &format!(
                    "          have {name} \"!i. i < r {l} ==> $H (r {b} + i) = {x} i\"\n            \
                     {{ apply store_read \"r {b}\" \"r {l}\" \"{x}\" >> {{ {{ assumption }} | {{ intro1; intro; intro; use dj{b} \"i\"; have yes \"sp + 96 <= r {b} + i /\\ r {b} + i < sp + 96 + {a}\" {{ split >> arith }}; absurd }} | {{ intro1; intro; intro; have d \"!i j. i < r {ul} ==> j < r {l} ==> ~(r {u} + i = r {b} + j)\" {{ assumption }}; have no \"~(r {u} + $HX = r {b} + i)\" {{ apply d >> {{ assumption | arith | {{ focus [ap, as]; auto 50 [] }} }} }}; have yes \"r {u} + $HX = r {b} + i\" {{ arith }}; absurd }} | {{ intro1; intro; intro; arith }} | {{ intro1; intro; intro; have bx \"$HX < r {ul}\" {{ {{ assumption }} | {{ arith }} | {{ focus [ap, as]; auto 50 [] }} }}; use dj{u} \"$HX\"; have yes \"sp + 96 <= r {u} + $HX /\\ r {u} + $HX < sp + 96 + {a}\" {{ split >> arith }}; absurd }} }} }}\n",
                    a = self.area,
                    u = wrote.filter(|w| self.owners.iter().skip(1).any(|o| o == w)).or(self.owner).unwrap_or(0),
                    ul = wrote.filter(|w| self.owners.iter().skip(1).any(|o| o == w)).or(self.owner).unwrap_or(0) + 1
                );
            }
            names.push(name.clone());
            on.rins[idx] = name;
        }
        if let Some((cb, cap)) = self.cells {
            let hit = match (word, wrote) {
                (Some(Some(k)), Some(w)) if w == cb => Some(k),
                _ => None,
            };
            let wider = match word.is_some() {
                true => "apply storeq_away; focus []; auto 50 []",
                false => "apply loadq_skip; intro; focus []; auto 50 []",
            };
            let by = match word.is_some() {
                true => "apply storeq_away; { { left; arith } | { right; arith } }",
                false => "apply loadq_skip; intro; arith",
            };
            on.cellf.resize(cap, None);
            for j in 0..cap {
                if hit == Some(j) {
                    on.cellf[j] = Some(format!("wv{c}_{cb}"));
                    continue;
                }
                let prev = path.cellf.get(j).cloned().flatten();
                let a = Self::cell_at(cb, j);
                let fits = |w: &usize| !self.wide.contains(w) && self.slots.iter().position(|s| s.0 == *w).is_some_and(|i| i < self.slots.len() - self.arrays);
                let proof = match wrote.filter(|w| word.is_none() && fits(w)) {
                    Some(w) => format!(
                        "apply loadq_skip; intro; have dz \"~(sp + 96 <= $HA /\\ $HA < sp + 96 + {area})\" {{ apply djx{w} >> {{ arith | {{ focus [ap, as]; auto 50 [] }} }} }}; have yes \"sp + 96 <= $HA /\\ $HA < sp + 96 + {area}\" {{ split >> arith }}; absurd",
                        area = self.area
                    ),
                    None => format!("{{ {by} }} | {{ {wider} }}"),
                };
                out += &format!("          have cl{c}_{j} \"load 8 $H ({a}) = load 8 $HB ({a})\" {{ {proof} }}\n");
                names.push(format!("cl{c}_{j}"));
                if let Some(prev) = prev {
                    late += &format!("          simp_keep cl{c}_{j} [{prev}]\n");
                    if !prev.starts_with("wv") {
                        late += &format!("          clear {prev}\n");
                    }
                }
                on.cellf[j] = Some(format!("cl{c}_{j}"));
            }
        }
        let loadw = self.loadw();
        out += &format!(
            "          have fnS{c} \"fine $R $H\" {{ repeat {{ assumption{loadw} | apply fine_store | apply fine_update | apply fine_byte | arith | apply div_word | {{ apply mod_byte }} | {{ unfold [WORD_def]; arith }} | {{ unfold [WADD_def, WSUB_def, WMUL_def]; apply mod_less }} | {{ apply byte_word \"{base}\"; assumption }} | {{ unfold [fine_def]; conjs >> assumption }} | {{ focus [kw, wd, rinl]; close }} | {{ focus [kw, wd, rinl]; decide }} | {{ focus [kw, wd, rinl]; meson 4000 }} | {{ focus [kw, wd, rinb]; auto 100 [WORD_def] }} }} }}\n",
            base = path.base
        );
        names.push(format!("fnS{c}"));
        if !self.wide.is_empty() {
            out += &format!("          have rinl{c} \"!a. load 8 $H a < WORD\" {{ intro; apply loadq_word \"$R\"; assumption }}\n");
            out += &format!("          have rinb{c} \"!a. $H a < 256\" {{ intro; apply byte_small \"$R\"; assumption }}\n");
            names.push(format!("rinb{c}"));
            names.push(format!("rinl{c}"));
        }
        out += &format!(
            "          obtain \"?{hs}. $H = {hs}\" {{ exists \"$H\"; simp }}\n          \
             have hb{c} \"$H = {hs}\" {{ assumption }}\n"
        );
        for n in &names {
            out += &format!("          simp_keep {n} [hb{c}]\n");
        }
        out += &late;
        out += &self.cellq(path, &mut on, &hs, &c.to_string(), &late);
        out += &format!("          rewrite [hb{c}]\n          clear hb{c}\n");
        (out, on)
    }

    fn call(&self, ci: usize, path: &Path) -> Res<String> {
        let n = self.counter.get() + 1;
        self.counter.set(n);
        let call = &self.body.calls[ci];
        let site = self.sites.get(ci).ok_or("direct: more calls in the code than in the source")?;
        let (cf, cg) = self
            .callees
            .iter()
            .find(|(f, _)| f.name == site.callee)
            .ok_or("direct: an unknown callee")?;
        let cname = format!("pel_{}", cf.name);
        let a = call.a.iter().enumerate().fold("(\\j. j)".to_string(), |t, (j, v)| match v == &j {
            true => t,
            false => format!("(UPDATE {t} {j} {v})"),
        });
        let a = match a.starts_with("(UPDATE") {
            true => a,
            false => format!("(UPDATE {a} 0 0)"),
        };
        let kept = match call.saved.is_empty() {
            true => "(\\y. F)".to_string(),
            false => format!("(\\y. {})", call.saved.iter().map(|y| format!("y = {y}")).collect::<Vec<_>>().join(" \\/ ")),
        };
        let val_of = |from: usize| -> Res<String> { Ok(path.vals[self.slot_index(from)?].clone()) };
        let mut args_g = vec![];
        let mut args_gn = vec![];
        let mut wits = vec![];
        let mut si = 0;
        for (x, _) in &cf.params {
            match &cg.before[x] {
                Place::Slice(j, _) | Place::Unique(j, _) => {
                    let (_, from) = site.slices.get(si).copied().ok_or("direct: a slice argument")?;
                    let part = site.parts.get(si).cloned().flatten();
                    si += 1;
                    let v = val_of(from)?;
                    let v = match part {
                        Some((lo, _)) => {
                            let at = format!("({} + i)", self.translate(&lo, path));
                            match v.strip_prefix("(\\i. ").and_then(|t| t.strip_suffix(')')) {
                                Some(body) => format!("(\\i. {})", ident_replace(body, "i", &at)),
                                None => format!("(\\i. {v} {at})"),
                            }
                        }
                        None => v,
                    };
                    args_g.push(crate::lower::whole(&format!("(g {})", j + 1), &v));
                    args_gn.push(crate::lower::whole(&format!("(g{n} {})", j + 1), &v));
                    wits.push(format!("\"{}\"", crate::lower::whole(&format!("(gz{n} {})", j + 1), &v)));
                }
                Place::Param(j) => {
                    args_g.push(format!("(g {j})"));
                    args_gn.push(format!("(g{n} {j})"));
                }
                _ => return Err("direct: a callee parameter".into()),
            }
        }
        let wn = format!("w{n}");
        let upart: Option<(String, String)> = site.unique.and_then(|(uj, _)| {
            site.slices.iter().zip(&site.parts).find(|((j, _), _)| *j == uj).and_then(|(_, p)| p.clone())
        });
        let upart = upart.map(|(lo, hi)| (self.translate(&lo, path), self.translate(&hi, path)));
        let part_rules = |lo: &str, hi: &str| {
            fill(
                PART_INDEX,
                &[
                    ("N", n.to_string()),
                    ("W", wn.clone()),
                    ("LO", lo.into()),
                    ("HI", hi.into()),
                    ("REDUCE", format!("update_at, update_same{}{}", path.prev, Self::cells(path))),
                ],
            )
        };
        let wcall = site.unique.is_some_and(|(j, _)| cg.wide.contains(&j));
        let ocell = |j: usize, h: &str, b: &str| match cg.wide.contains(&j) {
            true => format!("load 8 {h} ({b} + 8 * i)"),
            false => format!("{h} ({b} + i)"),
        };
        let oext = |j: usize, g: &str| match cg.wide.contains(&j) {
            true => format!("8 * {g} {}", j + 1),
            false => format!("{g} {}", j + 1),
        };
        let cell = |h: &str, b: &str| match wcall {
            true => format!("load 8 {h} ({b} + 8 * i)"),
            false => format!("{h} ({b} + i)"),
        };
        let many: Vec<(usize, usize, String, String)> = match site.owns.len() >= crate::modular::MANY {
            true => site
                .owns
                .iter()
                .map(|(j, from)| {
                    let part = site.slices.iter().zip(&site.parts).find(|((sj, _), _)| sj == j).and_then(|(_, p)| p.clone());
                    let (lo, hi) = part.unwrap_or_default();
                    (*j, *from, self.translate(&lo, path), self.translate(&hi, path))
                })
                .collect(),
            false => vec![],
        };
        let djmore: String =
            site.owns.iter().skip(1).map(|u| format!(" | {{ intro; note dz djx{} \"j\"; {{ arith | {{ auto 50 [] }} }} }}", u.1)).collect();
        let kid = self.ev.as_ref().and_then(|r| r.kids.iter().find(|k| k.name == cf.name).cloned());
        let observation = kid.as_ref().filter(|k| k.event).map(|k| k.observation);
        let evk = observation.is_some();
        let rd = observation.map(|o| o.args(&format!("e{n}"), &format!("(elog_of {})", path.log))).unwrap_or_default();
        let hb = match self.ev.is_some() {
            true => "hq",
            false => "h2",
        };
        let lb = match self.ev.is_some() {
            true => " x",
            false => "",
        };
        let mut lcnt = String::new();
        let lp = match (&kid, evk) {
            (Some(k), true) => {
                let (params, kk, nn) = k.may.clone().ok_or_else(|| format!("direct: {} reads but says no bound", cf.name))?;
                let actual: Vec<String> = args_g.iter().take(params.len()).cloned().collect();
                let named: Vec<String> = args_gn.iter().take(params.len()).cloned().collect();
                for (tag, what, bound) in [("kc", "ecount", &kk), ("kn", "elen", &nn)] {
                    let b = subst(bound, &params, &named);
                    if b.contains("sq_of") {
                        lcnt += &format!("          have {tag}{n} \"{what} e{n} <= {b}\" {{ assumption }}\n          simp_keep {tag}{n} [sq_len_of, @CLIST@]\n");
                    }
                }
                format!(
                    " /\\ eapp e{n} (elog_of {log}) = x /\\ reads_only e{n} /\\ ecount e{n} <= {} /\\ elen e{n} <= {}",
                    subst(&kk, &params, &actual),
                    subst(&nn, &params, &actual),
                    log = path.log
                )
            }
            _ if self.ev.is_some() => format!(" /\\ eapp Enil (elog_of {}) = x", path.log),
            _ => String::new(),
        };
        let eb = match evk {
            true => format!(" e{n}"),
            false => String::new(),
        };
        let (qf, ensg, mut hw) = match site.unique {
            Some(_) if !many.is_empty() => {
                let names: String = (0..many.len()).map(|k| format!(" w{n}_{k}")).collect();
                let eqs: String = many
                    .iter()
                    .enumerate()
                    .map(|(k, (j, ..))| format!(" /\\ sq_len w{n}_{k} = g {m} /\\ (!i. i < g {m} ==> {} = sq_at w{n}_{k} i)", ocell(*j, hb, &format!("g {j}")), m = j + 1))
                    .collect();
                (
                    format!("\\g v {hb}{lb}. ?{}{eb}. {}{eqs}{lp}", names.trim_start(), crate::modular::post_read(cf, &format!("{}{names}", args_g.join(" ")), "v", &rd)?),
                    crate::modular::post_read(cf, &format!("{}{names}", args_gn.join(" ")), &format!("(k{n} {})", call.d), &rd)?,
                    many.iter()
                        .enumerate()
                        .map(|(k, (j, ..))| {
                            format!(
                                "          have hl{n}_{k} \"sq_len w{n}_{k} = g{n} {m}\" {{ assumption }}\n          simp_keep hl{n}_{k} [c0_{n}, c1_{n}, c2_{n}, c3_{n}, c4_{n}, c5_{n}, c6_{n}, c7_{n}]\n          have hw{n}_{k} \"!i. i < g{n} {m} ==> {} = sq_at w{n}_{k} i\" {{ assumption }}\n          simp_keep hw{n}_{k} [c0_{n}, c1_{n}, c2_{n}, c3_{n}, c4_{n}, c5_{n}, c6_{n}, c7_{n}]\n",
                                ocell(*j, &format!("h{n}"), &format!("g{n} {j}")),
                                m = j + 1
                            )
                        })
                        .collect(),
                )
            }
            Some((j, _)) => (
                format!(
                    "\\g v {hb}{lb}. ?{wn}{eb}. {} /\\ sq_len {wn} = g {m} /\\ (!i. i < g {m} ==> {} = sq_at {wn} i){lp}",
                    crate::modular::post_read(cf, &format!("{} {wn}", args_g.join(" ")), "v", &rd)?,
                    cell(hb, &format!("g {j}")),
                    m = j + 1
                ),
                crate::modular::post_read(cf, &format!("{} {wn}", args_gn.join(" ")), &format!("(k{n} {})", call.d), &rd)?,
                format!(
                    "          have hl{n} \"sq_len {wn} = g{n} {m}\" {{ assumption }}\n          simp_keep hl{n} [c0_{n}, c1_{n}, c2_{n}, c3_{n}, c4_{n}, c5_{n}, c6_{n}]\n          have hw{n} \"!i. i < g{n} {m} ==> {} = sq_at {wn} i\" {{ assumption }}\n          simp_keep hw{n} [c0_{n}, c1_{n}, c2_{n}, c3_{n}, c4_{n}, c5_{n}, c6_{n}]\n",
                    cell(&format!("h{n}"), &format!("g{n} {j}")),
                    m = j + 1
                ),
            ),
            None => (
                match evk {
                    true => format!("\\g v {hb}{lb}. ?{}. {}{lp}", eb.trim_start(), crate::modular::post_read(cf, &args_g.join(" "), "v", &rd)?),
                    false => format!("\\g v {hb}{lb}. {}{lp}", post(cf, &args_g.join(" "), "v")?),
                },
                crate::modular::post_read(cf, &args_gn.join(" "), &format!("(k{n} {})", call.d), &rd)?,
                String::new(),
            ),
        };
        if let (Some((j, from)), true) = (site.unique, upart.is_some()) {
            hw += &format!(
                "          have pb{n} \"r {from} <= g{n} {j} /\\ g{n} {j} + {} <= r {from} + {}\" {{ {{ split >> arith }} | {{ focus [c{j}_{n}, c{}_{n}, iv, ap, as]; auto 300 [{}] }} }}\n",
                oext(j, &format!("g{n}")),
                oext(j, "r").replace(&format!("r {}", j + 1), &format!("r {}", from + 1)),
                j + 1,
                self.adefs
            );
        }
        for (k, (j, from, _, _)) in many.iter().enumerate().skip(1) {
            hw += &format!(
                "          have pb{n}_{k} \"r {from} <= g{n} {j} /\\ g{n} {j} + {} <= r {from} + {}\" {{ {{ split >> arith }} | {{ focus [c{j}_{n}, c{}_{n}, iv, ap, as]; auto 300 [{}] }} }}\n",
                oext(*j, &format!("g{n}")),
                oext(*j, "r").replace(&format!("r {}", j + 1), &format!("r {}", from + 1)),
                j + 1,
                self.adefs
            );
        }
        let mut picks = String::new();
        let pk = match self.ev.is_some() {
            true => "pick2",
            false => "pick",
        };
        let k = site.k;
        for level in 0..k {
            let c = k - 1 - level;
            let cond = if level == 0 { "{ simp [t7, update_at, update_same] }" } else { "{ simp [update_at, update_same] }" };
            picks += &format!("          apply {pk}_at \"{c}\"\n          {cond}\n");
        }
        if site.n > 1 && k < site.n - 1 {
            let cond = if k == 0 { "{ simp [t7, update_at, update_same] }" } else { "{ simp [update_at, update_same] }" };
            picks += &format!("          apply {pk}_first\n          {cond}\n");
        }
        let writes: Vec<String> = self.sites_writes();
        let mut pickm = String::new();
        let mut cur = format!("g{n}");
        let mut last = "p0".to_string();
        if site.n > 1 {
            for level in 0..k {
                let c = k - 1 - level;
                let a_w = &writes[level];
                let rest = fold_pickm(&writes[level + 1..]);
                let next = format!("(UPDATE {cur} 7 {c})");
                let cond = if level == 0 { format!("{{ simp [c7_{n}] }}") } else { "{ simp [update_at] }".to_string() };
                pickm += &format!(
                    "                have p{} \"{rest} {next} x\" {{ apply pickm_skip \"{a_w}\" \"{rest}\" \"{cur}\" \"x\" \"{c}\" >> {{ {{ apply {last} }} | assumption | {cond} }} }}\n",
                    level + 1
                );
                last = format!("p{}", level + 1);
                cur = next;
            }
            if k < site.n - 1 {
                let rest = fold_pickm(&writes[k + 1..]);
                let cond = if k == 0 { format!("{{ simp [c7_{n}] }}") } else { "{ simp [update_at] }".to_string() };
                pickm += &format!(
                    "                have pw \"{} {cur} x\" {{ apply pickm_stop \"{}\" \"{rest}\" \"{cur}\" \"x\" >> {{ {{ apply {last} }} | assumption | {cond} }} }}\n",
                    writes[k], writes[k]
                );
                last = "pw".to_string();
            }
        }
        let clist: String = (0..8).map(|j| format!("c{j}_{n}")).collect::<Vec<_>>().join(", ");
                let take = |from: usize| {
                    if self.owners.iter().any(|u| self.wide.contains(u)) && self.owners.contains(&from) {
                        let pick = self.pick_owner(from);
                        return match self.area {
                            0 => format!(" | {{ intro; have ow \"{}\" {{ {pick}split >> {{ assumption | arith }} }}; absurd }}", self.owns),
                            a => format!(" | {{ intro; have ow \"{} \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ left; {pick}split >> {{ assumption | arith }} }}; absurd }}", self.owns),
                        };
                    }
                    format!(
                        " | {{ intro; have ow \"owned {p} (lens r) r x\" {{ apply owned_take \"{p}\" \"lens r\" \"r\" \"{from}\" \"x\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{from}]; arith }} | arith }} }}; absurd }}",
                        p = self.perms
                    ) + &match self.area {
                        0 => String::new(),
                        a => format!(
                            " | {{ intro; have ow \"owned {p} (lens r) r x \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ right; arith }}; absurd }} | {{ intro; have ow \"owned {p} (lens r) r x \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ left; apply owned_take \"{p}\" \"lens r\" \"r\" \"{from}\" \"x\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{from}]; arith }} | arith }} }}; absurd }}",
                            p = self.perms
                        ),
                    }
                };
        let (out, writes_proof, outproof) = match site.unique {
            Some(_) if !many.is_empty() => {
                let out: String = many.iter().map(|(j, ..)| format!(" /\\ ~(g{n} {j} <= x /\\ x < g{n} {j} + {})", oext(*j, &format!("g{n}")))).collect();
                let rg = many.iter().map(|(j, ..)| format!("({cur} {j} <= x /\\ x < {cur} {j} + {})", oext(*j, &cur))).collect::<Vec<_>>().join(" \\/ ");
                let cases: String = many
                    .iter()
                    .map(|(j, ..)| format!(" {{ have yes \"g{n} {j} <= x /\\ x < g{n} {j} + {}\" {{ split >> assumption }}; absurd }}", oext(*j, &format!("g{n}"))))
                    .collect();
                let mut froms: Vec<usize> = vec![];
                for m in &many {
                    if !froms.contains(&m.1) {
                        froms.push(m.1);
                    }
                }
                (
                    out,
                    format!(
                        "                have wr \"pel_{cn}_writes {cur} x\" {{ apply {last} }}\n                \
                         have rg \"{rg}\" {{ apply {cname}_writes_in; assumption }}\n                \
                         simp_keep rg [update_at, update_same]\n                cases rg{cases}",
                        cn = cf.name
                    ),
                    froms.iter().map(|f| take(*f)).collect(),
                )
            }
            None => (
                String::new(),
                format!(
                    "                have no \"~pel_{}_writes {cur} x\" {{ apply {cname}_reads_only }}\n                absurd",
                    cf.name
                ),
                String::new(),
            ),
            Some((_, from)) if wcall => (
                format!(" /\\ ~(r {from} <= x /\\ x < r {from} + 8 * r {})", from + 1),
                format!(
                    "                have wr \"pel_{cn}_writes {cur} x\" {{ apply {last} }}\n                \
                     simp_keep wr [pel_{cn}_writes_def, update_at, update_same, {clist}]\n                focus [wr, h]; auto",
                    cn = cf.name
                ),
                match (self.owners.contains(&from), self.area) {
                    (true, 0) => format!(" | {{ intro; have ow \"{}\" {{ {}split >> {{ assumption | arith }} }}; absurd }}", self.owns, self.pick_owner(from)),
                    (true, a) => format!(
                        " | {{ intro; have ow \"{} \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ left; {}split >> {{ assumption | arith }} }}; absurd }}",
                        self.owns,
                        self.pick_owner(from)
                    ),
                    (false, a) => format!(
                        " | {{ intro; have ow \"{} \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ right; arith }}; absurd }}",
                        self.owns
                    ),
                },
            ),
            Some((j, from)) => (
                match upart.is_some() {
                    true => format!(" /\\ ~(g{n} {j} <= x /\\ x < g{n} {j} + g{n} {})", j + 1),
                    false => format!(" /\\ ~(r {from} <= x /\\ x < r {from} + r {})", from + 1),
                },
                format!(
                    "                have wr \"pel_{cn}_writes {cur} x\" {{ apply {last} }}\n                unfold_at wr [pel_{cn}_writes_def]\n                \
                     have ow1 \"owned (UPDATE (\\y. Dead) {j} Unique) (lens {cur}) {cur} x\" {{ {drops}assumption }}\n                \
                     have rg \"{cur} {j} <= x /\\ x < {cur} {j} + {cur} ({j} + 1)\" {{ apply owned_one; assumption }}\n                \
                     simp_keep rg [update_at, update_same{keep}]\n                absurd",
                    cn = cf.name,
                    drops = site.drops,
                    keep = match upart.is_some() {
                        true => String::new(),
                        false => format!(", {clist}"),
                    }
                ),
                format!(
                    " | {{ intro; have ow \"owned {} (lens r) r x\" {{ apply owned_take \"{}\" \"lens r\" \"r\" \"{from}\" \"x\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{from}]; arith }} | arith }} }}; absurd }}",
                    self.perms, self.perms
                ) + &match self.area {
                    0 => String::new(),
                    a => format!(
                        " | {{ intro; have ow \"owned {p} (lens r) r x \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ right; arith }}; absurd }} | {{ intro; have ow \"owned {p} (lens r) r x \\/ (sp + 96 <= x /\\ x < sp + 96 + {a})\" {{ left; apply owned_take \"{p}\" \"lens r\" \"r\" \"{from}\" \"x\" >> {{ simp [UPDATE_def] | {{ rewrite [lens{from}]; arith }} | arith }} }}; absurd }}",
                        p = self.perms
                    ),
                },
            ),
        };
        let memobody = match &path.memo {
            None => format!("              apply mem{n} >> {{ assumption{outproof} }}"),
            Some(m) => format!(
                "              have a \"h{n} x = $H x\" {{ apply mem{n} >> {{ assumption{outproof} }} }}\n              rewrite [a]; apply {m} >> assumption"
            ),
        };
        let mut new = path.clone();
        if self.ev.is_some() {
            new.log = format!("lg{n}");
            new.steps.push(match evk {
                true => (Some(format!("e{n}")), format!("le{n}")),
                false => (None, format!("lq{n}")),
            });
            new.goal = format!("evg lo hi m0 R W evok {} u (elog_of lg{n})", path.pp);
        }
        new.last = Some(ci);
        new.trail.push(self.call_lines.get(ci).copied().unwrap_or(0));
        new.base = format!("k{n}");
        let mut prev = String::new();
        for y in &call.saved {
            prev += &format!(", k{y}_{n}");
        }
        prev += &format!(", k29_{n}, k31_{n}");
        new.prev = prev;
        new.memo = Some(format!("memo{n}"));
        new.heap = format!("h{n}");
        let mut rins = String::new();
        if !self.wide.is_empty() {
            rins += &format!("          have rinl{n} \"!a. load 8 h{n} a < WORD\" {{ intro; apply loadq_word \"k{n}\"; assumption }}\n");
            rins += &format!("          have rinb{n} \"!a. h{n} a < 256\" {{ intro; apply byte_small \"k{n}\"; assumption }}\n");
        }
        for (idx, (b, _, _)) in self.slots.iter().enumerate() {
            let l = b + 1;
            let name = format!("rin{b}_{n}");
            let stack = self.slots.iter().position(|s| s.0 == *b).is_some_and(|i| i >= self.slots.len() - self.arrays);
            if self.wide.contains(b) {
                let mine = many.iter().position(|m| m.1 == *b);
                match site.unique {
                    _ if mine.is_some() => {
                        let k = mine.unwrap_or(0);
                        rins += &format!(
                            "          have {name} \"!i. i < r {l} ==> load 8 h{n} (r {b} + 8 * i) = sq_at w{n}_{k} i\" {{ assumption }}\n          \
                             have rinw{b}_{n} \"!i. i < r {l} ==> sq_at w{n}_{k} i < WORD\" {{ intro; have e \"load 8 h{n} (r {b} + 8 * i) = sq_at w{n}_{k} i\" {{ apply {name}; assumption }}; note lb rinl{n} \"r {b} + 8 * i\"; simp_at lb [e]; assumption }}\n"
                        );
                        new.vals[idx] = format!("(sq_at w{n}_{k})");
                    }
                    Some(_) if many.iter().any(|m| cg.wide.contains(&m.0)) => {
                        let seps: String = many.iter().map(|m| self.wsep(m.1, *b, l)).collect();
                        rins += &format!(
                            "          have {name} \"!i. i < r {l} ==> load 8 h{n} (r {b} + 8 * i) = {} i\"\n            {{ intro; have a \"load 8 h{n} (r {b} + 8 * i) = load 8 $H (r {b} + 8 * i)\" {{ apply load_same; intro; apply mem{n} >> {{ {{ intro; arith }} | {{ apply ok{b} >> {{ assumption | arith }} }}{seps} | {{ intro; focus []; auto 50 [] }} | {{ intro; auto 100 [] }} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                            path.vals[idx],
                            path.rins[idx]
                        );
                    }
                    Some((j, from)) if from == *b && upart.is_some() => {
                        let (lo, hi) = upart.clone().unwrap_or_default();
                        rins += &fill(
                            WORD_PART,
                            &[
                                ("N", n.to_string()),
                                ("U", j.to_string()),
                                ("V", (j + 1).to_string()),
                                ("B", b.to_string()),
                                ("L", l.to_string()),
                                ("W", wn.clone()),
                                ("CALLEE", cname.clone()),
                                ("OLD", path.vals[idx].clone()),
                                ("RIN", path.rins[idx].clone()),
                                ("INDEX", part_rules(&lo, &hi)),
                                ("REDUCE", format!("update_at, update_same{}{}", path.prev, Self::cells(path))),
                                ("LO", lo),
                                ("HI", hi),
                            ],
                        );
                        new.vals[idx] = format!("u{n}");
                    }
                    Some((_, from)) if from == *b => {
                        rins += &format!(
                            "          have {name} \"!i. i < r {l} ==> load 8 h{n} (r {b} + 8 * i) = sq_at {wn} i\" {{ assumption }}\n          \
                             have rinw{b}_{n} \"!i. i < r {l} ==> sq_at {wn} i < WORD\" {{ intro; have e \"load 8 h{n} (r {b} + 8 * i) = sq_at {wn} i\" {{ apply {name}; assumption }}; note lb rinl{n} \"r {b} + 8 * i\"; simp_at lb [e]; assumption }}\n"
                        );
                        new.vals[idx] = format!("(sq_at {wn})");
                    }
                    other => {
                        let away = match other {
                            None => String::new(),
                            Some((_, from)) if upart.is_none() && self.frame_apart(*b, from).is_some() => self.frame_apart(*b, from).unwrap_or_default(),
                            Some((_, from)) if !stack || self.owner == Some(from) && self.wide.contains(&from) => " | { intro; focus []; auto 50 [] }".to_string(),
                            Some((_, from)) if self.wide.contains(&from) || self.slots.iter().position(|s| s.0 == from).is_some_and(|i| i >= self.slots.len() - self.arrays) => " | { intro; arith }".to_string(),
                            Some((_, from)) => format!(
                                " | {{ apply range_out \"r {from}\" \"r {}\" \"sp + 96\" \"sp + 96 + {}\" >> {{ {{ apply dj{from} }} | arith }} }}",
                                from + 1,
                                self.area
                            ),
                        };
                        let away = match other {
                            Some((_, from)) => format!("{}{away}", self.wsep(from, *b, l)),
                            None => away,
                        };
                        let away = match self.owner.filter(|_| !stack && !self.slots[idx].1 && self.owners.len() == 1) {
                            Some(u) => {
                                let bytes = if self.wide.contains(&u) { format!("8 * r {}", u + 1) } else { format!("r {}", u + 1) };
                                format!("{away} | {{ apply wide_apart \"r {u}\" \"{bytes}\" \"r {b}\" \"8 * r {l}\" \"i\" \"j\" >> {{ {{ apply sep{b} }} | assumption | arith }} }}")
                            }
                            None => away,
                        };
                        let away = match upart.is_some() {
                            true => format!(
                                "{} | {{ intro; arith }} | {{ intro; note dz djx{} \"j\"; {{ arith | {{ auto 50 [] }} }} }}{} | {{ intro; auto 100 [] }}",
                                if away.contains("focus []") { "" } else { away.as_str() },
                                site.unique.map_or(0, |u| u.1),
                                djmore
                            ),
                            false => away,
                        };
                        rins += &format!(
                            "          have {name} \"!i. i < r {l} ==> load 8 h{n} (r {b} + 8 * i) = {} i\"\n            {{ intro; have a \"load 8 h{n} (r {b} + 8 * i) = load 8 $H (r {b} + 8 * i)\" {{ apply load_same; intro; apply mem{n} >> {{ {{ intro; arith }} | {{ apply ok{b} >> {{ assumption | arith }} }}{away} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                            path.vals[idx],
                            path.rins[idx]
                        );
                    }
                }
                new.rins[idx] = name;
                continue;
            }
            if let Some((_, from)) = site.unique.filter(|(_, from)| self.wide.contains(from) && many.is_empty()) {
                let away = match stack {
                    true if self.owner == Some(from) => "{ intro; focus []; auto 50 [] }".to_string(),
                    true => "{ intro; arith }".to_string(),
                    false => format!(
                        "{{ intro; use dj{b} \"i\"; have yes \"sp + 96 <= r {b} + i /\\ r {b} + i < sp + 96 + {}\" {{ split >> arith }}; absurd }} | {{ have dz \"~(r {from} <= r {b} + i /\\ r {b} + i < r {from} + 8 * r {fl})\" {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"8 * r {fl}\" >> assumption }}; use dj{b} \"i\"; intro; auto 50 [] }} | {{ have dz \"~(r {from} <= r {b} + i /\\ r {b} + i < r {from} + 8 * r {fl})\" {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"8 * r {fl}\" >> assumption }}; intro; auto 50 [] }}",
                        self.area,
                        fl = from + 1
                    ),
                };
                rins += &format!(
                    "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }} | {away} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                    path.vals[idx],
                    path.rins[idx]
                );
                new.rins[idx] = name;
                continue;
            }
            let apart = |from: usize| {
                format!(
                    " | {{ have dz \"~(r {from} <= r {b} + i /\\ r {b} + i < r {from} + {fl})\" {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"{fl}\" >> assumption }}; intro; have yes \"r {from} <= r {b} + i /\\ r {b} + i < r {from} + {fl}\" {{ split >> arith }}; absurd }}",
                    fl = if self.wide.contains(&from) { format!("8 * r {}", from + 1) } else { format!("r {}", from + 1) }
                )
            };
            if !many.is_empty() {
                let reduce = format!("update_at, update_same{}", path.prev);
                let (old, oldrin) = (path.vals[idx].clone(), path.rins[idx].clone());
                let mut away = String::new();
                let mut seen: Vec<usize> = vec![];
                for m in &many {
                    if m.1 != *b && !seen.contains(&m.1) {
                        away += &apart(m.1);
                        seen.push(m.1);
                    }
                }
                if self.area > 0 && !self.slots.iter().position(|s| s.0 == *b).is_some_and(|i| i >= self.slots.len() - self.arrays) && many.iter().any(|m| self.wide.contains(&m.1)) {
                    away += &format!(
                        " | {{ intro; use dj{b} \"i\"; have yes \"sp + 96 <= r {b} + i /\\ r {b} + i < sp + 96 + {}\" {{ split >> arith }}; absurd }}",
                        self.area
                    );
                }
                let same = format!(
                    "have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }}{away} | {{ intro; arith }} | {{ intro; auto 100 [] }} }} }}"
                );
                if many.iter().all(|m| m.1 != *b) {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {old} i\"\n            {{ intro; {same}; rewrite [a]; apply {oldrin} ; assumption }}\n"
                    );
                    new.rins[idx] = name;
                    continue;
                }
                let u = format!("u{n}s{b}");
                rins += &format!(
                    "          obtain \"?{u}. !i. h{n} (r {b} + i) = {u} i\" {{ exists \"\\i. h{n} (r {b} + i)\"; simp }}\n          \
                     have uo{n}s{b} \"!i. h{n} (r {b} + i) = {u} i\" {{ assumption }}\n          \
                     have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {u} i\" {{ intro; apply uo{n}s{b} }}\n"
                );
                let mut outside = String::new();
                for (k, (_, from, lo, hi)) in many.iter().enumerate() {
                    if from == b {
                        rins += &format!(
                            "          have rinp{n}_{k} \"!i. i < DIFF ({hi}) ({lo}) ==> {u} (({lo}) + i) = sq_at w{n}_{k} i\" {{ repeat {{ simp [{reduce}] }}; focus [uo{n}s{b}, hw{n}_{k}]; auto 300 [] }}\n          \
                             simp_keep rinp{n}_{k} [{reduce}]\n"
                        );
                        outside += &format!(" ==> ~(({lo}) <= i /\\ i < ({hi}))");
                    }
                }
                rins += &format!(
                    "          have rino{n}s{b} \"!i. i < r {l}{outside} ==> {u} i = {old} i\"\n            \
                     {{ repeat {{ simp [{reduce}] }}; intro\n              \
                     {same}\n              \
                     have b \"$H (r {b} + i) = {old} i\" {{ {{ apply {oldrin}; assumption }} | {{ simp [] }} }}\n              \
                     have c \"h{n} (r {b} + i) = {u} i\" {{ apply uo{n}s{b} }}\n              \
                     focus [a, b, c]; auto 50 [] }}\n          \
                     simp_keep rino{n}s{b} [{reduce}]\n"
                );
                new.vals[idx] = u;
                new.rins[idx] = name;
                continue;
            }
            match site.unique {
                Some((_, from)) if from == *b && upart.is_some() => {
                    let (lo, hi) = upart.clone().unwrap_or_default();
                    let reduce = format!("update_at, update_same{}", path.prev);
                    let indices = part_rules(&lo, &hi);
                    let cells = Self::cells(path);
                    rins += &format!(
                        "          obtain \"?u{n}. !i. h{n} (r {b} + i) = u{n} i\" {{ exists \"\\i. h{n} (r {b} + i)\"; simp }}\n          \
                         have uo{n} \"!i. h{n} (r {b} + i) = u{n} i\" {{ assumption }}\n          \
                         have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = u{n} i\" {{ intro; apply uo{n} }}\n          \
                         have rinp{n} \"!i. i < DIFF ({hi}) ({lo}) ==> u{n} (({lo}) + i) = sq_at {wn} i\" {{ repeat {{ simp [{reduce}] }}; focus [uo{n}, hw{n}]; auto 300 [] }}\n          \
                         {indices}          \
                         have rino{n} \"!i. i < r {l} ==> ~(({lo}) <= i /\\ i < ({hi})) ==> u{n} i = {old} i\"\n            \
                         {{ repeat {{ simp [{reduce}] }}; intro\n              \
                         have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }} | {{ intro; arith }} | {{ intro; auto 100 [] }} }} }}\n              \
                         have b \"$H (r {b} + i) = {old} i\" {{ {{ apply {oldrin}; assumption }} | {{ simp [] }} }}\n              \
                         have c \"h{n} (r {b} + i) = u{n} i\" {{ apply uo{n} }}\n              \
                         focus [a, b, c]; auto 50 [] }}\n          \
                         simp_keep rino{n} [{reduce}{cells}]\n",
                        old = path.vals[idx],
                        oldrin = path.rins[idx]
                    );
                    new.vals[idx] = format!("u{n}");
                }
                Some((_, from)) if from == *b => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = sq_at {wn} i\" {{ assumption }}\n"
                    );
                    new.vals[idx] = format!("(sq_at {wn})");
                }
                Some((_, from)) if upart.is_some() => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }} | {{ have dz \"~(r {from} <= r {b} + i /\\ r {b} + i < r {from} + r {fl})\" {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"r {fl}\" >> assumption }}; intro; have yes \"r {from} <= r {b} + i /\\ r {b} + i < r {from} + r {fl}\" {{ split >> arith }}; absurd }} | {{ intro; arith }} | {{ intro; auto 100 [] }} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                        path.vals[idx],
                        path.rins[idx],
                        fl = from + 1
                    );
                }
                Some((_, from)) => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ {{ apply ok{b}; assumption }} | {{ apply disj_range \"r {b}\" \"r {l}\" \"r {from}\" \"r {}\" >> assumption }} }} }}; rewrite [a]; apply {} ; assumption }}\n",
                        path.vals[idx],
                        from + 1,
                        path.rins[idx]
                    );
                }
                None => {
                    rins += &format!(
                        "          have {name} \"!i. i < r {l} ==> h{n} (r {b} + i) = {} i\"\n            {{ intro; have a \"h{n} (r {b} + i) = $H (r {b} + i)\" {{ apply mem{n} >> {{ apply ok{b}; assumption }} }}; rewrite [a]; apply {} ; assumption }}\n",
                        path.vals[idx],
                        path.rins[idx]
                    );
                }
            }
            new.rins[idx] = name;
        }
        if let Some((cb, cap)) = self.cells {
            new.cellf.resize(cap, None);
            for j in 0..cap {
                let prev = path.cellf.get(j).cloned().flatten();
                let a = Self::cell_at(cb, j);
                let out = match site.unique {
                    Some((_, from)) if !self.wide.contains(&from) && self.slots.iter().position(|s| s.0 == from).is_some_and(|i| i < self.slots.len() - self.arrays) => format!(
                        " | {{ apply range_out \"r {from}\" \"r {}\" \"sp + 96\" \"sp + 96 + {}\" >> {{ {{ apply dj{from} }} | arith }} }}",
                        from + 1,
                        self.area
                    ),
                    Some((_, from)) if upart.is_none() => self.frame_apart(cb, from).unwrap_or_default(),
                    _ => String::new(),
                };
                let out = match upart.is_some() {
                    true => format!(
                        "{out} | {{ intro; arith }} | {{ intro; note dz djx{} \"j\"; {{ arith | {{ auto 50 [] }} }} }}{} | {{ intro; auto 100 [] }}",
                        site.unique.map_or(0, |u| u.1),
                        djmore
                    ),
                    false => out,
                };
                rins += &format!(
                    "          have cc{n}_{j} \"load 8 h{n} ({a}) = load 8 $H ({a})\" {{ apply load_same; intro; apply mem{n} >> {{ {{ intro; arith }} | {{ apply ok{cb} >> {{ assumption | arith }} }} | {{ intro; focus []; auto 50 [] }}{out} }} }}\n"
                );
                if let Some(prev) = prev {
                    rins += &format!("          simp_keep cc{n}_{j} [{prev}]\n");
                    if !prev.starts_with("wv") {
                        rins += &format!("          clear {prev}\n");
                    }
                }
                new.cellf[j] = Some(format!("cc{n}_{j}"));
            }
        }
        let mut posts = String::new();
        for (i, p) in self.post_asserts.get(ci).map(|v| v.as_slice()).unwrap_or(&[]).iter().enumerate() {
            let name = format!("ap{n}_{i}");
            posts += &format!(
                "          have {name} \"{}\" {{ repeat {{ simp [{}] }}; {{ {{ focus []; paths 300 [{a}] }} | {{ focus [ap, as, rin]; paths 300 [{a}] }} }} }}\n          simp_keep {name} [{}]\n",
                self.translate_at(p, &new, &format!("k{n}")),
                new.prev.trim_start_matches(", "),
                new.prev.trim_start_matches(", "),
                a = self.adefs
            );
        }
        rins += &self.cellq(path, &mut new, &format!("h{n}"), &n.to_string(), "");
        if !self.body.heads.is_empty() && self.small.iter().any(|(b, _)| site.unique.is_some_and(|u| u.1 == *b) || site.owns.iter().any(|o| o.1 == *b)) {
            rins += &format!("          simp_keep qe{n} [{cname}_ensures_def, sq_at_of_if]\n");
        }
        rins += &posts;
        let mut alts = vec![];
        for (b, uniq, _) in &self.slots {
            if self.wide.contains(b) {
                alts.push(format!("{{ apply rr{b} >> {{ assumption | arith }} }}"));
                alts.push(format!("{{ apply ok{b} >> {{ assumption | arith }} }}"));
                if *uniq {
                    alts.push(format!("{{ apply ww{b} >> {{ assumption | arith }} }}"));
                }
                continue;
            }
            alts.push(format!("{{ apply rr{b}; assumption }}"));
            alts.push(format!("{{ apply ok{b}; assumption }}"));
            if *uniq {
                alts.push(format!("{{ apply ww{b}; assumption }}"));
            }
        }
        for r in &path.rins {
            alts.push(format!("{{ apply {r}; assumption }}"));
        }
        for ((_, from), part) in site.slices.iter().zip(&site.parts) {
            if part.is_some() {
                if site.unique.is_some_and(|(_, u)| u == *from) || site.owns.iter().any(|(_, u)| u == from) {
                    alts.push(format!("{{ apply wwx{from}; arith }}"));
                }
                alts.push(format!("{{ apply rrx{from}; arith }}"));
                alts.push("{ focus [dj]; auto 300 [] }".to_string());
                alts.push(format!("{{ apply okx{from}; arith }}"));
                if let Ok(i) = self.slot_index(*from) {
                    alts.push(format!("{{ focus [{}]; auto 300 [] }}", path.rins[i]));
                }
            }
        }
        let mut partalts = String::new();
        let (xe, xs) = match evk {
            true => (" \"e\"", " | simp"),
            false => ("", ""),
        };
        if !many.is_empty() {
            partalts += &format!(
                "{{ intro; exists {}{xe}; conjs >> {{ assumption | {{ intro; simp [] }} | {{ intro; assumption }}{xs} }} }} | ",
                (0..many.len()).map(|k| format!("\"w {k}\"")).collect::<Vec<_>>().join(" ")
            );
        }
        let owners: Vec<(usize, usize)> = match many.is_empty() {
            true => site.unique.into_iter().collect(),
            false => site.owns.clone(),
        };
        for (uj, us) in owners {
            let on_stack = |b: usize| self.slots.iter().position(|s| s.0 == b).is_some_and(|i| i >= self.slots.len() - self.arrays);
            let index = |part: &Option<(String, String)>, var: &str| match part {
                Some((lo, _)) => format!("({}) + {var}", self.translate(lo, path)),
                None => var.to_string(),
            };
            let upart0 = site.slices.iter().zip(&site.parts).find(|((j, _), _)| *j == uj).and_then(|(_, p)| p.clone());
            for ((sj, ss), spart) in site.slices.iter().zip(&site.parts) {
                if *sj == uj || *ss == us || (upart0.is_none() && spart.is_none()) {
                    continue;
                }
                let before = site.owns.iter().position(|o| o.0 == *sj).zip(site.owns.iter().position(|o| o.0 == uj));
                if !many.is_empty() && before.is_some_and(|(a, b)| a < b) {
                    continue;
                }
                let (iu, is) = (index(&upart0, "pi"), index(spart, "pj"));
                let facts = match (on_stack(us), on_stack(*ss)) {
                    (true, true) => String::new(),
                    (true, false) => format!("note d1 pa{ss}_{us} \"{is}\" \"{iu}\"; "),
                    (false, true) => format!("note d1 pa{us}_{ss} \"{iu}\" \"{is}\"; "),
                    (false, false) => format!(
                        "have d0 \"!i j. i < r {} ==> j < r {} ==> ~(r {us} + i = r {ss} + j)\" {{ assumption }}; note d1 d0 \"{iu}\" \"{is}\"; ",
                        us + 1,
                        ss + 1
                    ),
                };
                partalts += &format!("{{ intro_as \"pi\" \"pj\"; intro; {facts}{{ arith | {{ auto 100 [] }} }} }} | ");
                if !facts.is_empty() {
                    partalts += &format!(
                        "{{ intro_as \"pi\" \"pj\"; intro; {facts}simp_keep d1 [update_at, update_same{}]; {{ arith | {{ focus [d1]; auto 300 [] }} | {{ auto 100 [] }} }} }} | ",
                        path.prev
                    );
                }
            }
        }
        let mut notes = String::new();
        for ((_, from), part) in site.slices.iter().zip(&site.parts) {
            if let (Some((lo, _)), Ok(i)) = (part, self.slot_index(*from)) {
                notes += &format!(
                    " | {{ note cx {r} \"({lo}) + pk\"; focus [cx, rinp]; auto 100 [] }} | {{ note cx {r} \"({lo}) + pk\"; simp_keep cx [update_at, update_same{}]; focus [cx, rinp]; auto 100 [] }}",
                    path.prev,
                    r = path.rins[i],
                    lo = self.translate(lo, path)
                );
            }
        }
        if !notes.is_empty() {
            partalts += &format!("{{ intro_as \"pk\"; intro; conjs >> {{ @SLICEALTS@{notes} | assumption | simp [] | {{ simp []; {{ @SLICEALTS@{notes} | assumption }} }} }} }} | ");
        }
        let unfold = format!(
            "unfold [{cname}_spec_def, {cname}_call_def, {}{}, {cname}_requires_def, reads_def, readq_def, safe_def]",
            match site.unique.is_some() {
                _ if !many.is_empty() => "contract_sqn_def",
                true => "contract_sq_def",
                false => "contract_def",
            },
            observation.map(|o| format!(", {}", o.definitions())).unwrap_or_default()
        );
        let unfold = match (self.ev.is_some(), evk) {
            (true, true) => format!("{unfold}\n          split {{ {{ exists \"{l}\"; simp [] }} | {{ unfold [evlog_def]; exists \"{l}\"; simp [] }} }}", l = path.log),
            (true, false) => format!("unfold [liftq_def]; split {{ exists \"{}\"; simp [] }}\n          {unfold}", path.log),
            _ => unfold,
        };
        let tfacts: String = (0..8).map(|j| format!("          have t{j} \"gz{n} {j} = $R ({a} {j})\" {{ apply gj; arith }}\n")).collect();
        let kfacts: String = call
            .saved
            .iter()
            .map(|y| format!("          have k{y}_{n} \"k{n} {y} = $R {y}\" {{ apply kr{n} >> {{ arith | {{ simp [] }} }} }}\n          simp_keep k{y}_{n} [update_at, update_same{}]\n", path.prev))
            .collect();
        let cfacts: String = (0..8)
            .map(|j| format!("          have c{j}_{n} \"g{n} {j} = $R ({a} {j})\" {{ apply gj{n}; arith }}\n          simp_keep c{j}_{n} [update_at, update_same{}]\n", path.prev))
            .collect();
        let next = call.at + call.len;
        let after = self.after(next, &new, "          ")?;
        let walt_q = "{ intro; exists \"w\"; split >> { assumption | { intro; simp [] } | { intro; assumption } } }".to_string();
        let world: Vec<(&str, String)> = match (self.ev.is_some(), evk) {
            (false, _) => vec![
                ("CALLLEM", "call_into".into()),
                ("CALLW", String::new()),
                ("ZC", self.z.clone()),
                ("CALLG", " \"$G\"".into()),
                ("QALT", String::new()),
                ("WALT", walt_q),
                ("UNT", String::new()),
                ("LGN", String::new()),
                ("LFACT", String::new()),
                ("LCNT", String::new()),
                ("GQ", String::new()),
            ],
            (true, ev_kid) => vec![
                ("CALLLEM", "call_t".into()),
                ("CALLW", "\"lo\" \"hi\" \"m0\" ".into()),
                ("ZC", self.zz.clone()),
                ("CALLG", String::new()),
                (
                    "QALT",
                    match ev_kid {
                        true => String::new(),
                        false => " { intro; split { assumption } { simp [eapp_def] } } | { intro; conjs >> { assumption | simp [eapp_def] } } |".into(),
                    },
                ),
                (
                    "WALT",
                    match ev_kid {
                        true => "{ intro; exists \"w\" \"e\"; conjs >> { assumption | { intro; simp [] } | { intro; assumption } | simp } } | { intro; exists \"e\"; conjs >> { assumption | { intro; simp [] } | { intro; assumption } | simp } }".into(),
                        false => walt_q,
                    },
                ),
                ("UNT", "{ assumption }\n      ".into()),
                ("LCNT", lcnt.clone()),
                ("LGN", format!(" \"lg{n}\"")),
                (
                    "LFACT",
                    match ev_kid {
                        true => format!("          have le{n} \"eapp e{n} (elog_of {l}) = elog_of lg{n}\" {{ assumption }}\n", l = path.log),
                        false => format!("          have lq{n} \"elog_of {l} = elog_of lg{n}\" {{ apply nil_step; assumption }}\n", l = path.log),
                    },
                ),
                (
                    "GQ",
                    match ev_kid {
                        true => format!("          have gq{n} \"{ensg}\" {{ assumption }}\n          unfold_at gq{n} [{cname}_ensures_def, gread_len]\n"),
                        false => String::new(),
                    },
                ),
            ],
        };
        let call_text = fill(CALL, &world);
        Ok(fill(
            &call_text,
            &[
                ("M", self.m.clone()),
                ("Z", self.z.clone()),
                ("A", a),
                ("S", kept),
                (
                    "KR",
                    match call.saved.is_empty() {
                        true => String::new(),
                        false => format!(
                            "          have kr{n} \"!y. y < 10 /\\ ~(y = {}) /\\ ({}) ==> k{n} y = $R y\" {{ assumption }}\n",
                            call.d,
                            call.saved.iter().map(|y| format!("y = {y}")).collect::<Vec<_>>().join(" \\/ ")
                        ),
                    },
                ),
                ("PRE", call.pre.clone()),
                ("POST", call.post.clone()),
                ("D", call.d.to_string()),
                ("QF", qf),
                ("WHERE", format!("line {}: the requires of {} at this call", self.call_lines.get(ci).copied().unwrap_or(0), site.callee.trim_start_matches("pel_"))),
                ("BASE", path.base.clone()),
                ("PREV", path.prev.clone()),
                ("CODE", self.code.clone()),
                ("FRAME", self.frame.clone()),
                ("N", n.to_string()),
                ("TFACTS", tfacts),
                ("PICKS", picks),
                ("SPECUNFOLD", unfold),
                ("WIT", wits.join(" ")),
                ("PARTALTS", partalts),
                ("SLICEALTS", if alts.is_empty() { "assumption".to_string() } else { alts.join(" | ") }),
                ("DEFS", self.defs.clone()),
                ("ADEFS", self.adefs.clone()),
                ("KFACTS", kfacts),
                ("CFACTS", cfacts),
                ("K0", self.k0.clone()),
                ("H0", self.h0.clone()),
                ("ENSG", ensg),
                (
                    "RESULT",
                    match crate::syntax::loan::origin(cf) {
                        Some(_) => format!("          results apo{n} qe{n} [{cname}_ensures_def]\n"),
                        None => String::new(),
                    },
                ),
                (
                    "CLIST",
                    match site.parts.iter().any(|p| p.is_some()) {
                        true => format!("{clist}, update_at, update_same{}{}", path.prev, Self::cells(path)),
                        false => clist,
                    },
                ),
                ("HW", hw),
                ("OUT", out),
                ("PICKM", pickm),
                ("WRITES", writes_proof),
                ("PERMS", self.perms.clone()),
                ("OWN", self.own.clone()),
                ("OUTPROOF", outproof),
                ("MEMOBODY", memobody),
                ("RINS", rins),
                ("AT", call.at.to_string()),
                ("NEXT", next.to_string()),
                ("AFTER", after),
                ("LOADW", self.loadw()),
                ("HAVES", self.haves(self.call_asserts.get(ci).map(|v| v.as_slice()).unwrap_or(&[]), path, &n.to_string(), "      ")),
            ],
        ))
    }

    fn sites_writes(&self) -> Vec<String> {
        self.callees.iter().map(|(f, _)| format!("pel_{}_writes", f.name)).collect()
    }
}

pub(crate) fn leaf_run(
    f: &FnDef,
    g: &Signature,
    name: &str,
    printed: &str,
    adefs: &str,
    leaf: Leaf,
    fin: &str,
    loops: &[(String, String, Option<(usize, usize)>)],
    stops: &[Option<usize>],
    marks: crate::direct::Marks,
) -> Res<String> {
    let body = parse_leaf(printed)?;
    if loops.len() != body.heads.len() {
        return Err("direct: loops in the source and in the code differ".into());
    }
    let mut slots = vec![];
    let mut unique = None;
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(b, _) => slots.push((*b, false, crate::lower::sq_at(x))),
            Place::Unique(b, _) => {
                slots.push((*b, true, crate::lower::sq_at(x)));
                unique = unique.or(Some(*b));
            }
            _ => {}
        }
    }
    let mut fields = vec![];
    for e in &f.requires {
        let crate::syntax::ExprKind::Bin("==", a, n) = &e.kind else { continue };
        let (crate::syntax::ExprKind::Len(x), crate::syntax::ExprKind::Num(n)) = (&a.kind, &n.kind) else { continue };
        let crate::syntax::ExprKind::Var(x) = &x.kind else { continue };
        if let Some(Place::Slice(b, _)) = g.before.get(x) {
            if g.wide.contains(b) && (1..=16).contains(n) {
                fields.push((*b, *n as usize));
            }
        }
    }
    let end = 4 * body.instrs.len();
    let mut records = vec![];
    for l in loops {
        let ens = match &l.2 {
            Some((d, v)) => Some((*d, post(f, &format!("{}{}", leaf.actual, leaf.written), &format!("(@K@ {v})"))?)),
            None => None,
        };
        records.push((l.0.clone(), l.1.clone(), ens));
    }
    let ctx = Ctx {
        name: name.to_string(),
        body: &body,
        sites: &[],
        callees: vec![],
        m: String::new(),
        z: String::new(),
        k0: "r".into(),
        h0: "h".into(),
        code: String::new(),
        frame: String::new(),
        perms: perms_of(g),
        own: format!("~owned {} (lens r) r x", perms_of(g)),
        owner: unique,
        area: 0,
        owns: String::new(),
        arrays: 0,
        big: vec![],
        guards: vec![],
        cells: None,
        qidx: vec![],
        stores: None,
        fb: None,
        end,
        slots: slots.clone(),
        fields,
        unique,
        owners: vec![],
        defs: adefs.to_string(),
        adefs: adefs.to_string(),
        params: f.params.iter().map(|(x, _)| (x.clone(), g.before[x].clone())).collect(),
        call_asserts: vec![],
        post_asserts: vec![],
        ret_asserts: vec![],
        link: leaf.link.clone(),
        at_heads: leaf.heads.clone(),
        at_points: leaf.points.clone(),
        leaf: Some(leaf),
        stops: stops.to_vec(),
        fin: fin.to_string(),
        marks: marks.0,
        lines: marks.1,
        call_lines: marks.2,
        ret_lines: marks.3,
        wide: g.wide.clone(),
        loops: records,
        counter: std::cell::Cell::new(0),
        ev: None,
        zz: String::new(),
        evloop: vec![],
        ghosts: vec![],
        kr: vec![],
        small: vec![],
        lent: None,
    };
    let path = Path {
        last: None,
        base: "r".into(),
        prev: String::new(),
        vals: slots.iter().map(|s| s.2.clone()).collect(),
        rins: slots.iter().map(|s| format!("rin{}", s.0)).collect(),
        cellf: vec![],
        writes: vec![],
        memo: None,
        heap: "h".into(),
        goal: format!("at u {fin}"),
        inside: vec![],
        through: vec![],
        roles: vec![],
        asserted: None,
        heads: vec![],
        trail: vec![],
        log: "t".into(),
        steps: vec![],
        pp: String::new(),
        since: vec![],
        cellq: vec![],
    };
    let mut out = String::new();
    for (b, _, x) in &slots {
        match ctx.wide.contains(b) {
            true => {
                let m = b + 1;
                out += &format!("  have rin{b} \"!i. i < r {m} ==> load 8 h (r {b} + 8 * i) = {x} i\" {{ assumption }}\n");
                for j in 0..ctx.fields.iter().find(|(s, _)| s == b).map(|f| f.1).unwrap_or(0) {
                    out += &format!(
                        "  have rin{b}f{j} \"load 8 h ({a}) = {x} {j}\" {{ have e \"load 8 h (r {b} + 8 * {j}) = {x} {j}\" {{ apply rin{b}; arith }}; simp_at e []; assumption }}\n",
                        a = Ctx::cell_at(*b, j)
                    );
                }
                if ctx.unique == Some(*b) {
                    out += "  have rdqm \"!v. v < WORD ==> word_fit v = v\" { intro; apply word_fit_small; assumption }\n";
                }
                out += &format!(
                    "  have rdw{b} \"!i. i < r {m} ==> {x} i < WORD\" {{ intro; have e \"load 8 h (r {b} + 8 * i) = {x} i\" {{ apply rin{b}; assumption }}; \
                     have lb \"load 8 h (r {b} + 8 * i) < room 8\" {{ apply load_less; assumption }}; simp_at lb [room_word, e]; assumption }}\n"
                );
            }
            false => out += &format!("  have rin{b} \"!i. i < r {} ==> h (r {b} + i) = {x} i\" {{ intro; auto }}\n", b + 1),
        }
    }
    if ctx.leaf.as_ref().is_some_and(|l| l.link.is_some()) {
        for y in ctx.param_regs() {
            out += &format!(
                "  have lkw{y} \"r {y} < WORD\" {{ use_given \"!y. r y < WORD\" \"{y}\"; assumption }}\n  \
                 have lkr{y} \"r {y} < 18446744073709551616\" {{ have a \"r {y} < WORD\" {{ assumption }}; unfold_at a [WORD_def]; assumption }}\n"
            );
        }
        for (b, _, x) in &slots {
            if !ctx.wide.contains(b) {
                out += &format!(
                    "  have lkb{b} \"!i. i < r {} ==> {x} i < 256\" {{ intro; use rin{b} \"i\"; use_given \"!p. h p < 256\" \"r {b} + i\"; close }}\n",
                    b + 1
                );
            }
        }
    }
    let ext = |n: usize| match ctx.wide.contains(&n) {
        true => format!("8 * r {}", n + 1),
        false => format!("r {}", n + 1),
    };
    if let Some(u) = ctx.unique {
        for (b, uniq, _) in &slots {
            if !uniq && (ctx.wide.contains(b) || ctx.wide.contains(&u)) {
                out += &format!(
                    "  have sep{b} \"{eu} = 0 \\/ {eb} = 0 \\/ r {u} + {eu} <= r {b} \\/ r {b} + {eb} <= r {u}\" {{ apply pair_apart; assumption }}\n",
                    eu = ext(u),
                    eb = ext(*b)
                );
            }
        }
    }
    let owned: Vec<usize> = slots.iter().filter(|s| s.1).map(|s| s.0).collect();
    if owned.len() >= crate::modular::MANY {
        for (i, u) in owned.iter().enumerate() {
            for u2 in &owned[i + 1..] {
                out += &format!(
                    "  have presep{u}x{u2} \"{m} = 0 \\/ {m2} = 0 \\/ r {u} + {m} <= r {u2} \\/ r {u2} + {m2} <= r {u}\" {{ apply pair_apart; assumption }}\n",
                    m = ext(*u),
                    m2 = ext(*u2)
                );
            }
        }
    }
    if owned.len() >= crate::modular::MANY {
        for (b, uniq, _) in &slots {
            for o in &owned {
                if !uniq {
                    out += &format!(
                        "  have presep{o}_{b} \"{m} = 0 \\/ {l} = 0 \\/ r {o} + {m} <= r {b} \\/ r {b} + {l} <= r {o}\" {{ apply pair_apart; assumption }}\n",
                        m = ext(*o),
                        l = ext(*b)
                    );
                }
            }
        }
    }
    for (name, stmt, by) in apart_facts(&ctx, &slots, &field_counts(f, g)) {
        out += &format!("  have {name} \"{stmt}\" {{ {by} }}\n");
    }
    out += "  have mk0 \"0 = 0\" { arith }\n  at_state {\n";
    if let Some(leaf) = &ctx.leaf {
        for l in (0..ctx.body.heads.len()).rev() {
            if ctx.top(l) {
                out += &format!("  {}", ctx.enter_leaf(l, &path, leaf, 1)?);
            }
        }
    }
    Ok(out + &ctx.after(0, &path, "  ")? + " }")
}

pub(crate) fn field_counts(f: &FnDef, g: &Signature) -> Vec<(usize, usize)> {
    let mut fields = vec![];
    for e in &f.requires {
        let crate::syntax::ExprKind::Bin("==", a, n) = &e.kind else { continue };
        let (crate::syntax::ExprKind::Len(x), crate::syntax::ExprKind::Num(n)) = (&a.kind, &n.kind) else { continue };
        let crate::syntax::ExprKind::Var(x) = &x.kind else { continue };
        if let Some(Place::Slice(b, _) | Place::Unique(b, _)) = g.before.get(x) {
            if g.wide.contains(b) && (1..=16).contains(n) {
                fields.push((*b, *n as usize));
            }
        }
    }
    fields
}

pub(crate) fn apart_names(f: &FnDef, g: &Signature) -> Vec<String> {
    let fields = field_counts(f, g);
    let owned: Vec<usize> = g.unique.clone();
    let mut out = vec![];
    if owned.len() < crate::modular::MANY && !lone(&owned, &g.wide, &fields) {
        return out;
    }
    for u in owned.iter().filter(|u| g.wide.contains(u)) {
        let Some(nu) = fields.iter().find(|x| x.0 == *u).map(|x| x.1) else { continue };
        for (b, nb) in fields.iter().filter(|x| x.0 != *u).chain([(*u, nu)].iter()) {
            for j in 0..nu {
                for i in 0..*nb {
                    out.push(format!("apq{u}_{j}_{b}_{i}"));
                }
            }
        }
    }
    if !out.is_empty() {
        for (b, n) in &fields {
            out.push(format!("rlq{b}"));
            out.extend((0..*n).map(|j| format!("rlq{b}f{j}")));
        }
    }
    out
}

pub(crate) fn lone(owned: &[usize], wide: &[usize], fields: &[(usize, usize)]) -> bool {
    owned.len() == 1 && wide.contains(&owned[0]) && fields.iter().any(|x| x.0 == owned[0]) && fields.iter().any(|x| x.0 != owned[0])
}

fn apart_facts(ctx: &Ctx, slots: &[(usize, bool, String)], fields: &[(usize, usize)]) -> Vec<(String, String, String)> {
    let owned: Vec<usize> = slots.iter().filter(|s| s.1).map(|s| s.0).collect();
    let mut out = vec![];
    if (owned.len() < crate::modular::MANY && !lone(&owned, &ctx.wide, fields)) || !owned.iter().any(|u| ctx.wide.contains(u) && fields.iter().any(|x| x.0 == *u)) {
        return out;
    }
    for (b, n) in fields {
        let Some((_, _, x)) = slots.iter().find(|s| s.0 == *b) else { continue };
        let m = b + 1;
        out.push((format!("rlq{b}"), format!("r {m} = {n}"), format!("have a \"{} = r {m}\" {{ assumption }}; have c \"{} = {n}\" {{ assumption }}; arith", x.replace("sq_at", "sq_len").trim_start_matches('(').trim_end_matches(')'), x.replace("sq_at", "sq_len").trim_start_matches('(').trim_end_matches(')'))));
        for j in 0..*n {
            out.push((
                format!("rlq{b}f{j}"),
                format!("load 8 h ({}) = {x} {j}", Ctx::cell_at(*b, j)),
                format!("have e \"load 8 h (r {b} + 8 * {j}) = {x} {j}\" {{ apply rin{b}; arith }}; simp_at e []; assumption"),
            ));
        }
    }
    for u in owned.iter().filter(|u| ctx.wide.contains(u)) {
        let Some(nu) = fields.iter().find(|x| x.0 == *u).map(|x| x.1) else { continue };
        for j in 0..nu {
            for i in 0..nu {
                let (a, p) = (Ctx::cell_at(*u, j), Ctx::cell_at(*u, i));
                out.push(match i == j {
                    true => (
                        format!("apq{u}_{j}_{u}_{i}"),
                        format!("!(hh:num -> num) vv. load 8 (store 8 hh ({a}) vv) ({p}) = word_fit vv"),
                        format!("intro; have e \"load 8 (store 8 hh (r {u} + 8 * {j}) vv) (r {u} + 8 * {j}) = word_fit vv\" {{ apply storeq_same }}; simp_at e []; assumption"),
                    ),
                    false => (
                        format!("apq{u}_{j}_{u}_{i}"),
                        format!("!(hh:num -> num) vv. load 8 (store 8 hh ({a}) vv) ({p}) = load 8 hh ({p})"),
                        "intro; apply storeq_away; { { left; arith } | { right; arith } }".to_string(),
                    ),
                });
            }
        }
        for (b, nb) in fields.iter().filter(|x| x.0 != *u) {
            let sep = match (owned.iter().position(|o| o == u), owned.iter().position(|o| o == b)) {
                (Some(x), Some(y)) if x < y => format!("presep{u}x{b}"),
                (Some(_), Some(_)) => format!("presep{b}x{u}"),
                _ if owned.len() < crate::modular::MANY => format!("sep{b}"),
                _ => format!("presep{u}_{b}"),
            };
            for j in 0..nu {
                for i in 0..*nb {
                    let (a, p) = (Ctx::cell_at(*u, j), Ctx::cell_at(*b, i));
                    out.push((
                        format!("apq{u}_{j}_{b}_{i}"),
                        format!("!(hh:num -> num) vv. load 8 (store 8 hh ({a}) vv) ({p}) = load 8 hh ({p})"),
                        format!("intro; apply storeq_away; cases {sep} >> {{ {{ left; arith }} | {{ right; arith }} }}"),
                    ));
                }
            }
        }
    }
    out
}

fn tidy(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find("(sq_of ") {
        out += &rest[..i];
        let body = &rest[i + 7..];
        let mut depth = 0usize;
        let mut cut = None;
        for (j, ch) in body.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' if depth == 0 => break,
                ')' => depth -= 1,
                ' ' if depth == 0 => {
                    cut = Some(j);
                    break;
                }
                _ => {}
            }
        }
        let name = cut.and_then(|j| body[j..].strip_prefix(" (sq_at ")).and_then(|t| {
            let end = t.find(')')?;
            (t[..end].chars().all(|c| c.is_alphanumeric() || c == '_') && t[end..].starts_with("))")).then(|| &t[..end])
        });
        match (cut, name) {
            (Some(j), Some(name)) => {
                out += name;
                rest = &body[j + " (sq_at ".len() + name.len() + "))".len()..];
            }
            _ => {
                out += "(sq_of ";
                rest = body;
            }
        }
    }
    out + rest
}

pub(crate) fn fold_pickm(list: &[String]) -> String {
    match list {
        [] => "none_writes".into(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("(pickm {first} {})", fold_pickm(rest)),
    }
}

pub(crate) fn fold_pick(list: &[String]) -> String {
    match list {
        [] => "none_spec".into(),
        [one] => one.clone(),
        [first, rest @ ..] => format!("(pick {first} {})", fold_pick(rest)),
    }
}

fn is_store(i: &str) -> bool {
    i.starts_with("Strb") || i.starts_with("Strq")
}

fn literals(text: &str) -> Vec<Option<usize>> {
    let mut writes = vec![];
    for (at, _) in text.match_indices("Writeq ") {
        let mut words = text[at..].split_whitespace().skip(2);
        writes.push(match (words.next(), words.next()) {
            (Some("(Lit"), Some(n)) => n.split_once(')').and_then(|(d, _)| d.parse::<usize>().ok()),
            _ => None,
        });
    }
    writes
}

fn conslist(xs: &[String]) -> String {
    let mut out = "Nil".to_string();
    for x in xs.iter().rev() {
        let x = if x.contains(' ') { format!("({x})") } else { x.clone() };
        out = if out == "Nil" { format!("Cons {x} Nil") } else { format!("Cons {x} ({out})") };
    }
    out
}

fn in_range(f: &FnDef, g: &Signature) -> Vec<(String, usize)> {
    let out = std::cell::RefCell::new(vec![]);
    let bound = std::cell::RefCell::new(vec![]);
    for e in &f.ensures {
        crate::lower::rebuild(e, &|x| {
            match &x.kind {
                ExprKind::Quant(_, q, ..) => bound.borrow_mut().push(q.clone()),
                ExprKind::Index(b, i) => {
                    if let (ExprKind::Var(b), ExprKind::Var(q)) = (&b.kind, &i.kind) {
                        if let Some(Place::Unique(n, _)) = g.before.get(b) {
                            let pair = (q.clone(), *n);
                            if bound.borrow().contains(q) && !out.borrow().contains(&pair) {
                                out.borrow_mut().push(pair);
                            }
                        }
                    }
                }
                _ => {}
            }
            None
        });
    }
    out.into_inner()
}

thread_local! {
    static HEAD_ONLY: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
}

pub(crate) fn head(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed: &str) -> Res<(String, bool)> {
    HEAD_ONLY.with(|h| h.set(Some(512 << 20)));
    let text = assemble(face, theirs, items, known, printed, false);
    let whole = HEAD_ONLY.with(|h| h.replace(None)) != Some(0);
    Ok((text?, whole))
}

pub fn proof(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed: &str) -> Res<String> {
    assemble(face, theirs, items, known, printed, false)
}

pub(crate) fn outline(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed: &str) -> Res<String> {
    assemble(face, theirs, items, known, printed, true)
}

fn assemble(face: &[Item], theirs: &[Vec<Item>], items: &[Item], known: &[Item], printed: &str, outline: bool) -> Res<String> {
    let f = declared(face)?;
    let g = signature(f)?;
    let name = format!("pel_{}", f.name);
    let _ = take_sites();
    let _ = take_events();
    let _ = (take_loops(), crate::lower::take_ghosts());
    let _ = crate::lower::take_lines();
    let _ = (crate::lower::take_heads(), crate::lower::take_points());
    let text = caller(face, theirs, items)?;
    let (at_heads, at_points) = (crate::lower::take_heads(), crate::lower::take_points());
    let link = std::env::var("PEL_LINK").ok().and_then(|_| crate::oblige::link(&f.name));
    let arrays = crate::lower::take_array();
    let loose = crate::lower::loose();
    let spot = |at: usize| at.to_string();
    let area = crate::lower::area(&arrays);
    let qidx = literals(&text);
    let mut arr: Vec<(usize, usize, String, usize)> = vec![];
    let mut wide: Vec<usize> = g.wide.clone();
    let mut at = 96;
    for (b, n, x, w) in &arrays {
        arr.push((*b, *n, x.clone(), at));
        at += crate::lower::bytes(*n, *w);
        if *w {
            wide.push(*b);
        }
    }
    crate::sepsub::set_arrays(arrays.iter().zip(&arr).map(|(a, b)| (a.0, b.3, crate::lower::bytes(a.1, a.3))).collect());
    let (main, marks) = crate::direct::marks(&name, "prog", &text, printed)?;
    let printed = main.as_str();
    let loops = take_loops();
    let ghosts = crate::lower::take_ghosts();
    let sites = take_sites();
    let events = take_events();
    let (mut call_asserts, mut ret_asserts) = (vec![], vec![]);
    let mut stack: Vec<(Vec<String>, Option<usize>, Vec<String>)> = vec![];
    let mut pending: Vec<String> = vec![];
    let mut guards: Vec<String> = vec![];
    let mut last: Option<usize> = None;
    let mut calls_seen = 0;
    let mut after_call: Vec<Vec<String>> = vec![];
    let mut fresh = false;
    for e in &events {
        match e {
            Event::Assert => {}
            Event::Call => {
                call_asserts.push(std::mem::take(&mut pending));
                last = Some(calls_seen);
                calls_seen += 1;
                after_call.push(vec![]);
            }
            Event::Return => ret_asserts.push((last, guards.clone(), std::mem::take(&mut pending))),
            Event::Branch(c) => {
                stack.push((pending.clone(), last, guards.clone()));
                guards.push(c.clone());
            }
            Event::Join => {
                let (p, l, g) = stack.pop().unwrap_or_default();
                (pending, last, guards) = (p, l, g);
            }
            Event::Other => {}
        }
        fresh = matches!(e, Event::Call) || (fresh && matches!(e, Event::Assert));
    }
    let elided = outline && sites.is_empty() && arrays.is_empty()
        && matches!(std::env::var("PEL_OPT").as_deref(), Ok("lean" | "guided")) && !printed.contains("Subsp ");
    let direct = outline && std::env::var("PEL_OPT").as_deref() == Ok("guided")
        && crate::opt::facts::Facts::read()?.exports();
    let extended = sites.iter().any(|s| s.extended);
    let allocated = outline && (extended || crate::opt::call_mode().is_some_and(|m| m >= pel_optimizer::CallMode::Parameters));
    let body = parse_body(printed, elided, direct, ret_asserts.len(), allocated)?;
    if loops.len() != body.heads.len() {
        return Err(format!("direct: {} loops in the source and {} in the code", loops.len(), body.heads.len()));
    }
    if body.rets.len() + 1 > ret_asserts.len() {
        return Err(format!("direct: {} returns in the source and {} in the code", ret_asserts.len(), body.rets.len() + 1));
    }
    let count = if allocated { body.instrs.iter().filter(|i| *i == "Blr 29").count() } else { body.calls.len() };
    if count != sites.len() {
        return Err(format!("direct: {} calls in the source and {count} in the code", sites.len()));
    }
    let mut callees = vec![];
    for t in theirs.iter().filter(|t| t.iter().any(|i| matches!(i, Item::Fn(f) if !f.ghost))) {
        let c = declared(t)?;
        callees.push((c, signature(c)?));
    }
    let again = callees.iter().any(|(c, _)| c.name == f.name);
    let looped = again || cycle().is_some_and(|c| callees.iter().any(|(k, _)| c.contains(&k.name)));
    if again && callees.last().is_none_or(|(c, _)| c.name != f.name) {
        return Err("direct: a function that calls itself must come last in its own callees".into());
    }
    let writes: Vec<String> = callees.iter().map(|(c, _)| format!("pel_{}_writes", c.name)).collect();
    let specs: Vec<String> = callees.iter().map(|(c, _)| format!("pel_{}_spec", c.name)).collect();
    let (m, z) = if extended {
        (crate::direct::fold(&writes, "pickm8"), crate::direct::fold(&specs, "pick8"))
    } else {
        (fold_pickm(&writes), fold_pick(&specs))
    };
    let size = 4 * body.instrs.len();
    let end = body.base + size;
    let v = body.v;
    let perms = perms_of(&g);
    let code = match area {
        0 => format!("(hfunc {name}_frame {name}_inner {v})"),
        a => format!("(gfunc {name}_frame {name}_inner {v} {a})"),
    };
    let wide_own = g.unique.iter().copied().find(|u| g.wide.contains(u));
    let held = crate::owner::owners(&g);
    let mixed = held.len() >= crate::modular::MANY && crate::owner::mixed(&held);
    let owns = match wide_own {
        _ if mixed => format!("({})", crate::owner::ranges(&held, "r", "x")),
        Some(u) => format!("(r {u} <= x /\\ x < r {u} + 8 * r {})", u + 1),
        None => format!("owned {perms} (lens r) r x"),
    };
    let own = match area {
        0 => format!("~{owns}"),
        a => format!("~({owns} \\/ (sp + 96 <= x /\\ x < sp + 96 + {a}))"),
    };
    let k0 = format!("(UPDATE (UPDATE r 31 sp) 29 (q + size {code}))");
    let h0 = format!("(pushed {name}_frame 0 (UPDATE r 31 sp) h)");
    let ev = reads_now();
    if ev.is_some() && looped {
        return Err(format!("{} says it reads and calls itself; a recursion through a reader is not proved yet (the missing lemma is the rule that unrolls the ranked contract over evs)", f.name));
    }
    if ev.is_some() && loops.iter().any(|l| l.2.is_some()) {
        return Err(format!("{} says it reads and returns from inside a loop; the loop rule over the log carries no early result yet, so return after the loop", f.name));
    }
    let evloop: Vec<bool> = (0..body.heads.len()).map(|l| ev.is_some() && body.calls.iter().any(|c| body.heads[l] <= c.at && c.at <= body.tails[l])).collect();
    let mut kr = vec![];
    for l in 0..body.heads.len() {
        let mut total = 0u64;
        if evloop[l] {
            for (ci, c) in body.calls.iter().enumerate() {
                if c.at < body.heads[l] || c.at > body.tails[l] {
                    continue;
                }
                let callee = sites.get(ci).map(|s| s.callee.clone()).unwrap_or_default();
                let kid = ev.as_ref().and_then(|r| r.kids.iter().find(|k| k.name == callee));
                if let Some(k) = kid.filter(|k| k.event) {
                    let times = k.may.as_ref().map(|m| m.1.replace(['(', ')', ' '], "")).unwrap_or_default();
                    match times.parse::<u64>() {
                        Ok(t) => total += t,
                        Err(_) if times.is_empty() && f.unbounded => {}
                        Err(_) => return Err(format!("{} calls {callee} inside a loop, and {callee} says it reads at most {times} times; inside a loop the generator needs a number there, so each round is bounded by a constant", f.name)),
                    }
                }
            }
        }
        kr.push(total);
    }
    let ghosts: Vec<String> = (0..body.heads.len()).map(|l| ghosts.get(l).cloned().unwrap_or_else(|| "T".into())).collect();
    let open: Vec<bool> = evloop.iter().map(|e| *e && f.diverges).collect();
    crate::sepgen::sepev::loops(&ghosts, &kr, &open);
    if let Some(l) = (0..body.heads.len()).find(|l| ev.is_none() && ghosts[*l] != "T" && ghosts[*l] != "") {
        return Err(format!("{}: the loop at line {} names the input or the output in its invariant, but {} neither reads nor writes", f.name, marks.1.get(l).copied().unwrap_or(0), f.name));
    }
    let lg = match ev.is_some() {
        true => " lg",
        false => "",
    };
    let zz = match &ev {
        Some(r) => z_lift(&z, &r.kids),
        None => z.clone(),
    };
    let gb = format!(
        "p1 = q + {end} /\\ Q (k {v}) h1{lg} /\\ (!y. outs {name}_frame y ==> k y = {k0} y) /\\ (!x. ~(sp <= x + n /\\ x < sp) /\\ {own} ==> h1 x = {h0} x)"
    );
    let gpred = format!("(\\k z1 c1 p1 h1. {gb})");
    let (_, _, actual) = given(f, &g);
    let actual = actual.join(" ");
    let mut slots = vec![];
    let mut unique = None;
    let mut owners: Vec<usize> = vec![];
    for (x, _) in &f.params {
        match &g.before[x] {
            Place::Slice(b, _) => slots.push((*b, false, crate::lower::sq_at(x))),
            Place::Unique(b, _) => {
                slots.push((*b, true, crate::lower::sq_at(x)));
                owners.push(*b);
                unique = unique.or(Some(*b));
            }
            _ => {}
        }
    }
    let owner = unique;
    for (b, _, x, _) in &arr {
        slots.push((*b, true, crate::lower::sq_at(x)));
    }
    let qt = match ev.is_some() {
        true => "(Q:num -> (num -> num) -> elog -> bool)",
        false => "(Q:num -> (num -> num) -> bool)",
    };
    let observation = ev.as_ref().map(|e| e.observation).unwrap_or(crate::observation::Observation::Bytes);
    let read = observation.args("e", "(elog_of t)");
    let (be, bounds, gr, ql) = match &ev {
        Some(r) => ("e ", format!("reads_only e /\\ ecount e <= {} /\\ elen e <= {} /\\ ", r.own.0, r.own.1), read.as_str(), " (eapp e (elog_of t))"),
        None => ("", String::new(), "", ""),
    };
    let plural = owners.len() >= crate::modular::MANY;
    let outs = |w: &dyn Fn(usize) -> String| -> String {
        owners
            .iter()
            .enumerate()
            .map(|(k, u)| format!("sq_len {w} = r {m} /\\ (!i. i < r {m} ==> {} = sq_at {w} i)", crate::owner::Owner::of(*u, g.wide.contains(u)).at("r", "h1", "i"), m = u + 1, w = w(k)))
            .collect::<Vec<_>>()
            .join(" /\\ ")
    };
    let mut cq_proof = None;
    let cq = match unique {
        Some(_) if plural => {
            let flat: String = (0..owners.len()).map(|k| format!(" w{}", k + 1)).collect();
            let family: String = (0..owners.len()).map(|k| format!(" (w {k})")).collect();
            let pick = (0..owners.len()).rev().fold("SNil".to_string(), |e, k| format!("(if y = {k} then w{} else {e})", k + 1));
            let ce = match ev.is_some() {
                true => " \"e\"",
                false => "",
            };
            cq_proof = Some(format!(
                "have cq0 \"!{be}w v. {bounds}{} ==> (!h1. {} ==> {qt} v h1{ql})\" {{ assumption }}\n      \
                 intro; apply cq0{ce} \"\\y. {pick}\" >> {{ {{ simp []; assumption }} | {{ simp []; conjs >> assumption }} | assumption }}",
                crate::modular::post_read(f, &format!("{actual}{family}"), "v", gr)?,
                outs(&|k| format!("(w {k})"))
            ));
            format!(
                "!{be}{} v. {bounds}{} ==> (!h1. {} ==> {qt} v h1{ql})",
                flat.trim_start(),
                crate::modular::post_read(f, &format!("{actual}{flat}"), "v", gr)?,
                outs(&|k| format!("w{}", k + 1))
            )
        }
        Some(u) => format!(
            "!{be}w v. {bounds}{} ==> (!h1. sq_len w = r {m} /\\ (!i. i < r {m} ==> {} = sq_at w i) ==> {qt} v h1{ql})",
            crate::modular::post_read(f, &format!("{actual} w"), "v", gr)?,
            if g.wide.contains(&u) { format!("load 8 h1 (r {u} + 8 * i)") } else { format!("h1 (r {u} + i)") },
            m = u + 1
        ),
        None => format!("!{be}v. {bounds}{} ==> (!h1. {qt} v h1{ql})", crate::modular::post_read(f, &actual, "v", gr)?),
    };
    let mut known_all: Vec<&[Item]> = vec![known, face, items];
    for t in theirs {
        known_all.push(t);
    }
    let specs_defs = unfolds(&known_all);
    let ens: String = callees.iter().map(|(c, _)| format!("pel_{}_ensures_def, ", c.name)).collect();
    let _ = specs_defs;
    let defs = format!("{ens}{name}_requires_def");
    let adefs = format!("{}{ens}{name}_requires_def", clear(&known_all));
    let mut slices = String::new();
    for (b, uniq, x) in &slots {
        let pairs = [("B", b.to_string()), ("L", (b + 1).to_string()), ("X", x.clone()), ("H0", h0.clone()), ("K0", k0.clone())];
        if let Some((_, n, _, at)) = arr.iter().find(|a| a.0 == *b) {
            slices += &fill(
                if wide.contains(b) { ARRQ } else { ARR },
                &[("B", b.to_string()), ("N", n.to_string()), ("A", area.to_string()), ("O", spot(*at)), ("H0", h0.clone()), ("K0", k0.clone())],
            );
            let fr = frame(area);
            for (c, _, _) in slots.iter().filter(|s| s.0 != *b) {
                let l = c + 1;
                let local = arr.iter().any(|a| a.0 == *c);
                let mixed = wide.contains(b) || wide.contains(c);
                if local && mixed {
                    continue;
                }
                let nb = if wide.contains(b) { 8 * n } else { *n };
                let ec = if wide.contains(c) { format!("8 * r {l}") } else { format!("r {l}") };
                let outside = match (local, wide.contains(c)) {
                    (true, _) => "arith".to_string(),
                    (false, false) => format!(
                        "use mm{c} \"j\"\n        \
                         have no \"~(r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31)\" {{ assumption }}\n        \
                         have yes \"r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31\" {{ split >> arith }}\n        \
                         absurd"
                    ),
                    (false, true) => format!(
                        "have lo \"r {c} <= r {c} + j\" {{ arith }}\n        \
                         have hi \"r {c} + j < r {c} + 8 * r {l}\" {{ arith }}\n        \
                         use mm{c} \"r {c} + j\"\n        \
                         have no \"~(r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31)\" {{ assumption }}\n        \
                         have yes \"r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31\" {{ split >> arith }}\n        \
                         absurd"
                    ),
                };
                slices += &format!(
                    "    have ap{b}_{c} \"!i j. i < {nb} ==> j < {ec} ==> ~(sp + {at} + i = r {c} + j)\"\n      {{ intro1; intro1; intro; intro; {outside} }}\n"
                );
                slices += &format!(
                    "    have pa{c}_{b} \"!j i. j < {ec} ==> i < {nb} ==> ~(r {c} + j = sp + {at} + i)\"\n      {{ intro1; intro1; intro; intro; {outside} }}\n"
                );
            }
            continue;
        }
        if wide.contains(b) {
            slices += &fill(SLICEQ, &pairs).replace("(n + 96)", &format!("({})", frame(area)));
            if area > 0 {
                slices += &fill(APART, &pairs).replace("(n + 96)", &format!("({})", frame(area))).replace("@A@", &area.to_string());
            }
            if *uniq {
                slices += &fill(WWQ, &pairs).replace("(n + 96)", &format!("({})", frame(area)));
            }
            continue;
        }
        slices += &fill(SLICE, &pairs).replace("(n + 96)", &format!("({})", frame(area)));
        if area > 0 {
            let fr = frame(area);
            let (c, l) = (b, b + 1);
            slices += &format!(
                "    have dj{c} \"!j. j < r {l} ==> ~(sp + 96 <= r {c} + j /\\ r {c} + j < sp + 96 + {area})\"\n      \
                 {{ intro1; intro; intro; use mm{c} \"j\"\n        \
                 have no \"~(r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31)\" {{ assumption }}\n        \
                 have yes \"r 31 <= r {c} + j + ({fr}) /\\ r {c} + j < r 31\" {{ split >> arith }}\n        \
                 absurd }}\n    \
                 have djx{c} \"!x. r {c} <= x /\\ x < r {c} + r {l} ==> ~(sp + 96 <= x /\\ x < sp + 96 + {area})\"\n      \
                 {{ intro1; intro; intro; have e0 \"x = r {c} + DIFF x (r {c})\" {{ apply diff_spec; assumption }}\n        \
                 obtain \"?i. i < r {l} /\\ x = r {c} + i\" {{ exists \"DIFF x (r {c})\"; split >> {{ arith | assumption }} }}\n        \
                 use dj{c} \"i\"\n        \
                 have yes \"sp + 96 <= r {c} + i /\\ r {c} + i < sp + 96 + {area}\" {{ split >> arith }}\n        \
                 absurd }}\n"
            );
        }
        if *uniq {
            slices += &fill(WW, &pairs).replace("(n + 96)", &format!("({})", frame(area)));
        }
    }
    if let Some(u) = unique {
        let ext = |n: usize| crate::modular::extent(&g, n);
        for b in &g.shared {
            if g.wide.contains(b) || g.wide.contains(&u) {
                slices += &format!(
                    "    have sep{b} \"{eu} = 0 \\/ {eb} = 0 \\/ r {u} + {eu} <= r {b} \\/ r {b} + {eb} <= r {u}\" {{ apply pair_apart; assumption }}\n",
                    eu = ext(u),
                    eb = ext(*b)
                );
            }
        }
    }
    let mut swaps = vec![];
    for (i, u) in owners.iter().enumerate() {
        for u2 in &owners[i + 1..] {
            swaps.push((*u, *u2));
        }
    }
    for (u, u2) in swaps {
        let ext = |n: usize| crate::modular::extent(&g, n);
        slices += &format!(
            "    have swp{u2}_{u} \"!i j. i < {m2} ==> j < {m} ==> ~(r {u2} + i = r {u} + j)\"\n      \
             {{ intro1; intro1; intro; intro; have d0 \"!i j. i < {m} ==> j < {m2} ==> ~(r {u} + i = r {u2} + j)\" {{ assumption }}; \
             have no \"~(r {u} + j = r {u2} + i)\" {{ apply d0 >> assumption }}; have yes \"r {u} + j = r {u2} + i\" {{ arith }}; absurd }}\n",
            m = ext(u),
            m2 = ext(u2)
        );
    }
    if mixed {
        let ext = |n: usize| crate::modular::extent(&g, n);
        let params: Vec<usize> = g.unique.iter().chain(&g.shared).copied().collect();
        for a in &g.unique {
            for b in params.iter().filter(|b| *b != a) {
                let (ea, eb) = (ext(*a), ext(*b));
                let flip = (0..4).map(|k| format!("{{ {}{}assumption }}", "right; ".repeat(k), if k < 3 { "left; " } else { "" })).collect::<Vec<_>>().join(" | ");
                slices += &format!(
                    "    have wsep{a}_{b} \"{ea} = 0 \\/ {eb} = 0 \\/ r {a} + {ea} <= r {b} \\/ r {b} + {eb} <= r {a}\" {{ {{ apply pair_apart; assumption }} | {{ have t \"{eb} = 0 \\/ {ea} = 0 \\/ r {b} + {eb} <= r {a} \\/ r {a} + {ea} <= r {b}\" {{ apply pair_apart; assumption }}; cases t >> {{ {flip} }} }} }}\n"
                );
            }
        }
    }
    let owned = match unique {
        Some(_) if mixed => {
            let sides: String = held
                .iter()
                .map(|o| match o.wide() {
                    true => format!(
                        "    {{ have vv \"!p. r {u} <= p /\\ p < r {u} + 8 * r {} ==> (V:num -> bool) p\" {{ assumption }}\n      apply vv >> {{ assumption | {{ split >> assumption }} }} }}\n",
                        o.n + 1,
                        u = o.n
                    ),
                    false => format!(
                        "    {{ obtain \"?i. q' = r {u} + i\" {{ exists \"DIFF q' (r {u})\"; apply diff_spec; arith }}\n      \
                         have e \"q' = r {u} + i\" {{ assumption }}\n      \
                         have vv \"!i. i < r {} ==> (V:num -> bool) (r {u} + i)\" {{ assumption }}\n      \
                         rewrite [e]; apply vv; arith }}\n",
                        o.n + 1,
                        u = o.n
                    ),
                })
                .collect();
            format!(
                "    have wi \"{}\" {{ apply {name}_writes_in; {{ assumption | {{ unfold [{name}_writes_def]; assumption }} }} }}\n    cases wi\n{sides}",
                crate::owner::ranges(&held, "r", "q'")
            )
        }
        Some(_) if plural => {
            let alts = owners.iter().map(|u| format!("(r {u} <= q' /\\ q' < r {u} + r {})", u + 1)).collect::<Vec<_>>().join(" \\/ ");
            let sides: String = owners
                .iter()
                .map(|u| {
                    format!(
                        "    {{ obtain \"?i. q' = r {u} + i\" {{ exists \"DIFF q' (r {u})\"; apply diff_spec; arith }}\n      \
                         have e \"q' = r {u} + i\" {{ assumption }}\n      \
                         have vv \"!i. i < r {} ==> (V:num -> bool) (r {u} + i)\" {{ assumption }}\n      \
                         rewrite [e]; apply vv; arith }}\n",
                        u + 1
                    )
                })
                .collect();
            format!(
                "    have wi \"{alts}\" {{ apply {name}_writes_in; {{ assumption | {{ unfold [{name}_writes_def]; assumption }} }} }}\n    cases wi\n{sides}"
            )
        }
        Some(u) if g.wide.contains(&u) => format!(
            "    have vv \"!p. r {u} <= p /\\ p < r {u} + 8 * r {} ==> (V:num -> bool) p\" {{ assumption }}\n    intro; apply vv >> assumption",
            u + 1
        ),
        Some(u) => fill(OWNED, &[("U", u.to_string()), ("U1", (u + 1).to_string()), ("PERMS", perms.clone())]),
        None => format!("    have no \"~{name}_writes r q'\" {{ apply {name}_reads_only }}\n    unfold_at no [{name}_writes_def]\n    absurd"),
    };
    let ctx = Ctx {
        name: name.clone(),
        body: &body,
        sites: &sites,
        callees,
        m: m.clone(),
        z: z.clone(),
        k0: k0.clone(),
        h0: h0.clone(),
        code: code.clone(),
        frame: format!("{name}_frame"),
        perms: perms.clone(),
        own: own.clone(),
        owner,
        owns: owns.clone(),
        area,
        arrays: arr.len(),
        big: arr.iter().filter(|a| a.1 >= 5).map(|a| a.0).collect(),
        guards: in_range(f, &g),
        cells: arr.iter().find(|a| a.2 == "pel__cells").map(|a| (a.0, a.1)),
        qidx,
        stores: loose.as_ref().map(|l| l.1.clone()),
        fb: loose.as_ref().map(|l| l.0),
        end,
        slots: slots.clone(),
        fields: vec![],
        unique: arr.first().map(|a| a.0).or(unique),
        owners: owners.clone(),
        defs,
        adefs,
        params: f
            .params
            .iter()
            .map(|(x, _)| (x.clone(), g.before[x].clone()))
            .chain(arr.iter().map(|(b, _, x, _)| (x.clone(), Place::Unique(*b, crate::lower::sq_at(x)))))
            .collect(),
        call_asserts,
        post_asserts: after_call,
        ret_asserts,
        leaf: None,
        link: link.clone(),
        at_heads,
        at_points,
        stops: vec![],
        fin: String::new(),
        marks: marks.0,
        lines: marks.1,
        call_lines: marks.2,
        ret_lines: marks.3,
        wide: wide.clone(),
        loops: loops
            .iter()
            .map(|l| {
                let ens = match (&l.2, unique) {
                    (Some((d, v)), Some(u)) => Some((*d, post(f, &format!("{actual} (sq_of (r {}) {})", u + 1, if g.wide.contains(&u) { format!("(\\i. load 8 @H@ (r {u} + 8 * i))") } else { format!("(\\i. @H@ (r {u} + i))") }), &format!("(@K@ {v})"))?)),
                    (Some((d, v)), None) => Some((*d, post(f, &actual, &format!("(@K@ {v})"))?)),
                    (None, _) => None,
                };
                Ok((l.0.clone(), l.1.clone(), ens))
            })
            .collect::<Res<_>>()?,
        counter: std::cell::Cell::new(0),
        ev: ev.clone(),
        zz: zz.clone(),
        evloop: evloop.clone(),
        ghosts: ghosts.clone(),
        kr: kr.clone(),
        small: arr
            .iter()
            .filter(|a| wide.contains(&a.0) && a.1 <= 8 && a.2 != "pel__cells" && sites.iter().any(|s| s.slices.iter().any(|x| x.1 == a.0)))
            .map(|a| (a.0, a.1))
            .collect(),
        lent: unique.filter(|u| wide.contains(u) && crate::syntax::loan::origin(f).is_some()),
    };
    let pp = format!("(\\u1 lg. at u1 {gpred})");
    let goal0 = match ev.is_some() {
        true => format!("evg lo hi m0 R W evok {pp} u (elog_of t)"),
        false => format!("at u {gpred}"),
    };
    let path = Path {
        last: None,
        base: k0.clone(),
        prev: match &loose {
            Some(_) => ", wsp96".to_string(),
            None => arr.iter().map(|a| format!(", wsp{}", a.3)).collect(),
        },
        vals: slots.iter().map(|s| s.2.clone()).collect(),
        rins: slots.iter().map(|s| format!("rin{}", s.0)).collect(),
        cellf: vec![],
        writes: vec![],
        memo: None,
        heap: h0.clone(),
        goal: goal0.clone(),
        inside: vec![],
        through: vec![],
        roles: vec![],
        asserted: None,
        heads: vec![],
        trail: vec![],
        log: "t".into(),
        steps: vec![],
        pp: pp.clone(),
        since: vec![],
        cellq: vec![],
    };
    let _ = &path.heap;
    let rest = if outline { String::new() } else { ctx.after(body.base, &path, "        ")? };
    let fix = |t: String| {
        let t = match &loose {
            Some((fb, _)) => reg_replace(&t, *fb, "(sp + 96)"),
            None => t,
        };
        arr.iter().fold(t, |t, (b, n, x, at)| {
            let t = reg_replace(&t, *b, &format!("(sp + {})", spot(*at)));
            let t = reg_replace(&t, b + 1, &n.to_string());
            let view = match wide.contains(b) {
                true => format!("(\\i. load 8 h (sp + {} + 8 * i))", spot(*at)),
                false => format!("(\\i. h (sp + {} + i))", spot(*at)),
            };
            crate::lower::rebind(&t, x, &n.to_string(), &view)
        })
    };
    let mut slices = slices;
    if link.is_some() {
        for (_, place) in ctx.params.iter().filter(|(x, _)| f.params.iter().any(|p| p.0 == *x)) {
            match place {
                Place::Slice(b, x) | Place::Unique(b, x) if *b < 40 && !wide.contains(b) => {
                    for y in [*b, b + 1] {
                        slices += &format!(
                            "    have lkr{y} \"r {y} < 18446744073709551616\" {{ have a \"r {y} < WORD\" {{ use_given \"!y. r y < WORD\" \"{y}\"; assumption }}; unfold_at a [WORD_def]; assumption }}\n"
                        );
                    }
                    slices += &format!(
                        "    have lkb{b} \"!i. i < r {} ==> {x} i < 256\" {{ intro; use rin{b} \"i\"; use_given \"!a. {h0} a < 256\" \"r {b} + i\"; close }}\n",
                        b + 1
                    );
                }
                Place::Param(y) => {
                    slices += &format!(
                        "    have lkr{y} \"r {y} < 18446744073709551616\" {{ have a \"r {y} < WORD\" {{ use_given \"!y. r y < WORD\" \"{y}\"; assumption }}; unfold_at a [WORD_def]; assumption }}\n"
                    );
                }
                _ => {}
            }
        }
    }
    let (rest, slices) = (fix(rest), fix(slices));
    let hv = match ev.is_some() {
        true => "x4",
        false => "h1",
    };
    let talt = match area {
        0 => String::new(),
        a => {
            let t = format!(" | {{ intro; have mg \"!x. ~(sp <= x + n /\\ x < sp) /\\ {own} ==> {hv} x = @H0@ x\" {{ assumption }}; apply mg {{ assumption }} {{ intro; have c \"owned @PERMS@ (lens r) r q' \\/ (sp + 96 <= q' /\\ q' < sp + 96 + {a})\" {{ assumption }}; cases c {{ absurd }} {{ have t \"sp + 96 <= q' /\\ q' < sp + 96 + {a}\" {{ split >> assumption }}; absurd }} }} }}");
            match wide_own {
                Some(_) => {
                    let whole = owns.replace("x", "q'");
                    let sides = "{ split >> assumption } | { left; split >> assumption } | { right; split >> assumption } | { left; left; split >> assumption } | { left; right; split >> assumption } | { right; left; split >> assumption } | { right; right; split >> assumption }";
                    let frame = format!("have t \"sp + 96 <= q' /\\ q' < sp + 96 + {a}\" {{ split >> assumption }}; absurd");
                    let old = format!("cases c {{ absurd }} {{ {frame} }}");
                    assert!(t.contains(&old));
                    t.replace(&old, &format!("cases c >> {{ {{ have t0 \"{whole}\" {{ {sides} }}; absurd }} | {{ {frame} }} }}"))
                        .replace("owned @PERMS@ (lens r) r q'", &whole)
                }
                None => t,
            }
        }
    };
    let main = match area {
        0 => MAIN.replace(
            "    have cq \"@CQ@\" { assumption }\n",
            "    have cq \"@CQ@\" { assumption }\n    have fr0 \"fine r h\" { assumption }\n    have wd0 \"!y. r y < WORD\" { unfold_at fr0 [fine_def]; assumption }\n",
        ),
        a => MAIN
            .replace("hfunc_def", "gfunc_def")
            .replace("hfunc_size", "gfunc_size")
            .replace("(n + 96)", &format!("(n + 96 + {a})"))
            .replace(
                "  { simp [@NAME@_frame_def, has_def] }\n  { simp }\n",
                "  { simp [@NAME@_frame_def, has_def] }\n  { simp }\n  { simp }\n",
            )
            .replace("    have cq \"@CQ@\" { assumption }\n", &format!(
                    "    have cq \"@CQ@\" {{ assumption }}\n{}{}",
                    ARR0.replace("@A@", &a.to_string()),
                    arr.iter()
                        .take(if loose.is_some() { 1 } else { arr.len() })
                        .map(|x| format!("    have wsp{o} \"WADD sp {o} = sp + {o}\" {{ apply wadd_small {{ arith }} {{ arith }} }}\n", o = x.3))
                        .collect::<String>()
                ),
            ),
    };
    let main = match wide_own {
        Some(_) if mixed => main.replace("\"@NAME@_inner\" \"@PERMS@\"", &format!("\"@NAME@_inner\" \"(\\(r:num -> num) p. {})\"", crate::owner::ranges(&held, "r", "p"))),
        Some(u) => main.replace(
            "\"@NAME@_inner\" \"@PERMS@\"",
            &format!("\"@NAME@_inner\" \"(\\(r:num -> num) p. r {u} <= p /\\ p < r {u} + 8 * r {})\"", u + 1),
        ),
        None => main,
    };
    let label = name.clone();
    let (pickm, pick) = (m.clone(), z.clone());
    let main = match &cq_proof {
        Some(proof) => main.replace("    have cq \"@CQ@\" { assumption }\n", &format!("    have cq \"@CQ@\" {{ {proof} }}\n")),
        None => main,
    };
    let fr = frame(area);
    let func = match (ev.is_some(), area > 0, wide_own.is_some()) {
        (true, false, _) => "func_direct_t",
        (true, true, _) => "func_frame_t",
        (false, false, false) => "func_direct_g",
        (false, true, false) => "func_frame_g",
        (false, false, true) => "func_direct_any_g",
        (false, true, true) => "func_frame_any_g",
    };
    let fa = match area {
        0 => String::new(),
        a => format!(" \"{a}\""),
    };
    let world: Vec<(&str, String)> = match ev.is_some() {
        false => vec![
            ("HEAD", format!("!f q n. (!p. tame (f p)) /\\ installed {name}_code f q /\\ q + {name}_size < WORD /\\\n  meets f (q + {name}_size) n {m} {z} ==> meets f q ({fr}) {name}_writes {name}_spec")),
            ("CF", "f".into()),
            ("MZ1", format!("meets f (q + size {code}) n {m} {z}")),
            ("MZ2", format!("meets f (q + {name}_size) n {m} {z}")),
            ("FW", "\"f\" ".into()),
            ("TAME", "  { assumption }\n".into()),
            ("OI", "intro1; ".repeat(5)),
            ("TQ", "Q".into()),
            ("SPECLOG", String::new()),
            ("HI", "intro1; ".repeat(8)),
            ("HQ", "Q".into()),
            ("EVDEFS", String::new()),
            ("TAIL", QTAIL.replace("@TALT@", &talt)),
        ],
        true => vec![
            ("HEAD", format!("!m0 lo hi q n. installed {name}_code (within lo hi (fetch m0)) q /\\ q + {name}_size < WORD /\\\n  meets2 tlog (sys_conv lo hi m0) n {m} anyl {zz} (q + {name}_size) ==> meets2 tlog (sys_conv lo hi m0) ({fr}) {name}_writes anyl {name}_spec q")),
            ("CF", "(within lo hi (fetch m0))".into()),
            ("MZ1", format!("meets2 tlog (sys_conv lo hi m0) n {m} anyl {zz} (q + size {code})")),
            ("MZ2", format!("meets2 tlog (sys_conv lo hi m0) n {m} anyl {zz} (q + {name}_size)")),
            ("FW", "\"lo\" \"hi\" \"m0\" ".into()),
            ("TAME", String::new()),
            ("OI", "intro1; ".repeat(6)),
            ("TQ", "t Q".into()),
            ("SPECLOG", format!("  {{ apply {name}_spec_log }}\n")),
            ("HI", "intro1; ".repeat(10)),
            ("HQ", "(elog_of t) Q".into()),
            ("EVDEFS", format!("{}, ", observation.definitions())),
            ("TAIL", LTAIL.replace("@TALT@", &talt)),
        ],
    };
    let mut pairs: Vec<(&str, String)> = world;
    pairs.extend([("FUNC", func.to_string()), ("FR", fr), ("FA", fa), ("GOAL0", goal0)]);
    let main = fill(&main, &pairs);
    let text = fill(
        &main,
        &[
            ("NAME", name),
            ("BODY", conslist(&body.instrs)),
            ("CODE", code),
            ("FC", (4 * body.spills.len()).to_string()),
            ("BASE", body.base.to_string()),
            ("SPILLS", body.spills.iter().rev().fold("Kept".to_string(), |t, r| format!("(Spill {r} {t})"))),
            ("SIZE", size.to_string()),
            ("M", m),
            ("Z", z),
            ("PERMS", perms),
            ("V", v.to_string()),
            ("END", end.to_string()),
            ("K0", k0),
            ("H0", h0),
            ("CQ", cq),
            ("SLICES", slices),
            ("G", gpred),
            ("GB", gb),
            ("OWNED", owned),
            ("REST", rest),
        ],
    );
    let text = match link.is_some() {
        true => format!(
            "theorem {name}_view: !(h:num -> num) b i v j. UPDATE h (b + i) v (b + j) = UPDATE (\\j. h (b + j)) i v j\nproof intro; unfold [UPDATE_def]; close qed\n\n{text}",
            name = format!("pel_{}", f.name)
        ),
        false => text,
    };
    match looped {
        true => recursive(&text, &label, f, &g, face, items, known, area, &pickm, &pick),
        false => Ok(text),
    }
}

thread_local! {
    static CYCLE: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
}

pub fn set_cycle(names: Option<Vec<String>>) {
    CYCLE.with(|c| *c.borrow_mut() = names);
}

fn cycle() -> Option<Vec<String>> {
    CYCLE.with(|c| c.borrow().clone())
}

pub fn measure(f: &FnDef, items: &[Item]) -> Res<String> {
    let g = signature(f)?;
    let written = items.iter().find_map(|i| match i {
        Item::Fn(d) if d.name == f.name && d.body.is_some() => d.measure.as_ref(),
        _ => None,
    });
    let Some(m) = written.or(f.measure.as_ref()) else {
        return Err(format!("line {}: a function that calls itself, also through other functions, needs decreases", f.line));
    };
    crate::lower::spec(m, &g.before, false)
}

pub fn deep_defs(face: &[Item], items: &[Item], known: &[Item]) -> Res<String> {
    let f = declared(face)?;
    let name = format!("pel_{}", f.name);
    let mu = measure(f, items)?;
    let shown = crate::modular::interface(face, known)?;
    let block = |head: &str| -> Res<String> {
        let at = shown.find(head).ok_or("direct: a definition of the interface is missing")?;
        let end = shown[at..].find(";\n\n").ok_or("direct: a definition of the interface is missing")?;
        Ok(shown[at..at + end].to_string())
    };
    let requires = block(&format!("define {name}_requires"))?;
    let (head, body) = requires.split_once(" =\n").ok_or("direct: the requires of the interface")?;
    let mut defs = format!(
        "{} =\n  ({}) /\\ ({mu} < d);\n\n",
        head.replacen(&format!("define {name}_requires"), &format!("define {name}_requiresd (d:num)"), 1),
        body.trim()
    );
    defs += &block(&format!("define {name}_call"))?
        .replacen(&format!("define {name}_call"), &format!("define {name}_calld (d:num)"), 1)
        .replace(&format!("({name}_requires "), &format!("({name}_requiresd d "));
    defs += ";\n\n";
    defs += &block(&format!("define {name}_spec "))?
        .replacen(&format!("define {name}_spec "), &format!("define {name}_specd (d:num) "), 1)
        .replace(&format!("{name}_call "), &format!("{name}_calld d "));
    defs += ";\n\n";
    let g = signature(f)?;
    let (names, _, _) = crate::modular::given(f, &g);
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    defs += &format!(
        "theorem {name}_specd_grows: !d. grows ({name}_specd d)\nproof\n  intro1; unfold [grows_def]; intro\n  \
         have t \"{name}_specd d U V r h Q\" {{ assumption }}; unfold_at t [{name}_specd_def]\n  \
         unfold [{name}_specd_def]\n  exists {}\n  \
         conjs >> {{ assumption | {{ apply reads_grow \"U\" >> assumption }} | {{ apply readq_grow \"U\" >> assumption }} | {{ intro1; intro; auto }} }}\nqed\n\n",
        witnesses.join(" ")
    );
    Ok(defs)
}

pub fn depth(f: &FnDef, items: &[Item]) -> Res<(String, usize)> {
    let g = signature(f)?;
    let mu = measure(f, items)?;
    for e in &f.requires {
        let crate::syntax::ExprKind::Bin(op, a, b) = &e.kind else { continue };
        let (crate::syntax::ExprKind::Num(k), Ok(left)) = (&b.kind, crate::lower::spec(a, &g.before, false)) else { continue };
        if left != mu || *k < 0 || *k > 4096 {
            continue;
        }
        match *op {
            "<=" => return Ok((mu, *k as usize + 1)),
            "<" => return Ok((mu, *k as usize)),
            _ => {}
        }
    }
    Err(format!(
        "line {}: a function that calls itself needs a requires that bounds its measure by a number up to 4096, like `n <= 100`",
        f.line
    ))
}

#[allow(clippy::too_many_arguments)]
fn recursive(text: &str, name: &str, f: &FnDef, g: &Signature, face: &[Item], items: &[Item], known: &[Item], area: usize, m: &str, z: &str) -> Res<String> {
    let mu_deep = depth(f, items);
    let others: Vec<String> = cycle().unwrap_or_default().into_iter().map(|c| format!("pel_{c}")).filter(|c| c != name).collect();
    let defs = match cycle() {
        Some(_) => String::new(),
        None => deep_defs(face, items, known)?,
    };
    let _ = measure(f, items)?;
    let start = text.find(&format!("theorem {name}_contract:")).ok_or("direct: the contract theorem")?;
    let end = start + text[start..].find("\nqed").ok_or("direct: the contract theorem")? + 4;
    let spec = format!("{name}_spec");
    let mut zd = match z == spec {
        true => format!("({name}_specd d)"),
        false => z.replace(&format!("{spec})"), &format!("({name}_specd d))")).replace(&format!("{spec} "), &format!("({name}_specd d) ")),
    };
    for o in &others {
        let os = format!("{o}_spec");
        zd = match zd == os {
            true => format!("({o}_specd d)"),
            false => zd.replace(&format!("{os})"), &format!("({o}_specd d))")).replace(&format!("{os} "), &format!("({o}_specd d) ")),
        };
    }
    let mut step = text[start..end]
        .replacen("!f q n.", "!d f q n.", 1)
        .replace(&format!("{spec}_def"), &format!("{name}_specd_def"))
        .replace(&format!("{name}_call_def"), &format!("{name}_calld_def"))
        .replace(&format!("{name}_requires_def"), &format!("{name}_requiresd_def, {name}_requires_def"))
        .replace(&format!(" n {name}_writes {spec}"), &format!(" n {name}_writes ({name}_specd d)"))
        .replace(&format!("\"{name}_writes\" \"{spec}\""), &format!("\"{name}_writes\" \"({name}_specd d)\""));
    if z.starts_with('(') {
        step = step.replace(z, &zd);
    }
    for o in &others {
        step = step
            .replace(&format!("{o}_spec_def"), &format!("{o}_specd_def"))
            .replace(&format!("{o}_call_def"), &format!("{o}_calld_def"))
            .replace(&format!("{o}_requires_def"), &format!("{o}_requiresd_def, {o}_requires_def"));
        let os = format!("{o}_spec");
        let mut out = String::new();
        let mut rest = step.as_str();
        while let Some(at) = rest.find(&os) {
            let after = &rest[at + os.len()..];
            out += &rest[..at];
            match after.starts_with('d') || after.starts_with('_') {
                true => out += &os,
                false => out += &format!("({o}_specd d)"),
            }
            rest = after;
        }
        out += rest;
        step = out;
        let short = o.trim_start_matches("pel_");
        let at_call = format!("the requires of {short} at this call");
        step = step.replace(&at_call, &format!("{at_call}, or its measure does not get smaller"));
    }
    let mut out = String::new();
    let mut rest = step.as_str();
    while let Some(at) = rest.find(&spec) {
        let after = &rest[at + spec.len()..];
        out += &rest[..at];
        match after.starts_with('d') || after.starts_with('_') {
            true => out += &spec,
            false => out += &format!("({name}_specd (1 + d))"),
        }
        rest = after;
    }
    out += rest;
    let at_call = format!("the requires of {} at this call", f.name);
    step = out.replace(&at_call, &format!("{at_call}, or its measure does not get smaller"));
    let total = 96 + area;
    let fr = match area {
        0 => "96".to_string(),
        a => format!("96 + {a}"),
    };
    let unfold = format!("{name}_specd_def, {name}_calld_def, {name}_spec_def, {name}_call_def, contract_def, contract_sq_def, contract_sqn_def, {name}_requiresd_def, {name}_requires_def");
    let (names, _, _) = crate::modular::given(f, g);
    let witnesses: Vec<String> = names.iter().map(|n| format!("\"{n}\"")).collect();
    let mut wrap = format!(
        "theorem {name}_never: !U V r h (Q:num -> (num -> num) -> bool). ~{name}_specd 0 U V r h Q\nproof\n  \
         intro1; intro1; intro1; intro1; intro1; intro\n  \
         have t \"{name}_specd 0 U V r h Q\" {{ assumption }}\n  unfold_at t [{unfold}]\n  arith\nqed\n\n\
         theorem {name}_shrinks: !d U V r h (Q:num -> (num -> num) -> bool). {name}_specd d U V r h Q ==> {name}_specd (SUC d) U V r h Q\nproof\n  \
         intro1; intro1; intro1; intro1; intro1; intro1; intro\n  \
         have t \"{name}_specd d U V r h Q\" {{ assumption }}\n  unfold_at t [{unfold}]\n  unfold [{unfold}]\n  \
         exists {wit}\n  conjs >> {{ assumption | arith | {{ intro; auto }} | auto }}\nqed\n\n",
        wit = witnesses.join(" ")
    );
    if let (Ok((_, deep)), true) = (mu_deep, z.contains(&spec)) {
        let (lemma, extra, plus, sum) = match others.is_empty() {
            true => ("meets_rec2", String::new(), "n".to_string(), total.to_string()),
            false => ("meets_rec3", " \"e\"".to_string(), "(n + e)".to_string(), format!("({total} + e)")),
        };
        let (bind, title) = match others.is_empty() {
            true => ("!f q n0.", "whole"),
            false => ("!f q n0 e.", "whole"),
        };
        wrap += &format!(
            "theorem {name}_{title}: {bind} (!p. tame (f p)) /\\ installed {name}_code f q /\\ q + {name}_size < WORD /\\\n  \
             (!d n. n0 <= n ==> meets f q n {name}_writes ({name}_specd d) ==> meets f (q + {name}_size) {plus} {m} {zd}) ==>\n  \
             meets f q (n0 + {deep} * {sum}) {name}_writes {name}_spec\nproof\n  \
             intro\n  \
             have all \"!d. meets f q (n0 + d * {sum}) {name}_writes ({name}_specd d)\"\n    \
             {{ apply {lemma} \"f\" \"q\" \"{name}_size\" \"{total}\"{extra} \"n0\" \"{name}_writes\" \"{name}_specd\" \"{m}\" \"(\\d. {zd})\"\n      \
             {{ apply {name}_never }}\n      \
             {{ intro; rewrite [arith_suc_add]; have e0 \"{total} + n = n + {fr}\" {{ arith }}; rewrite [e0]; apply {name}_contract >> assumption }}\n      \
             {{ assumption }} }}\n  \
             apply meets_narrow \"f\" \"q\" \"n0 + {deep} * {sum}\" \"{name}_writes\" \"{name}_specd {deep}\"\n  \
             {{ apply all }}\n  \
             {{ intro1; intro1; intro1; intro1; intro1; intro\n    \
             have t \"{name}_spec U V r h Q\" {{ assumption }}\n    unfold_at t [{unfold}]\n    unfold [{unfold}]\n    \
             exists {}\n    conjs >> {{ assumption | arith | {{ intro; auto }} | auto }} }}\nqed\n",
            witnesses.join(" ")
        );
    }
    Ok(format!("{}{defs}{step}\n\n{wrap}{}", &text[..start], &text[end..]))
}

fn peel(t: &str) -> Option<(String, String)> {
    let inner = t.strip_prefix('(')?.strip_suffix(')')?;
    let mut depth = 0usize;
    let mut end = None;
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    end = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let end = end?;
    let same = inner[..end].strip_prefix('(')?;
    let rest = inner[end + 1..].strip_prefix(" /\\ ")?;
    let half = same.len().checked_sub(3)? / 2;
    let (a, b) = (same.get(..half)?, same.get(half..)?.strip_prefix(" = ")?);
    (a == b).then(|| (a.to_string(), rest.to_string()))
}

#[cfg(test)]
mod tests {
    #[test]
    fn sequence_folding_keeps_argument_boundaries() {
        let arg = "(sq_of (r 1) (sq_at s_table))";
        assert_eq!(super::tidy(&format!("(predicate {arg} 0 {arg})")), "(predicate s_table 0 s_table)");
        assert_eq!(super::tidy(arg), "s_table");
    }

    #[test]
    fn only_prefix_assertions_die_at_an_unconditional_tail_call() {
        let face = crate::syntax::parse("pub trust fn caller(x: usize) -> (r: usize) ensures r == x;").unwrap();
        let callee = crate::syntax::parse("pub trust fn identity(x: usize) -> (r: usize) ensures r == x;").unwrap();
        let plan = |body: &str| {
            let items = crate::syntax::parse(&format!(
                "pub fn caller(x: usize) -> (r: usize) ensures r == x {{ let mut y = x; {body} }}"
            )).unwrap();
            super::hints(&face, std::slice::from_ref(&callee), &items).unwrap()
        };
        let tail = plan("assert y == x; let k = identity(y); return k;");
        assert_eq!(tail.args.len(), 1);
        assert_eq!(tail.ghost, 0);
        let after = plan("let k = identity(y); assert y == x; return k;");
        assert_ne!(after.ghost, 0);
        let twice = plan("assert y == x; let k = identity(y); let z = identity(k); return z;");
        assert_eq!(twice.args.len(), 2);
        assert_ne!(twice.ghost, 0);
        let branch = plan("assert y == x; if x == 0 { return y; } let k = identity(y); return k;");
        assert_ne!(branch.ghost, 0);
    }

    #[test]
    fn old_values_of_written_parameters_stay_at_entry() {
        let view = "(\\i. load 8 h1 (r 0 + 8 * i))";
        let inv = "(!v_j. v_j < (sq_len s_s) ==> (((a 0) v_j) = ((sq_at s_s) v_j))) /\\ s_s = s_s";
        let got = super::bind_slice(inv, "s", "(r 1)", true, Some(view));
        assert_eq!(got, "(!v_j. v_j < (r 1) ==> (((a 0) v_j) = ((sq_at s_s) v_j))) /\\ s_s = s_s");
        let local = super::bind_slice("((sq_at s_t) 0) = 1", "t", "4", false, Some(view));
        assert_eq!(local, format!("({view} 0) = 1"));
    }
}

#[cfg(test)]
mod return_tests {
    use super::*;

    #[test]
    fn conditional_join_at_the_result_move_is_not_an_early_return() {
        let code = "Cons (Mov 4 1) (Cons (Movz 10 0) (Cons (Cmp 10 2) (Cons (Bhs 12) (Cons (Mov 4 0) (Cons (Branch 4) (Cons (Mov 0 4) (Cons Ret (Nil))))))))";
        let single = parse_body(code, true, false, 1, false).unwrap();
        assert!(single.rets.is_empty());
        assert_eq!(single.v, 0);
        assert_eq!(single.instrs.last().unwrap(), "Mov 0 4");
        let multiple = parse_body(code, true, false, 2, false).unwrap();
        assert_eq!(multiple.rets, [20]);
        assert_eq!(multiple.v, 4);
        assert_eq!(multiple.instrs.last().unwrap(), "Branch 4");
        let direct = parse_body("Cons Ret (Nil)", true, false, 1, false).unwrap();
        assert!(direct.rets.is_empty() && direct.instrs.is_empty() && direct.v == 0);
    }
    #[test]
    fn call_can_return_in_place_in_an_outline() {
        let code = "Cons (Subsp 96) (Cons (Strx 29 0) (Cons (Strx 30 8) (Cons (Adr 29 24) (Cons (Blr 29) (Cons (Ldrx 29 0) (Cons (Ldrx 30 8) (Cons (Addsp 96) (Cons Ret (Nil)))))))))";
        let body = parse_body(code, false, true, 1, false).unwrap();
        assert_eq!(body.v, 0);
        assert_eq!(body.instrs, ["Blr 29"]);
        assert_eq!(body.calls.len(), 1);
        assert!(parse_body(code, false, false, 1, false).is_err());
        for malformed in ["Ldrx 29 8", "Ldrx 30 0", "Ldrx 29 0 4", "Mov 0 29"] {
            assert!(parse_body(&code.replace("Ldrx 29 0", malformed), false, true, 1, false).is_err());
        }
    }

}
