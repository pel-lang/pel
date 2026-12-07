use crate::syntax::{Expr, ExprKind, FnDef};
use crate::Res;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Job {
    pub name: String,
    pub kind: &'static str,
    pub f: FnDef,
    pub face: String,
    pub shape: String,
    pub body: String,
    pub calls: Vec<String>,
    pub looped: bool,
    pub deps: Vec<PathBuf>,
}

pub struct Report {
    pub name: String,
    pub pinned: Vec<(String, String)>,
    pub missing: Vec<String>,
    pub row: [Option<bool>; 6],
    pub secs: f64,
}

struct Claim {
    name: String,
    stmt: String,
    proof: String,
}

fn show(e: &Expr) -> Option<String> {
    Some(match &e.kind {
        ExprKind::Num(n) => n.to_string(),
        ExprKind::Var(x) => x.clone(),
        ExprKind::Len(s) => format!("{}.len()", show(s)?),
        ExprKind::Bin(op @ ("+" | "-" | "*" | "/" | "%"), a, b) => format!("({} {op} {})", show(a)?, show(b)?),
        _ => return None,
    })
}

pub fn clause(f: &FnDef) -> Option<String> {
    if f.free.is_empty() {
        return None;
    }
    let parts: Vec<String> = f
        .free
        .iter()
        .map(|(n, e)| match e {
            Some(e) => format!("{n}[{}..]", show(e).unwrap_or_else(|| "?".into())),
            None => n.clone(),
        })
        .collect();
    Some(format!("free {}", parts.join(", ")))
}

fn lower(e: &Expr, result: Option<&str>, ins: &[(String, String)]) -> Option<String> {
    Some(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => n.to_string(),
        ExprKind::Var(x) if Some(x.as_str()) == result => format!("v_{x}_a"),
        ExprKind::Var(x) if ins.iter().any(|a| a.0 == format!("v_{x}")) => format!("v_{x}"),
        ExprKind::Len(s) => match &s.kind {
            ExprKind::Var(x) if ins.iter().any(|a| a.0 == format!("s_{x}")) => format!("sq_len s_{x}"),
            _ => return None,
        },
        ExprKind::Bin(op @ ("+" | "*"), a, b) => format!("({} {op} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        ExprKind::Bin("-", a, b) => format!("(DIFF {} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        ExprKind::Bin("/", a, b) => format!("(DIV {} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        _ => return None,
    })
}

fn statement(text: &str, name: &str) -> Option<String> {
    let head = format!("theorem {name}:");
    let at = text.find(&head)?;
    let rest = &text[at + head.len()..];
    let end = rest.find("\nproof")?;
    Some(rest[..end].split_whitespace().collect::<Vec<_>>().join(" "))
}

fn terms(s: &str) -> Vec<String> {
    let (mut out, mut depth, mut cur) = (vec![], 0i32, String::new());
    for c in s.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if c.is_whitespace() && depth == 0 {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn subst(s: &str, var: &str, val: &str) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'';
    let (mut out, mut cur) = (String::new(), String::new());
    for c in s.chars().chain(std::iter::once(' ')) {
        if word(c) {
            cur.push(c);
            continue;
        }
        out += if cur == var { val } else { &cur };
        cur.clear();
        out.push(c);
    }
    out.pop();
    out
}

fn sum(x: &str) -> Option<u64> {
    let clean: String = x.chars().filter(|c| *c != '(' && *c != ')').collect();
    let mut total = 0u64;
    for p in clean.split('+') {
        match p.trim() {
            "n" => {}
            t => total += t.parse::<u64>().ok()?,
        }
    }
    Some(total)
}

fn stack(j: &Job, totals: &HashMap<String, Result<u64, String>>) -> Result<(u64, u64, Claim), String> {
    if j.kind == "trust fn" {
        return Err("a trust fn: its contract is assumed, nothing about its code is proved".into());
    }
    if j.looped {
        return Err("part of a recursion: no theorem bounds the depth of the calls".into());
    }
    let n = &j.name;
    let stmt = statement(&j.body, &format!("pel_{n}_accepted")).ok_or(format!("no pel_{n}_accepted"))?;
    let dot = stmt.find('.').ok_or("no binder")?;
    let binder: Vec<&str> = stmt[..dot].trim_start_matches('!').split_whitespace().filter(|v| *v != "n").collect();
    let rest = &stmt[dot + 1..];
    let cut = rest.rfind("==>").ok_or("no premise")?;
    let (pre, concl) = (rest[..cut].trim(), rest[cut + 3..].trim());
    let body = concl.strip_prefix("meets2 ").ok_or("the accepted theorem is not a meets2")?;
    let t = terms(body);
    if t.len() < 4 {
        return Err("the accepted theorem has an unexpected form".into());
    }
    let own = sum(&t[2]).ok_or(format!("the stack term {} is not n plus numbers", t[2]))?;
    let mut below = 0;
    for c in &j.calls {
        match totals.get(c) {
            Some(Ok(v)) => below = below.max(*v),
            Some(Err(_)) => return Err(format!("calls {c}, whose stack is not bounded")),
            None => return Err(format!("calls {c}, which has no stack fact")),
        }
    }
    let total = own + below;
    let nc = below.to_string();
    let x = subst(&t[2], "n", &nc);
    let tail = t[3..].join(" ");
    let at = format!("meets2 {} {} {x} {tail}", t[0], subst(&t[1], "n", &nc));
    let fin = format!("meets2 {} {} {total} {tail}", t[0], subst(&t[1], "n", &nc));
    let claim_stmt = format!("!{}. {} ==>\n  {fin}", binder.join(" "), subst(pre, "n", &nc));
    let proof = match x == total.to_string() {
        true => format!("  intro; apply pel_{n}_accepted >> {{ assumption | arith }}"),
        false => format!("  intro\n  have last \"{at}\" {{ apply pel_{n}_accepted >> {{ assumption | arith }} }}\n  have depth \"{x} = {total}\" {{ simp }}\n  unfold_at last [depth]; assumption"),
    };
    Ok((own, total, Claim { name: format!("pel_{n}_stack"), stmt: claim_stmt, proof }))
}

struct Unique {
    owner: Option<String>,
    level: &'static str,
    claim: Claim,
}

fn uniques(j: &Job) -> Res<Vec<Unique>> {
    let name = &j.name;
    let v = match j.shape.contains(&format!("define pel_{name}_vensures ")) {
        true => "v",
        false => "",
    };
    let src = if v.is_empty() { &j.face } else { &j.shape };
    let Some(ens) = crate::project::arguments(src, &format!("pel_{name}_{v}ensures")) else { return Ok(vec![]) };
    let req = crate::project::arguments(src, &format!("pel_{name}_{v}requires"));
    let rname = j.f.result.as_ref().map(|r| r.0.clone());
    let result = match ens.iter().any(|a| Some(a.0.clone()) == rname.as_ref().map(|r| format!("w_{r}"))) {
        true => rname.as_ref().map(|r| format!("w_{r}")),
        false => rname.as_ref().map(|r| format!("v_{r}")).filter(|r| ens.iter().any(|a| a.0 == *r)),
    };
    let is_out = |n: &str| n.starts_with("t_") || n.starts_with("w_") || n == "v_pel__r" || Some(n) == result.as_deref();
    let ins: Vec<(String, String)> = ens.iter().filter(|a| !is_out(&a.0)).cloned().collect();
    let outs: Vec<(String, String)> = ens.iter().filter(|a| is_out(&a.0)).cloned().collect();
    for (x, _) in &j.f.free {
        if Some(x) != rname.as_ref() && !outs.iter().any(|o| o.0 == format!("t_{x}") || o.0 == format!("w_{x}")) {
            return Err(format!("`free {x}`: {x} is not the result of {name} nor a slice it writes"));
        }
    }
    let mut binders: Vec<String> = ins.iter().map(|(n, t)| format!("({n}:{t})")).collect();
    for side in ["a", "b"] {
        binders.extend(outs.iter().map(|(n, t)| format!("({n}_{side}:{t})")));
    }
    let call = |side: &str| -> String {
        let args: Vec<String> = ens.iter().map(|(n, _)| if is_out(n) { format!("{n}_{side}") } else { n.clone() }).collect();
        format!("pel_{name}_{v}ensures {}", args.join(" "))
    };
    let mut hyps = vec![];
    let mut defs = vec![format!("pel_{name}_{v}ensures_def")];
    if let Some(req) = &req {
        let args: Vec<String> = req.iter().map(|a| a.0.clone()).collect();
        hyps.push(format!("pel_{name}_{v}requires {}", args.join(" ")));
        defs.push(format!("pel_{name}_{v}requires_def"));
    }
    hyps.push(call("a"));
    hyps.push(call("b"));
    let ones = "intro1; ".repeat(binders.len());
    let roles: String = (0..hyps.len()).map(|i| format!("intro_role f{i}; ")).collect();
    let proof = format!("  {{ {{ unfold [{d}]; {ones}{roles}each f; intro; close }} | {{ unfold [{d}]; intro; close }} }}", d = defs.join(", "));
    let make = |thm: String, goal: String| Claim { name: thm, stmt: format!("!{}.\n  {} ==>\n  {goal}", binders.join(" "), hyps.join(" ==>\n  ")), proof: proof.clone() };
    let mut out = vec![];
    for o in &outs {
        if o.0 == "v_pel__r" {
            continue;
        }
        if o.1 != "seq" {
            let goal = format!("{n}_a = {n}_b", n = o.0);
            let owner = match Some(&o.0) == result.as_ref() {
                true => None,
                false => o.0.strip_prefix("t_").or(o.0.strip_prefix("w_")).map(|s| s.to_string()),
            };
            let thm = match &owner {
                None => format!("pel_{name}_unique"),
                Some(x) => format!("pel_{name}_unique_{x}"),
            };
            out.push(Unique { owner, level: "all", claim: make(thm, goal) });
            continue;
        }
        let x = o.0.trim_start_matches("t_").to_string();
        if !ins.iter().any(|a| a.0 == format!("s_{x}")) {
            continue;
        }
        let below = |bound: &str| format!("(!i. i < {bound} ==> sq_at {n}_a i = sq_at {n}_b i)", n = o.0);
        out.push(Unique { owner: Some(x.clone()), level: "all", claim: make(format!("pel_{name}_unique_{x}"), below(&format!("sq_len s_{x}"))) });
        if let Some(r) = result.as_ref().filter(|r| r.starts_with("v_") && outs.iter().any(|o| o.0 == **r && o.1 != "seq")) {
            out.push(Unique { owner: Some(x.clone()), level: "result", claim: make(format!("pel_{name}_unique_{x}_below"), below(&format!("{r}_a"))) });
        }
        for (fx, e) in &j.f.free {
            if *fx != x {
                continue;
            }
            if let Some(e) = e {
                let bound = lower(e, rname.as_deref(), &ins).ok_or(format!("`free {x}[..]`: the start may use numbers, number parameters, lengths and the result only"))?;
                out.push(Unique { owner: Some(x.clone()), level: "free", claim: make(format!("pel_{name}_unique_{x}_kept"), below(&bound)) });
            }
        }
    }
    Ok(out)
}

fn prove(exe: &Path, out: &Path, name: &str, deps: &[PathBuf], mut claims: Vec<Claim>) -> (Vec<String>, HashMap<String, String>) {
    let mut failed: HashMap<String, String> = HashMap::new();
    let thy = out.join(format!("{name}_facts.thy"));
    let lib = out.join(format!("{name}_facts.lib"));
    let proof = out.join(format!("{name}_facts.holproof"));
    let mut alone = false;
    loop {
        if claims.is_empty() {
            let _ = std::fs::remove_file(&thy);
            let _ = std::fs::remove_file(&lib);
            let _ = std::fs::remove_file(&proof);
            return (vec![], failed);
        }
        let take = if alone { 1 } else { claims.len() };
        let mut text = String::new();
        let mut starts = vec![];
        for c in &claims[..take] {
            starts.push(text.matches('\n').count() + 1);
            text += &format!("theorem {}: {}\nproof\n{}\nqed\n\n", c.name, c.stmt, c.proof);
        }
        if std::fs::write(&thy, &text).is_err() {
            return (vec![], failed);
        }
        let mut cmd = Command::new(exe);
        for d in deps {
            cmd.arg("--use").arg(d);
        }
        cmd.arg("--save").arg(&lib).arg(&thy).arg("--export").arg(&proof);
        cmd.env("PEL_GIVEN_CHECK", "1");
        cmd.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::piped());
        let Ok(mut child) = cmd.spawn() else { return (vec![], failed) };
        let mut err = String::new();
        let mut pipe = child.stderr.take();
        let reader = std::thread::spawn(move || {
            let mut s = String::new();
            if let Some(p) = pipe.as_mut() {
                use std::io::Read;
                let _ = p.read_to_string(&mut s);
            }
            s
        });
        let start = std::time::Instant::now();
        let done = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Some(status),
                Ok(None) if start.elapsed().as_secs() >= 120 => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(10)),
                Err(_) => break None,
            }
        };
        err += &reader.join().unwrap_or_default();
        match done {
            Some(s) if s.success() && take == claims.len() => return (claims.iter().map(|c| c.name.clone()).collect(), failed),
            Some(s) if s.success() => {
                alone = true;
                let c = claims.remove(0);
                claims.push(c);
                continue;
            }
            None if take > 1 => {
                alone = true;
                continue;
            }
            None => {
                let c = claims.remove(0);
                failed.insert(c.name, "out of time (120 s)".into());
                continue;
            }
            Some(_) => {}
        }
        let line: usize = err.split(": line ").nth(1).and_then(|r| r.split(':').next()).and_then(|n| n.trim().parse().ok()).unwrap_or(1);
        let at = starts.iter().rposition(|s| *s <= line).unwrap_or(0);
        let why = err.lines().next().unwrap_or("failed").to_string();
        let why = match why.find(&format!("{}: ", claims[at].name)) {
            Some(i) => why[i + claims[at].name.len() + 2..].to_string(),
            None => why,
        };
        let why = match why.strip_prefix("line ").and_then(|r| r.split_once(": ")) {
            Some((n, r)) if n.chars().all(|c| c.is_ascii_digit()) => r.to_string(),
            _ => why,
        };
        let why = why.replace("close: close: ", "close: ");
        let why = match why.trim_end().ends_with("false when") {
            true => format!("{}: close found no values; the goal is outside what it decides", why.trim_end().trim_end_matches("false when").trim_end().trim_end_matches(':')),
            false => why,
        };
        let c = claims.remove(at);
        failed.insert(c.name, why.chars().take(300).collect());
    }
}

fn json_list(items: &[String]) -> String {
    format!("[{}]", items.join(", "))
}

pub fn run(exe: &Path, out: &Path, jobs: &[Job]) -> Res<Vec<Report>> {
    let mut totals: HashMap<String, Result<u64, String>> = HashMap::new();
    let mut reports = vec![];
    let mut pending: Vec<&Job> = jobs.iter().collect();
    let mut sorted: Vec<&Job> = vec![];
    while !pending.is_empty() {
        let at = pending.iter().position(|j| j.calls.iter().all(|c| sorted.iter().any(|s| s.name == *c) || !jobs.iter().any(|x| x.name == *c) || *c == j.name)).unwrap_or(0);
        sorted.push(pending.remove(at));
    }
    for j in sorted {
        let start = std::time::Instant::now();
        let n = &j.name;
        let mut claims = vec![];
        let st = stack(j, &totals);
        if let Ok((_, _, c)) = &st {
            claims.push(Claim { name: c.name.clone(), stmt: c.stmt.clone(), proof: c.proof.clone() });
        }
        let within = statement(&j.body, &format!("pel_{n}_within"));
        if let Some(s) = &within {
            claims.push(Claim { name: format!("pel_{n}_steps_at_most"), stmt: s.clone(), proof: format!("  intro; apply pel_{n}_within >> assumption") });
        }
        let us = match j.kind {
            "trust fn" => vec![],
            _ => uniques(j).map_err(|e| format!("{}: {e}", j.f.name))?,
        };
        for u in &us {
            claims.push(Claim { name: u.claim.name.clone(), stmt: u.claim.stmt.clone(), proof: u.claim.proof.clone() });
        }
        let stmts: HashMap<String, String> = claims.iter().map(|c| (c.name.clone(), c.stmt.split_whitespace().collect::<Vec<_>>().join(" "))).collect();
        let (proved, failed) = prove(exe, out, n, &j.deps, claims);
        let ok = |t: &str| proved.iter().any(|p| p == t);
        let mut pinned: Vec<(String, String)> = vec![];
        let mut missing = vec![];
        let mut fields = vec![format!("\"function\": {}", crate::project::quoted(n)), format!("\"kind\": {}", crate::project::quoted(j.kind))];
        fields.push(format!("\"face\": {}", crate::project::quoted(&hash(&j.face))));
        let rname = j.f.result.as_ref().map(|r| r.0.clone());
        let freed = |x: &str| j.f.free.iter().any(|(f, e)| f == x && e.is_none());
        let mut result_fixed = None;
        if j.kind != "trust fn" {
            if let Some(u) = us.iter().find(|u| u.owner.is_none()) {
                let fixed = ok(&u.claim.name);
                result_fixed = Some(fixed);
                let why = failed.get(&u.claim.name).cloned().unwrap_or_default();
                fields.push(format!(
                    "\"result\": {{\"name\": {}, \"fixed\": {fixed}, \"theorem\": {}, \"free\": {}, \"reason\": {}}}",
                    crate::project::quoted(rname.as_deref().unwrap_or("")),
                    if fixed { crate::project::quoted(&u.claim.name) } else { "null".into() },
                    rname.as_deref().is_some_and(freed),
                    crate::project::quoted(&why)
                ));
                pinned.push((
                    format!("{n}.exact.result"),
                    match fixed {
                        true => format!("exact ({}: {})", u.claim.name, stmts[&u.claim.name]),
                        false => "not shown".into(),
                    },
                ));
                if !fixed && !rname.as_deref().is_some_and(freed) {
                    missing.push(format!(
                        "{n}: the result {} is not fixed by the contract ({}); say in ensures what it is, or mark it: free {}",
                        rname.clone().unwrap_or_default(),
                        why,
                        rname.clone().unwrap_or_default()
                    ));
                }
            }
        }
        let mut owners: Vec<String> = vec![];
        for u in &us {
            if let Some(x) = &u.owner {
                if !owners.contains(x) {
                    owners.push(x.clone());
                }
            }
        }
        let mut bytes = vec![];
        let mut bytes_fixed = None;
        for x in &owners {
            let get = |lv: &str| us.iter().find(|u| u.owner.as_deref() == Some(x.as_str()) && u.level == lv);
            let all = get("all").is_some_and(|u| ok(&u.claim.name));
            let below = get("result").is_some_and(|u| ok(&u.claim.name));
            let kept = get("free").is_some_and(|u| ok(&u.claim.name));
            let mark = j.f.free.iter().find(|(f, _)| f == x).map(|(_, e)| e.as_ref().and_then(show).map(|s| format!("{x}[{s}..]")).unwrap_or_else(|| x.clone()));
            let why = get("all").and_then(|u| failed.get(&u.claim.name)).cloned().unwrap_or_default();
            let (level, thm) = match (all, kept, below) {
                (true, _, _) => ("all", get("all").map(|u| u.claim.name.clone())),
                (_, true, _) => ("below the free mark", get("free").map(|u| u.claim.name.clone())),
                (_, _, true) => ("below the result", get("result").map(|u| u.claim.name.clone())),
                _ => ("none shown", None),
            };
            bytes.push(format!(
                "{{\"owner\": {}, \"fixed\": {}, \"theorem\": {}, \"free\": {}, \"reason\": {}}}",
                crate::project::quoted(x),
                crate::project::quoted(level),
                thm.as_deref().map(crate::project::quoted).unwrap_or("null".into()),
                mark.as_deref().map(crate::project::quoted).unwrap_or("null".into()),
                crate::project::quoted(&why)
            ));
            pinned.push((
                format!("{n}.exact.{x}"),
                match &thm {
                    Some(t) => format!("{level} ({t}: {})", stmts[t]),
                    None => "not shown".into(),
                },
            ));
            let fine = all || freed(x) || kept;
            bytes_fixed = Some(bytes_fixed.unwrap_or(true) && all);
            if !fine {
                let r = rname.clone().unwrap_or_default();
                missing.push(match below {
                    true => format!("{n}: {x}[i] may hold any value when i >= {r} (only {x}[0..{r}] is fixed; {why}); add `forall j in {r}..{x}.len(): {x}[j] == old({x})[j]` or mark it: free {x}[{r}..]"),
                    false => format!("{n}: no byte of {x} is shown fixed by the contract ({why}); say what {x} holds, or mark it: free {x}"),
                });
            }
        }
        fields.push(format!("\"bytes\": {}", json_list(&bytes)));
        let (stack_text, stack_n) = match &st {
            Ok((own, total, c)) if ok(&c.name) => {
                fields.push(format!("\"stack\": {{\"own\": {own}, \"total\": {total}, \"theorem\": {}}}", crate::project::quoted(&c.name)));
                totals.insert(n.clone(), Ok(*total));
                (format!("stack <= {total} ({}: {})", c.name, stmts[&c.name]), Some(*total))
            }
            other => {
                let why = match other {
                    Ok((_, _, c)) => format!("the stack theorem did not pass: {}", failed.get(&c.name).cloned().unwrap_or_default()),
                    Err(e) => e.clone(),
                };
                fields.push(format!("\"stack\": {{\"total\": null, \"reason\": {}}}", crate::project::quoted(&why)));
                totals.insert(n.clone(), Err(why.clone()));
                (format!("unbounded ({why})"), None)
            }
        };
        pinned.push((format!("{n}.proved.stack"), stack_text));
        let writes = match owners.is_empty() {
            true => "nothing".to_string(),
            false => owners.join(", "),
        };
        let foot = match stack_n {
            Some(t) => format!("writes {writes}; stack <= {t}"),
            None => format!("writes {writes}; stack unbounded"),
        };
        fields.push(format!(
            "\"footprint\": {{\"allowed\": {}, \"code\": {}, \"stack\": {}, \"note\": \"the code's writes are proved inside the owners the contract allows; no theorem narrows them further, so the footprint inside an owner is pinned only through the bytes the contract fixes\"}}",
            json_list(&owners.iter().map(|o| crate::project::quoted(o)).collect::<Vec<_>>()),
            json_list(&owners.iter().map(|o| crate::project::quoted(o)).collect::<Vec<_>>()),
            stack_n.map(|t| t.to_string()).unwrap_or("null".into())
        ));
        pinned.push((format!("{n}.proved.footprint"), foot));
        let steps_ok = within.is_some() && ok(&format!("pel_{n}_steps_at_most"));
        let steps_text = match (&within, steps_ok) {
            (Some(s), true) => {
                let b = s.split("meets_in (\\r. ").nth(1).map(|r| {
                    let mut depth = 1i32;
                    r.chars().take_while(|c| {
                        match c {
                            '(' => depth += 1,
                            ')' => depth -= 1,
                            _ => {}
                        }
                        depth > 0
                    })
                    .collect::<String>()
                });
                let b = b.unwrap_or_default();
                fields.push(format!("\"steps\": {{\"bound\": {}, \"theorem\": \"pel_{n}_steps_at_most\"}}", crate::project::quoted(&b)));
                format!("steps <= {b} (pel_{n}_steps_at_most: {})", stmts[&format!("pel_{n}_steps_at_most")])
            }
            _ => {
                let why = match (j.kind, &within, j.calls.is_empty()) {
                    ("trust fn", _, _) => "a trust fn: nothing about its code is proved".to_string(),
                    (_, Some(_), _) => format!("the steps theorem did not pass: {}", failed.get(&format!("pel_{n}_steps_at_most")).cloned().unwrap_or_default()),
                    ("given fn", None, true) => "given without a `within` clause: the producer proved no bound".to_string(),
                    ("given fn", None, false) => "given and calls others: `within` is not yet for a function that calls".to_string(),
                    _ => "compiled: the generator writes no counted proof (`within` is for given functions only)".to_string(),
                };
                fields.push(format!("\"steps\": {{\"bound\": null, \"reason\": {}}}", crate::project::quoted(&why)));
                format!("unbounded ({why})")
            }
        };
        pinned.push((format!("{n}.proved.steps"), steps_text));
        let events = match &j.f.reads {
            Some((k, b)) => format!(
                "{{\"clause\": {}, \"exact\": false, \"note\": \"the clause bounds the reads from above only; it has no exact form\"}}",
                crate::project::quoted(&format!("reads at most {} times, at most {} bytes", show(k).unwrap_or_default(), show(b).unwrap_or_default()))
            ),
            None => "{\"clause\": null, \"exact\": true, \"note\": \"reads nothing\"}".to_string(),
        };
        fields.push(format!("\"events\": {events}"));
        if let Some(c) = clause(&j.f) {
            fields.push(format!("\"marked\": {}", crate::project::quoted(&c)));
        }
        fields.push(format!("\"exact_mode\": {}", json_list(&missing.iter().map(|m| crate::project::quoted(m)).collect::<Vec<_>>())));
        fields.push(format!("\"pinned\": {}", json_list(&pinned.iter().map(|(k, t)| format!("{{\"key\": {}, \"text\": {}}}", crate::project::quoted(k), crate::project::quoted(t))).collect::<Vec<_>>())));
        let secs = start.elapsed().as_secs_f64();
        fields.push(format!("\"seconds\": {secs:.2}"));
        let path = out.join(format!("{n}.freedom.json"));
        std::fs::write(&path, format!("{{\n  {}\n}}\n", fields.join(",\n  "))).map_err(|e| format!("{}: {e}", path.display()))?;
        let row = [result_fixed, bytes_fixed, Some(stack_n.is_some()), Some(stack_n.is_some()), Some(steps_ok), j.f.reads.as_ref().map(|_| false)];
        reports.push(Report { name: n.clone(), pinned, missing, row, secs });
    }
    Ok(reports)
}

fn hash(text: &str) -> String {
    crate::exe::sha256(text.as_bytes()).iter().map(|x| format!("{x:02x}")).collect()
}

pub fn table(reports: &[Report]) -> String {
    let mark = |b: Option<bool>| match b {
        Some(true) => "yes",
        Some(false) => "no",
        None => "-",
    };
    let mut out = String::from("  freedom: function, result fixed, bytes fixed, footprint pinned, stack bounded, steps bounded, reads exact\n");
    for r in reports {
        out += &format!(
            "  freedom: {}: {} {} {} {} {} {} ({:.1} s)\n",
            r.name,
            mark(r.row[0]),
            mark(r.row[1]),
            mark(r.row[2]),
            mark(r.row[3]),
            mark(r.row[4]),
            mark(r.row[5]),
            r.secs
        );
    }
    out
}

pub fn saved(out: &Path, name: &str, face: &str) -> Option<Vec<(String, String)>> {
    let text = std::fs::read_to_string(out.join(format!("{name}.freedom.json"))).ok()?;
    let face_at = text.find("\"face\": \"")? + 9;
    if text[face_at..].split('"').next()? != hash(face) {
        return None;
    }
    let at = text.find("\"pinned\": [")? + 11;
    let mut out = vec![];
    let mut rest = &text[at..];
    while let Some(k) = rest.find("{\"key\": ") {
        rest = &rest[k + 8..];
        let (key, r) = unquote(rest)?;
        let r = r.strip_prefix(", \"text\": ")?;
        let (t, r) = unquote(r)?;
        out.push((key, t));
        rest = r;
    }
    Some(out)
}

fn unquote(s: &str) -> Option<(String, &str)> {
    let s = s.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = s.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '"' => return Some((out, &s[i + 1..])),
            '\\' => match chars.next()?.1 {
                'n' => out.push('\n'),
                't' => out.push('\t'),
                'u' => {
                    let h: String = (0..4).filter_map(|_| chars.next().map(|x| x.1)).collect();
                    out.push(char::from_u32(u32::from_str_radix(&h, 16).ok()?)?);
                }
                c => out.push(c),
            },
            c => out.push(c),
        }
    }
    None
}

#[derive(PartialEq)]
enum Change {
    Same,
    Better,
    Worse,
}

fn level(t: &str) -> u32 {
    match t {
        t if t.starts_with("all") || t.starts_with("exact") => 3,
        t if t.starts_with("below the free mark") => 2,
        t if t.starts_with("below the result") => 2,
        _ => 0,
    }
}

fn number(t: &str, head: &str) -> Option<u64> {
    t.split(head).nth(1)?.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

fn compare(key: &str, old: &str, new: &str, leq: &dyn Fn(&str, &str) -> bool) -> Change {
    if old == new {
        return Change::Same;
    }
    let part = key.splitn(2, '.').nth(1).unwrap_or("");
    let by = |o: Option<u64>, n: Option<u64>| match (o, n) {
        (_, None) if o.is_some() => Change::Worse,
        (None, _) => Change::Better,
        (Some(a), Some(b)) if b <= a => Change::Better,
        _ => Change::Worse,
    };
    match part {
        "proved.stack" => by(number(old, "stack <= "), number(new, "stack <= ")),
        "proved.footprint" => {
            let owners = |t: &str| t.strip_prefix("writes ").and_then(|r| r.split(';').next()).map(|s| s.split(", ").map(|x| x.to_string()).collect::<Vec<_>>()).unwrap_or_default();
            let (a, b) = (owners(old), owners(new));
            match b.iter().all(|x| a.contains(x) || x == "nothing") {
                false => Change::Worse,
                true => by(number(old, "stack <= "), number(new, "stack <= ")),
            }
        }
        "proved.steps" => {
            let bound = |t: &str| t.strip_prefix("steps <= ").map(|r| r.split(" (pel_").next().unwrap_or("").to_string());
            match (bound(old), bound(new)) {
                (_, None) => Change::Worse,
                (None, Some(_)) => Change::Better,
                (Some(a), Some(b)) if leq(&b, &a) => Change::Better,
                _ => Change::Worse,
            }
        }
        _ => match level(new).cmp(&level(old)) {
            std::cmp::Ordering::Greater => Change::Better,
            std::cmp::Ordering::Less => Change::Worse,
            std::cmp::Ordering::Equal if level(new) == 0 => Change::Same,
            std::cmp::Ordering::Equal => Change::Better,
        },
    }
}

fn good(key: &str, t: &str) -> bool {
    match key.splitn(2, '.').nth(1).unwrap_or("") {
        "proved.stack" | "proved.steps" => !t.starts_with("unbounded"),
        "proved.footprint" => !t.ends_with("unbounded"),
        _ => level(t) > 0,
    }
}

pub fn pin(root: &Path, exe: &Path, out: &Path, reports: &[Report], deps: &HashMap<String, Vec<PathBuf>>) -> Res<Vec<String>> {
    let Some(old) = crate::approve::pinned(root)? else { return Ok(vec![]) };
    let mut problems = vec![];
    let mut notes = vec![];
    let mut better: Vec<(String, String)> = vec![];
    for r in reports {
        let uses = deps.get(&r.name).cloned().unwrap_or_default();
        let leq = |a: &str, b: &str| -> bool {
            let thy = out.join(format!("{}_steps_leq.thy", r.name));
            let text = format!("theorem steps_leq: !(r:num -> num). {a} <= {b}\nproof\n  {{ arith | {{ intro1; arith }} | {{ intro1; simp []; arith }} }}\nqed\n");
            if std::fs::write(&thy, text).is_err() {
                return false;
            }
            let mut cmd = Command::new(exe);
            for d in &uses {
                cmd.arg("--use").arg(d);
            }
            cmd.arg("--save").arg(out.join("steps_leq.lib")).arg(&thy).arg("--export").arg(out.join("steps_leq.holproof"));
            cmd.env("PEL_GIVEN_CHECK", "1").stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null());
            let fine = cmd.status().is_ok_and(|s| s.success());
            let _ = std::fs::remove_file(out.join("steps_leq.lib"));
            let _ = std::fs::remove_file(out.join("steps_leq.holproof"));
            fine
        };
        for (k, t) in &r.pinned {
            match old.iter().find(|o| o.0 == *k) {
                None if good(k, t) => {
                    notes.push(format!("pinned: {k}: {}", short(t)));
                    better.push((k.clone(), t.clone()));
                }
                None => problems.push(format!("{k} is {} and not approved yet", short(t))),
                Some((_, _, None)) => problems.push(format!("{k}: {} does not agree with {} (now: {})", crate::approve::TEXT, crate::approve::LOCK, short(t))),
                Some((_, _, Some(o))) => match compare(k, o, t, &leq) {
                    Change::Same => {}
                    Change::Better => {
                        notes.push(format!("better: {k}: {} (was {})", short(t), short(o)));
                        better.push((k.clone(), t.clone()));
                    }
                    Change::Worse => problems.push(format!("{k} got worse: {} (approved: {})", short(t), short(o))),
                },
            }
        }
    }
    if !problems.is_empty() {
        return Err(format!(
            "the proved facts are worse than {}:\n  {}\n  hint: read the change, then run `pel approve {}`",
            root.join(crate::approve::LOCK).display(),
            problems.join("\n  "),
            root.display()
        ));
    }
    if !better.is_empty() {
        crate::approve::set(root, &better)?;
        notes.push(format!("{} updated ({} facts)", crate::approve::LOCK, better.len()));
    }
    Ok(notes)
}

fn short(t: &str) -> String {
    t.split(" (pel_").next().unwrap_or(t).to_string()
}

pub fn exact_mode(root: &Path) -> bool {
    if std::env::var("PEL_EXACT").is_ok_and(|v| v == "1") {
        return true;
    }
    std::fs::read_to_string(root.join("pel.toml")).is_ok_and(|t| {
        t.lines().any(|l| {
            let w: Vec<&str> = l.split('=').map(|s| s.trim()).collect();
            w.len() == 2 && w[0] == "exact" && w[1] == "true"
        })
    })
}
