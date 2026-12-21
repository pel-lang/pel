use crate::syntax::{Expr, ExprKind, FnDef};
use crate::Res;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

pub struct Job {
    pub name: String,
    pub file: String,
    pub kind: &'static str,
    pub f: FnDef,
    pub face: String,
    pub reqdefs: String,
    pub relations: Vec<Relation>,
    pub shape: String,
    pub registers: bool,
    pub body: String,
    pub calls: Vec<String>,
    pub looped: bool,
    pub deps: Vec<PathBuf>,
    pub code: String,
}

pub struct Report {
    pub name: String,
    pub changed: Vec<String>,
    pub stack: Option<u64>,
    pub steps: Option<String>,
    pub counted: Option<String>,
    pub free: Option<String>,
    pub spare: Option<String>,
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
        ExprKind::Index(a, i) if matches!(&a.kind, ExprKind::Var(x) if crate::syntax::descriptor::header(x).is_some()) => {
            format!("{}[{}]", show(a)?, show(i)?)
        }
        ExprKind::Bin(op @ ("+" | "-" | "*" | "/" | "%"), a, b) => format!("({} {op} {})", show(a)?, show(b)?),
        _ => return None,
    })
}

pub fn clause(f: &FnDef) -> Option<String> {
    marks(f, |_| true)
}

fn spare(mark: &(String, Option<Expr>)) -> bool {
    crate::syntax::own::spare(&mark.0, mark.1.as_ref())
        || mark.1.as_ref().and_then(|e| crate::syntax::descriptor::spare(&mark.0, e)).is_some()
}

fn marks(f: &FnDef, keep: impl Fn(&(String, Option<Expr>)) -> bool) -> Option<String> {
    let parts: Vec<String> = f
        .free
        .iter()
        .filter(|m| keep(m))
        .map(|(n, e)| match e {
            Some(e) => format!("{n}[{}..]", show(e).unwrap_or_else(|| "?".into())),
            None => n.clone(),
        })
        .collect();
    if parts.is_empty() {
        return None;
    }
    Some(format!("free {}", parts.join(", ")))
}

fn lower(e: &Expr, result: Option<&str>, ins: &[(String, String)]) -> Option<String> {
    Some(match &e.kind {
        ExprKind::Num(n) if *n >= 0 => n.to_string(),
        ExprKind::Var(x) if Some(x.as_str()) == result => format!("v_{x}_a"),
        ExprKind::Var(x) if ins.iter().any(|a| a.0 == format!("v_{x}")) => format!("v_{x}"),
        ExprKind::Cast(value, ty) if ty == "usize" && matches!(&value.kind, ExprKind::Index(a, _) if matches!(&a.kind, ExprKind::Var(x) if x == crate::project::ARGUMENT_WORDS)) => lower(value, result, ins)?,
        ExprKind::Index(a, i) => match &a.kind {
            ExprKind::Var(x) if x == crate::project::ARGUMENT_WORDS && ins.iter().any(|a| a.0 == format!("s_{x}")) => {
                format!("(sq_at s_{x} {})", lower(i, result, ins)?)
            }
            ExprKind::Old(x) if ins.iter().any(|a| a.0 == format!("s_{x}")) => {
                format!("(sq_at s_{x} {})", lower(i, result, ins)?)
            }
            ExprKind::Call(name, args) if name == "#sub" => {
                let [seq, start, _] = args.as_slice() else { return None };
                let ExprKind::Old(x) = &seq.kind else { return None };
                if !ins.iter().any(|a| a.0 == format!("s_{x}")) {
                    return None;
                }
                let i = lower(i, result, ins)?;
                if matches!(start.kind, ExprKind::Num(0)) {
                    format!("(sq_at s_{x} {i})")
                } else {
                    format!("(sq_at s_{x} ({} + {i}))", lower(start, result, ins)?)
                }
            }
            _ => return None,
        },
        ExprKind::Len(s) => match &s.kind {
            ExprKind::Var(x) if ins.iter().any(|a| a.0 == format!("s_{x}")) => format!("(sq_len s_{x})"),
            _ => return None,
        },
        ExprKind::Bin(op @ ("+" | "*"), a, b) => format!("({} {op} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        ExprKind::Bin("-", a, b) => format!("(DIFF {} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        ExprKind::Bin("/", a, b) => match (&a.kind, &b.kind) {
            (ExprKind::Num(n), ExprKind::Num(d)) if *n >= 0 && *d > 0 => (n / d).to_string(),
            _ => format!("(DIV {} {})", lower(a, result, ins)?, lower(b, result, ins)?),
        },
        ExprKind::Call(f, args) if !f.is_empty() && f.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') => {
            let mut term = format!("(spec_{f}");
            for arg in args {
                term.push(' ');
                match &arg.kind {
                    ExprKind::Old(x) if ins.iter().any(|a| a.0 == format!("s_{x}")) => {
                        term.push_str(&format!("s_{x}"));
                    }
                    _ => term.push_str(&lower(arg, result, ins)?),
                }
            }
            term.push(')');
            term
        }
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

fn group(s: &str) -> Option<&str> {
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(&s[..i + 1]);
        }
    }
    None
}

fn parts(body: &str, t: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    let key = format!("(sq_sub {t} ");
    let mut rest = body;
    while let Some(k) = rest.find(&key) {
        let tail = &rest[k..];
        let found = group(tail).and_then(|g| tail[g.len()..].strip_prefix(" = ").and_then(|r| r.starts_with('(').then_some(r)).and_then(group).map(|e| (g.to_string(), e.to_string())));
        out.extend(found);
        rest = &rest[k + key.len()..];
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
    if j.looped {
        let with: Vec<&str> = j.calls.iter().map(|c| c.as_str()).collect();
        return Err(format!("part of a recursion (calls {}): one call takes at most {own} bytes of its own, but the depth of the calls is not bounded by any theorem: meets2 has no rule that counts nested calls by a decreasing measure", with.join(", ")));
    }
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

fn result_name(j: &Job) -> Option<String> {
    let r = j.f.result.as_ref().map(|r| r.0.clone());
    if r.as_deref() != Some("pel__r") {
        return r;
    }
    let ens = crate::project::arguments(&j.shape, &format!("pel_{}_vensures", j.name)).unwrap_or_default();
    ens.iter().filter_map(|a| a.0.strip_prefix("w_")).find(|x| !ens.iter().any(|b| b.0 == format!("v_{x}"))).map(|x| x.to_string()).or(r)
}

struct Unique {
    owner: Option<String>,
    level: &'static str,
    claim: Claim,
    shown: String,
}

#[derive(Default)]
struct OutputRanges {
    offsets: Vec<String>,
    widths: Vec<String>,
    relative: Vec<String>,
    ends: Vec<String>,
    unchanged: Vec<String>,
    cuts: Vec<String>,
}

fn output_ranges(f: &FnDef, owner: &str, ins: &[(String, String)]) -> OutputRanges {
    fn clauses<'a>(expr: &'a Expr, atoms: &mut Vec<&'a Expr>) {
        match &expr.kind {
            ExprKind::Bin("==>", _, body) => clauses(body, atoms),
            ExprKind::Bin("&&", a, b) => {
                clauses(a, atoms);
                clauses(b, atoms);
            }
            _ => atoms.push(expr),
        }
    }
    let mut ranges = OutputRanges::default();
    let OutputRanges { offsets, widths, relative, ends, unchanged, cuts } = &mut ranges;
    let mut conditions = vec![];
    for e in &f.ensures {
        clauses(e, &mut conditions);
        let ExprKind::Bin("==>", guard, body) = &e.kind else { continue };
        let ExprKind::Bin(op @ ("<" | "<=" | "==" | "!=" | ">=" | ">"), a, b) = &guard.kind else { continue };
        let result = f.result.as_ref().map(|(r, _)| r.as_str());
        let (Some(left), Some(right)) = (lower(a, result, ins), lower(b, result, ins)) else { continue };
        let mut post = vec![];
        clauses(body, &mut post);
        if post.iter().any(|p| matches!(&p.kind, ExprKind::Bin("==", x, y)
            if matches!((&x.kind, &y.kind), (ExprKind::Var(s), ExprKind::Old(t)) if s == owner && t == s))) {
            let guard = match *op {
                "==" => format!("{left} = {right}"),
                "!=" => format!("~({left} = {right})"),
                ">=" => format!("{right} <= {left}"),
                ">" => format!("{right} < {left}"),
                op => format!("{left} {op} {right}"),
            };
            if !unchanged.contains(&guard) {
                unchanged.push(guard);
            }
        }
    }
    let mut starts = vec![];
    let mut stops = vec![];
    for e in conditions {
        let ExprKind::Quant(true, key, lo, hi, prop) = &e.kind else { continue };
        let mut equalities = vec![];
        clauses(prop, &mut equalities);
        for equality in equalities {
            let ExprKind::Bin("==", left, right) = &equality.kind else { continue };
            for read in [left, right] {
                let ExprKind::Index(a, index) = &read.kind else { continue };
                if !matches!(&a.kind, ExprKind::Var(x) if x == owner) {
                    continue;
                }
                if matches!(&index.kind, ExprKind::Var(v) if v == key) {
                    if let Some(start) = lower(lo, None, ins).filter(|s| s != "0") {
                        starts.push(start);
                    }
                    if let Some(stop) = lower(hi, None, ins) {
                        stops.push(stop);
                    }
                }
                let ExprKind::Bin("+", i, j) = &index.kind else { continue };
                for (var, step) in [(i, j), (j, i)] {
                    if matches!(&var.kind, ExprKind::Var(x) if x == key) && !mentions(step, key) {
                        if matches!(&step.kind, ExprKind::Var(name) if f.result.as_ref().is_some_and(|(r, _)| r == name)) {
                            if let Some(n) = lower(hi, None, ins).filter(|n| !widths.contains(n)) {
                                widths.push(n);
                            }
                            crate::value::walk(prop, &mut |expr| {
                                if let ExprKind::Bin("<", j, limit) = &expr.kind {
                                    if matches!(&j.kind, ExprKind::Var(x) if x == key) {
                                        if let Some(n) = lower(limit, None, ins).filter(|n| !widths.contains(n)) {
                                            widths.push(n);
                                        }
                                    }
                                }
                                true
                            });
                        }
                        if let Some((name, _)) = f.result.as_ref().filter(|(r, _)| {
                            matches!(&step.kind, ExprKind::Bin("+" | "-" | "*" | "/", ..)) && mentions(step, r)
                        }) {
                            if let Some(s) = lower(step, Some(name), ins) {
                                let base = subst(&s, &format!("v_{name}_a"), &format!("v_{name}_b"));
                                if !relative.contains(&base) {
                                    relative.push(base);
                                }
                            }
                        }
                        if let Some(s) = lower(step, None, ins).filter(|s| s != "0") {
                            if let Some(width) = lower(hi, None, ins) {
                                let end = format!("({s}) + ({width})");
                                if !ends.contains(&end) {
                                    ends.push(end);
                                }
                            }
                            if !offsets.contains(&s) {
                                offsets.push(s);
                            }
                        }
                    }
                }
            }
        }
    }
    for start in starts {
        if stops.contains(&start) && !cuts.contains(&start) {
            cuts.push(start);
        }
    }
    ranges
}

fn shifted_ranges(bases: &[String], finish: &str) -> String {
    let shifted: String = bases.iter().map(|base| format!("each_at \"DIFF i ({base})\" h; ")).collect();
    let mut compare = format!("{shifted}diffs; {finish}");
    for base in bases.iter().rev().take(3) {
        compare = format!("cases \"({base}) <= i\" >> {{ {compare} }}");
    }
    compare
}

fn update_depends_on(e: &Expr, owner: &str, result: &str) -> bool {
    match &e.kind {
        ExprKind::Bin("==", a, b) => {
            let target = |x: &Expr| matches!(&x.kind, ExprKind::Var(v) if v == owner);
            target(a) && mentions(b, result) || target(b) && mentions(a, result)
        }
        ExprKind::Bin("==>", _, b) => update_depends_on(b, owner, result),
        ExprKind::Bin("&&", a, b) => update_depends_on(a, owner, result) || update_depends_on(b, owner, result),
        _ => false,
    }
}

fn output_cases(f: &FnDef, owner: &str, ins: &[(String, String)]) -> Option<String> {
    let mut points = vec![];
    for e in &f.ensures {
        crate::value::walk(e, &mut |part| {
            if let ExprKind::Index(base, i) = &part.kind {
                if matches!(&base.kind, ExprKind::Var(x) if x == owner) {
                    if let Some(at) = lower(i, None, ins).filter(|s| !points.contains(s)) {
                        points.push(at);
                    }
                }
            }
            true
        });
    }
    let (last, previous) = points.split_last()?;
    let mut cases = String::new();
    for at in previous {
        cases += &format!("cases \"i = {at}\" {{ close }} {{ {{ close | {{ ");
    }
    cases += &format!("cases \"i = {last}\" {{ close }} {{ close }}");
    cases += &" } } }".repeat(previous.len());
    Some(cases)
}

#[derive(Clone)]
enum RelationInput {
    Term(Box<Expr>),
    First,
    Second,
    Parameter(String),
}

pub struct Relation {
    lemma: String,
    inputs: Vec<RelationInput>,
}

pub fn relations(f: &FnDef, scopes: &[&[crate::syntax::Item]]) -> Vec<Relation> {
    let Some((result, _)) = &f.result else { return vec![] };
    let mut matches = vec![];
    for clause in &f.ensures {
        let ExprKind::Call(spec, args) = &clause.kind else { continue };
        for item in scopes.iter().flat_map(|s| s.iter()) {
            let crate::syntax::Item::Fn(proof) = item else { continue };
            if !proof.ghost || proof.trusted || proof.body.is_none() || proof.params.len() != args.len() + 1 {
                continue;
            }
            let [first, second] = proof.requires.as_slice() else { continue };
            let (ExprKind::Call(one, a), ExprKind::Call(two, b)) = (&first.kind, &second.kind) else { continue };
            if one != spec || two != spec || a.len() != args.len() || b.len() != args.len() {
                continue;
            }
            let [goal] = proof.ensures.as_slice() else { continue };
            let ExprKind::Bin("==", left, right) = &goal.kind else { continue };
            let (ExprKind::Var(x), ExprKind::Var(y)) = (&left.kind, &right.kind) else { continue };
            let mut bind = HashMap::new();
            if !args.iter().zip(a).zip(b).all(|((arg, a), b)| {
                let (ExprKind::Var(u), ExprKind::Var(v)) = (&a.kind, &b.kind) else { return false };
                match &arg.kind {
                    ExprKind::Var(name) if name == result => u == x && v == y,
                    ExprKind::Var(name) | ExprKind::Old(name) if u == v && u != x && u != y => {
                        bind.insert(u, RelationInput::Parameter(name.clone())).is_none()
                    }
                    _ if u == v && u != x && u != y && !mentions(arg, result) => {
                        bind.insert(u, RelationInput::Term(Box::new(arg.clone()))).is_none()
                    }
                    _ => false,
                }
            }) {
                continue;
            }
            if x == y || bind.len() + 2 != proof.params.len() || matches.iter().any(|m: &Relation| m.lemma == proof.name) {
                continue;
            }
            let inputs: Option<Vec<_>> = proof.params.iter().map(|(k, _)| match k {
                k if k == x => Some(RelationInput::First),
                k if k == y => Some(RelationInput::Second),
                k => bind.get(k).cloned(),
            }).collect();
            if let Some(inputs) = inputs {
                matches.push(Relation { lemma: proof.name.clone(), inputs });
            }
        }
    }
    matches
}

fn relation_term(e: &Expr, ins: &[(String, String)]) -> Option<String> {
    match &e.kind {
        ExprKind::Call(op, args) if op == "#sub" => {
            let [source, start, end] = args.as_slice() else { return None };
            let seq = relation_term(source, ins)?;
            Some(format!("(sq_sub {seq} {} {})", lower(start, None, ins)?, lower(end, None, ins)?))
        }
        ExprKind::Old(x) if ins.iter().any(|a| a.0 == format!("s_{x}")) => Some(format!("s_{x}")),
        _ => lower(e, None, ins),
    }
}

fn relation_path(rel: &Relation, ins: &[(String, String)], result: &str) -> Option<String> {
    let mut tactic = format!("apply_at lemma_{}", rel.lemma);
    for p in &rel.inputs {
        let name = match p {
            RelationInput::Term(term) => relation_term(term, ins)?,
            RelationInput::First => format!("{result}_a"),
            RelationInput::Second => format!("{result}_b"),
            RelationInput::Parameter(key) => ins.iter().find(|(n, _)| {
                n.strip_prefix("v_") == Some(key) || n.strip_prefix("s_") == Some(key)
            })?.0.clone(),
        };
        tactic += &format!(" \"{name}\"");
    }
    Some(format!("{tactic} >> assumption"))
}

fn uniques(j: &Job, flat: bool) -> Res<Vec<Unique>> {
    let name = &j.name;
    let v = match !flat && j.shape.contains(&format!("define pel_{name}_vensures ")) {
        true => "v",
        false => "",
    };
    let src = if v.is_empty() { &j.face } else { &j.shape };
    let Some(ens) = crate::project::arguments(src, &format!("pel_{name}_{v}ensures")) else { return Ok(vec![]) };
    let req = crate::project::arguments(src, &format!("pel_{name}_{v}requires"));
    let rname = result_name(j);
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
    let mut args = ins.clone();
    for side in ["a", "b"] {
        args.extend(outs.iter().map(|(n, t)| (format!("{n}_{side}"), t.clone())));
    }
    let binders: Vec<String> = args.iter().map(|(n, t)| format!("({n}:{t})")).collect();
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
    let roles: String = (0..hyps.len()).map(|i| format!("intro_open f{i}; ")).collect();
    let split = format!(" | {{ unfold [{}]; intro; auto }}", defs.join(", "));
    let typed = ens.iter().any(|a| a.1.starts_with("spec_"));
    let body = src.split(&format!("define pel_{name}_{v}ensures ")).nth(1).and_then(|r| r.split("\n\n").next()).unwrap_or("");
    let whole = body.contains("= (sq_of ") || body.contains("= (sq_put ") || body.contains("= s_")
        || outs.iter().any(|(n, t)| t == "seq" && body.contains(&format!("({n} = (spec_")));
    let mut guarded = String::new();
    if !j.reqdefs.is_empty() && src.contains("= (sq_put ") {
        guarded = format!(" | {{ unfold [{}{}]; intro; auto }}", defs.join(", "), j.reqdefs);
    }
    if src.contains("==> (!") {
        let mut more = defs.clone();
        more.extend(src.lines().filter_map(|line| {
            let spec = line.strip_prefix("define spec_")?.split_whitespace().next()?;
            Some(format!("spec_{spec}_def"))
        }));
        guarded += &format!(" | {{ unfold [{}]; {ones}guarded_unique }}", more.join(", "));
    }
    if !v.is_empty() && body.contains("(dec_") {
        let identifiers = body.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .filter(|s| !s.is_empty()).collect::<std::collections::BTreeSet<_>>();
        let records = identifiers.iter().filter_map(|s| s.strip_prefix("dec_")).collect::<Vec<_>>();
        let reductions = identifiers.iter().filter(|s| s.starts_with("dec_") ||
                records.iter().any(|r| s.starts_with(&format!("spec_{r}_"))))
            .map(|s| format!("unfold [{s}_def]")).collect::<Vec<_>>().join(" | ");
        guarded += &format!(" | {{ unfold [{}]; repeat {{ {reductions} }}; intro; auto }}", defs.join(", "));
    }
    let proof = |deep: bool| format!("  {{ {{ unfold [{d}]; {ones}{roles}each f; intro; close }}{guarded}{} | {{ unfold [{d}]; intro; close }} }}", if deep || typed || whole { split.as_str() } else { "" }, d = defs.join(", "));
    let make = |thm: String, goal: String| Claim { name: thm, stmt: format!("!{}.\n  {} ==>\n  {goal}", binders.join(" "), hyps.join(" ==>\n  ")), proof: proof(!goal.contains("sq_at")) };
    let alt = |x: &str| -> Option<String> {
        let side = |t: &str, k: &str| outs.iter().fold(t.to_string(), |acc, o| subst(&acc, &o.0, &format!("{}_{k}", o.0)));
        let mut haves = vec![];
        let mut ats = vec![];
        let mut equal = String::new();
        let pieces = parts(body, &format!("t_{x}"));
        if let Some((part, _)) = pieces.first().filter(|(part, _)| body.contains("==>") && pieces.iter().all(|(p, _)| p == part)) {
            let (a, b) = (side(part, "a"), side(part, "b"));
            return Some(format!(
                " | {{ unfold [{}]; {ones}{roles}have eq \"{a} = {b}\" {{ auto }}; intro; \
                have same \"sq_at {a} i = sq_at {b} i\" {{ rewrite [eq]; refl }}; \
                have length \"sq_len {a} = sq_len {b}\" {{ rewrite [eq]; refl }}; \
                unfold_at length [sq_len_sub]; unfold_at same [sq_at_sub, arith_add_0l]; each_at \"i\" f; diffs; close }}",
                defs.join(", ")
            ));
        }
        for (k, (part, e)) in pieces.into_iter().enumerate() {
            let (pa, pb) = (side(&part, "a"), side(&part, "b"));
            let (a, b) = (side(&e, "a"), side(&e, "b"));
            let finish = if a == b {
                "rewrite [ea, eb]; intro; simp []"
            } else {
                let r = result.as_ref().filter(|r| outs.iter().any(|(n, t)| n == *r && t == "num"))?;
                if subst(&a, &format!("{r}_a"), &format!("{r}_b")) != b {
                    return None;
                }
                equal = format!("have er \"{r}_a = {r}_b\" {{ conjs >> {{ assumption | arith | close }} }}; ");
                "intro; rewrite [ea, eb]; rewrite [er]; simp []"
            };
            haves.push(format!("have pa{k} \"!v_i. sq_at {pa} v_i = sq_at {pb} v_i\" {{ have ea \"{pa} = {a}\" {{ conjs >> assumption }}; have eb \"{pb} = {b}\" {{ conjs >> assumption }}; {finish} }}; "));
            ats.push(format!("have pi{k} \"sq_at {pa} i = sq_at {pb} i\" {{ apply pa{k} }}; "));
        }
        match haves.is_empty() {
            true => None,
            false => {
                let finish = if equal.is_empty() { "simp_all [sq_at_sub]; close" } else { "simp_all [sq_at_sub, arith_add_0l]; diffs; close" };
                Some(format!(" | {{ unfold [{}]; {ones}{roles}{equal}{}each f; intro; {}{finish} }}", defs.join(", "), haves.concat(), ats.concat()))
            }
        }
    };
    let make_x = |thm: String, goal: String, x: &str| {
        let mut c = make(thm, goal);
        if let Some(a) = alt(x) {
            c.proof = format!("  {{ {}{a} }}", c.proof.trim());
        }
        let OutputRanges { offsets, widths, relative, ends, unchanged, cuts } = output_ranges(&j.f, x, &ins);
        if body.contains("(spec_") && body.contains("==>") {
            let args = offsets.iter().map(|s| format!(" \"{s}\"")).collect::<String>();
            c.proof = format!(
                "  {{ {} | {{ unfold [{}]; {ones}{{ {{ simp []; guarded_unique{args} }} | {{ guarded_unique{args} }} }} }} }}",
                c.proof.trim(), defs.join(", ")
            );
        }
        if !offsets.is_empty() {
            if src.contains("==> (!") {
                let args = offsets.iter().map(|s| format!(" \"{s}\"")).collect::<String>();
                c.proof = format!(
                    "  {{ {} | {{ unfold [{}]; {ones}guarded_unique{args} }} }}",
                    c.proof.trim(), defs.join(", ")
                );
            }
            let shifted: String = offsets.iter().map(|k| format!("each_at \"DIFF i ({k})\" f; ")).collect();
            c.proof = format!(
                "  {{ {} | {{ unfold [{definitions}]; {ones}{roles}intro; each_at \"i\" f; {shifted}diffs; close }} | {{ unfold [{definitions}]; {ones}{roles}intro; {shifted}diffs; auto }} }}",
                c.proof.trim(), definitions = defs.join(", ")
            );
            let compare = shifted_ranges(&offsets, "close");
            c.proof = format!(
                "  {{ {} | {{ unfold [{}]; intro; each_at \"i\" h; {compare} }} }}", c.proof.trim(), defs.join(", ")
            );
        }
        let result_update = result.as_ref().and_then(|r| r.strip_prefix("v_"))
            .is_some_and(|r| j.f.ensures.iter().any(|e| update_depends_on(e, x, r)));
        if let Some(r) = result.as_ref().filter(|r| {
            r.starts_with("v_") && outs.iter().any(|(n, t)| n == *r && t == "num")
                && (result_update || j.f.ensures.iter().any(|e| matches!(&e.kind,
                    ExprKind::Quant(true, _, lo, hi, _) if mentions(lo, &r[2..]) || mentions(hi, &r[2..]))))
        }) {
            let finish = if result_update {
                "{ { each h; intro; close } | { simp_all [same]; intro; auto } }"
            } else {
                "each h; intro; close"
            };
            let args = args.iter().map(|(n, _)| format!("\"{n}\"")).collect::<Vec<_>>().join(" ");
            let intro = "intro1; ".repeat(binders.len() + hyps.len());
            let left = call("a");
            let right = call("b");
            c.proof = format!(
                "  {{ {} | {{ {intro}have same \"{r}_a = {r}_b\" {{ apply pel_{name}_unique {args} >> assumption }}; \
                have left \"{left}\" {{ assumption }}; have right \"{right}\" {{ assumption }}; \
                unfold_at left [pel_{name}_{v}ensures_def]; unfold_at right [pel_{name}_{v}ensures_def]; {finish} }} }}",
                c.proof.trim()
            );
        }
        if let Some(r) = result.as_ref().filter(|r| outs.iter().any(|(n, t)| n == *r && t == "num")) {
            let mut proposals: Vec<_> = j.relations.iter().filter_map(|rel| relation_path(rel, &ins, r)).collect();
            let points = output_cases(&j.f, x, &ins);
            if proposals.is_empty() && (!offsets.is_empty() || points.is_some()) && body.contains(&format!("t_{x} = s_{x}")) {
                proposals.push("auto".to_string());
            }
            for proposal in proposals {
                let mut bases = offsets.clone();
                bases.extend(relative.iter().cloned());
                if !widths.is_empty() {
                    bases.push(format!("{r}_b"));
                }
                let mut finish = "close".to_string();
                for end in ends.iter().take(2) {
                    finish = format!("cases \"i < {end}\" >> {{ {finish} }}");
                }
                for width in widths.iter().take(2) {
                    finish = format!("cases \"i < {r}_b + ({width})\" >> {{ {finish} }}");
                }
                let mut compare = shifted_ranges(&bases, &finish);
                if let Some(cases) = &points {
                    compare = format!("{{ {compare} }} | {{ {cases} }}");
                }
                let agree = format!("have xy \"t_{x}_a = t_{x}_b\" {{ auto }}; rewrite [xy]");
                let guarded = |mut branch: String, nonzero: bool| {
                    for guard in unchanged.iter().take(2) {
                        let guard = subst(guard, &format!("{r}_a"), &format!("{r}_b"));
                        if nonzero && (guard == format!("{r}_b = 0") || guard == format!("0 = {r}_b")) {
                            continue;
                        }
                        branch = format!("cases \"{guard}\" {{ {agree} }} {{ {branch} }}");
                    }
                    branch
                };
                compare = guarded(compare, true);
                let update = if body.contains(&format!("t_{x} = (sq_put ")) {
                    format!("{{ {agree} }} | ")
                } else {
                    String::new()
                };
                let compare = format!("have nz \"~({r}_b = 0)\" {{ arith }}; simp_all [same, nz]; {update}each_at \"i\" h; {{ {compare} }}");
                c.proof = format!(
                    "  {{ {} | {{ unfold [{}]; intro; have same \"{r}_a = {r}_b\" {{ {proposal} }}; cases \"{r}_a = 0\" >> {{ {{ {agree} }} | {{ {compare} }} }} }} }}",
                    c.proof.trim(), defs.join(", ")
                );
                if !offsets.is_empty() {
                    let compare = shifted_ranges(&bases, &format!("cases \"{r}_b = 0\" >> {{ close }}"));
                    c.proof = format!(
                        "  {{ {} | {{ unfold [{}]; intro; have same \"{r}_a = {r}_b\" {{ {proposal} }}; simp_all [same]; each_at \"i\" h; {compare} }} }}",
                        c.proof.trim(), defs.join(", ")
                    );
                    if !unchanged.is_empty() {
                        let compare = guarded(format!("each_at \"i\" h; {}", shifted_ranges(&bases, "close")), false);
                        c.proof = format!(
                            "  {{ {} | {{ unfold [{}]; intro; have same \"{r}_a = {r}_b\" {{ {proposal} }}; simp_all [same]; {compare} }} }}",
                            c.proof.trim(), defs.join(", ")
                        );
                    }
                    if !cuts.is_empty() {
                        let mut partition = compare;
                        for cut in cuts.iter().take(2) {
                            partition = format!("cases \"({cut}) <= i\" >> {{ {partition} }}");
                        }
                        c.proof = format!(
                            "  {{ {} | {{ unfold [{}]; intro; have same \"{r}_a = {r}_b\" {{ {proposal} }}; simp_all [same]; each_at \"i\" h; {partition} }} }}",
                            c.proof.trim(), defs.join(", ")
                        );
                    }
                }
            }
        }
        if let Some(cases) = output_cases(&j.f, x, &ins) {
            c.proof = format!(
                "  {{ {} | {{ unfold [{}]; {ones}{roles}each f; intro; {cases} }} }}",
                c.proof.trim(), defs.join(", ")
            );
        }
        if j.f.requires.iter().any(|e| {
            let ExprKind::Bin("==", a, b) = &e.kind else { return false };
            let single = |n: &Expr, k: &Expr| matches!(&n.kind, ExprKind::Len(s) if matches!(&s.kind, ExprKind::Var(y) if y == x))
                && matches!(k.kind, ExprKind::Num(1));
            single(a, b) || single(b, a)
        }) {
            c.proof = format!(
                "  {{ {} | {{ unfold [{}]; intro; have cell \"i = 0\" {{ arith }}; rewrite [cell]; auto }} }}",
                c.proof.trim(), defs.join(", ")
            );
        }
        c
    };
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
            let mut claim = make(thm, goal);
            if owner.is_none() {
                for proposal in j.relations.iter().filter_map(|rel| relation_path(rel, &ins, &o.0)) {
                    claim.proof = format!("  {{ {{ unfold [{}]; intro; {proposal} }} | {} }}", defs.join(", "), claim.proof.trim());
                }
            }
            out.push(Unique { owner, level: "all", claim, shown: String::new() });
            continue;
        }
        let x = o.0.trim_start_matches("t_").to_string();
        if !ins.iter().any(|a| a.0 == format!("s_{x}")) {
            continue;
        }
        let below = |bound: &str| format!("(!i. i < {bound} ==> sq_at {n}_a i = sq_at {n}_b i)", n = o.0);
        let words = j.face.split(&format!("(sq_len s_{x}) = (")).nth(1).and_then(|r| r.split(&format!(" * v_{x}__n)")).next()).filter(|_| ins.iter().any(|a| a.0 == format!("v_{x}__n")));
        let all = match words.and_then(|k| k.parse::<usize>().ok()) {
            Some(k) => format!("(!j. j < v_{x}__n ==> {})", (0..k).map(|m| format!("sq_at {n}_a ({k} * j + {m}) = sq_at {n}_b ({k} * j + {m})", n = o.0)).collect::<Vec<_>>().join(" /\\ ")),
            None => below(&format!("sq_len s_{x}")),
        };
        let all_claim = match words.is_some() {
            true => make(format!("pel_{name}_unique_{x}"), all),
            false => make_x(format!("pel_{name}_unique_{x}"), all, &x),
        };
        out.push(Unique { owner: Some(x.clone()), level: "all", claim: all_claim, shown: String::new() });
        if let Some(r) = result.as_ref().filter(|r| r.starts_with("v_") && outs.iter().any(|o| o.0 == **r && o.1 != "seq")) {
            out.push(Unique { owner: Some(x.clone()), level: "result", claim: make_x(format!("pel_{name}_unique_{x}_below"), below(&format!("{r}_a")), &x), shown: String::new() });
        }
        for (fx, e) in &j.f.free {
            if *fx != x {
                continue;
            }
            if let Some(e) = e {
                let bound = match crate::syntax::descriptor::spare(&x, e) {
                    Some((header, offset)) if outs.iter().any(|(n, t)| *n == format!("t_{header}") && t == "seq") => {
                        format!("sq_at t_{header}_a {offset}")
                    }
                    _ => lower(e, rname.as_deref(), &ins).ok_or(format!("`free {x}[..]`: the start may use numbers, number parameters, lengths and the result only"))?,
                };
                out.push(Unique { owner: Some(x.clone()), level: "free", claim: make_x(format!("pel_{name}_unique_{x}_kept"), below(&bound), &x), shown: String::new() });
            }
        }
    }
    out.sort_by_key(|u| u.owner.is_some());
    let mut one: Vec<String> = ins.iter().map(|(n, t)| format!("({n}:{t})")).collect();
    one.extend(outs.iter().map(|(n, t)| format!("({n}_a:{t})")));
    let hyps1 = hyps[..hyps.len() - 1].to_vec();
    let ones1 = "intro1; ".repeat(one.len());
    let roles1: String = (0..hyps1.len()).map(|i| format!("intro_open f{i}; ")).collect();
    let proof1 = format!("  {{ {{ unfold [{d}]; {ones1}{roles1}each f; intro; close }} | {{ unfold [{d}]; intro; close }} }}", d = defs.join(", "));
    for o in outs.iter().filter(|o| o.1 == "seq") {
        let x = o.0.trim_start_matches("t_").to_string();
        if !ins.iter().any(|a| a.0 == format!("s_{x}")) || ins.iter().any(|a| a.0 == format!("v_{x}__n")) {
            continue;
        }
        let mut starts: Vec<&Expr> = vec![];
        for e in &j.f.ensures {
            if let ExprKind::Quant(true, _, lo, hi, _) = &e.kind {
                if matches!(&hi.kind, ExprKind::Len(v) if matches!(&v.kind, ExprKind::Var(y) if *y == x)) {
                    starts.push(lo);
                }
            }
        }
        for (k, lo) in starts.iter().enumerate() {
            let (Some(b), Some(shown)) = (lower(lo, rname.as_deref(), &ins), show(lo)) else { continue };
            let goal = format!("(!i. {b} <= i /\\ i < sq_len s_{x} ==> sq_at t_{x}_a i = sq_at s_{x} i)");
            let claim = Claim { name: format!("pel_{name}_keeps_{x}_{k}"), stmt: format!("!{}.\n  {} ==>\n  {goal}", one.join(" "), hyps1.join(" ==>\n  ")), proof: proof1.clone() };
            out.push(Unique { owner: Some(x.clone()), level: "keep", claim, shown });
        }
    }
    Ok(out)
}

struct Memo<'a> {
    out: &'a Path,
    stem: &'a str,
    key: crate::proof_cache::Key,
    files: crate::proof_cache::Products,
    start: std::time::Instant,
    fresh: bool,
}

impl<'a> Memo<'a> {
    fn new(exe: &Path, out: &'a Path, stem: &'a str, text: &str, deps: &[PathBuf]) -> Res<Self> {
        let start = std::time::Instant::now();
        let key = crate::proof_cache::Key::new(exe, stem, &[b"freedom", text.as_bytes()], deps)?;
        let files = crate::proof_cache::Products::new(stem, vec![format!("{stem}.thy"), format!("{stem}.memo")], true);
        let fresh = std::env::var("PEL_FRESH").is_ok_and(|v| v == "1") || crate::proof_cache::isolated();
        Ok(Self { out, stem, key, files, start, fresh })
    }

    fn path(&self) -> PathBuf {
        self.out.join(format!("{}.memo", self.stem))
    }

    fn read(&self) -> Option<Vec<String>> {
        let text = std::fs::read_to_string(self.path()).ok()?;
        let (payload, saved) = text.rsplit_once('\n')?;
        if hash(payload) != saved {
            return None;
        }
        let mut lines = payload.lines();
        if lines.next()? != self.key.full {
            return None;
        }
        let kind = lines.next()?;
        let rest: Vec<String> = lines.map(String::from).collect();
        match kind {
            "proof" if self.files.valid(self.out, &self.key, true) => Some(rest),
            "negative" if rest.iter().all(|r| r.starts_with("no\t") || r.starts_with("err\t")) => Some(rest),
            _ => None,
        }
    }

    fn recall(&self) -> Option<Vec<String>> {
        if self.fresh {
            return None;
        }
        if let Some(rest) = self.read() {
            crate::profile::auxiliary(self.stem, self.start, "unchanged");
            return Some(rest);
        }
        self.files.find(&self.key)?.restore(self.out, &self.files).ok()?;
        self.files.seal(self.out, &self.key).ok()?;
        let rest = self.read()?;
        crate::profile::auxiliary(self.stem, self.start, "shared");
        Some(rest)
    }

    fn remember(&self, proof: bool, rest: &[String]) {
        crate::profile::auxiliary(self.stem, self.start, if proof { "proved" } else { "negative" });
        let path = self.path();
        let _ = std::fs::remove_file(&path);
        if !rest.iter().all(|l| settled(l)) {
            return;
        }
        let kind = if proof { "proof" } else { "negative" };
        let payload = format!("{}\n{kind}\n{}", self.key.full, rest.join("\n"));
        if std::fs::write(path, format!("{payload}\n{}", hash(&payload))).is_ok()
            && proof && self.files.seal(self.out, &self.key).is_ok() && !self.fresh {
            self.files.publish(self.out, &self.key);
        }
    }

    fn allow_search(&self) -> Res<()> {
        if std::env::var_os("PEL_NO_SEARCH").is_some() {
            return Err(format!("{}: there is no kept proof and PEL_NO_SEARCH is set", self.stem));
        }
        Ok(())
    }
}

fn holds(out: &Path, stem: &str, names: &[String]) -> bool {
    let lib = std::fs::read_to_string(out.join(format!("{stem}.lib"))).unwrap_or_default();
    names.iter().all(|n| lib.lines().any(|l| l.strip_prefix("fact ").and_then(|r| r.split(' ').next()) == Some(n.as_str())))
}

fn settled(why: &str) -> bool {
    std::env::var("PEL_GIVEN_SECS").is_err() && !why.contains(".lib: ") && !why.contains("No such file") && !why.contains("cannot run")
}

fn prove(exe: &Path, out: &Path, name: &str, deps: &[PathBuf], claims: Vec<Claim>) -> Res<(Vec<String>, HashMap<String, String>)> {
    let stem = format!("{name}_facts");
    let trimmed = crate::trimuse::trim(deps, &claims.iter().map(|c| format!("{}\n{}", c.stmt, c.proof)).collect::<Vec<_>>().join("\n"));
    let text = claims.iter().map(said).collect::<String>();
    let memo = Memo::new(exe, out, &stem, &text, &trimmed)?;
    if let Some(rest) = memo.recall() {
        let proved: Vec<String> = rest.iter().filter_map(|l| l.strip_prefix("ok\t").map(String::from)).collect();
        let failed = rest.iter().filter_map(|l| l.strip_prefix("no\t").and_then(|r| r.split_once('\t')).map(|(a, b)| (a.to_string(), b.to_string()))).collect();
        if holds(out, &stem, &proved) && (proved.is_empty() || crate::project::record_uses(out, &stem, &trimmed).is_ok()) {
            return Ok((proved, failed));
        }
    }
    memo.allow_search()?;
    let (proved, failed) = prove_now(exe, out, name, deps, claims);
    let mut rest: Vec<String> = proved.iter().map(|p| format!("ok\t{p}")).collect();
    let mut no: Vec<String> = failed.iter().map(|(a, b)| format!("no\t{a}\t{}", b.replace(['\t', '\n'], " "))).collect();
    no.sort();
    rest.extend(no);
    memo.remember(!proved.is_empty(), &rest);
    Ok((proved, failed))
}

fn said(c: &Claim) -> String {
    format!("theorem {}: {}\nproof\n{}\nqed\n\n", c.name, c.stmt, c.proof)
}

fn reason(err: &str, starts: &[usize], claims: &[Claim]) -> (usize, String) {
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
    (at, why)
}

fn prove_now(exe: &Path, out: &Path, name: &str, deps: &[PathBuf], mut claims: Vec<Claim>) -> (Vec<String>, HashMap<String, String>) {
    let mut failed: HashMap<String, String> = HashMap::new();
    let thy = out.join(format!("{name}_facts.thy"));
    let lib = out.join(format!("{name}_facts.lib"));
    let proof = out.join(format!("{name}_facts.holproof"));
    let uses = out.join(format!("{name}_facts.uses"));
    let deps = &crate::trimuse::trim(deps, &claims.iter().map(|c| format!("{}\n{}", c.stmt, c.proof)).collect::<Vec<_>>().join("\n"));
    if let Err(e) = crate::project::record_uses(out, &format!("{name}_facts"), deps) {
        return (vec![], claims.iter().map(|c| (c.name.clone(), e.clone())).collect());
    }
    let mut alone = false;
    loop {
        if claims.is_empty() {
            let _ = std::fs::remove_file(&thy);
            let _ = std::fs::remove_file(&lib);
            let _ = std::fs::remove_file(&proof);
            let _ = std::fs::remove_file(&uses);
            return (vec![], failed);
        }
        let take = if alone { 1 } else { claims.len() };
        let mut text = String::new();
        let mut starts = vec![];
        for c in &claims[..take] {
            starts.push(text.matches('\n').count() + 1);
            text += &said(c);
        }
        if std::fs::write(&thy, &text).is_err() {
            return (vec![], failed);
        }
        let mut cmd = crate::proof_cache::prover(exe, false);
        for d in deps {
            cmd.arg("--use").arg(d);
        }
        cmd.arg("--save").arg(&lib).arg(&thy).arg("--export").arg(&proof);
        cmd.env("PEL_GIVEN_CHECK", "1").env("PEL_SKIP_FAILED", "1");
        cmd.stdout(std::process::Stdio::null()).stderr(std::process::Stdio::piped());
        let Ok(got) = cmd.output() else { return (vec![], failed) };
        let err = String::from_utf8_lossy(&got.stderr).to_string();
        let done = Some(got.status);
        match done {
            Some(s) if s.success() && take == claims.len() => {
                let skipped: Vec<(usize, String)> = err.lines().filter_map(|l| l.strip_prefix("[skipped] ")).map(|l| reason(&format!("{}: {l}", thy.display()), &starts, &claims)).collect();
                for (i, (at, why)) in skipped.into_iter().enumerate() {
                    let c = claims.remove(at - i);
                    failed.insert(c.name, why.chars().take(300).collect());
                }
                if claims.is_empty() {
                    continue;
                }
                let _ = std::fs::write(&thy, claims.iter().map(said).collect::<String>());
                return (claims.iter().map(|c| c.name.clone()).collect(), failed);
            }
            Some(s) if s.success() => {
                alone = true;
                let c = claims.remove(0);
                claims.push(c);
                continue;
            }
            None => return (vec![], failed),
            Some(_) => {}
        }
        let (at, why) = reason(&err, &starts, &claims);
        let c = claims.remove(at);
        failed.insert(c.name, why.chars().take(300).collect());
    }
}

fn once(exe: &Path, out: &Path, stem: &str, deps: &[PathBuf], text: &str) -> Result<(), String> {
    let memo = Memo::new(exe, out, stem, text, deps)?;
    if let Some(rest) = memo.recall() {
        return match rest.iter().find_map(|l| l.strip_prefix("err\t")) {
            Some(e) => Err(e.to_string()),
            None if rest.as_slice() == ["ok"] => crate::project::record_uses(out, stem, deps),
            None => Err(format!("{stem}: invalid proof record")),
        };
    }
    memo.allow_search()?;
    let got = once_now(exe, out, stem, deps, text);
    match &got {
        Ok(()) => memo.remember(true, &["ok".to_string()]),
        Err(e) => memo.remember(false, &[format!("err\t{}", e.replace(['\t', '\n'], " "))]),
    }
    got
}

fn once_now(exe: &Path, out: &Path, stem: &str, deps: &[PathBuf], text: &str) -> Result<(), String> {
    let thy = out.join(format!("{stem}.thy"));
    std::fs::write(&thy, text).map_err(|e| e.to_string())?;
    let mut cmd = crate::proof_cache::prover(exe, false);
    for d in deps {
        cmd.arg("--use").arg(d);
    }
    cmd.arg("--save").arg(out.join(format!("{stem}.lib"))).arg(&thy).arg("--export").arg(out.join(format!("{stem}.holproof")));
    cmd.env("PEL_GIVEN_CHECK", "1").stdout(std::process::Stdio::null()).stderr(std::process::Stdio::piped());
    let got = cmd.output().map_err(|e| e.to_string())?;
    let uses = out.join(format!("{stem}.uses"));
    if got.status.success() {
        return crate::project::record_uses(out, stem, deps);
    }
    let _ = std::fs::remove_file(&uses);
    let _ = std::fs::remove_file(out.join(format!("{stem}.holproof")));
    let err = String::from_utf8_lossy(&got.stderr).replace(&format!("{}/", out.display()), "");
    let _ = std::fs::remove_file(out.join(format!("{stem}.lib")));
    Err(format!("the counted proof did not pass: {}", err.lines().next().unwrap_or("failed").chars().take(300).collect::<String>()))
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
    let mut level: HashMap<String, usize> = HashMap::new();
    for j in &sorted {
        let l = j.calls.iter().filter(|c| **c != j.name).filter_map(|c| level.get(c)).max().map_or(0, |l| l + 1);
        level.insert(j.name.clone(), l);
    }
    let mut done: HashMap<String, Report> = HashMap::new();
    for l in 0..=level.values().copied().max().unwrap_or(0) {
        let wave: Vec<&Job> = sorted.iter().filter(|j| level[&j.name] == l).copied().collect();
        let next = std::sync::atomic::AtomicUsize::new(0);
        let got: Vec<Res<(Report, Result<u64, String>)>> = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..wave.len().min(crate::pool::jobs())).map(|_| scope.spawn(|| {
                let mut mine = vec![];
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(j) = wave.get(i) else { break };
                    mine.push((i, one(exe, out, j, &totals)));
                }
                mine
            })).collect();
            let mut all: Vec<(usize, Res<(Report, Result<u64, String>)>)> = workers.into_iter().flat_map(|w| w.join().unwrap_or_default()).collect();
            all.sort_by_key(|x| x.0);
            all.into_iter().map(|x| x.1).collect()
        });
        for g in got {
            let (r, t) = g?;
            totals.insert(r.name.clone(), t);
            done.insert(r.name.clone(), r);
        }
    }
    for j in sorted {
        reports.extend(done.remove(&j.name));
    }
    Ok(reports)
}

fn one(exe: &Path, out: &Path, j: &Job, totals: &HashMap<String, Result<u64, String>>) -> Res<(Report, Result<u64, String>)> {
    let start = std::time::Instant::now();
    let total_out;
    let n = &j.name;
    let mut claims = vec![];
    let st = stack(j, &totals);
    if let Ok((_, _, c)) = &st {
        claims.push(Claim { name: c.name.clone(), stmt: c.stmt.clone(), proof: c.proof.clone() });
    }
    let within = statement(&j.body, &format!("pel_{n}_within"));
    let mut count_why = None;
    let mut counted = None;
    if j.kind == "compiled fn" && within.is_none() {
        match crate::counted::theory(n, &j.body, &j.code).and_then(|c| once(exe, out, &format!("{n}_steps"), &j.deps, &c.text).map(|_| c)) {
            Ok(c) => counted = statement(&c.text, &format!("pel_{n}_steps")).map(|st| (c, st)),
            Err(e) => count_why = Some(e),
        }
    }
    if let Some(s) = &within {
        claims.push(Claim { name: format!("pel_{n}_steps_at_most"), stmt: s.clone(), proof: format!("  intro; apply pel_{n}_within >> assumption") });
    }
    let us = match j.kind {
        "trust fn" => vec![],
        _ => uniques(j, false).map_err(|e| format!("{}: {e}", j.f.name))?,
    };
    for u in &us {
        claims.push(Claim { name: u.claim.name.clone(), stmt: u.claim.stmt.clone(), proof: u.claim.proof.clone() });
    }
    let mut register_claims = vec![];
    if j.registers && !us.is_empty() && j.f.free.is_empty()
        && crate::project::arguments(&j.shape, &format!("pel_{n}_vensures"))
            .is_some() {
        let from = format!("pel_{n}_unique");
        let to = format!("pel_{n}_register_unique");
        for u in uniques(j, true)?.into_iter().filter(|u| u.level == "all") {
            let name = u.claim.name.replacen(&from, &to, 1);
            register_claims.push(name.clone());
            claims.push(Claim { name, stmt: u.claim.stmt, proof: u.claim.proof.replace(&from, &to) });
        }
    }
    let stmts: HashMap<String, String> = claims.iter().map(|c| (c.name.clone(), c.stmt.split_whitespace().collect::<Vec<_>>().join(" "))).collect();
    let (proved, failed) = prove(exe, out, n, &j.deps, claims)?;
    let ok = |t: &str| proved.iter().any(|p| p == t);
    let mut pinned: Vec<(String, String)> = vec![];
    for name in register_claims.iter().filter(|s| ok(s)) {
        pinned.push((format!("{n}.proved.{name}"), format!("exact ({name}: {})", stmts[name])));
    }
    let mut missing = vec![];
    let mut fields = vec![format!("\"function\": {}", crate::project::quoted(n)), format!("\"kind\": {}", crate::project::quoted(j.kind))];
    fields.push(format!("\"face\": {}", crate::project::quoted(&hash(&j.face))));
    let rname = result_name(j);
    let freed = |x: &str| j.f.free.iter().any(|(f, e)| f == x && e.is_none());
    let mut result_fixed = None;
    if j.kind != "trust fn" {
        if let Some(u) = us.iter().find(|u| u.owner.is_none()) {
            let fixed = ok(&u.claim.name);
            result_fixed = Some(fixed);
            let why = search_reason(fixed, failed.get(&u.claim.name));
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
                let r = rname.clone().unwrap_or_default();
                let fix = match guard(&j.f, &r) {
                    Some(c) => format!("{c} ==> {r} == <what {n} returns then>"),
                    None => format!("{r} == <what {n} returns, in terms of the inputs>"),
                };
                missing.push(place(j, &format!("could not prove a unique result {r}"), &why, &fix, &r));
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
        let why = search_reason(all, get("all").and_then(|u| failed.get(&u.claim.name)));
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
        let fine = all || freed(x) || kept || (x == crate::syntax::own::VALUE_STATUS && rname.as_deref().is_some_and(freed));
        bytes_fixed = Some(bytes_fixed.unwrap_or(true) && all);
        if !fine {
            let r = rname.clone().unwrap_or_default();
            let keep = |lo: &str| format!("forall j in {lo}..{x}.len(): {x}[j] == old({x})[j]");
            let kept = us.iter().find(|u| u.owner.as_deref() == Some(x.as_str()) && u.level == "keep" && ok(&u.claim.name)).map(|u| u.shown.clone());
            missing.push(match (below, guard(&j.f, x), written_to(&j.f, x).and_then(|e| text(e).map(|t| (t, show(e).is_some())))) {
                (false, None, _) if kept.is_some() => {
                    let lo = kept.unwrap_or_default();
                    place(j, &format!("could not prove uniqueness of {x}[0..{lo}]"), &why, &format!("forall j in 0..{lo}: {x}[j] == <what {n} writes there>"), x)
                }
                (true, _, _) => place(j, &format!("could not prove uniqueness of {x}[{r}..]"), &why, &keep(&r), &format!("{x}[{r}..]")),
                (false, Some(c), _) => place(j, &format!("could not prove uniqueness of {x} (check the case {c})"), &why, &format!("{c} ==> {} (if {n} leaves {x} as it was then)", keep("0")), x),
                (false, None, Some((hi, ok))) => place(j, &format!("could not prove uniqueness of {x} (check {x}[{hi}..])"), &why, &keep(&hi), &if ok { format!("{x}[{hi}..]") } else { x.clone() }),
                (false, None, None) => place(j, &format!("could not prove uniqueness of {x}"), &why, &format!("{} (if {n} does not write {x}), or say what each byte holds", keep("0")), x),
            });
        }
    }
    fields.push(format!("\"bytes\": {}", json_list(&bytes)));
    let (stack_text, stack_n) = match &st {
        Ok((own, total, c)) if ok(&c.name) => {
            fields.push(format!("\"stack\": {{\"own\": {own}, \"total\": {total}, \"theorem\": {}}}", crate::project::quoted(&c.name)));
            total_out = Ok(*total);
            (format!("stack <= {total} ({}: {})", c.name, stmts[&c.name]), Some(*total))
        }
        other => {
            let why = match other {
                Ok((_, _, c)) => format!("the stack theorem did not pass: {}", failed.get(&c.name).cloned().unwrap_or_default()),
                Err(e) => e.clone(),
            };
            fields.push(format!("\"stack\": {{\"total\": null, \"reason\": {}}}", crate::project::quoted(&why)));
            total_out = Err(why.clone());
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
    let mut ranges = vec![];
    let mut changed = vec![];
    for x in &owners {
        let keep = us.iter().find(|u| u.owner.as_deref() == Some(x.as_str()) && u.level == "keep" && ok(&u.claim.name));
        match keep {
            Some(u) => {
                let r = format!("{x}[0..{}]", u.shown);
                changed.push(r.clone());
                ranges.push(format!("{{\"owner\": {}, \"writes\": {}, \"theorem\": {}}}", crate::project::quoted(x), crate::project::quoted(&r), crate::project::quoted(&u.claim.name)));
                pinned.push((format!("{n}.proved.writes_{x}"), format!("only {r} ({}: {})", u.claim.name, stmts[&u.claim.name])));
            }
            None => {
                ranges.push(format!("{{\"owner\": {}, \"writes\": null, \"reason\": \"no proved bound on the changed range of {x}\"}}", crate::project::quoted(x)));
                pinned.push((format!("{n}.proved.writes_{x}"), format!("all of {x} (no theorem narrows it)")));
            }
        }
    }
    fields.push(format!("\"ranges\": {}", json_list(&ranges)));
    let steps_ok = (within.is_some() && ok(&format!("pel_{n}_steps_at_most"))) || counted.is_some();
    let mut steps = None;
    let steps_text = match (&within, &counted, steps_ok) {
        (_, Some((c, st)), _) => {
            steps = Some(c.shown.clone());
            fields.push(format!(
                "\"steps\": {{\"bound\": {}, \"shown\": {}, \"loops\": {}, \"theorem\": \"pel_{n}_steps\"}}",
                crate::project::quoted(&c.bound),
                crate::project::quoted(&c.shown),
                c.loops
            ));
            format!("steps <= {} (pel_{n}_steps: {st})", c.bound)
        }
        (Some(s), None, true) => {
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
            steps = b.clone();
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
                _ => format!("compiled: {}", count_why.clone().unwrap_or_default()),
            };
            let sep = j.kind == "compiled fn" && j.calls.is_empty() && j.body.contains(&format!("theorem pel_{n}_tri:"));
            let why = match sep {
                true => "compiled on the separation path: pel_F_tri has no counted form, so the steps are not checked on this path".to_string(),
                false => why,
            };
            fields.push(format!("\"steps\": {{\"bound\": null, \"reason\": {}}}", crate::project::quoted(&why)));
            match sep {
                true => format!("unchecked ({why})"),
                false => format!("unbounded ({why})"),
            }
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
    crate::pool::write_generated(&path, format!("{{\n  {}\n}}\n", fields.join(",\n  "))).map_err(|e| format!("{}: {e}", path.display()))?;
    let row = [result_fixed, bytes_fixed, Some(stack_n.is_some()), Some(stack_n.is_some()), Some(steps_ok), j.f.reads.as_ref().map(|_| false)];
    let counted = counted.map(|(c, _)| c.bound);
    Ok((Report { name: n.clone(), changed, stack: stack_n, steps, counted, free: marks(&j.f, |m| !spare(m)), spare: marks(&j.f, spare), pinned, missing, row, secs }, total_out))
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
        p if p.starts_with("proved.writes_") => {
            let range = |t: &str| t.strip_prefix("only ").map(|r| r.split(" (pel_").next().unwrap_or("").to_string());
            match (range(old), range(new)) {
                (Some(a), Some(b)) if a == b => Change::Better,
                (None, Some(_)) => Change::Better,
                (None, None) => Change::Same,
                _ => Change::Worse,
            }
        }
        "proved.steps" => {
            let bound = |t: &str| t.strip_prefix("steps <= ").map(|r| r.split(" (pel_").next().unwrap_or("").to_string());
            match (bound(old), bound(new)) {
                _ if new.starts_with("unchecked") => Change::Same,
                (None, None) => Change::Same,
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
        "proved.stack" | "proved.steps" => !t.starts_with("unbounded") && !t.starts_with("unchecked"),
        "proved.footprint" => !t.ends_with("unbounded"),
        p if p.starts_with("proved.writes_") => t.starts_with("only "),
        _ => level(t) > 0,
    }
}

pub struct Pins {
    pub changes: Vec<(String, String)>,
    pub notes: Vec<String>,
}

pub fn pin<'a>(root: &Path, exe: &Path, out: &Path, reports: impl Iterator<Item = &'a Report>, deps: &HashMap<String, Vec<PathBuf>>) -> Res<Pins> {
    let Some(old) = crate::approve::pinned(root)? else { return Ok(Pins { changes: vec![], notes: vec![] }) };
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
            let mut cmd = crate::proof_cache::prover(exe, false);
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
        notes.push(format!("{} updated ({} facts)", crate::approve::LOCK, better.len()));
    }
    Ok(Pins { changes: better, notes })
}

fn short(t: &str) -> String {
    t.split(" (pel_").next().unwrap_or(t).to_string()
}

pub fn exact_mode(root: &Path) -> Res<Option<String>> {
    if let Ok(v) = std::env::var("PEL_EXACT") {
        return match v.as_str() {
            "1" => Ok(None),
            "0" => Ok(Some("PEL_EXACT=0".into())),
            _ => Err(format!("PEL_EXACT={v}: write PEL_EXACT=1 for exact mode or PEL_EXACT=0 for loose mode")),
        };
    }
    let path = root.join("pel.toml");
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut got: Option<Option<String>> = None;
    for (i, l) in text.lines().enumerate() {
        let Some((k, v)) = l.split('#').next().unwrap_or("").split_once('=') else { continue };
        if k.trim() != "exact" {
            continue;
        }
        if got.is_some() {
            return Err(format!("{}:{}: exact is set twice", path.display(), i + 1));
        }
        got = Some(match v.trim() {
            "true" => None,
            "false" => Some("pel.toml: exact = false".into()),
            v => return Err(format!("{}:{}: exact = {v}: write exact = true or exact = false (exact mode is the default)", path.display(), i + 1)),
        });
    }
    Ok(got.flatten())
}

fn text(e: &Expr) -> Option<String> {
    Some(match &e.kind {
        ExprKind::Num(n) => n.to_string(),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Var(x) => x.clone(),
        ExprKind::Old(x) => format!("old({x})"),
        ExprKind::Len(s) => format!("{}.len()", text(s)?),
        ExprKind::Index(a, i) => format!("{}[{}]", text(a)?, text(i)?),
        ExprKind::Not(a) => format!("!({})", text(a)?),
        ExprKind::Bin(op, a, b) => format!("{} {op} {}", wrap(a)?, wrap(b)?),
        ExprKind::Call(f, args) => format!("{f}({})", args.iter().map(text).collect::<Option<Vec<_>>>()?.join(", ")),
        _ => return None,
    })
}

fn wrap(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Bin(..) => Some(format!("({})", text(e)?)),
        _ => text(e),
    }
}

fn mentions(e: &Expr, x: &str) -> bool {
    match &e.kind {
        ExprKind::Var(y) | ExprKind::Old(y) => y == x,
        ExprKind::Part(y, a, b, _) => y == x || mentions(a, x) || mentions(b, x),
        ExprKind::Len(a) | ExprKind::Not(a) | ExprKind::Neg(a) | ExprKind::Cast(a, _) => mentions(a, x),
        ExprKind::Index(a, b) | ExprKind::Bin(_, a, b) => mentions(a, x) || mentions(b, x),
        ExprKind::Call(_, v) | ExprKind::Make(_, _, v) => v.iter().any(|a| mentions(a, x)),
        ExprKind::If(a, b, c) | ExprKind::Quant(_, _, a, b, c) => mentions(a, x) || mentions(b, x) || mentions(c, x),
        ExprKind::Match(a, arms) => mentions(a, x) || arms.iter().any(|(_, b)| mentions(b, x)),
        _ => false,
    }
}

fn guard(f: &FnDef, x: &str) -> Option<String> {
    f.ensures.iter().find_map(|e| match &e.kind {
        ExprKind::Bin("==>", c, b) if mentions(b, x) => match &c.kind {
            ExprKind::Bin(op @ ("<" | "<=" | ">" | ">=" | "==" | "!="), l, r) => {
                let flip = [("<", ">="), ("<=", ">"), (">", "<="), (">=", "<"), ("==", "!="), ("!=", "==")];
                Some(format!("{} {} {}", wrap(l)?, flip.iter().find(|f| f.0 == *op)?.1, wrap(r)?))
            }
            ExprKind::Not(a) => text(a),
            _ => Some(format!("!({})", text(c)?)),
        },
        _ => None,
    })
}

fn written_to<'a>(f: &'a FnDef, x: &str) -> Option<&'a Expr> {
    f.ensures.iter().find_map(|e| match &e.kind {
        ExprKind::Quant(true, _, _, hi, b) if mentions(b, x) && !matches!(&hi.kind, ExprKind::Len(v) if matches!(&v.kind, ExprKind::Var(y) if y == x)) => Some(&**hi),
        _ => None,
    })
}

fn search_reason(proved: bool, failure: Option<&String>) -> String {
    if proved {
        return String::new();
    }
    let why = failure.map(String::as_str).unwrap_or("");
    if why.is_empty() || why.contains("false when") || why.contains("found no values") {
        "search inconclusive (no counterexample verified)".into()
    } else {
        format!("proof incomplete ({why})")
    }
}

fn place(j: &Job, title: &str, why: &str, fix: &str, free: &str) -> String {
    let sig = std::fs::read_to_string(&j.file).ok().and_then(|t| t.lines().nth(j.f.line.saturating_sub(1) as usize).map(|l| l.trim().to_string())).unwrap_or_default();
    let hidden = "pel__outcome_payload";
    let (title, fix, free) = match (j.f.params.iter().any(|p| p.0 == hidden), &j.f.result) {
        (true, Some((r, _))) if title.contains(hidden) => (
            format!("could not prove what {r} carries"),
            format!("{r}.is_ok() ==> {r}.value() == <the value then>\n        !{r}.is_ok() ==> {r}.error() == <the error then>"),
            r.clone(),
        ),
        (true, Some((r, _))) if title.starts_with("could not prove a unique result") => {
            (format!("could not prove whether {r} is Ok or Err"), format!("{r}.is_ok() == <the condition for Ok>"), r.clone())
        }
        (true, Some((r, _))) => {
            let say = |t: &str| t.replace(&format!("{hidden}[0] != 0"), &format!("!{r}.is_ok()")).replace(&format!("{hidden}[0] == 0"), &format!("{r}.is_ok()"));
            (say(title), say(fix), say(free))
        }
        _ => (title.to_string(), fix.to_string(), free.to_string()),
    };
    format!(
        "{}:{}: {}: {title}\n      {sig}\n    {}\n    if intended, add to the ensures of {}\n        {fix}\n    or, if it is open on purpose, mark it after the ensures\n        free {free}",
        j.file,
        j.f.line,
        j.name,
        why,
        j.name
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{parse, Item};

    const FACT: &str = "proof fn determine(t: &[u64], pos: nat, n: nat, a: nat, b: nat)
        requires mark(t, pos, n, a), mark(t, pos, n, b)
        ensures a == b {}";

    fn subject() -> FnDef {
        let mut items = parse("pub fn adjust(t: &mut [u64], h: &mut [u64]) -> (r: usize)
            ensures mark(old(t), old(h)[0], 17, r),
                old(h)[0] < old(h)[1] ==> t == old(t),
                forall i in 0..old(h)[1]: t[old(h)[0] + i] == 0
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        f
    }

    fn inputs() -> Vec<(String, String)> {
        vec![("s_t".into(), "seq".into()), ("s_h".into(), "seq".into())]
    }

    #[test]
    fn instantiate_uniqueness_from_input_fields_and_constants() {
        let f = subject();
        let items = parse(FACT).unwrap();
        let found = relations(&f, &[&items, &items]);
        assert_eq!(found.len(), 1);
        let path = relation_path(&found[0], &inputs(), "v_r").unwrap();
        assert!(path.contains(r#"lemma_determine "s_t" "(sq_at s_h 0)" "17" "v_r_a" "v_r_b""#));
        assert!(relation_path(&found[0], &inputs()[..1], "v_r").is_none());
        let ranges = output_ranges(&f, "t", &inputs());
        assert_eq!(ranges.unchanged, ["(sq_at s_h 0) < (sq_at s_h 1)"]);
        assert_eq!(ranges.offsets, ["(sq_at s_h 0)"]);
        assert_eq!(ranges.ends, ["((sq_at s_h 0)) + ((sq_at s_h 1))"]);
    }

    #[test]
    fn uniqueness_from_derived_input_lengths() {
        let mut items = parse("pub fn op(t: &mut [u64], h: &[u64]) -> (r: usize)
            ensures mark(old(t), h.len() / 2, t.len() - 1, r),
                forall i in 0..h.len(): t[t.len() / 2 + i] == 0
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        let facts = parse(FACT).unwrap();
        let rel = relations(&f, &[&facts]);
        let path = relation_path(&rel[0], &inputs(), "v_r").unwrap();
        assert!(path.contains(r#""(DIV (sq_len s_h) 2)" "(DIFF (sq_len s_t) 1)""#));
        let ranges = output_ranges(&f, "t", &inputs());
        assert_eq!(ranges.offsets, ["(DIV (sq_len s_t) 2)"]);
    }

    #[test]
    fn output_equality_uses_the_result_on_either_side() {
        let mut items = parse("pub fn change(t: &mut [u64], h: &mut [u64]) -> (r: usize)
            ensures
                r == 0 ==> t == old(t),
                r != 0 ==> h == old(h) && t == old(t).put(0, r),
                old(t).put(r, 0) == t,
                t == old(t).put(0, r) ==> r != 0,
                t[0] == r
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        let dependencies = |name| f.ensures.iter().map(|e| update_depends_on(e, name, "r")).collect::<Vec<_>>();
        assert_eq!(dependencies("t"), [false, true, true, false, false]);
        assert_eq!(dependencies("h"), [false; 5]);
    }

    #[test]
    fn shifted_updates_can_be_guarded_by_the_result() {
        let mut items = parse("pub fn move_to(t: &mut [u64], h: &mut [u64]) -> (r: usize)
            ensures
                r != 7 ==> t == old(t),
                r == 7 ==> h == old(h),
                forall j in 0..old(h)[1]: r == 7 ==> t[3 + old(h)[0] + j] == old(t)[j]
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        let moved = output_ranges(&f, "t", &inputs());
        assert_eq!(moved.unchanged, ["~(v_r_a = 7)"]);
        assert_eq!(moved.offsets, ["(3 + (sq_at s_h 0))"]);
        assert_eq!(output_ranges(&f, "h", &inputs()).unchanged, ["v_r_a = 7"]);
    }

    #[test]
    fn adjacent_direct_intervals_share_one_cut() {
        let mut items = parse("pub fn merge(t: &mut [u64], h: &[u64]) -> (r: usize)
            ensures
                forall i in 1..h.len()/5: t[i] == old(t)[i],
                forall j in h.len()/5..t.len()/3: t[j] == 0,
                forall k in t.len()/3..t.len(): t[k+1] == 0,
                forall j in h.len()/5..t.len()/3: t[j] == 0
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        assert_eq!(output_ranges(&f, "t", &inputs()).cuts, ["(DIV (sq_len s_h) 5)"]);
        assert!(output_ranges(&f, "h", &inputs()).cuts.is_empty());
    }

    #[test]
    fn instantiate_displacements_in_result_units() {
        let mut items = parse("pub fn op(t: &mut [u64], h: &[u64]) -> (r: usize)
            ensures forall i in 0..h.len(): r != 0 ==> t[(r - 1) * (32 / 4) + i] == h[i]
            { return 0; }").unwrap();
        let Item::Fn(f) = items.pop().unwrap() else { panic!() };
        let ranges = output_ranges(&f, "t", &inputs());
        assert_eq!(ranges.relative, ["((DIFF v_r_b 1) * 8)"]);
        assert!(ranges.offsets.is_empty());
    }

    #[test]
    fn instantiate_nested_specification_arguments() {
        let facts = parse(FACT).unwrap();
        for (expr, accepted) in [("width(old(h), chunks(h.len(), 64))", true), ("chunks(r, 64)", false), ("chunks(h[0], 64)", false)] {
            let source = format!("pub fn op(t: &mut [u64], h: &mut [u64]) -> (r: usize)
                ensures mark(old(t), {expr}, 17, r)
                {{ return 0; }}");
            let mut items = parse(&source).unwrap();
            let Item::Fn(f) = items.pop().unwrap() else { panic!() };
            let relations = relations(&f, &[&facts]);
            let path = relations.first().and_then(|rel| relation_path(rel, &inputs(), "v_r"));
            assert_eq!(path.is_some(), accepted, "{expr}");
            if let Some(path) = path {
                assert!(path.contains("(spec_width s_h (spec_chunks (sq_len s_h) 64))"));
            }
        }
    }

    #[test]
    fn reject_nonfunctional_or_unchecked_relations() {
        for change in [
            FACT.replace("a == b", "a <= b"),
            FACT.replace("a == b", "a == a"),
            FACT.replace("pos, n, b", "n, pos, b"),
            FACT.replace("n, b)", "n, a)"),
            FACT.replace("mark(t, pos, n, b)", "other(t, pos, n, b)"),
            FACT.replace("ensures", ", a > 0 ensures"),
        ] {
            let items = parse(&change).unwrap();
            assert!(relations(&subject(), &[&items]).is_empty());
        }
        let mut items = parse(FACT).unwrap();
        let Item::Fn(f) = &mut items[0] else { panic!() };
        f.trusted = true;
        assert!(relations(&subject(), &[&items]).is_empty());
    }
}
