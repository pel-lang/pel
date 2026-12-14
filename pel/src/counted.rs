use std::collections::HashMap;

pub fn step_limit(root: &std::path::Path) -> Result<Option<[u32; 2]>, String> {
    let text = match std::fs::read_to_string(root.join("pel.toml")) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("pel.toml: {e}")),
    };
    let mut limit = None;
    for (line, item) in text.lines().enumerate() {
        let item = item.split('#').next().unwrap_or("").trim();
        let (name, value) = item.split_once('=').unwrap_or((item, ""));
        if name.trim() != "step_limit" {
            continue;
        }
        let fail = || format!("pel.toml:{}: write step_limit = [base, per_byte] with two nonnegative 32-bit integers", line + 1);
        if limit.is_some() {
            return Err(format!("pel.toml:{}: duplicate step_limit", line + 1));
        }
        let pair = value.trim().strip_prefix('[').and_then(|s| s.strip_suffix(']')).ok_or_else(fail)?;
        let (base, rate) = pair.split_once(',').ok_or_else(fail)?;
        limit = Some([base.trim().parse().map_err(|_| fail())?, rate.trim().parse().map_err(|_| fail())?]);
    }
    Ok(limit)
}

pub fn limit_theory([base, rate]: [u32; 2], bound: &str) -> String {
    include_str!("step_limit.thy").replace("@BASE@", &base.to_string()).replace("@RATE@", &rate.to_string()).replace("@BOUND@", bound)
}

pub struct Counted {
    pub text: String,
    pub bound: String,
    pub shown: String,
    pub loops: usize,
}

fn block(text: &str, head: &str) -> Option<String> {
    let at = text.find(head)?;
    let end = text[at..].find("\nqed\n")?;
    Some(text[at..at + end + 5].to_string())
}

fn group(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    if !s.starts_with('(') {
        let end = s.find(|c: char| c.is_whitespace() || c == ')').unwrap_or(s.len());
        return Some((&s[..end], &s[end..]));
    }
    let mut depth = 0;
    for (i, c) in s.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some((&s[1..i], &s[i + 1..]));
                }
            }
            _ => {}
        }
    }
    None
}

fn instrs(code: &str, name: &str) -> Result<Vec<Vec<String>>, String> {
    let head = format!("define {name}_code = ");
    let at = code.find(&head).ok_or("no code listing")? + head.len();
    let mut rest = code[at..].split(';').next().unwrap_or("").trim();
    let mut out = vec![];
    loop {
        while rest.starts_with('(') && rest.ends_with(')') && group(rest).is_some_and(|(_, r)| r.trim().is_empty()) {
            rest = rest[1..rest.len() - 1].trim();
        }
        if rest == "Nil" {
            return Ok(out);
        }
        let r = rest.strip_prefix("Cons ").ok_or("the code is not a list of instructions")?;
        let (i, r) = group(r).ok_or("unbalanced code")?;
        let mut words: Vec<String> = vec![];
        let mut t = i.trim();
        while !t.is_empty() {
            let (w, r) = group(t).ok_or("unbalanced instruction")?;
            words.push(if t.starts_with('(') { format!("({w})") } else { w.to_string() });
            t = r.trim();
        }
        out.push(words);
        rest = r.trim();
    }
}

const WORD: u128 = 1 << 64;

fn succ(code: &[Vec<String>], i: usize) -> Result<Vec<Option<usize>>, String> {
    let w = &code[i];
    let to = |off: &str| -> Result<Option<usize>, String> {
        let o: u128 = off.parse().map_err(|_| format!("branch offset {off}"))?;
        let t = (4 * i as u128 + o) % WORD;
        if t % 4 != 0 || (t / 4) as usize >= code.len() {
            return Err(format!("a branch at instruction {i} leaves the code"));
        }
        Ok(Some((t / 4) as usize))
    };
    let next = || if i + 1 < code.len() { Ok(Some(i + 1)) } else { Err(format!("the code runs past its end at instruction {i}")) };
    Ok(match w[0].as_str() {
        "Ret" => vec![None],
        "Branch" => vec![to(&w[1])?],
        "Cbz" => vec![next()?, to(&w[2])?],
        "Bne" | "Blo" | "Bhs" => vec![next()?, to(&w[1])?],
        "Blr" => return Err("it calls another function: there is no counted rule for a call yet".into()),
        "Undefined" => return Err("an undefined instruction".into()),
        "Ext" if w.get(1).is_some_and(|s| s.starts_with("(Bcond ")) => {
            let (name, args) = crate::opt::decode_extended(&w.join(" ")).ok_or("unrecognized conditional branch")?;
            if name != "Beq" || args.len() != 1 {
                return Err("unsupported conditional branch".into());
            }
            vec![next()?, to(&args[0].to_string())?]
        }
        "Ext" if ["(Bcond", "(Cbr", "(Tbr", "(Bl", "(Breg"].iter().any(|b| w[1].starts_with(b)) => return Err(format!("the branch {} is not counted yet", w[1])),
        _ => vec![next()?],
    })
}

fn longest(code: &[Vec<String>], at: usize, head: Option<usize>, first: bool, seen: &mut Vec<usize>, memo: &mut HashMap<usize, u64>) -> Result<u64, String> {
    if !first && Some(at) == head {
        return Ok(0);
    }
    if let Some(v) = memo.get(&at).filter(|_| !first) {
        return Ok(*v);
    }
    if seen.contains(&at) {
        return Err("a loop in the code that is not the counted loop".into());
    }
    seen.push(at);
    let mut best = 0;
    for s in succ(code, at)? {
        let v = match s {
            None => 0,
            Some(t) => longest(code, t, head, false, seen, memo)?,
        };
        best = best.max(v);
    }
    seen.pop();
    if !first {
        memo.insert(at, best + 1);
    }
    Ok(best + 1)
}

#[derive(Debug)]
enum T {
    Atom(String),
    App(Vec<T>),
    Bin(String, Box<T>, Box<T>),
}

fn parse(s: &str) -> Option<T> {
    let toks: Vec<String> = {
        let mut v = vec![];
        let mut cur = String::new();
        for c in s.chars() {
            if c == '(' || c == ')' || c == '+' || c == '*' || c.is_whitespace() {
                if !cur.is_empty() {
                    v.push(std::mem::take(&mut cur));
                }
                if !c.is_whitespace() {
                    v.push(c.to_string());
                }
            } else {
                cur.push(c);
            }
        }
        if !cur.is_empty() {
            v.push(cur);
        }
        v
    };
    fn sum(t: &[String], i: &mut usize) -> Option<T> {
        let mut l = prod(t, i)?;
        while *i < t.len() && t[*i] == "+" {
            *i += 1;
            l = T::Bin("+".into(), Box::new(l), Box::new(prod(t, i)?));
        }
        Some(l)
    }
    fn prod(t: &[String], i: &mut usize) -> Option<T> {
        let mut l = app(t, i)?;
        while *i < t.len() && t[*i] == "*" {
            *i += 1;
            l = T::Bin("*".into(), Box::new(l), Box::new(app(t, i)?));
        }
        Some(l)
    }
    fn app(t: &[String], i: &mut usize) -> Option<T> {
        let mut parts = vec![];
        while *i < t.len() && t[*i] != ")" && t[*i] != "+" && t[*i] != "*" {
            if t[*i] == "(" {
                *i += 1;
                let x = sum(t, i)?;
                if t.get(*i)? != ")" {
                    return None;
                }
                *i += 1;
                parts.push(x);
            } else {
                parts.push(T::Atom(t[*i].clone()));
                *i += 1;
            }
        }
        match parts.len() {
            0 => None,
            1 => parts.pop(),
            _ => Some(T::App(parts)),
        }
    }
    let mut i = 0;
    let t = sum(&toks, &mut i)?;
    (i == toks.len()).then_some(t)
}

fn exact(t: &T) -> bool {
    match t {
        T::Atom(a) => a.chars().all(|c| c.is_ascii_digit()),
        T::Bin(_, a, b) => exact(a) && exact(b),
        T::App(p) => matches!(p.as_slice(), [T::Atom(f), T::Atom(n)] if f == "r" && n.chars().all(|c| c.is_ascii_digit())),
    }
}

fn reg(t: &T) -> Option<String> {
    match t {
        T::App(p) => match p.as_slice() {
            [T::App(q), T::Atom(n)] if n.chars().all(|c| c.is_ascii_digit()) => match q.as_slice() {
                [T::Atom(a), T::Atom(u)] if a == "regs" && u == "u" => Some(n.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn upper(t: &T, known: &HashMap<String, String>) -> Result<String, String> {
    Ok(match t {
        T::Atom(a) if a.chars().all(|c| c.is_ascii_digit()) => a.clone(),
        T::Atom(a) => return Err(format!("the measure uses {a}, which is not fixed at entry")),
        T::Bin(op, a, b) => format!("({} {op} {})", upper(a, known)?, upper(b, known)?),
        T::App(p) => match p.as_slice() {
            [T::Atom(f), a, b] if f == "DIFF" && exact(b) => format!("(DIFF {} {})", upper(a, known)?, upper(b, known)?),
            [T::Atom(f), a, _] if f == "DIFF" => upper(a, known)?,
            [T::Atom(f), T::Atom(n)] if f == "r" && n.chars().all(|c| c.is_ascii_digit()) => format!("(r {n})"),
            [T::Atom(f), a, b] if f == "DIV" => format!("(DIV {} {})", upper(a, known)?, upper(b, known)?),
            _ => match reg(t).and_then(|n| known.get(&n).cloned()) {
                Some(e) => e,
                None => return Err("the measure is not bounded by the inputs at entry (only DIFF, +, * of entry registers, numbers, and registers the invariant bounds by them)".into()),
            },
        },
    })
}

fn top(s: &str, word: &str) -> Option<usize> {
    let mut d = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '(' => d += 1,
            ')' => d -= 1,
            _ if d == 0 && s[i..].starts_with(word) => return Some(i),
            _ => {}
        }
    }
    None
}

fn outer(s: &str) -> &str {
    let t = s.trim();
    if t.starts_with('(') && term(t) == Some(t) {
        outer(&t[1..t.len() - 1])
    } else {
        t
    }
}

fn bound(s: &str, known: &HashMap<String, String>) -> Result<String, String> {
    let t = outer(s);
    if let Some(rest) = t.strip_prefix("if ") {
        let th = top(rest, " then ").ok_or("the measure could not be read")?;
        let el = top(&rest[th..], " else ").ok_or("the measure could not be read")? + th;
        let (a, b) = (&rest[th + 6..el], &rest[el + 6..]);
        return Ok(format!("({} + {})", bound(a, known)?, bound(b, known)?));
    }
    upper(&parse(t).ok_or("the measure could not be read")?, known)
}

fn term(s: &str) -> Option<&str> {
    let s = s.trim_start();
    if s.starts_with('(') {
        let mut d = 0;
        for (i, c) in s.char_indices() {
            match c {
                '(' => d += 1,
                ')' => {
                    d -= 1;
                    if d == 0 {
                        return Some(&s[..=i]);
                    }
                }
                _ => {}
            }
        }
        None
    } else {
        s.split(|c: char| c.is_whitespace() || c == ')').next().filter(|x| !x.is_empty())
    }
}

fn known(inv: &str) -> HashMap<String, String> {
    let mut out = HashMap::new();
    for n in 0..32 {
        for (pat, eq) in [(format!("(k {n}) = "), true), (format!("(k {n}) <= "), false), (format!("k {n} = "), true)] {
            let mut rest = inv;
            while let Some(i) = rest.find(&pat) {
                let prev = rest[..i].chars().last();
                let after = &rest[i + pat.len()..];
                rest = after;
                if pat.starts_with('k') && prev.is_some_and(|c| c.is_ascii_alphanumeric() || c == '(' || c == '_') {
                    continue;
                }
                let _ = eq;
                if let Some(e) = term(after).and_then(parse) {
                    if let Ok(u) = upper(&e, &HashMap::new()) {
                        out.entry(n.to_string()).or_insert(u);
                    }
                }
            }
        }
    }
    out
}

fn quoted(s: &str, n: usize) -> Option<Vec<String>> {
    let mut out = vec![];
    let mut rest = s;
    for _ in 0..n {
        let a = rest.find('"')?;
        let b = rest[a + 1..].find('"')? + a + 1;
        out.push(rest[a + 1..b].to_string());
        rest = &rest[b + 1..];
    }
    Some(out)
}

fn subst(s: &str, var: &str, val: &str) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '$';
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

fn shown(bound: &str, pro: &str) -> String {
    let mut out = bound.to_string();
    for line in pro.lines() {
        let l = line.trim().trim_end_matches("/\\").trim();
        if let Some((a, b)) = l.split_once(" = r ") {
            if let (Some(x), true) = (a.strip_prefix("sq_len s_"), b.chars().all(|c| c.is_ascii_digit())) {
                out = out.replace(&format!("(r {b})"), &format!("{x}.len()"));
            }
        }
    }
    out
}

pub fn theory(name: &str, body: &str, code: &str) -> Result<Counted, String> {
    let n = format!("pel_{name}");
    let list = instrs(code, &n)?;
    for i in 0..list.len() {
        succ(&list, i)?;
    }
    let pro = block(body, &format!("theorem {n}_pro:")).ok_or("no single-function proof to count (the function calls others)")?;
    let contract = block(body, &format!("theorem {n}_contract:")).ok_or("no contract theorem")?;
    let start = "?u. reaches f R W (Mach r z c q h nf vf) u /\\ ";
    if !pro.contains(start) {
        return Err("the proof does not have the expected form".into());
    }
    let loops = pro.matches("apply mloop ").count();
    if loops > 1 || pro.contains("apply mloop_") {
        return Err(format!("{loops} loops: only one loop is counted for now"));
    }
    let mut text = pro.replacen(&format!("theorem {n}_pro:"), &format!("theorem {n}_counted:"), 1);
    let (bound, inner) = match loops {
        0 => {
            let b = longest(&list, 0, None, true, &mut vec![], &mut HashMap::new())?;
            (b.to_string(), None)
        }
        _ => {
            let at = text.find("apply mloop ").unwrap();
            let args = quoted(&text[at..], 6).ok_or("the loop rule has an unexpected form")?;
            let (inv, meas) = (&args[3], &args[4]);
            let pc: usize = inv.split("p1 = q + ").nth(1).and_then(|r| r.split(|c: char| !c.is_ascii_digit()).next()).and_then(|x| x.parse().ok()).ok_or("no loop head in the invariant")?;
            let head = pc / 4;
            let a = longest(&list, 0, Some(head), true, &mut vec![], &mut HashMap::new())?;
            let c = longest(&list, head, Some(head), true, &mut vec![], &mut HashMap::new())?;
            let mbody = meas.strip_prefix("\\u. ").ok_or("the measure is not a function of the state")?;
            let ub = bound(mbody, &known(inv))?;
            let pot = |state: &str| format!("{c} * {} + {c}", subst(mbody, "u", state));
            let old = format!("apply mloop \"f\" \"R\" \"W\" \"{inv}\" \"{meas}\" \"{}\"", args[5]);
            if !text.contains(&old) {
                return Err("the loop rule has an unexpected form".into());
            }
            text = text.replacen(&old, &format!("apply mloop_in \"f\" \"R\" \"W\" \"{inv}\" \"{meas}\" \"\\u. {}\" \"{}\" \"{c}\" {{ intro; arith }}", pot("u"), args[5]), 1);
            let lt = "==> ?u. reaches f R W t u /\\ (($G) u)\"";
            if text.matches(lt).count() != 1 {
                return Err("the loop statement has an unexpected form".into());
            }
            text = text.replacen(lt, &format!("==> ?u. spent 0 ({}) f R W t u /\\ (($G) u)\"", pot("t")), 1);
            let ob = "obtain \"?w. reaches f R W (Mach $R $Z $C $P $H $N $V) w /\\ ";
            let o = text.find(ob).ok_or("no entry into the loop")?;
            let lt_at = text[o..].find("\" { apply lt").ok_or("no entry into the loop")? + o;
            let entry = "Mach $R $Z $C $P $H $N $V";
            text = format!("{}apply spent_from \"f\" \"R\" \"W\" \"{entry}\" \"$G\" \"{}\"\n            {{ apply lt{}", &text[..o], pot(&format!("({entry})")), &text[lt_at + "\" { apply lt".len()..]);
            let gw = text.find("have gw").ok_or("no end of the entry")?;
            let line_end = text[gw..].find('\n').ok_or("no end of the entry")? + gw;
            let ex = text[line_end..].find("exists \"w\"; split { assumption } { { assumption } | { simp_at ").ok_or("no end of the entry")? + line_end;
            let ex_end = text[ex..].find("assumption } }").ok_or("no end of the entry")? + ex + "assumption } }".len();
            let line_start = text[..gw].rfind('\n').unwrap_or(0);
            text = format!("{}\n            {{ simp [regs_def, UPDATE_def]; diffs; arith }}{}", &text[..line_start], &text[ex_end..]);
            text = text.replace("conjs >> { { repeat { apply upd_low", "conjs >> { { arith } | { repeat { apply upd_low");
            (format!("(({} + {c}) + ({c} * {ub}))", a), Some(c))
        }
    };
    let _ = inner;
    text = text.replacen(start, &format!("?u. spent 0 ({bound}) f R W (Mach r z c q h nf vf) u /\\ "), 1);
    let mut fixed = String::new();
    let mut rest = text.as_str();
    while let Some(i) = rest.find("apply reach_here") {
        fixed += &rest[..i];
        let after = &rest[i + "apply reach_here".len()..];
        if after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
            fixed += "apply reach_here";
        } else {
            fixed += "apply reach_here_in { arith }";
        }
        rest = after;
    }
    fixed += rest;
    let text = fixed;
    let stmt_end = pro.find("\nproof\n").ok_or("no proof")?;
    let after = pro[..stmt_end].split(start).nth(1).ok_or("no goal")?.to_string();
    let args = contract.split(&format!("apply {n}_runs ")).nth(1).and_then(|r| r.split(" >> ").next()).ok_or("the contract proof has an unexpected form")?.to_string();
    let obt = contract.find("  obtain \"?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ ").ok_or("the contract proof has an unexpected form")?;
    let fin_start = obt + "  obtain \"?k z1 c1 p1 h1 nf1 vf1. reaches f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ ".len();
    let fin_end = contract[fin_start..].find("\"\n").ok_or("the contract proof has an unexpected form")? + fin_start;
    let fin = &contract[fin_start..fin_end];
    let runs_end = contract[fin_end..].find(" }\n").ok_or("the contract proof has an unexpected form")? + fin_end + 3;
    let mut bnd = contract[..obt].to_string();
    bnd += &format!(
        "  obtain \"?u. spent 0 ({bound}) f R W (Mach r z c q h nf vf) u /\\ {after}\"\n    {{ apply {n}_counted {args} >> {{ assumption | auto }} }}\n  \
         obtain \"?k z1 c1 p1 h1 j nf1 vf1. 0 + j <= ({bound}) /\\ took j f R W (Mach r z c q h nf vf) (Mach k z1 c1 p1 h1 nf1 vf1) /\\ {fin}\"\n    \
         {{ apply at_reach_in \"f\" \"R\" \"W\" \"Mach r z c q h nf vf\" \"u\" \"\\k z1 c1 p1 h1. {fin}\" \"0\" \"{bound}\" >> assumption }}\n"
    );
    bnd += &contract[runs_end..];
    let bnd = bnd
        .replacen(&format!("theorem {n}_contract:"), &format!("theorem {n}_steps:"), 1)
        .replacen(&format!("meets f q n {n}_writes"), &format!("meets_in (\\r. {bound}) f q n {n}_writes"), 1)
        .replacen("unfold [meets_def]", "unfold [meets_in_def]", 1)
        .replacen("exists \"k\" \"z1\" \"c1\" \"h1\" \"nf1\" \"vf1\"\n", "exists \"k\" \"z1\" \"c1\" \"h1\" \"j\" \"nf1\" \"vf1\"\n", 1)
        .replacen("conjs >> { {", "conjs >> { arith | {", 1);
    if !bnd.contains("meets_in (") || !bnd.contains("\"j\"") {
        return Err("the contract proof has an unexpected form".into());
    }
    Ok(Counted { text: format!("{text}\n{bnd}"), shown: shown(&bound, &pro), bound, loops })
}
