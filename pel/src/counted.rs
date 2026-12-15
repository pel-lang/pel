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

fn longest(code: &[Vec<String>], at: usize, heads: &[usize], first: bool, seen: &mut Vec<usize>, memo: &mut HashMap<usize, u64>) -> Result<u64, String> {
    if !first && heads.contains(&at) {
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
            Some(t) => longest(code, t, heads, false, seen, memo)?,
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

struct LoopCost {
    label: String,
    head: usize,
    rate: u64,
    stride: u64,
    bound: String,
    measure: String,
}

impl LoopCost {
    fn potential(&self, amount: &str) -> String {
        let Self { rate, stride, .. } = *self;
        if stride == 1 {
            return format!("{rate} * {amount} + {rate}");
        }
        let unit = rate.div_ceil(stride);
        let tail = (stride - 1) * (rate - unit);
        format!("(if {amount} < {stride} then {rate} * {amount} else {unit} * {amount} + {tail}) + {rate}")
    }

    fn allowance(&self, state: &str) -> String {
        self.potential(&subst(&self.measure, "u", state))
    }

    fn entry_proof(&self, state: &str) -> String {
        let start = "simp [regs_def, UPDATE_def]; diffs";
        if self.stride == 1 {
            return format!("{start}; arith");
        }
        let initial = subst(&self.measure, "u", state);
        let Self { stride, bound, .. } = self;
        format!("{start}; cases_simp \"{initial} < {stride}\" [regs_def, UPDATE_def] >> {{ cases_simp \"{bound} < {stride}\" >> {{ simp []; arith }} }}")
    }
}

fn descending_stride(list: &[Vec<String>], head: usize, measure: &str) -> Option<u64> {
    let [zero, guard, done, width, cmp, split] = list.get(head..head + 6)? else { return None };
    let [op, low, initial] = &zero[..] else { return None };
    let [test, arg, n] = &guard[..] else { return None };
    let [mov, reg, chunk] = &width[..] else { return None };
    if op != "Movz" || initial != "0" || test != "Cmp" || arg != low || n == low || done.first()? != "Bhs"
        || mov != "Movz" || reg == n || cmp != &["Cmp", n, reg] || split.first()? != "Blo"
        || measure != format!("((regs u) {n})")
    {
        return None;
    }
    let small = succ(list, head + 5).ok()?.last().copied()??;
    let exit = succ(list, head + 2).ok()?.last().copied()??;
    let end = small + list.get(small..exit)?.iter().position(|w| w.first().is_some_and(|op| op == "Branch"))? + 1;
    let step = chunk.parse::<u64>().ok()?;
    let counter = n.parse::<u64>().ok()?;
    let retreats = |start: usize, stop: usize, delta: &str| -> Option<bool> {
        let [sub, inner @ .., branch] = list.get(start..stop)? else { return None };
        let stable = |w: &Vec<String>| match w.first().map(String::as_str) {
            Some("Stay" | "Strb") => true,
            Some("Add" | "Ldrb") => w.get(1).is_some_and(|d| d != n),
            Some("Ext") => crate::opt::decode_extended(&w.join(" ")).is_some_and(|(op, args)| {
                op == "Store" || op == "Packed" && args.first().is_some_and(|d| *d != counter)
            }),
            _ => false,
        };
        Some(sub == &["Subi", n, n, delta] && branch.first()? == "Branch"
            && succ(list, stop - 1).ok()? == [Some(head)] && inner.iter().all(stable))
    };
    ((2..=64).contains(&step) && retreats(head + 6, small, chunk)? && retreats(small, end, "1")?).then_some(step)
}

fn guarded_stride(list: &[Vec<String>], head: usize, measure: &str) -> Option<u64> {
    let test = list.get(head)?;
    if test.first()? == "Movz" {
        return descending_stride(list, head, measure);
    }
    if test.len() != 3 || test[0] != "Cmp" || list.get(head + 1)?.first()? != "Bhs" {
        return None;
    }
    let (i, n) = (&test[1], &test[2]);
    if measure != format!("(DIFF (r {n}) ((regs u) {i}))") {
        return None;
    }
    let exit = succ(list, head + 1).ok()?.last().copied()??;
    let body = list.get(head + 2..exit)?;
    let offset = body.iter().take_while(|w| w.first().is_some_and(|op| op == "Add")).count();
    let local = body.get(offset)?.first()? == "Movz";
    let mov = if local { &body[offset] } else { list.get(head.checked_sub(1)?)? };
    let guard = offset + usize::from(local);
    let [sub, cmp, tail] = body.get(guard..guard + 3)? else { return None };
    if mov.len() != 3 || mov[0] != "Movz" || sub.len() != 4 || sub[0] != "Sub" || sub[2] != *n || sub[3] != *i
        || cmp != &["Cmp", &sub[1], &mov[1]] || tail.first()? != "Blo"
        || [sub[1].as_str(), i, n].contains(&mov[1].as_str())
        || body[..offset].iter().any(|op| op.get(1) == Some(&mov[1])) {
        return None;
    }
    if !local && !body[guard + 3..].iter().all(|w| match w.first().map(String::as_str) {
        Some("Strb" | "Branch" | "Stay") => true,
        Some("Addi") => w.get(1) == Some(i),
        Some("Ext") => crate::opt::decode_extended(&w.join(" ")).is_some_and(|(op, _)| op == "Store"),
        _ => false,
    }) {
        return None;
    }
    let branch = head + 2 + guard + 2;
    let small = succ(list, branch).ok()?.last().copied()??;
    let step = mov[2].parse::<u64>().ok()?;
    let advances = |start: usize, end: usize, delta: &str| -> Option<bool> {
        let path = list.get(start..end)?;
        let [inner @ .., advance, jump] = path else { return None };
        Some((start..start + inner.len()).all(|pos| succ(list, pos).is_ok_and(|next| next == [Some(pos + 1)]))
            && advance == &["Addi", i, i, delta] && jump.first()? == "Branch"
            && succ(list, end - 1).ok()? == [Some(head)])
    };
    ((2..=64).contains(&step) && advances(branch + 1, small, &mov[2])? && advances(small, exit, "1")?).then_some(step)
}

fn loop_costs(list: &[Vec<String>], text: &mut String) -> Result<Vec<LoopCost>, String> {
    let mut costs = vec![];
    let mut changes = vec![];
    for (at, _) in text.match_indices("apply mloop ") {
        let args = quoted(&text[at..], 6).ok_or("the loop rule has an unexpected form")?;
        let (inv, measure) = (&args[3], &args[4]);
        let pc: usize = inv.split("p1 = q + ").nth(1).and_then(|r| r.split(|c: char| !c.is_ascii_digit()).next())
            .and_then(|x| x.parse().ok()).ok_or("no loop head in the invariant")?;
        let head = pc / 4;
        if pc % 4 != 0 || head >= list.len() {
            return Err("invalid loop head".into());
        }
        let rate = longest(list, head, &[head], true, &mut vec![], &mut HashMap::new())?;
        let measure = measure.strip_prefix("\\u. ").ok_or("the measure is not a function of the state")?;
        let ceiling = bound(measure, &known(inv))?;
        let rule = format!("apply mloop \"f\" \"R\" \"W\" \"{inv}\" \"\\u. {measure}\" \"{}\"", args[5]);
        if !text[at..].starts_with(&rule) {
            return Err("the loop rule has an unexpected form".into());
        }
        let statement = text[..at].rfind("have lt").ok_or("missing loop statement")?;
        let label = text[statement + 5..at].split_whitespace().next().ok_or("missing loop label")?;
        if !label.strip_prefix("lt").is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            || costs.iter().any(|l: &LoopCost| l.head == head || l.label == label)
        {
            return Err("invalid or repeated loop label or head".into());
        }
        let stride = guarded_stride(list, head, measure).unwrap_or(1);
        let item = LoopCost { label: label.to_string(), head, rate, stride, bound: ceiling, measure: measure.to_string() };
        let old = "==> ?u. reaches f R W t u /\\ (($G) u)\"";
        let index = text[statement..at].find(old).ok_or("the loop statement has an unexpected form")? + statement;
        changes.push((index..index + old.len(), format!("==> ?u. spent 0 ({}) f R W t u /\\ (($G) u)\"", item.allowance("t"))));
        changes.push((at..at + rule.len(), format!(
            "apply mloop_in \"f\" \"R\" \"W\" \"{inv}\" \"\\u. {measure}\" \"\\u. {}\" \"{}\" \"{rate}\" {{ intro; arith }}",
            item.allowance("u"), args[5]
        )));
        costs.push(item);
    }
    for (range, change) in changes.into_iter().rev() {
        text.replace_range(range, &change);
    }
    Ok(costs)
}

fn loop_entries(text: &mut String, costs: &[LoopCost]) -> Result<(), String> {
    let mut reached = vec![false; costs.len()];
    let mut offset = 0;
    let prefix = "obtain \"?w. reaches f R W (Mach $R $Z $C $P $H $N $V) w /\\ ";
    while let Some(start) = text[offset..].find(prefix) {
        let at = start + offset;
        let end = at + text[at..].find('\n').ok_or("unterminated loop entry")?;
        let (_, label) = text[at..end].split_once("\" { apply ").ok_or("unexpected loop entry")?;
        let id = costs.iter().position(|c| c.label == label.trim()).ok_or("no such loop at entry")?;
        reached[id] = true;
        let entry = "Mach $R $Z $C $P $H $N $V";
        let state = format!("({entry})");
        let term = costs[id].allowance(&state);
        let proof = costs[id].entry_proof(&state);
        let rewritten = format!("apply spent_from \"f\" \"R\" \"W\" \"{entry}\" \"$G\" \"{term}\"\n            {{ apply {label}");
        let goal = text[end..].find("have gw").ok_or("no end of the entry")? + end;
        let line = text[..goal].rfind('\n').ok_or("no end of the entry")?;
        let last = "exists \"w\"; split { assumption } { { assumption } | { simp_at ";
        let close = "assumption } }";
        let ex = text[goal..].find(last).ok_or("unexpected end of the entry")? + goal;
        let ex_end = text[ex..].find(close).ok_or("unexpected end of the entry")? + ex + close.len();
        if text[end..ex_end].contains(prefix) {
            return Err("overlapping loop entries".into());
        }
        text.replace_range(line..ex_end, &format!("\n            {{ {proof} }}"));
        text.replace_range(at..end, &rewritten);
        offset = at + rewritten.len();
    }
    if reached.contains(&false) {
        return Err("no entry into a counted loop".into());
    }
    *text = text.replace("conjs >> { { repeat { apply upd_low", "conjs >> { { arith } | { repeat { apply upd_low");
    Ok(())
}

fn entry_cost(list: &[Vec<String>], text: &mut String) -> Result<String, String> {
    if list.is_empty() {
        return Err("no instructions to count".into());
    }
    let loops = loop_costs(list, text)?;
    let heads: Vec<_> = loops.iter().map(|l| l.head).collect();
    let prefix = longest(list, 0, &heads, true, &mut vec![], &mut HashMap::new())?;
    if !loops.is_empty() {
        loop_entries(text, &loops)?;
    }
    Ok(combined_bound(prefix, &loops))
}

fn combined_bound(prefix: u64, loops: &[LoopCost]) -> String {
    if let Some(entry) = loops.iter().max_by_key(|l| l.rate) {
        if entry.stride > 1 && loops.iter().all(|l| l.stride == entry.stride && l.bound == entry.bound) {
            return format!("({prefix} + ({}))", entry.potential(&entry.bound));
        }
    }
    let Some(exit) = loops.iter().map(|l| l.rate).max() else {
        return prefix.to_string();
    };
    let mut terms: Vec<(&str, u64)> = vec![];
    for entry in loops {
        if let Some((_, rate)) = terms.iter_mut().find(|(key, _)| *key == entry.bound) {
            *rate = (*rate).max(entry.rate);
        } else {
            terms.push((&entry.bound, entry.rate));
        }
    }
    terms.into_iter().fold(format!("({prefix} + {exit})"), |v, (amount, rate)| format!("({v} + ({rate} * {amount}))"))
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
    if pro.contains("apply mloop_") {
        return Err("the loop rule has no counting proof".into());
    }
    let mut text = pro.replacen(&format!("theorem {n}_pro:"), &format!("theorem {n}_counted:"), 1);
    let bound = entry_cost(&list, &mut text)?;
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

#[cfg(test)]
mod tests {
    use super::*;

    fn listing(text: &[&str]) -> Vec<Vec<String>> {
        text.iter().map(|line| line.split_whitespace().map(str::to_string).collect()).collect()
    }

    fn cost(code: &[Vec<String>], start: usize, heads: &[usize]) -> Result<u64, String> {
        longest(code, start, heads, true, &mut vec![], &mut HashMap::new())
    }

    #[test]
    fn alternatives_share_a_prefix_and_can_have_different_iteration_costs() {
        let code = listing(&[
            "Blo 16", "Stay", "Bne 18446744073709551612", "Ret",
            "Stay", "Stay", "Bne 18446744073709551608", "Ret",
        ]);
        assert_eq!(cost(&code, 0, &[1, 4]).unwrap(), 1);
        assert_eq!(cost(&code, 1, &[1]).unwrap(), 3);
        assert_eq!(cost(&code, 4, &[4]).unwrap(), 4);
        assert!(cost(&code, 0, &[1]).is_err());
        let later = listing(&["Bne 0", "Stay", "Blo 0", "Ret"]);
        assert!(cost(&later, 0, &[0]).is_err());
    }

    #[test]
    fn bounds_group_equal_entry_values_and_keep_independent_limits() {
        let limits = [(9, "(r 4)"), (7, "(r 4)"), (5, "(r 3)")];
        let loops: Vec<_> = limits.into_iter().enumerate().map(|(head, (rate, amount))| LoopCost {
            label: format!("lt{head}"), head, rate, stride: 1, bound: amount.into(), measure: "((regs u) 5)".into()
        }).collect();
        assert_eq!(combined_bound(2, &loops[..1]), "((2 + 9) + (9 * (r 4)))");
        assert_eq!(combined_bound(2, &loops[..2]), combined_bound(2, &loops[..1]));
        assert_eq!(combined_bound(2, &loops), "(((2 + 9) + (9 * (r 4))) + (5 * (r 3)))");
        assert_eq!(combined_bound(2, &[]), "2");
        assert!(loop_entries(&mut String::new(), &loops).is_err());
        assert!(loop_costs(&listing(&["Ret"]), &mut "apply mloop ".to_string()).is_err());
    }

    #[test]
    fn guarded_stride_tracks_both_advances_and_the_count_register() {
        let mut code = listing(&[
            "Cmp 6 4", "Bhs 52", "Movz 10 8", "Sub 12 4 6", "Cmp 12 10", "Blo 20", "Stay", "Stay",
            "Addi 6 6 8", "Branch 18446744073709551580", "Stay", "Stay", "Addi 6 6 1",
            "Branch 18446744073709551564", "Ret",
        ]);
        let measure = "(DIFF (r 4) ((regs u) 6))";
        assert_eq!(cost(&code, 0, &[0]).unwrap(), 10);
        assert_eq!(guarded_stride(&code, 0, measure), Some(8));
        assert_eq!(guarded_stride(&code, 0, "(DIFF (r 3) ((regs u) 6))"), None);
        for (idx, altered) in [
            (0, "Cmp 6 5"), (1, "Blo 52"), (2, "Movz 10 7"), (3, "Sub 12 6 4"), (4, "Cmp 10 12"),
            (5, "Blo 24"), (6, "Branch 12"), (8, "Addi 6 6 1"), (9, "Branch 0"),
            (12, "Addi 6 6 8"), (13, "Branch 4"),
        ] {
            let mut bad = code.clone();
            bad[idx] = listing(&[altered]).remove(0);
            assert_eq!(guarded_stride(&bad, 0, measure), None, "{altered}");
        }
        for stride in [2, 3, 4, 8, 11, 16, 32, 64] {
            code[2][2] = stride.to_string();
            code[8][3] = stride.to_string();
            assert_eq!(guarded_stride(&code, 0, measure), Some(stride));
            let entry = LoopCost {
                label: "lt0".into(), head: 0, rate: 10, stride, bound: "(r 4)".into(), measure: measure.into(),
            };
            let unit = 10u64.div_ceil(stride);
            let balance = |n| unit * n + (10 - unit) * u64::min(n, stride - 1) + 10;
            for n in 1..=4096 {
                let step = if n < stride { 1 } else { stride };
                assert!(balance(n - step) + 10 <= balance(n));
                assert!(balance(n) <= 10 * n + 10);
            }
            if stride == 8 {
                assert_eq!(combined_bound(1, &[entry]), "(1 + ((if (r 4) < 8 then 10 * (r 4) else 2 * (r 4) + 56) + 10))");
            }
        }
    }

    #[test]
    fn guarded_stride_tracks_an_invariant_width() {
        let code = listing(&[
            "Movz 11 8", "Cmp 6 3", "Bhs 44", "Add 10 2 6", "Sub 12 3 6", "Cmp 12 11", "Blo 16",
            "Ext (Ldsr 3 0 13 0 10 3 0)", "Addi 6 6 8", "Branch 18446744073709551584",
            "Strb 4 0 10", "Addi 6 6 1", "Branch 18446744073709551572", "Ret",
        ]);
        let measure = "(DIFF (r 3) ((regs u) 6))";
        assert_eq!(guarded_stride(&code, 1, measure), Some(8));
        for (idx, altered) in [
            (0, "Movz 11 7"), (0, "Mov 11 8"), (3, "Add 11 2 6"), (4, "Sub 11 3 6"),
            (5, "Cmp 12 10"), (6, "Blo 12"), (7, "Movz 11 2"), (8, "Addi 6 6 7"),
            (10, "Ext (Ldsr 3 1 11 0 10 3 0)"), (11, "Addi 6 6 8"), (12, "Branch 0"),
        ] {
            let mut bad = code.clone();
            bad[idx] = listing(&[altered]).remove(0);
            assert_eq!(guarded_stride(&bad, 1, measure), None, "{altered}");
        }
    }

    #[test]
    fn backward_stride_reaches_a_shared_exit() {
        let code = listing(&[
            "Movz 10 0", "Cmp 10 7", "Bhs 76", "Movz 12 8", "Cmp 7 12", "Blo 28",
            "Subi 7 7 8", "Add 10 3 7", "Add 11 2 7", "Ext (Ldsr 3 1 11 0 11 3 0)",
            "Ext (Ldsr 3 0 11 0 10 3 0)", "Branch 18446744073709551572",
            "Subi 7 7 1", "Add 10 3 7", "Add 11 2 7", "Ldrb 11 0 11", "Strb 11 0 10",
            "Branch 18446744073709551548", "Stay", "Stay", "Stay", "Ret",
        ]);
        let measure = "((regs u) 7)";
        assert_eq!(guarded_stride(&code, 0, measure), Some(8));
        assert_eq!(guarded_stride(&code, 0, "((regs u) 6)"), None);
        for (idx, altered) in [
            (0, "Movz 10 1"), (1, "Cmp 7 10"), (2, "Bhs 52"), (3, "Movz 12 7"), (4, "Cmp 12 7"),
            (5, "Blo 24"), (6, "Subi 7 7 1"), (7, "Add 7 3 7"), (8, "Branch 8"),
            (9, "Ext (Ldsr 3 1 7 0 11 3 0)"), (10, "Blr 4"), (11, "Branch 0"),
            (12, "Subi 7 7 8"), (13, "Add 7 3 7"), (15, "Ldrb 7 0 11"), (17, "Branch 4"),
        ] {
            let mut bad = code.clone();
            bad[idx] = listing(&[altered]).remove(0);
            assert_eq!(guarded_stride(&bad, 0, measure), None, "{idx} {altered}");
        }
        let branch = |rate, stride| LoopCost {
            label: "lt1".into(), head: 0, rate, stride, bound: "(r 4)".into(), measure: measure.into(),
        };
        let same = [branch(10, 8), branch(12, 8)];
        let mixed = [branch(10, 8), branch(12, 1)];
        assert_eq!(combined_bound(3, &same), "(3 + ((if (r 4) < 8 then 12 * (r 4) else 2 * (r 4) + 70) + 12))");
        assert_eq!(combined_bound(3, &mixed), "((3 + 12) + (12 * (r 4)))");
        for n in 0..=4096 {
            let cost = |rate| 3 + rate + if n < 8 { rate * n } else { 2 * n + (rate - 2) * 7 };
            assert!(cost(10) <= cost(12));
            assert!(cost(12) <= 15 + 12 * n);
        }
    }

    #[test]
    fn a_known_exit_without_a_loop_still_counts_every_branch() {
        let code = listing(&["Blo 8", "Stay", "Ret"]);
        assert_eq!(entry_cost(&code, &mut String::new()).unwrap(), "3");
        assert!(entry_cost(&[], &mut String::new()).is_err());
        assert!(entry_cost(&listing(&["Branch 0"]), &mut String::new()).is_err());
        assert!(entry_cost(&listing(&["Branch 8"]), &mut String::new()).is_err());
    }
}
