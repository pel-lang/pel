use super::{scan, Token};
use std::collections::BTreeSet;

struct Item<'a> {
    kind: &'a str,
    name: &'a str,
    public: bool,
    tokens: std::ops::Range<usize>,
}

fn items<'a>(tokens: &[Token<'a>]) -> Result<Vec<Item<'a>>, String> {
    let mut out = Vec::<Item>::new();
    let mut at = 0;
    while !tokens[at].1.is_empty() {
        let from = at;
        let line = tokens[at].0;
        let public = tokens[at].1 == "pub";
        at += usize::from(public);
        let kind = tokens[at].1;
        at += 1;
        if kind == "spec" {
            at += 1;
        }
        if public && kind != "fn" {
            return Err(format!("line {line}: only a function can be public"));
        }
        if !matches!(kind, "fn" | "spec" | "lemma" | "const" | "enum" | "fold") {
            return Err(format!("line {line}: expected a declaration"));
        }
        let name = tokens.get(at).map_or("", |t| t.1);
        let mut depth = 0;
        loop {
            let Some(&(_, t, _)) = tokens.get(at).filter(|t| !t.1.is_empty()) else {
                return Err(format!("line {line}: unfinished declaration '{name}'"));
            };
            at += 1;
            depth += i32::from(t == "{") - i32::from(t == "}");
            if depth <= 0 && (t == "}" || t == ";" && kind == "const") {
                break;
            }
        }
        if out.iter().any(|i| i.name == name) {
            return Err(format!("line {line}: duplicate name '{name}'"));
        }
        out.push(Item {
            kind,
            name,
            public,
            tokens: from..at,
        });
    }
    Ok(out)
}

pub fn exports(src: &str) -> Result<Vec<String>, String> {
    let tokens = scan(src)?;
    let found = items(&tokens)?;
    let public = found.iter().filter(|i| i.public);
    Ok(public.map(|i| i.name.to_string()).collect())
}

pub fn select(src: &str, name: &str) -> Result<String, String> {
    let tokens = scan(src)?;
    let items = items(&tokens)?;
    let Some(root) = items.iter().position(|i| i.public && i.name == name) else {
        return Err(format!("no public function '{name}'"));
    };
    let mut kept = BTreeSet::from([root]);
    let mut open = vec![root];
    while let Some(k) = open.pop() {
        for at in items[k].tokens.clone() {
            let (_, text, _) = tokens[at];
            let called = tokens[at + 1].1 == "(" && (at == 0 || tokens[at - 1].1 != ".");
            let used = items[..root].iter().position(|i| {
                i.name == text && (called || matches!(i.kind, "const" | "enum" | "fold"))
            });
            if let Some(next) = used.filter(|&n| kept.insert(n)) {
                open.push(next);
            }
        }
    }
    let mut out = String::with_capacity(src.len());
    let mut from = 0;
    for (k, item) in items.iter().enumerate() {
        let start = tokens[item.tokens.start].2;
        let last = tokens[item.tokens.end - 1];
        let end = last.2 + last.1.len();
        out.push_str(&src[from..start]);
        if kept.contains(&k) {
            let first = item.tokens.start + usize::from(item.public);
            out.push_str(&src[tokens[first].2..end]);
        } else {
            out.extend(src[start..end].chars().filter(|&c| c == '\n'));
        }
        from = end;
    }
    out.push_str(&src[from..]);
    Ok(out)
}
