use super::{scan, Token};
use std::collections::BTreeSet;

struct Item<'a> {
    kind: &'a str,
    name: &'a str,
    public: bool,
    tokens: std::ops::Range<usize>,
}

fn opens(token: &str) -> bool {
    matches!(
        token,
        "fn" | "spec" | "lemma" | "const" | "enum" | "struct" | "fold"
    )
}

fn uses<'a>(tokens: &[Token<'a>]) -> Result<Vec<&'a str>, String> {
    let mut out = Vec::new();
    let mut at = 0;
    while tokens[at].1 == "use" {
        let line = tokens[at].0;
        if tokens.get(at + 2).is_none_or(|t| t.1 != ";") {
            return Err(format!("line {line}: expected 'use name;'"));
        }
        out.push(tokens[at + 1].1);
        at += 3;
    }
    Ok(out)
}

fn items<'a>(tokens: &[Token<'a>]) -> Result<Vec<Item<'a>>, String> {
    let mut out = Vec::<Item>::new();
    let mut at = 3 * uses(tokens)?.len();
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
        if !opens(kind) {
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
            let next = tokens.get(at).map_or("", |t| t.1);
            let last = next.is_empty() || next == "pub" || opens(next);
            if depth <= 0 && last && (t == "}" || t == ";" && kind == "const") {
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

struct Text<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    items: Vec<Item<'a>>,
}

impl<'a> Text<'a> {
    fn new(source: &'a str) -> Result<Self, String> {
        let tokens = scan(source)?;
        let items = items(&tokens)?;
        Ok(Self {
            source,
            tokens,
            items,
        })
    }

    fn keep(&self, kept: &dyn Fn(usize) -> bool) -> String {
        let mut out = String::with_capacity(self.source.len());
        let used = uses(&self.tokens).map_or(0, |u| 3 * u.len());
        let mut from = match used {
            0 => 0,
            n => self.tokens[n - 1].2 + 1,
        };
        out.extend(self.source[..from].chars().filter(|&c| c == '\n'));
        for (k, item) in self.items.iter().enumerate() {
            let start = self.tokens[item.tokens.start].2;
            let last = self.tokens[item.tokens.end - 1];
            let end = last.2 + last.1.len();
            out.push_str(&self.source[from..start]);
            if kept(k) {
                let first = item.tokens.start + usize::from(item.public);
                out.push_str(&self.source[self.tokens[first].2..end]);
            } else {
                out.extend(self.source[start..end].chars().filter(|&c| c == '\n'));
            }
            from = end;
        }
        out.push_str(&self.source[from..]);
        out
    }
}

fn squeezed(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut blank = true;
    for line in text.lines() {
        if !(blank && line.trim().is_empty()) {
            out.push_str(line);
            out.push('\n');
        }
        blank = line.trim().is_empty();
    }
    if !blank {
        out.push('\n');
    }
    out
}

pub fn select(src: &str, name: &str, used: &[&str]) -> Result<String, String> {
    let main = Text::new(src)?;
    let names = uses(&main.tokens)?;
    if names.len() != used.len() {
        return Err(format!("supply the used files: {}", names.join(", ")));
    }
    let mut texts = Vec::new();
    for (k, (name, text)) in names.iter().zip(used).enumerate() {
        let text = Text::new(text).map_err(|e| format!("{name}: {e}"))?;
        let needs = uses(&text.tokens)?;
        if let Some(first) = needs.iter().find(|n| !names[..k].contains(n)) {
            return Err(format!("'{name}' uses '{first}': use '{first}' before it"));
        }
        texts.push(text);
    }
    texts.push(main);
    let last = texts.len() - 1;
    let main = &texts[last];
    let root = main.items.iter().position(|i| i.public && i.name == name);
    let Some(root) = root else {
        return Err(format!("no public function '{name}'"));
    };
    let all = texts.iter().enumerate();
    let all = all.flat_map(|(t, text)| (0..text.items.len()).map(move |k| (t, k)));
    let all = all.filter(|&x| x <= (last, root)).collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    for &(t, k) in &all {
        let name = texts[t].items[k].name;
        if !seen.insert(name) {
            return Err(format!("duplicate name '{name}'"));
        }
    }
    let mut kept = BTreeSet::from([(last, root)]);
    let mut open = vec![(last, root)];
    while let Some((t, k)) = open.pop() {
        let tokens = &texts[t].tokens;
        for at in texts[t].items[k].tokens.clone() {
            let text = tokens[at].1;
            let called = tokens[at + 1].1 == "(" && (at == 0 || tokens[at - 1].1 != ".");
            let used = all.iter().copied().find(|&(t, k)| {
                let item = &texts[t].items[k];
                item.name == text
                    && (called || matches!(item.kind, "const" | "enum" | "struct" | "fold"))
            });
            if let Some(next) = used.filter(|&n| n < (last, root) && kept.insert(n)) {
                open.push(next);
            }
        }
    }
    let mut out = String::new();
    for (t, text) in texts.iter().enumerate() {
        let part = text.keep(&|k| kept.contains(&(t, k)));
        if t == last {
            out.push_str(&part);
        } else {
            out.push_str(&squeezed(&part));
        }
    }
    Ok(out)
}
