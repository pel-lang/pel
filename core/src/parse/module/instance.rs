use super::super::{builtin, identifier, SOURCE};
use super::{items, Item, Places, Text, Token, MARK};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn concrete(name: &str) -> String {
    format!("'{name}' needs type arguments, choose a concrete function that calls it")
}

pub(super) fn arguments(tokens: &[Token], at: usize) -> Option<usize> {
    if tokens.get(at + 1)?.1 != "[" {
        return None;
    }
    let mut i = at + 2;
    while let Some(&(_, word, _)) = tokens.get(i) {
        if word == "]" {
            return (tokens.get(i + 1)?.1 == "(").then_some(i);
        }
        if word != "," && !word.starts_with(|c: char| c == '_' || c.is_ascii_alphanumeric()) {
            break;
        }
        i += 1;
    }
    None
}

fn list<'a>(tokens: &[Token<'a>], at: usize, end: usize) -> Result<Vec<&'a str>, String> {
    let (line, name, _) = tokens[at];
    let mut names = Vec::new();
    for (i, &(_, word, _)) in tokens[at + 2..end].iter().enumerate() {
        if (i % 2 == 1) != (word == ",") {
            return Err(format!(
                "line {line}: expected comma-separated types for '{name}'"
            ));
        }
        if word != "," {
            names.push(word);
        }
    }
    if names.is_empty() {
        return Err(format!("line {line}: empty type list for '{name}'"));
    }
    Ok(names)
}

pub(super) fn parameters<'a>(tokens: &[Token<'a>], item: &Item) -> Result<Vec<&'a str>, String> {
    let at = item.word();
    if !matches!(item.kind, "fn" | "spec") || tokens.get(at + 1).map(|t| t.1) != Some("[") {
        return Ok(Vec::new());
    }
    let (line, name, _) = tokens[at];
    if item.public || item.outside || tokens[at - 1].1 != "fn" {
        return Err(format!(
            "line {line}: only a helper or a spec function can take type parameters"
        ));
    }
    if !identifier(name) {
        return Err(format!(
            "line {line}: expected a function name, found '{name}'"
        ));
    }
    let end = arguments(tokens, at).ok_or_else(|| {
        format!("line {line}: expected type parameters in brackets after '{name}'")
    })?;
    let names = list(tokens, at, end)?;
    let mut seen = BTreeSet::new();
    for &param in &names {
        if !identifier(param) || builtin(param).is_some() || param == name {
            return Err(format!("line {line}: invalid type parameter '{param}'"));
        }
        if !seen.insert(param) {
            return Err(format!("line {line}: duplicate type parameter '{param}'"));
        }
    }
    Ok(names)
}

fn type_slot(text: &Text, at: usize) -> bool {
    if matches!(text.word(at + 1), "::" | "{") {
        return true;
    }
    let before = |i| text.word(at.saturating_sub(i));
    match before(1) {
        "->" | "as" => true,
        "[" => matches!(before(2), "&" | "mut")
            || matches!(before(2), ":" | "->") && text.word(at + 1) == ";",
        ":" => matches!(before(3), "(" | "," | "let" | "mut" | "ghost"),
        "(" | "," => {
            let mut i = at;
            while i >= 2 && text.word(i - 1) == "," {
                i -= 2;
            }
            i >= 2 && text.word(i - 1) == "(" && text.word(i - 2) == "->"
        }
        _ => false,
    }
}

struct Instances<'a> {
    templates: BTreeMap<&'a str, usize>,
    named: BTreeSet<&'a str>,
    pending: BTreeSet<(usize, Vec<&'a str>)>,
    names: BTreeMap<(usize, Vec<&'a str>), String>,
    taken: BTreeSet<&'a str>,
    fresh: BTreeSet<String>,
}

impl<'a> Instances<'a> {
    fn request(
        &mut self,
        target: usize,
        args: Vec<&'a str>,
        name: &str,
        line: usize,
    ) -> Result<String, String> {
        let key = (target, args);
        if let Some(found) = self.names.get(&key) {
            return Ok(found.clone());
        }
        if self.fresh.len() >= 1024 {
            return Err(format!("line {line}: too many generic instances"));
        }
        let mut own = format!("{name}_{}", key.1.join("_"));
        if own.len() > 240 {
            own = "instance".into();
        }
        let base = own.clone();
        let mut n = 0;
        while self.taken.contains(own.as_str()) || !self.fresh.insert(own.clone()) {
            n += 1;
            own = format!("{base}_{n}");
        }
        self.pending.insert(key.clone());
        self.names.insert(key, own.clone());
        Ok(own)
    }

    fn render(
        &mut self,
        text: &Text<'a>,
        k: usize,
        args: &[&'a str],
        own: String,
    ) -> Result<String, String> {
        let item = &text.items[k];
        let bindings = item
            .parameters
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect::<BTreeMap<_, _>>();
        let mut gone = BTreeSet::new();
        let mut renamed = BTreeMap::new();
        let mut bytes = 0;
        let mut replace = |at: usize, name: &str| -> Result<(), String> {
            bytes += name.len();
            if bytes > SOURCE {
                let line = text.tokens[at].0;
                return Err(format!("line {line}: generic expansion is too large"));
            }
            renamed.insert(at, name.to_owned());
            Ok(())
        };
        let mut at = item.tokens.start;
        while at < item.tokens.end {
            let (line, word, _) = text.tokens[at];
            if at == item.word() && !args.is_empty() {
                let end = arguments(&text.tokens, at).unwrap();
                gone.extend(at + 1..=end);
                replace(at, &own)?;
                at = end + 1;
                continue;
            }
            if !text.field(at) {
                if let Some(&ty) = bindings.get(word) {
                    if !type_slot(text, at) {
                        return Err(format!(
                            "line {line}: '{word}' is a type parameter, not a value"
                        ));
                    }
                    replace(at, ty)?;
                } else if let Some(&target) = self.templates.get(word) {
                    if text.word(at + 1) == "(" {
                        return Err(format!("line {line}: '{word}' needs type arguments"));
                    }
                    if let Some(end) = arguments(&text.tokens, at) {
                        let mut types = list(&text.tokens, at, end)?;
                        let count = text.items[target].parameters.len();
                        if count != types.len() {
                            return Err(format!(
                                "line {line}: '{word}' expects {count} type arguments, found {}",
                                types.len()
                            ));
                        }
                        for ty in &mut types {
                            if let Some(t) = bindings.get(ty) {
                                *ty = t;
                            }
                            if builtin(ty).is_none() && !self.named.contains(ty) {
                                return Err(format!("line {line}: unknown type argument '{ty}'"));
                            }
                        }
                        let call = if target == k {
                            if types != args {
                                return Err(format!("line {line}: a recursive call must keep the same type arguments"));
                            }
                            own.clone()
                        } else {
                            if target > k {
                                return Err(format!(
                                    "line {line}: declare '{word}' before its caller"
                                ));
                            }
                            self.request(target, types, word, line)?
                        };
                        replace(at, &call)?;
                        gone.extend(at + 1..=end);
                        at = end + 1;
                        continue;
                    }
                }
            }
            at += 1;
        }
        Ok(text.piece(k, &gone, &|i| renamed.get(&i).map(String::as_str)))
    }
}

pub(in super::super) fn expand<'a>(src: &'a str, tokens: Vec<Token<'a>>) -> Result<String, String> {
    let places = Places::of(src);
    let found = items(&tokens).map_err(|e| places.told(&e))?;
    let text = Text::of("", src, tokens, found, Vec::new());
    let mut instances = Instances {
        templates: BTreeMap::new(),
        named: BTreeSet::new(),
        pending: BTreeSet::new(),
        names: BTreeMap::new(),
        taken: text.tokens.iter().map(|t| t.1).collect(),
        fresh: BTreeSet::new(),
    };
    let mut out = String::with_capacity(src.len());
    for (k, item) in text.items.iter().enumerate() {
        if !item.parameters.is_empty() {
            instances.templates.insert(item.name, k);
            continue;
        }
        if matches!(item.kind, "struct" | "enum") {
            instances.named.insert(item.name);
        }
        instances.pending.insert((k, Vec::new()));
        let mut group = Vec::new();
        let mut size = out.len();
        while let Some(key) = instances.pending.pop_last() {
            let item = &text.items[key.0];
            let own = instances
                .names
                .get(&key)
                .cloned()
                .unwrap_or_else(|| item.name.into());
            let (line, file) = places.origin(text.tokens[item.tokens.start].0);
            let body = instances
                .render(&text, key.0, &key.1, own)
                .map_err(|e| places.told(&e))?;
            let part = format!("{MARK}{line} {file}\n{body}\n");
            size += part.len();
            if size > SOURCE {
                return Err(format!("line {line}: generic expansion is too large"));
            }
            group.push(part);
        }
        for part in group.into_iter().rev() {
            out.push_str(&part);
        }
    }
    Ok(out)
}
