use super::super::head::{self, Count, Head};
use super::super::place::Places;
use super::{chosen, gather, items, resolve, scan, Item, Text, Token};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::ops::Range;

struct Json(String);

impl Json {
    fn text(value: &str) -> String {
        let mut out = String::from("\"");
        for c in value.chars() {
            match c {
                '"' | '\\' => out.extend(['\\', c]),
                '\n' => out.push_str("\\n"),
                c if u32::from(c) < 32 => write!(out, "\\u{:04x}", u32::from(c)).unwrap(),
                c => out.push(c),
            }
        }
        out + "\""
    }

    fn list(all: impl Iterator<Item = String>) -> String {
        format!("[{}]", all.collect::<Vec<_>>().join(", "))
    }

    fn put(&mut self, key: &str, value: &str) {
        let comma = if self.0.is_empty() { "" } else { ", " };
        write!(self.0, "{comma}\"{key}\": {value}").unwrap();
    }

    fn done(self) -> String {
        format!("{{{}}}", self.0)
    }
}

fn between(gap: &str, whole: bool) -> String {
    if gap.is_empty() || !whole {
        return " ".repeat(usize::from(!gap.is_empty()));
    }
    if !gap.contains("//") {
        return gap.into();
    }
    let mut lines = gap.split('\n');
    let last = lines.next_back().unwrap_or_default();
    match lines.next() {
        None => last.into(),
        Some(_) => format!("\n{last}"),
    }
}

fn said(src: &str, tokens: &[Token], part: &Range<usize>, whole: bool) -> String {
    let mut out = String::new();
    for at in part.clone() {
        if at > part.start {
            let before = tokens[at - 1];
            let gap = &src[before.2 + before.1.len()..tokens[at].2];
            out.push_str(&between(gap, whole));
        }
        out.push_str(tokens[at].1);
    }
    out
}

fn parted(tokens: &[Token], part: Range<usize>) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let (mut from, mut depth) = (part.start, 0);
    for at in part.clone() {
        match tokens[at].1 {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "," if depth == 0 => {
                out.push(from..at);
                from = at + 1;
            }
            _ => {}
        }
    }
    out.push(from..part.end);
    out.retain(|r| !r.is_empty());
    out
}

fn inner(tokens: &[Token], item: &Item) -> Range<usize> {
    let own = item.tokens.clone();
    let open = own.clone().find(|&at| tokens[at].1 == "{");
    open.map_or(own.end..own.end, |at| at + 1..own.end - 1)
}

fn meanings(text: Text, head: Range<usize>) -> Result<Vec<usize>, String> {
    let item = Item {
        kind: "fn",
        name: "",
        public: false,
        outside: false,
        inline: false,
        rules: Vec::new(),
        parameters: Vec::new(),
        tokens: head,
    };
    let texts = [text];
    let text = &texts[0];
    let mut found = BTreeSet::new();
    let mut open = vec![&item];
    while let Some(item) = open.pop() {
        let locals = text.locals(item);
        for at in item.tokens.clone().filter(|&at| !text.label(item, at)) {
            let local = locals.contains(text.word(at));
            let Some((_, k)) = resolve(&texts, 0, at, local)? else {
                continue;
            };
            let next = &text.items[k];
            if !matches!(next.kind, "fn" | "lemma" | "io") && found.insert(k) {
                open.push(next);
            }
        }
    }
    Ok(found.into_iter().collect())
}

pub fn names(src: &str) -> Result<String, String> {
    let (src, _) = opened(src)?;
    let tokens = scan(&src)?;
    let mut calls = BTreeMap::<_, usize>::new();
    for pair in tokens.windows(2) {
        if pair[1].1 == "(" {
            *calls.entry(pair[0].1).or_default() += 1;
        }
    }
    let rows = items(&tokens)?.into_iter();
    let rows = rows.filter(|i| matches!(i.kind, "fn" | "lemma"));
    let rows = rows
        .filter(|i| !i.outside && i.parameters.is_empty())
        .map(|item| {
            let count = calls.get(item.name).copied().unwrap_or_default();
            let aliasing = tokens[item.tokens.clone()]
                .windows(3)
                .any(|p| (p[0].1, p[1].1, p[2].1) == ("same", "or", "apart"));
            let mut row = Json(String::new());
            row.put("name", &Json::text(item.name));
            row.put("kind", &Json::text(item.kind));
            row.put("public", &item.public.to_string());
            row.put("inline", &item.inline.to_string());
            row.put("line", &tokens[item.tokens.start].0.to_string());
            row.put("said", &count.to_string());
            row.put("aliasing", &aliasing.to_string());
            row.done()
        });
    Ok(Json::list(rows))
}

fn opened(src: &str) -> Result<(String, bool), String> {
    let tokens = scan(src)?;
    let Err(e) = items(&tokens) else {
        return Ok((src.into(), false));
    };
    let last = tokens.len().checked_sub(2).map(|at| tokens[at]);
    let Some((_, ";", at)) = last else {
        return Err(e);
    };
    let braced = format!("{}{{}}{}", &src[..at], &src[at + 1..]);
    match items(&scan(&braced)?) {
        Ok(_) => Ok((braced, true)),
        Err(_) => Err(e),
    }
}

pub fn told(src: &str, name: &str, used: &[&str]) -> Result<String, String> {
    let (whole, declaration) = opened(src)?;
    let public = {
        let tokens = scan(&whole)?;
        let own = items(&tokens)?;
        let own = own.iter().filter(|i| i.public);
        own.map(|i| i.name.to_string()).collect::<BTreeSet<_>>()
    };
    let root = |items: &[Item]| {
        let root = items.iter().position(|i| i.kind == "fn" && i.name == name);
        let root = root.ok_or_else(|| format!("there is no function '{name}'"))?;
        if !items[root].parameters.is_empty() {
            return Err(super::instance::concrete(name));
        }
        Ok((vec![root], Some(root)))
    };
    let read = |text: String| {
        let end = text.rfind('{').filter(|_| declaration);
        let own = end.map(|end| format!("{};", &text[..end]));
        let parsed = head::told(own.as_deref().unwrap_or(&text), declaration);
        let parsed = parsed.map_err(|e| Places::of(&text).told(&e))?;
        Ok::<_, String>((text, parsed))
    };
    let rooted = || gather(&whole, used, false, &root).and_then(|made| read(made.0));
    let found = match declaration {
        true => rooted(),
        false => chosen(&whole, name, used).and_then(|made| read(made.0)),
    };
    let private = !declaration && !public.contains(name);
    let (text, parsed) = found.or_else(|e| match private {
        true => match rooted() {
            Err(_) if used.is_empty() => read(whole.clone()).map_err(|_| e),
            made => made.map_err(|_| e),
        },
        false => Err(e),
    })?;
    let places = Places::of(&text);
    let tokens = scan(&text)?;
    let own = items(&tokens)?;
    let head = parsed.heads.iter().find(|h| h.name == name);
    let head = head.ok_or_else(|| format!("the contract of '{name}' cannot be printed"))?;
    let show = |part: &Range<usize>| said(&text, &tokens, part, false);
    let shown = |part: &Range<usize>| Json::text(&show(part));
    let mut out = Json(String::new());
    out.put("name", &Json::text(name));
    let rows = |own: &Vec<(String, &str)>| {
        let own = own.iter();
        Json::list(own.map(|(name, kind)| format!("[{}, \"{kind}\"]", Json::text(name))))
    };
    let parameters = head.parameters.iter().zip(&head.passed).map(|(part, own)| {
        let from = head::parameter(part, &tokens);
        let ghost = from != part.start;
        let mut row = Json(String::new());
        row.put("name", &Json::text(tokens[from].1));
        row.put("type", &shown(&(from + 2..part.end)));
        row.put("ghost", &ghost.to_string());
        row.put("passed", &rows(own));
        match head.counts.get(tokens[from].1) {
            Some(Count::Fixed(count)) => row.put("count", &count.to_string()),
            Some(Count::Named(..)) => {
                let kind = show(&(from + 2..part.end));
                let count = kind.rsplit_once("; ").map_or("", |c| c.1);
                row.put("count", &Json::text(count.trim_end_matches(']')));
            }
            None => {}
        }
        row.done()
    });
    out.put("parameters", &Json::list(parameters));
    out.put("results", &Json::list(head.results.iter().map(shown)));
    out.put("given", &Json::list(head.given.iter().map(rows)));
    let words = tokens[head.own.clone()].windows(2);
    let mut words = words.map(|w| (w[0].1, w[1].1));
    out.put("io", &words.any(|w| w == ("with", "io")).to_string());
    let stack = head.stack.as_ref().map(show).unwrap_or_default();
    out.put("stack", &Json::text(&stack));
    let after = head.stack.as_ref().map_or("", |r| tokens[r.end].1);
    out.put("cleared", &(after == "cleared").to_string());
    let clauses = head.clauses.iter().filter(|c| c.0 != "changes");
    let clauses = clauses.map(|(kind, part)| format!("[\"{kind}\", {}]", shown(part)));
    let frames = head
        .frames
        .iter()
        .map(|text| format!("[\"ensures\", {}]", Json::text(text)));
    out.put("clauses", &Json::list(clauses.chain(frames)));
    let line = |at: usize| places.line(tokens[at].0);
    out.put("line", &Json::text(&line(head.own.start)));
    let whole = said(&text, &tokens, &head.own, true);
    out.put("head", &Json::text(&whole));
    out.put(
        "tables",
        &parsed.tables.iter().any(|t| t == name).to_string(),
    );
    let frees = |h: &Head| h.clauses.iter().any(|c| c.0 == "releases");
    let others = parsed.heads.iter().filter(|h| h.name != name);
    let others = others.collect::<Vec<_>>();
    out.put("spills", &others.iter().any(|h| frees(h)).to_string());
    let past = |w: &[Token]| (w[0].1, w[1].1) == ("io", ".");
    let past = head.clauses.iter().any(|c| {
        let own = tokens[c.1.start - 1..c.1.end + 1].windows(3);
        own.filter(|w| !matches!(w[0].1, "." | "::"))
            .any(|w| past(&w[1..]))
    });
    out.put("history", &past.to_string());
    let near = |h: &Head| {
        let item = own.iter().find(|i| i.kind == "fn" && i.name == h.name);
        let alone = item.is_some_and(|i| !i.inline && !i.outside);
        alone && !line(h.own.start).contains(' ') && !public.contains(&h.name)
    };
    let speaks = |h: &Head| {
        h.clauses
            .iter()
            .any(|c| matches!(c.0, "ensures" | "changes"))
    };
    let helpers = others.iter().filter(|h| near(h) && speaks(h));
    let helpers = helpers.map(|h| Json::text(&h.name));
    out.put("helpers", &Json::list(helpers));
    let found = Text::of("", &text, tokens.clone(), items(&tokens)?, Vec::new());
    let rows = meanings(found, head.own.clone())?.into_iter().map(|k| {
        let item = &own[k];
        let mut row = Json(String::new());
        row.put("name", &Json::text(item.name));
        row.put("kind", &Json::text(item.kind));
        let place = line(item.tokens.start);
        let (line, file) = place.split_once(" of ").unwrap_or((&place, ""));
        row.put("line", line);
        row.put("file", &Json::text(file));
        let whole = said(&text, &tokens, &item.tokens, true);
        row.put("text", &Json::text(&whole));
        let parts = parted(&tokens, inner(&tokens, item)).into_iter();
        let parts = parts.filter(|_| matches!(item.kind, "struct" | "enum"));
        let parts = parts.map(|part| match item.kind {
            "enum" => Json::text(tokens[part.start].1),
            _ => format!(
                "[{}, {}]",
                Json::text(tokens[part.start].1),
                shown(&(part.start + 2..part.end))
            ),
        });
        row.put("parts", &Json::list(parts));
        row.done()
    });
    out.put("definitions", &Json::list(rows));
    Ok(out.done())
}
