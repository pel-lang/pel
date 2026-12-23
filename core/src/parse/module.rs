use super::{scan, Token};
use std::collections::{BTreeMap, BTreeSet};

struct Item<'a> {
    kind: &'a str,
    name: &'a str,
    public: bool,
    outside: bool,
    inline: bool,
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
        let outside = !public && tokens[at].1 == "system";
        at += usize::from(outside);
        let inline = !public && !outside && tokens[at].1 == "inline";
        at += usize::from(inline);
        let kind = tokens[at].1;
        if outside && !matches!(kind, "fn" | "io") {
            return Err(format!("line {line}: expected 'system fn'"));
        }
        if inline && kind != "fn" {
            return Err(format!("line {line}: expected 'inline fn'"));
        }
        at += usize::from(kind != "io");
        if kind == "spec" {
            at += 1;
        }
        if public && kind != "fn" {
            return Err(format!("line {line}: only a function can be public"));
        }
        if !opens(kind) && !(outside && kind == "io") {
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
            let last =
                next.is_empty() || matches!(next, "pub" | "system" | "inline") || opens(next);
            if depth <= 0 && last && (t == "}" || t == ";" && (kind == "const" || outside)) {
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
            outside,
            inline,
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

type Place = (usize, usize);

struct Text<'a> {
    name: &'a str,
    source: &'a str,
    tokens: Vec<Token<'a>>,
    items: Vec<Item<'a>>,
    uses: Vec<usize>,
}

impl<'a> Text<'a> {
    fn keep(
        &self,
        kept: &dyn Fn(usize) -> bool,
        renamed: &dyn Fn(usize) -> Option<&'a str>,
    ) -> String {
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
                let mut at = self.tokens[first].2;
                for token in first..item.tokens.end {
                    if let Some(name) = renamed(token) {
                        let (_, old, place) = self.tokens[token];
                        out.push_str(&self.source[at..place]);
                        out.push_str(name);
                        at = place + old.len();
                    }
                }
                out.push_str(&self.source[at..end]);
            } else {
                out.extend(self.source[start..end].chars().filter(|&c| c == '\n'));
            }
            from = end;
        }
        out.push_str(&self.source[from..]);
        out
    }

    fn word(&self, at: usize) -> &'a str {
        self.tokens.get(at).map_or("", |t| t.1)
    }

    fn field(&self, at: usize) -> bool {
        at > 0 && self.word(at - 1) == "."
    }

    fn called(&self, at: usize) -> bool {
        self.word(at + 1) == "(" && !self.field(at)
    }

    fn locals(&self, item: &Item) -> BTreeSet<&'a str> {
        let mut out = BTreeSet::new();
        for at in item.tokens.start + 1..item.tokens.end {
            let (before, next) = (self.word(at - 1), self.word(at + 1));
            let bound = matches!(before, "let" | "mut" | "for" | "forall" | "snapshot")
                || matches!(before, "(" | "," | "{") && next == ":";
            if bound {
                out.insert(self.word(at));
            }
            if before == "let" && self.word(at) == "(" {
                let inner = (at + 1..item.tokens.end).map(|k| self.word(k));
                out.extend(inner.take_while(|t| *t != ")"));
            }
        }
        out
    }
}

fn shared(kind: &str) -> bool {
    matches!(kind, "const" | "enum" | "struct" | "fold" | "io")
}

struct Loader<'a, 'b> {
    given: std::slice::Iter<'b, &'a str>,
    known: BTreeMap<&'a str, Option<usize>>,
    missing: Vec<&'a str>,
    texts: Vec<Text<'a>>,
}

impl<'a> Loader<'a, '_> {
    fn load(&mut self, name: &'a str, source: &'a str) -> Result<usize, String> {
        let named = |e: String| match name {
            "" => e,
            _ => format!("{name}: {e}"),
        };
        let tokens = scan(source).map_err(named)?;
        let items = items(&tokens).map_err(named)?;
        let mut found = Vec::new();
        for next in uses(&tokens).map_err(named)? {
            match self.known.get(next) {
                Some(Some(k)) => found.push(*k),
                Some(None) => return Err(format!("'{name}' and '{next}' use each other")),
                None => {
                    let Some(text) = self.given.next() else {
                        self.missing.push(next);
                        continue;
                    };
                    self.known.insert(next, None);
                    let k = self.load(next, text)?;
                    self.known.insert(next, Some(k));
                    found.push(k);
                }
            }
        }
        self.texts.push(Text {
            name,
            source,
            tokens,
            items,
            uses: found,
        });
        Ok(self.texts.len() - 1)
    }
}

fn resolve(texts: &[Text], from: usize, at: usize, local: bool) -> Result<Option<Place>, String> {
    let text = &texts[from];
    let (word, called) = (text.word(at), text.called(at));
    if text.field(at) || word == "io" && text.word(at + 1) != "." {
        return Ok(None);
    }
    let fits = |item: &Item| item.name == word && (called || shared(item.kind));
    let find = |t: usize| texts[t].items.iter().position(fits).map(|k| (t, k));
    if let Some(own) = find(from) {
        return Ok(Some(own));
    }
    if local && !called {
        return Ok(None);
    }
    let mut found = text
        .uses
        .iter()
        .filter_map(|&t| find(t))
        .collect::<Vec<_>>();
    if found.len() > 1 {
        let offered = |&(t, k): &Place| {
            let item = &texts[t].items[k];
            item.public || item.outside
        };
        if found.iter().filter(|p| offered(p)).count() == 1 {
            found.retain(offered);
        }
    }
    match found[..] {
        [] if called => match (0..texts.len()).find_map(find) {
            Some((t, _)) if t + 1 < texts.len() => {
                let file = texts[t].name;
                Err(format!("'{word}' is in '{file}': add 'use {file};'"))
            }
            _ => Ok(None),
        },
        [] => Ok(None),
        [one] => Ok(Some(one)),
        [a, b, ..] => {
            let (a, b) = (texts[a.0].name, texts[b.0].name);
            Err(format!("'{word}' is in both '{a}' and '{b}'"))
        }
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
    let mut loader = Loader {
        given: used.iter(),
        known: BTreeMap::new(),
        missing: Vec::new(),
        texts: Vec::new(),
    };
    let last = loader.load("", src)?;
    if !loader.missing.is_empty() || loader.given.next().is_some() {
        let mut names = loader.known.keys().copied().collect::<Vec<_>>();
        names.extend(&loader.missing);
        return Err(format!("supply the used files: {}", names.join(", ")));
    }
    let texts = loader.texts;
    let main = &texts[last];
    let root = main.items.iter().position(|i| i.public && i.name == name);
    let Some(root) = root else {
        return Err(format!("no public function '{name}'"));
    };
    let mut kept = BTreeSet::from([(last, root)]);
    let mut open = vec![(last, root)];
    let mut links = BTreeMap::<Place, Place>::new();
    let mut loose = BTreeMap::<&str, bool>::new();
    while let Some((t, k)) = open.pop() {
        let text = &texts[t];
        let locals = text.locals(&text.items[k]);
        for at in text.items[k].tokens.clone() {
            let word = text.word(at);
            let found = resolve(&texts, t, at, locals.contains(word))?;
            let found = found.filter(|&n| n.0 < last || n.1 <= root);
            match found {
                Some(next) => {
                    links.insert((t, at), next);
                    if kept.insert(next) {
                        open.push(next);
                    }
                }
                None if !text.field(at) => *loose.entry(word).or_default() |= text.called(at),
                None => {}
            }
        }
    }
    let every = texts.iter().flat_map(|t| t.tokens.iter().map(|t| t.1));
    let every = every.collect::<BTreeSet<_>>();
    let mut fresh = BTreeMap::new();
    for &(t, k) in kept.iter().filter(|p| p.0 < last) {
        let item = &texts[t].items[k];
        if item.kind == "io" {
            continue;
        }
        let twin = |&&(u, j): &&Place| u != t && texts[u].items[j].name == item.name;
        let taken = loose
            .get(item.name)
            .is_some_and(|&c| c || shared(item.kind));
        if taken || kept.iter().any(|p| twin(&p)) {
            let mut name = format!("{}_in_{}", item.name, texts[t].name);
            while every.contains(name.as_str()) {
                name.push('_');
            }
            fresh.insert((t, k), name);
        }
    }
    let mut out = String::new();
    for (t, text) in texts.iter().enumerate() {
        let renamed = |at: usize| {
            let own = || {
                let item = text.items.iter().position(|i| {
                    let skip = usize::from(i.public || i.outside || i.inline)
                        + usize::from(i.kind == "spec")
                        + 1;
                    i.tokens.start + skip == at
                })?;
                Some((t, item))
            };
            let place = links.get(&(t, at)).copied().or_else(own)?;
            fresh.get(&place).map(String::as_str)
        };
        let part = text.keep(&|k| kept.contains(&(t, k)), &renamed);
        if t == last {
            out.push_str(&part);
        } else {
            out.push_str(&squeezed(&part));
        }
    }
    Ok(out)
}
