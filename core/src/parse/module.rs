mod claim;
mod instance;
mod projection;
pub(crate) use projection::Isolates;
pub(super) use projection::Projection;
pub use projection::Retained;

use super::place::{Places, MARK};
use super::{scan, Token};
use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::rc::Rc;

pub use claim::{names, told};
pub(super) use instance::expand;

struct Item<'a> {
    kind: &'a str,
    name: &'a str,
    public: bool,
    outside: bool,
    inline: bool,
    rules: Vec<&'a str>,
    parameters: Vec<&'a str>,
    tokens: Range<usize>,
}

impl Item<'_> {
    fn word(&self) -> usize {
        self.tokens.start
            + usize::from(self.public || self.outside || self.inline)
            + usize::from(self.kind == "spec")
            + 1
    }
}

fn opens(token: &str) -> bool {
    matches!(
        token,
        "fn" | "spec" | "lemma" | "const" | "enum" | "struct" | "layout" | "fold"
    )
}

struct Use<'a> {
    name: &'a str,
    pins: Vec<Token<'a>>,
}

fn uses<'a>(tokens: &[Token<'a>]) -> Result<(Vec<Use<'a>>, usize), String> {
    let mut out = Vec::new();
    let mut at = 0;
    while tokens[at].1 == "use" {
        let line = tokens[at].0;
        let word = |at: usize| tokens.get(at).map_or("", |t| t.1);
        let name = word(at + 1);
        let mut pins = Vec::new();
        at += 2;
        if word(at) == ":" {
            while matches!(word(at), ":" | ",") && !matches!(word(at + 1), "" | ";") {
                pins.push(tokens[at + 1]);
                at += 2;
            }
        }
        if word(at) != ";" {
            return Err(format!(
                "line {line}: expected 'use name;' or 'use name: item, item;'"
            ));
        }
        out.push(Use { name, pins });
        at += 1;
    }
    Ok((out, at))
}

fn items<'a>(tokens: &[Token<'a>]) -> Result<Vec<Item<'a>>, String> {
    let mut out = Vec::<Item>::new();
    let mut declared = HashSet::new();
    let mut at = uses(tokens)?.1;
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
        let check =
            |name| super::equal::user_definition(name).map_err(|e| format!("line {line}: {e}"));
        if matches!(kind, "spec" | "lemma")
            || kind == "const" && tokens.get(at + 2).is_some_and(|t| t.1 == "[")
        {
            check(name)?;
        }
        let mut depth = 0;
        let mut rules = Vec::new();
        loop {
            let Some(&(_, t, _)) = tokens.get(at).filter(|t| !t.1.is_empty()) else {
                return Err(format!("line {line}: unfinished declaration '{name}'"));
            };
            at += 1;
            depth += i32::from(t == "{") - i32::from(t == "}");
            let next = tokens.get(at).map_or("", |t| t.1);
            if kind == "spec" && depth == 1 && matches!(t, "{" | ";") && next == "rule" {
                let rule = tokens.get(at + 1).map_or("", |t| t.1);
                if rule != "(" {
                    check(rule)?;
                    rules.push(rule);
                }
            }
            let last =
                next.is_empty() || matches!(next, "pub" | "system" | "inline") || opens(next);
            if depth <= 0 && t == "}" && !last && strange(&tokens[at..]) {
                let line = tokens[at].0;
                return Err(format!(
                    "line {line}: expected a declaration, found '{next}'"
                ));
            }
            if depth <= 0 && last && (t == "}" || t == ";" && (kind == "const" || outside)) {
                break;
            }
        }
        let own = rules.iter().copied().chain([name]);
        if let Some(name) = own.clone().find(|n| kind != "io" && declared.contains(n)) {
            return Err(format!("line {line}: duplicate name '{name}'"));
        }
        declared.extend(own);
        let mut item = Item {
            kind,
            name,
            public,
            outside,
            inline,
            rules,
            parameters: Vec::new(),
            tokens: from..at,
        };
        item.parameters = instance::parameters(tokens, &item)?;
        out.push(item);
    }
    Ok(out)
}

pub(super) fn declarations(tokens: &[Token]) -> Result<Vec<Range<usize>>, String> {
    Ok(items(tokens)?
        .into_iter()
        .filter(|item| !matches!(item.kind, "fn" | "lemma"))
        .map(|item| item.tokens)
        .collect())
}

fn strange(rest: &[Token<'_>]) -> bool {
    let word = |k: usize| {
        let first = rest.get(k).and_then(|t| t.1.chars().next());
        first.is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    };
    let clause = [
        "requires",
        "ensures",
        "changes",
        "releases",
        "decreases",
        "stack",
        "macos",
        "same",
        "beside",
        "cleared",
        "else",
        "as",
    ];
    word(0) && word(1) && !clause.contains(&rest[0].1)
}

pub fn exports(src: &str) -> Result<Vec<String>, String> {
    let tokens = scan(src)?;
    let found = items(&tokens)?;
    let public = found.iter().filter(|i| i.public);
    Ok(public.map(|i| i.name.to_string()).collect())
}

type Place = (usize, usize);
type Link = (usize, Place);

fn titled(name: &str, e: String) -> String {
    match e.split_once(": ") {
        _ if name.is_empty() => e,
        Some((line, e)) if line.starts_with("line ") => format!("{line} of {name}.pel: {e}"),
        _ => format!("{name}.pel: {e}"),
    }
}

#[derive(Default)]
struct Index {
    cleared: OnceCell<Vec<(usize, usize)>>,
    qualified: OnceCell<Vec<usize>>,
    omitted: OnceCell<Box<str>>,
}

#[derive(Clone)]
struct Text<'a> {
    input: usize,
    name: &'a str,
    source: &'a str,
    tokens: Rc<Vec<Token<'a>>>,
    items: Rc<Vec<Item<'a>>>,
    names: Rc<HashMap<&'a str, Vec<usize>>>,
    index: Rc<Index>,
    uses: Vec<(usize, Vec<&'a str>)>,
}

impl<'a> Text<'a> {
    fn read(name: &'a str, source: &'a str) -> Result<Self, String> {
        let named = |e: String| titled(name, e);
        let tokens = scan(source).map_err(named)?;
        let items = items(&tokens).map_err(named)?;
        Ok(Self::of(name, source, tokens, items, Vec::new()))
    }

    fn of(
        name: &'a str,
        source: &'a str,
        tokens: Vec<Token<'a>>,
        items: Vec<Item<'a>>,
        uses: Vec<(usize, Vec<&'a str>)>,
    ) -> Self {
        let mut names = HashMap::<_, Vec<_>>::with_capacity(items.len());
        for (k, item) in items.iter().enumerate() {
            for own in item.rules.iter().chain([&item.name]) {
                names.entry(*own).or_default().push(k);
            }
        }
        Self {
            name,
            source,
            input: 0,
            tokens: Rc::new(tokens),
            items: Rc::new(items),
            names: Rc::new(names),
            index: Rc::default(),
            uses,
        }
    }
}

impl<'a> Text<'a> {
    fn omitted(&self) -> &str {
        self.index.omitted.get_or_init(|| {
            let part = self.keep(&|_| false, &BTreeSet::new(), &|_| None);
            if part.trim().is_empty() {
                Box::default()
            } else {
                part.into_boxed_str()
            }
        })
    }

    fn qualified(&self) -> impl Iterator<Item = &'a str> + '_ {
        let indices = self.index.qualified.get_or_init(|| {
            (0..self.tokens.len())
                .filter(|&at| self.word(at).contains(QUALIFIER))
                .collect()
        });
        indices.iter().map(|&at| self.word(at))
    }

    fn cleared(&self) -> &[(usize, usize)] {
        self.index.cleared.get_or_init(|| {
            self.items
                .iter()
                .enumerate()
                .filter_map(|(k, item)| Some((k, self.mark(item)?)))
                .collect()
        })
    }

    fn keep(
        &self,
        kept: &dyn Fn(usize) -> bool,
        gone: &BTreeSet<usize>,
        renamed: &dyn Fn(usize) -> Option<&'a str>,
    ) -> String {
        let mut out = String::with_capacity(self.source.len());
        let used = uses(&self.tokens).map_or(0, |u| u.1);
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
                out.push_str(&self.piece(k, gone, renamed));
            } else {
                let lines = last.0 - self.tokens[item.tokens.start].0;
                out.extend(std::iter::repeat_n('\n', lines));
            }
            from = end;
        }
        out.push_str(&self.source[from..]);
        out
    }

    fn piece<'b>(
        &self,
        k: usize,
        gone: &BTreeSet<usize>,
        renamed: &dyn Fn(usize) -> Option<&'b str>,
    ) -> String {
        let item = &self.items[k];
        let last = self.tokens[item.tokens.end - 1];
        let first = item.tokens.start + usize::from(item.public);
        let mut out = String::new();
        let mut at = self.tokens[first].2;
        for token in first..item.tokens.end {
            if gone.contains(&token) {
                let (_, word, place) = self.tokens[token];
                let (_, before, start) = self.tokens[token - 1];
                let (start, end) = (at.max(start + before.len()), place + word.len());
                out.push_str(&self.source[at..start]);
                out.extend(self.source[start..end].chars().filter(|&c| c == '\n'));
                at = end;
            } else if let Some(name) = renamed(token) {
                let (_, old, place) = self.tokens[token];
                out.push_str(&self.source[at..place]);
                out.push_str(name);
                at = place + old.len();
            }
        }
        out + &self.source[at..last.2 + last.1.len()]
    }

    fn past(&self, at: usize) -> Option<&'a str> {
        let io = self.word(at) == "io" && self.word(at + 1) == "." && !self.field(at);
        io.then(|| self.word(at + 2))
    }

    fn fields(&self, item: &Item) -> Vec<&'a str> {
        let named = item.tokens.clone().filter(|&at| self.word(at + 1) == ":");
        named.map(|at| self.word(at)).collect()
    }

    fn unsaid(
        &self,
        item: &Item,
        lost: &BTreeSet<&str>,
        proves: &dyn Fn(usize) -> bool,
    ) -> (BTreeSet<usize>, Option<usize>) {
        let mut out = BTreeSet::new();
        let missing = |at: usize| self.past(at).is_some_and(|f| lost.contains(f));
        let names = |all: &Range<usize>| all.clone().any(missing);
        if item.kind != "fn" || lost.is_empty() || !names(&item.tokens) {
            return (out, None);
        }
        let mut at = item.tokens.start;
        while at < item.tokens.end {
            let word = self.word(at);
            if matches!(word, "requires" | "ensures" | "invariant") {
                let (lines, end) = self.clauses(at + 1);
                let (gone, kept) = lines.into_iter().partition::<Vec<_>, _>(&names);
                for line in &gone {
                    let mut fields = line.clone().filter_map(|at| self.past(at));
                    if item.outside && (word == "requires" || fields.any(|f| !lost.contains(f))) {
                        return (out, Some(line.start));
                    }
                }
                if !gone.is_empty() {
                    let stays = |at: &usize| kept.iter().any(|line| line.contains(at));
                    out.extend((at..end).filter(|at| !stays(at)));
                    if !kept.is_empty() {
                        out.remove(&at);
                        for line in &kept[..kept.len() - 1] {
                            out.remove(&line.end);
                        }
                    }
                }
                at = end;
            } else if at > item.tokens.start && matches!(self.word(at - 1), "{" | "}" | ";") {
                let ends = |k: &usize| matches!(self.word(*k), ";" | "{" | "}");
                let end = (at..item.tokens.end).find(ends).unwrap_or(at);
                if self.word(end) == ";" && names(&(at..end)) && self.reasons(at..end, proves) {
                    out.extend(at..=end);
                    at = end;
                }
                at += 1;
            } else {
                at += 1;
            }
        }
        let left = item
            .tokens
            .clone()
            .find(|&at| missing(at) && !out.contains(&at));
        (out, left)
    }

    fn reasons(&self, line: Range<usize>, proves: &dyn Fn(usize) -> bool) -> bool {
        let call = match self.word(line.start) {
            "assert" => return true,
            "forall" => line.clone().find(|&at| self.word(at) == ":"),
            _ => line.start.checked_sub(1),
        };
        let Some(call) = call.map(|at| at + 1).filter(|&at| self.called(at)) else {
            return false;
        };
        let mut depth = 0;
        let close = (call + 1..line.end).find(|&at| {
            depth += i32::from(self.word(at) == "(") - i32::from(self.word(at) == ")");
            depth == 0
        });
        close.is_some_and(|at| at + 1 == line.end) && proves(call)
    }

    fn clauses(&self, from: usize) -> (Vec<Range<usize>>, usize) {
        let mut out = Vec::new();
        let (mut start, mut at, mut depth) = (from, from, 0);
        loop {
            let word = self.word(at);
            depth += i32::from(matches!(word, "(" | "[")) - i32::from(matches!(word, ")" | "]"));
            let next = self.word(at + 1).chars().next();
            let opens = next.is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '('));
            let ends = matches!(
                word,
                "" | "{" | "=" | ";" | "requires" | "ensures" | "invariant" | "decreases" | "stack"
            ) || word == "changes" && super::identifier(self.word(at + 1))
                || matches!(word, "releases" | "macos" | "same" | "beside") && opens;
            if depth == 0 && (ends || word == ",") {
                if start < at {
                    out.push(start..at);
                }
                start = at + 1;
            }
            if ends {
                return (out, at);
            }
            at += 1;
        }
    }

    fn mark(&self, item: &Item) -> Option<usize> {
        let head = item.tokens.clone().take_while(|&at| self.word(at) != "{");
        let mut rest = head.skip_while(|&at| self.word(at) != "stack").skip(1);
        let found = rest.find(|&at| {
            matches!(
                self.word(at),
                "cleared"
                    | "macos"
                    | "same"
                    | "beside"
                    | "requires"
                    | "ensures"
                    | "changes"
                    | "releases"
                    | "decreases"
            )
        });
        found.filter(|&at| item.kind == "fn" && self.word(at) == "cleared")
    }

    fn word(&self, at: usize) -> &'a str {
        self.tokens.get(at).map_or("", |t| t.1)
    }

    fn field(&self, at: usize) -> bool {
        at > 0 && matches!(self.word(at - 1), "." | "::")
    }

    fn label(&self, item: &Item, at: usize) -> bool {
        match item.kind {
            "enum" => true,
            "struct" | "layout" => self.word(at + 1) == ":",
            _ => false,
        }
    }

    fn called(&self, at: usize) -> bool {
        let call = match self.word(at + 1) {
            "(" => true,
            "[" => instance::arguments(&self.tokens, at).is_some(),
            _ => false,
        };
        call && !self.field(at)
    }

    fn locals(&self, item: &Item) -> BTreeSet<&'a str> {
        let mut out = BTreeSet::new();
        for at in item.tokens.start + 1..item.tokens.end {
            let (before, next) = (self.word(at - 1), self.word(at + 1));
            let bound = matches!(before, "let" | "mut" | "for" | "forall" | "together")
                || super::snapshot_binding(at - 1, |k| self.word(k))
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
    matches!(kind, "const" | "enum" | "struct" | "layout" | "fold" | "io")
}

struct Loader<'a, 'b> {
    given: &'b mut dyn Iterator<Item = Result<Text<'a>, String>>,
    known: BTreeMap<&'a str, Option<usize>>,
    missing: Vec<&'a str>,
    texts: Vec<Text<'a>>,
}

impl<'a> Loader<'a, '_> {
    fn load(&mut self, mut text: Text<'a>) -> Result<usize, String> {
        let name = text.name;
        let named = |e: String| titled(name, e);
        for Use { name: next, pins } in uses(&text.tokens).map_err(named)?.0 {
            let k = match self.known.get(next) {
                Some(Some(k)) => *k,
                Some(None) => {
                    let line = text.tokens.iter().find(|t| t.1 == next).map_or(1, |t| t.0);
                    let text = format!("line {line}: '{name}' and '{next}' use each other");
                    return Err(named(text));
                }
                None => {
                    let Some(text) = self.given.next() else {
                        self.missing.push(next);
                        continue;
                    };
                    self.known.insert(next, None);
                    let mut text = text.map_err(|e| titled(next, e))?;
                    text.name = next;
                    text.input = self.known.len();
                    let k = self.load(text)?;
                    self.known.insert(next, Some(k));
                    k
                }
            };
            let missing = |pin: &&Token| !self.texts[k].names.contains_key(pin.1);
            if let Some((line, pin, _)) = pins.iter().find(missing) {
                let text = format!("line {line}: there is no '{pin}' in '{next}'");
                return Err(named(text));
            }
            text.uses.push((k, pins.iter().map(|pin| pin.1).collect()));
        }
        self.texts.push(text);
        Ok(self.texts.len() - 1)
    }
}

fn resolve(texts: &[Text], from: usize, at: usize, local: bool) -> Result<Option<Place>, String> {
    let text = &texts[from];
    let (word, called) = (text.word(at), text.called(at));
    let told = |e: String| titled(text.name, format!("line {}: {e}", text.tokens[at].0));
    if text.field(at)
        || super::snapshot_binding(at, |k| text.word(k))
        || word == "io" && text.word(at + 1) != "."
    {
        return Ok(None);
    }
    let find = |t: usize| {
        let fits = |k: &&usize| called || shared(texts[t].items[**k].kind);
        let all = texts[t].names.get(word)?;
        all.iter().find(fits).map(|&k| (t, k))
    };
    if let Some(own) = find(from) {
        return Ok(Some(own));
    }
    if local && !called {
        return Ok(None);
    }
    let pinned = text.uses.iter().any(|(_, pins)| pins.contains(&word));
    let from = text
        .uses
        .iter()
        .filter(|(_, pins)| !pinned || pins.contains(&word));
    let mut found = from.filter_map(|&(t, _)| find(t));
    let Some(a) = found.next() else {
        if called {
            if let Some((t, _)) = (0..texts.len() - 1).find_map(find) {
                let file = texts[t].name;
                return Err(told(format!("'{word}' is in '{file}': add 'use {file};'")));
            }
        }
        return Ok(None);
    };
    let Some(b) = found.next() else {
        return Ok(Some(a));
    };
    let mut offered = [a, b].into_iter().chain(found).filter(|&(t, k)| {
        let item = &texts[t].items[k];
        item.public || item.outside
    });
    if let (Some(one), None) = (offered.next(), offered.next()) {
        return Ok(Some(one));
    }
    let (a, b) = (texts[a.0].name, texts[b.0].name);
    Err(told(format!(
        "'{word}' is in both '{a}' and '{b}': say which one, as in 'use {a}: {word};'"
    )))
}

fn squeezed(text: &str, name: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut blank = true;
    let mut last = 0;
    for (at, line) in (1..).zip(text.lines()) {
        if !(blank && line.trim().is_empty()) {
            if last + 1 != at || at == 1 {
                out.push_str(&format!("{MARK}{at} {name}\n"));
            }
            out.push_str(line);
            out.push('\n');
            last = at;
        }
        blank = line.trim().is_empty();
    }
    if !blank {
        out.push('\n');
    }
    out
}

struct Sorter<'a, 'b> {
    text: &'b Text<'a>,
    module: usize,
    links: &'b [Vec<Link>],
    open: Vec<usize>,
    visited: Vec<bool>,
    done: Vec<usize>,
}

impl Sorter<'_, '_> {
    fn visit(&mut self, k: usize) -> Result<(), String> {
        let item = |k: usize| &self.text.items[k];
        if let Some(from) = self.open.iter().position(|&j| j == k) {
            let circle = &self.open[from..];
            if circle.iter().all(|&j| item(j).kind == "fn") {
                let names = circle.iter().map(|&j| format!("'{}'", item(j).name));
                let line = self.text.tokens[item(k).tokens.start].0;
                let names = names.collect::<Vec<_>>().join(" and ");
                return Err(format!("line {line}: {names} call each other"));
            }
            return Ok(());
        }
        if self.visited[k] {
            return Ok(());
        }
        self.open.push(k);
        for &(_, (module, next)) in &self.links[k] {
            if module == self.module && next != k {
                self.visit(next)?;
            }
        }
        self.open.pop();
        self.visited[k] = true;
        self.done.push(k);
        Ok(())
    }
}

fn sorted(
    text: &Text,
    module: usize,
    kept: &[usize],
    root: Option<usize>,
    links: &[Vec<Link>],
) -> Result<Option<Vec<usize>>, String> {
    let late = |&k: &usize| links[k].iter().any(|&(_, (t, n))| t == module && n > k);
    let after = root.is_some_and(|root| kept.iter().any(|&k| k > root));
    if !after && !kept.iter().any(late) {
        return Ok(None);
    }
    let mut sorter = Sorter {
        text,
        module,
        links,
        open: Vec::new(),
        visited: vec![false; text.items.len()],
        done: Vec::with_capacity(kept.len()),
    };
    for &k in kept.iter().filter(|&&k| Some(k) != root) {
        sorter.visit(k)?;
    }
    if let Some(root) = root {
        sorter.visit(root)?;
    }
    Ok(Some(sorter.done))
}

const DRIVER: &str = "
spec fn same_as_lemmas(x: usize) -> usize { x }
fn after_lemmas(x: usize) -> usize ensures result == same_as_lemmas(x) { return x; }
";

pub struct Imports<'a>(Vec<Result<Text<'a>, String>>);

fn indexed<'a, 'b>(used: &'b [&'a str]) -> impl Iterator<Item = Result<Text<'a>, String>> + 'b {
    used.iter().map(|src| Text::read("", src))
}

impl<'a> Imports<'a> {
    pub fn new(used: &[&'a str]) -> Self {
        Self(indexed(used).collect())
    }

    pub fn updated<'b>(
        &'b self,
        changes: &'b BTreeMap<usize, String>,
    ) -> Result<Imports<'b>, String> {
        let mut files = self.0.clone();
        for (&index, source) in changes {
            let file = files.get_mut(index).ok_or("unknown import index")?;
            *file = Text::read("", source);
        }
        Ok(Imports(files))
    }

    pub fn select(&self, src: &str, name: &str, used: &[&str]) -> Result<String, String> {
        self.using(src, name, used, None)
    }

    fn using(
        &self,
        src: &str,
        name: &str,
        used: &[&str],
        launch: Option<&mut super::Launch>,
    ) -> Result<String, String> {
        checked(src, name, self.files(used), launch)
    }

    fn files<'b>(&'b self, used: &'b [&'b str]) -> impl Iterator<Item = Result<Text<'b>, String>> {
        used.iter()
            .enumerate()
            .map(|(k, &source)| match self.0.get(k) {
                Some(Ok(text)) if source == text.source => Ok(text.clone()),
                _ => Text::read("", source),
            })
    }

    pub fn focus(&self, src: &str, name: &str) -> Result<String, String> {
        choose_from(src, name, self.0.iter().cloned(), None).map(|(text, _, _)| text)
    }
}

impl super::Launch {
    pub fn select(
        &mut self,
        imports: &Imports,
        src: &str,
        name: &str,
        used: &[&str],
    ) -> Result<String, String> {
        self.select_with(imports, src, name, used, |_| Ok(false))
    }

    pub fn select_with(
        &mut self,
        imports: &Imports,
        src: &str,
        name: &str,
        used: &[&str],
        offer: impl FnOnce(Option<&str>) -> Result<bool, String>,
    ) -> Result<String, String> {
        if let Some((text, read)) = self.projection.apply(src, name, used) {
            let sent = offer(Some(&text))?;
            if self.projection.validated(&read) || self.validate(&read).is_ok() {
                return Ok(text);
            }
            let checked = imports.select(src, name, used)?;
            if sent && text != checked {
                return Err("the selected program changed during validation".into());
            }
            return Ok(checked);
        }
        offer(None)?;
        imports.using(src, name, used, Some(self))
    }
}

pub fn select(src: &str, name: &str, used: &[&str]) -> Result<String, String> {
    checked(src, name, indexed(used), None)
}

fn checked<'a>(
    src: &'a str,
    name: &str,
    given: impl Iterator<Item = Result<Text<'a>, String>>,
    launch: Option<&mut super::Launch>,
) -> Result<String, String> {
    let mut launch = launch;
    let mut record = launch.as_ref().map(|_| projection::Record::default());
    let proof = record.as_mut().map(|r| &mut r.proof);
    let (text, reached, modules) = choose_from(src, name, given, proof)?;
    let read = record.as_mut().map(|r| &mut r.read);
    let whole = readable(&modules, reached, launch.as_deref_mut(), read)?;
    if let (Some(session), Some(record), Some(whole)) = (launch, record, whole) {
        session.projection = record
            .finish(&modules, name, &text, whole)
            .unwrap_or_default();
    }
    Ok(text)
}

fn chosen<'a>(
    src: &'a str,
    name: &str,
    used: &[&'a str],
) -> Result<(String, Vec<String>, Modules<'a>), String> {
    choose_from(src, name, indexed(used), None)
}

fn choose_from<'a>(
    src: &'a str,
    name: &str,
    given: impl Iterator<Item = Result<Text<'a>, String>>,
    record: Option<&mut projection::Origins>,
) -> Result<(String, Vec<String>, Modules<'a>), String> {
    let mut alone = false;
    let mut kind = "lemma";
    let main = Text::read("", src)?;
    for item in main
        .items
        .iter()
        .filter(|i| i.kind == "fn" && i.name == name)
    {
        if !item.parameters.is_empty() {
            return Err(instance::concrete(name));
        }
        if item.inline || item.outside {
            let line = main.tokens[item.tokens.start].0;
            let kind = if item.inline { "inline" } else { "system" };
            let why = format!("the {kind} function '{name}' has no proof of its own");
            return Err(format!(
                "line {line}: {why}, choose a function that calls it"
            ));
        }
        alone = !item.public;
        kind = "fn";
    }
    alone |= kind == "lemma";
    let modules = load(main, given)?;
    let root = modules
        .main()
        .items
        .iter()
        .position(|i| i.kind == kind && i.name == name);
    let root = root.ok_or_else(|| format!("there is no function or lemma '{name}'"))?;
    let (text, reached) = projected(
        &modules,
        Purpose::Proof,
        vec![root],
        (!alone).then_some(root),
        record,
    )?;
    let text = match alone {
        _ if kind == "lemma" => text + DRIVER,
        true => driven(name, &text)?,
        false => text,
    };
    Ok((text, reached, modules))
}

fn readable(
    modules: &Modules,
    reached: Vec<String>,
    launch: Option<&mut super::Launch>,
    record: Option<&mut projection::Origins>,
) -> Result<Option<String>, String> {
    let mut seen = reached.into_iter().collect::<BTreeSet<_>>();
    let all = &modules.main().items;
    let rest = (0..all.len()).filter(|&k| {
        let i = &all[k];
        i.kind != "io" && !i.outside && i.parameters.is_empty() && !seen.contains(i.name)
    });
    let rest = rest.collect::<Vec<_>>();
    if rest.is_empty() {
        return Ok(None);
    }
    let whole = projected(modules, Purpose::Read, rest.clone(), None, record)
        .and_then(|(text, _)| driven("all", &text));
    if let Ok(text) = whole {
        let checked = match launch {
            Some(launch) => launch.validate(&text),
            None => super::validate(&text),
        };
        if checked.is_ok() {
            return Ok(Some(text));
        }
    }
    for k in rest.into_iter().rev() {
        let item = &all[k];
        if seen.contains(item.name) {
            continue;
        }
        let (text, reached) = collect(modules, Purpose::Read, vec![k], item.public.then_some(k))?;
        let whole = match (item.kind, item.public) {
            ("fn", true) => text,
            ("fn", false) => driven(item.name, &text)?,
            _ => text + DRIVER,
        };
        super::validate(&whole).map_err(|e| Places::of(&whole).told(&e))?;
        seen.extend(reached);
    }
    Ok(None)
}

fn driven(name: &str, text: &str) -> Result<String, String> {
    let tokens = scan(text)?;
    let threads = tokens.iter().any(|t| t.1 == "Threads");
    let io = tokens
        .windows(2)
        .any(|w| (w[0].1, w[1].1) == ("with", "io"));
    Ok(format!(
        "{text}\nfn {name}_alone(x: usize{}) -> usize{} stack {}\n{{ return x; }}\n",
        if threads {
            ", threads: &mut Threads"
        } else {
            ""
        },
        if io || threads { " with io" } else { "" },
        1 << 20
    ))
}

pub fn lemmas(src: &str, used: &[&str]) -> Result<(String, Vec<String>), String> {
    let modules = load(Text::read("", src)?, indexed(used))?;
    let items = &modules.main().items;
    let of = |kind: &str| {
        (0..items.len())
            .filter(|&k| items[k].kind == kind)
            .collect()
    };
    let (text, all) = collect(&modules, Purpose::Proof, of("lemma"), None)?;
    let (_, reached) = collect(&modules, Purpose::Reach, of("fn"), None)?;
    let reached = reached.into_iter().collect::<HashSet<_>>();
    let idle = all.into_iter().filter(|name| !reached.contains(name));
    Ok((text + DRIVER, idle.collect()))
}

fn silent(texts: &[Text], kept: &BTreeSet<Place>) -> Option<Place> {
    let calls = |p: &&Place| {
        let item = &texts[p.0].items[p.1];
        item.outside && item.kind == "fn"
    };
    let speaks = |p: &&Place| {
        let text = &texts[p.0];
        let item = &text.items[p.1];
        let own = &text.tokens[item.tokens.clone()];
        item.kind == "fn" && own.windows(2).any(|w| (w[0].1, w[1].1) == ("io", "."))
    };
    if kept.iter().any(|p| calls(&p)) || !kept.iter().any(|p| speaks(&p)) {
        return None;
    }
    let every = texts.iter().enumerate();
    let every = every.flat_map(|(t, text)| (0..text.items.len()).map(move |k| (t, k)));
    let every = every.filter(|p| calls(&p));
    every.min_by_key(|&(t, k)| (texts[t].items[k].tokens.len(), t, k))
}

type Roots<'a> = &'a dyn Fn(&[Item]) -> Result<(Vec<usize>, Option<usize>), String>;

const QUALIFIER: &str = "_in_";

struct Modules<'a> {
    texts: Vec<Text<'a>>,
    declarations: HashMap<&'a str, usize>,
    qualified: OnceCell<HashSet<&'a str>>,
}

impl<'a> Modules<'a> {
    fn main(&self) -> &Text<'a> {
        self.texts.last().unwrap()
    }

    fn qualified(&self) -> &HashSet<&'a str> {
        self.qualified
            .get_or_init(|| self.texts.iter().flat_map(Text::qualified).collect())
    }
}

fn load<'a>(
    main: Text<'a>,
    mut given: impl Iterator<Item = Result<Text<'a>, String>>,
) -> Result<Modules<'a>, String> {
    let mut loader = Loader {
        given: &mut given,
        known: BTreeMap::new(),
        missing: Vec::new(),
        texts: Vec::new(),
    };
    loader.load(main)?;
    if !loader.missing.is_empty() || loader.given.next().is_some() {
        let mut names = loader.known.keys().copied().collect::<Vec<_>>();
        names.extend(&loader.missing);
        return Err(format!("supply the used files: {}", names.join(", ")));
    }
    let mut declarations = HashMap::new();
    for text in &loader.texts {
        for &name in text.names.keys() {
            *declarations.entry(name).or_default() += 1;
        }
    }
    Ok(Modules {
        texts: loader.texts,
        declarations,
        qualified: OnceCell::new(),
    })
}

pub struct Entries<'a>(Modules<'a>);

impl<'a> Entries<'a> {
    pub fn new(src: &'a str, used: &[&'a str]) -> Result<Self, String> {
        load(Text::read("", src)?, indexed(used)).map(Self)
    }

    pub fn body(&self, name: &str) -> Result<String, String> {
        self.project(name, None)
    }

    fn project(
        &self,
        name: &str,
        record: Option<&mut projection::Origins>,
    ) -> Result<String, String> {
        let items = &self.0.main().items;
        let found = items.iter().position(|i| i.kind == "fn" && i.name == name);
        let k = found.ok_or_else(|| format!("there is no function '{name}'"))?;
        if items[k].inline || items[k].outside || !items[k].parameters.is_empty() {
            return Err(format!("'{name}' needs a concrete non-inline body"));
        }
        projected(&self.0, Purpose::Proof, vec![k], Some(k), record).map(|(text, _)| text)
    }
}

pub fn project(src: &str, name: &str, used: &[&str]) -> Result<String, String> {
    Entries::new(src, used)?.body(name)
}

fn gather(
    src: &str,
    used: &[&str],
    full: bool,
    roots: Roots,
) -> Result<(String, Vec<String>), String> {
    let modules = load(Text::read("", src)?, indexed(used))?;
    let (roots, root) = roots(&modules.main().items)?;
    let purpose = if full { Purpose::Read } else { Purpose::Proof };
    collect(&modules, purpose, roots, root)
}

enum Purpose {
    Proof,
    Read,
    Reach,
}

fn collect(
    modules: &Modules,
    purpose: Purpose,
    roots: Vec<usize>,
    root: Option<usize>,
) -> Result<(String, Vec<String>), String> {
    projected(modules, purpose, roots, root, None)
}

fn projected(
    modules: &Modules,
    purpose: Purpose,
    roots: Vec<usize>,
    root: Option<usize>,
    mut record: Option<&mut projection::Origins>,
) -> Result<(String, Vec<String>), String> {
    let texts = &modules.texts;
    let last = texts.len() - 1;
    let main = modules.main();
    let mut marks = BTreeSet::new();
    for (t, text) in texts.iter().enumerate() {
        for &(k, at) in text.cleared() {
            if !text.items[k].public {
                let line = text.tokens[at].0;
                let e = format!("line {line}: only a public function can be cleared");
                return Err(titled(text.name, e));
            }
            if t < last || root != Some(k) {
                marks.insert((t, at));
            }
        }
    }
    let mut asked = BTreeSet::new();
    for &k in &roots {
        let all = main.items[k].tokens.clone();
        let claim = all.take_while(|&at| main.word(at) != "{");
        asked.extend(claim.filter_map(|at| main.past(at)));
    }
    let more = texts.iter().flat_map(|text| {
        let blocks = text.items.iter().filter(|i| i.kind == "io").skip(1);
        blocks.map(|item| text.fields(item))
    });
    let lost = more
        .filter(|all| !matches!(purpose, Purpose::Read) && !all.iter().any(|f| asked.contains(f)));
    let lost = lost.flatten().collect::<BTreeSet<_>>();
    let mut gone = vec![BTreeSet::new(); texts.len()];
    let mut open = roots.into_iter().map(|k| (last, k)).collect::<Vec<_>>();
    let mut kept = open.iter().copied().collect::<BTreeSet<_>>();
    let mut links = texts
        .iter()
        .map(|t| vec![Vec::new(); t.items.len()])
        .collect::<Vec<_>>();
    let mut loose = HashMap::<&str, bool>::new();
    let mut history = BTreeSet::new();
    loop {
        let Some((t, k)) = open.pop() else {
            let Some(next) = silent(texts, &kept) else {
                break;
            };
            kept.insert(next);
            open.push(next);
            continue;
        };
        let text = &texts[t];
        let item = &text.items[k];
        let proves = |at: usize| {
            let found = resolve(texts, t, at, false).ok().flatten();
            found.is_some_and(|(u, k)| texts[u].items[k].kind == "lemma")
        };
        let (out, refused) = text.unsaid(item, &lost, &proves);
        if let Some(at) = refused {
            let line = text.tokens[at].0;
            let e = format!(
                "line {line}: this line needs a part of the history that the program does not name"
            );
            return Err(titled(text.name, e));
        }
        gone[t].extend(out);
        let locals = text.locals(item);
        let said = |at: &usize| !text.label(item, *at) && !gone[t].contains(at);
        for at in item.tokens.clone().filter(said) {
            let word = text.word(at);
            if !modules.declarations.contains_key(word) || item.parameters.contains(&word) {
                continue;
            }
            let found = resolve(texts, t, at, locals.contains(word))?;
            match found {
                Some(next) => {
                    links[t][k].push((at, next));
                    let near = &texts[next.0];
                    if near.items[next.1].kind == "io" && history.insert(next.0) {
                        for (k, item) in near.items.iter().enumerate() {
                            if item.kind == "io"
                                && near.fields(item).iter().all(|f| !lost.contains(f))
                            {
                                kept.insert((next.0, k));
                            }
                        }
                    }
                    if kept.insert(next) {
                        open.push(next);
                    }
                }
                None if !text.field(at) => *loose.entry(word).or_default() |= text.called(at),
                None => {}
            }
        }
    }
    let generic = kept
        .iter()
        .any(|&(t, k)| !texts[t].items[k].parameters.is_empty());
    let render = generic || !matches!(purpose, Purpose::Reach);
    let mut fresh = BTreeMap::<_, String>::new();
    for &(t, k) in kept.iter().filter(|p| render && p.0 < last) {
        let item = &texts[t].items[k];
        if item.kind == "io" {
            continue;
        }
        for &own in item.rules.iter().chain([&item.name]) {
            let taken = loose.get(own).is_some_and(|&c| c || shared(item.kind));
            if taken || modules.declarations[own] > 1 {
                let mut name = format!("{own}{QUALIFIER}{}", texts[t].name);
                while modules.qualified().contains(name.as_str())
                    || fresh.values().any(|n| *n == name)
                {
                    name.push('_');
                }
                fresh.insert(((t, k), own), name);
            }
        }
    }
    let mut out = String::new();
    for (t, text) in texts.iter().enumerate() {
        let own = kept.range((t, 0)..=(t, usize::MAX)).map(|p| p.1);
        let own = own.collect::<Vec<_>>();
        if let Some(data) = record.as_mut() {
            data.omitted(text, &own);
        }
        if t < last && own.is_empty() {
            if render && !text.omitted().is_empty() {
                out.push_str(&squeezed(text.omitted(), text.name));
            }
            continue;
        }
        let order = sorted(text, t, &own, root.filter(|_| t == last), &links[t]);
        let order = order.map_err(|e| titled(text.name, e))?;
        if !render {
            continue;
        }
        let mut changes = BTreeMap::new();
        if !fresh.is_empty() {
            for &k in &own {
                let word = text.items[k].word();
                let uses = &links[t][k];
                let declared = (!uses.iter().any(|&(at, _)| at == word)).then_some((word, (t, k)));
                for (at, place) in uses.iter().copied().chain(declared) {
                    if let Some(name) = fresh.get(&(place, text.word(at))) {
                        changes.insert(at, name.as_str());
                    }
                }
            }
        }
        for &(_, at) in marks.range((t, 0)..=(t, usize::MAX)) {
            changes.insert(at, "");
        }
        let renamed = |at: usize| changes.get(&at).copied();
        if let Some(data) = record.as_mut() {
            data.add(text, &own, &gone[t], &changes);
        }
        let name = match text.name {
            "" => ".",
            name => name,
        };
        if let Some(order) = order {
            for k in order {
                let line = text.tokens[text.items[k].tokens.start].0;
                out.push_str(&format!("{MARK}{line} {name}\n"));
                out.push_str(&text.piece(k, &gone[t], &renamed));
                out.push('\n');
            }
            continue;
        }
        let part = text.keep(&|k| kept.contains(&(t, k)), &gone[t], &renamed);
        if t < last {
            out.push_str(&squeezed(&part, text.name));
            continue;
        }
        if last > 0 {
            out.push_str(&format!("{MARK}1 .\n"));
        }
        out.push_str(&part);
    }
    if generic {
        if let Some(data) = record {
            data.expanded = out.len();
        }
        out = instance::expand(&out, scan(&out)?)?;
    }
    let own = main.items.iter().enumerate();
    let own = own.filter(|(k, i)| i.kind == "lemma" && kept.contains(&(last, *k)));
    Ok((out, own.map(|(_, i)| i.name.to_string()).collect()))
}
