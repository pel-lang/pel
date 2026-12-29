use super::{scan, scope, Guard, Parse, Parser, Token};
use crate::model::{Size, Width};
use std::collections::BTreeMap;
use std::ops::Range;

const KINDS: [&str; 9] = [
    "macos",
    "same",
    "beside",
    "decreases",
    "requires",
    "example",
    "ensures",
    "changes",
    "releases",
];

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Count {
    Fixed(u64),
    Named(String, u64, u64),
}

#[derive(Clone, Default, PartialEq)]
pub(crate) struct Head {
    pub name: String,
    pub own: Range<usize>,
    pub parameters: Vec<Range<usize>>,
    pub counts: BTreeMap<String, Count>,
    pub results: Vec<Range<usize>>,
    pub passed: Vec<Vec<(String, &'static str)>>,
    pub given: Vec<Vec<(String, &'static str)>>,
    pub stack: Option<Range<usize>>,
    pub(super) allowance: usize,
    pub clauses: Vec<(&'static str, Range<usize>)>,
    pub frames: Vec<String>,
    pub(super) collecting: bool,
    pub(super) guards: Vec<Vec<Guard>>,
    words: Vec<String>,
    closed: bool,
}

impl Head {
    pub(crate) fn offsets(&self, src: &str) -> Result<(usize, usize), String> {
        let tokens = scan(src)?;
        let heading = tokens
            .get(self.own.clone())
            .ok_or("missing function heading")?;
        let until = heading
            .get(..self.allowance)
            .ok_or("missing stack position")?;
        let (_, word, at) = until.last().ok_or("missing result type")?;
        Ok((until[0].2, at + word.len()))
    }

    pub(super) fn operand(&mut self, depth: usize, guard: &Guard) {
        if self.collecting {
            if depth == 0 {
                self.guards.push(Vec::new());
            }
            if let Some(chain) = self.guards.last_mut() {
                chain.push(guard.clone());
            }
        }
    }

    fn source_names(&mut self, tokens: &[Token]) -> Result<(), String> {
        for (part, passed) in self.parameters.iter().zip(&mut self.passed) {
            let at = parameter(part, tokens);
            let name = tokens[at].1;
            let parsed = &self.words[at - self.own.start];
            if parsed == name {
                continue;
            }
            if let Some(count) = self.counts.remove(parsed) {
                self.counts.insert(name.into(), count);
            }
            for (field, _) in passed {
                let root = field.split('.').next().unwrap();
                if root != parsed {
                    return Err(format!("cannot identify the parameter '{name}'"));
                }
                field.replace_range(..parsed.len(), name);
            }
            for text in &mut self.frames {
                let mut printed = String::new();
                let mut from = 0;
                for (_, word, at) in scan(text)? {
                    if word == parsed {
                        printed.push_str(&text[from..at]);
                        printed.push_str(name);
                        from = at + word.len();
                    }
                }
                printed.push_str(&text[from..]);
                *text = printed;
            }
        }
        Ok(())
    }

    fn parts(&mut self) -> impl Iterator<Item = &mut Range<usize>> {
        let clauses = self.clauses.iter_mut().map(|c| &mut c.1);
        let parts = self.parameters.iter_mut().chain(&mut self.results);
        parts.chain(&mut self.stack).chain(clauses)
    }

    fn moved(mut self, from: usize, to: usize) -> Self {
        let place = |r: &Range<usize>| r.start - from + to..r.end - from + to;
        for part in self.parts() {
            *part = place(part);
        }
        self.own = place(&self.own);
        self
    }

    fn left(&self, word: &dyn Fn(usize) -> String) -> Option<usize> {
        let mut own = self.clone();
        let mut parts = own.parts().map(|r| r.clone()).collect::<Vec<_>>();
        parts.sort_by_key(|r| r.start);
        let mut parts = parts.into_iter().peekable();
        let mut at = self.own.start + 2;
        while at < self.own.end {
            if let Some(part) = parts.next_if(|r| r.start == at && r.end > at) {
                at = part.end;
                continue;
            }
            let sign = matches!(&*word(at), "(" | ")" | "," | "->" | "with" | "io" | "stack");
            if !sign && word(at) != "cleared" && !KINDS.contains(&&*word(at)) {
                return Some(at);
            }
            at += 1;
        }
        parts.next().map(|r| r.start)
    }
}

pub(super) fn parameter(part: &Range<usize>, tokens: &[Token]) -> usize {
    let ghost = tokens[part.start].1 == "ghost" && tokens[part.start + 1].1 != ":";
    part.start + usize::from(ghost)
}

fn kind(width: Width) -> &'static str {
    match width {
        Width::Bool => "bool",
        Width::Byte => "u8",
        Width::Half => "u16",
        Width::Long => "u32",
        Width::Word => "u64",
        Width::Enum(_) => "enum",
        Width::Vector(_) | Width::Signed(Size::Quad) => "vector",
        Width::Signed(Size::Byte) => "i8",
        Width::Signed(Size::Half) => "i16",
        Width::Signed(Size::Word) => "i32",
        Width::Signed(Size::Double) => "i64",
    }
}

pub(super) fn kinds(parts: Vec<(String, Width)>) -> Vec<(String, &'static str)> {
    parts.into_iter().map(|(n, w)| (n, kind(w))).collect()
}

impl Parser<'_> {
    pub(super) fn heading(&mut self, name: &str) {
        self.heads.push(Head {
            name: name.into(),
            own: self.pos - 2..self.pos,
            ..Head::default()
        });
    }

    pub(super) fn noted(&mut self, note: impl FnOnce(&mut Head)) {
        if let Some(head) = self.heads.last_mut().filter(|h| !h.closed) {
            note(head);
        }
    }

    pub(super) fn headed(&mut self, end: usize) {
        let from = self.heads.last().map_or(end, |h| h.own.start);
        let words = self.tokens[from..end].iter().map(|t| t.1.to_string());
        let words = words.collect();
        self.noted(|head| {
            head.own.end = end;
            head.words = words;
            head.closed = true;
        });
    }

    pub(super) fn clause(&mut self, kind: &str, from: usize) {
        let part = from..self.pos;
        if let Some(kind) = KINDS.into_iter().find(|k| *k == kind) {
            self.noted(|head| head.clauses.push((kind, part)));
        }
    }
}

pub(crate) struct Told {
    pub function: super::Function,
    pub heads: Vec<Head>,
    pub tables: Vec<String>,
}

pub(crate) fn told(src: &str, declaration: bool) -> Result<Told, String> {
    read(
        src,
        if declaration {
            Parse::Declaration
        } else {
            Parse::Program
        },
    )
}

pub(super) fn definition(src: &str) -> Result<Told, String> {
    read(src, Parse::Definition)
}

fn read(src: &str, mode: Parse) -> Result<Told, String> {
    let renamed = match mode {
        Parse::Declaration => None,
        _ => scope::renamed(src)?,
    };
    let text = renamed.as_deref().unwrap_or(src);
    let (found, heads) = super::equal::headed(text, mode)?;
    let own = scan(src)?;
    let mut places = BTreeMap::new();
    for (k, w) in own.windows(2).enumerate() {
        let before = k.checked_sub(1).map_or("", |k| own[k].1);
        if w[0].1 == "fn" && before != "spec" {
            places.entry(w[1].1).or_insert(k);
        }
    }
    let heads = heads.into_iter().map(|head| {
        let line = |at: usize| own.get(at).map_or(0, |t| t.0);
        let to = places.get(&*head.name).copied();
        let to = to.ok_or("a function without a head")?;
        let (name, from) = (head.name.clone(), head.own.start);
        let lost = |at: usize| {
            format!(
                "line {}: the contract of '{}' cannot be printed: it goes on at '{}'",
                line(at),
                name,
                own.get(at).map_or("", |t| t.1)
            )
        };
        let mut head = head.moved(from, to);
        let same = |(a, b): (&Token, &String)| {
            a.1 == b || b.strip_prefix(a.1).is_some_and(|x| x.starts_with('_'))
        };
        let mine = own.get(head.own.clone()).ok_or_else(|| lost(to))?;
        if let Some(k) = mine.iter().zip(&head.words).position(|pair| !same(pair)) {
            return Err(lost(to + k));
        }
        let next = own.get(head.own.end).map_or("", |t| t.1);
        if !matches!(next, "{" | ";" | "=") {
            return Err(lost(head.own.end));
        }
        let word = |at: usize| own[at].1.to_string();
        if let Some(at) = head.left(&word) {
            return Err(lost(at));
        }
        head.source_names(&own)?;
        Ok(head)
    });
    let all = found.helpers.iter().chain([&found]);
    let tables = all.filter(|f| !f.tables.is_empty());
    let tables = tables.map(|f| f.name.clone());
    Ok(Told {
        heads: heads.collect::<Result<_, String>>()?,
        tables: tables.collect(),
        function: found,
    })
}
