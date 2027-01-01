use super::{scan, Token};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq)]
enum End {
    Brace,
    Head,
    Clause(usize),
}

struct Frame<'a> {
    names: BTreeMap<&'a str, String>,
    end: End,
}

struct Pass<'a, 'b> {
    tokens: &'b [Token<'a>],
    numbered: Option<HashSet<&'a str>>,
    next: HashMap<&'a str, usize>,
    records: BTreeSet<&'a str>,
    frames: Vec<Frame<'a>>,
    literals: Vec<bool>,
    changes: BTreeMap<usize, String>,
    plain: bool,
}

fn plain(word: &str) -> bool {
    word.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
        && word.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn name(word: &str) -> bool {
    word != "_" && word.starts_with(|c: char| c == '_' || c.is_ascii_alphabetic())
}

impl<'a> Pass<'a, '_> {
    fn word(&self, at: usize) -> &'a str {
        self.tokens.get(at).map_or("", |t| t.1)
    }

    fn bind(&mut self, at: usize) -> (&'a str, String) {
        let word = self.word(at);
        self.plain &= plain(word);
        let known = self.frames.iter().any(|f| f.names.contains_key(word));
        if !known && !matches!(word, "old" | "result") {
            return (word, word.into());
        }
        let numbered = self.numbered.get_or_insert_with(|| {
            let words = self.tokens.iter().map(|t| t.1);
            words
                .filter(|s| s.as_bytes().last().is_some_and(u8::is_ascii_digit) && s.contains('_'))
                .collect()
        });
        let next = self.next.entry(word).or_insert(2);
        let fresh = loop {
            let candidate = format!("{word}_{next}");
            *next += 1;
            if !numbered.contains(candidate.as_str()) {
                break candidate;
            }
        };
        self.changes.insert(at, fresh.clone());
        (word, fresh)
    }

    fn open(&mut self, names: Vec<(&'a str, String)>, end: End) {
        self.plain &= names.iter().all(|(name, _)| plain(name));
        let names = names.into_iter().collect();
        self.frames.push(Frame { names, end });
    }

    fn mention(&mut self, at: usize) {
        let (before, word, after) = (self.word(at - 1), self.word(at), self.word(at + 1));
        if matches!(before, "." | "::") || matches!(after, "(" | "::") {
            return;
        }
        let field = self.literals.last() == Some(&true) && matches!(before, "{" | ",");
        if field && after == ":" {
            return;
        }
        let mut frames = self.frames.iter().rev();
        let Some(own) = frames.find_map(|f| f.names.get(word)) else {
            return;
        };
        if own != word {
            let text = match field && matches!(after, "," | "}") {
                true => format!("{word}: {own}"),
                false => own.clone(),
            };
            self.changes.insert(at, text);
        }
    }

    fn function(&mut self, from: usize) -> usize {
        let mut at = from + 2;
        let mut names = Vec::new();
        while !matches!(self.word(at), ")" | "") {
            if matches!(self.word(at), "(" | ",")
                && self.word(at + 1) == "ghost"
                && self.word(at + 2) != ":"
            {
                at += 1;
            }
            if matches!(self.word(at), "(" | "," | "ghost") && self.word(at + 2) == ":" {
                if self.word(at + 1) == "old" {
                    names.push(self.bind(at + 1));
                } else {
                    names.push((self.word(at + 1), self.word(at + 1).into()));
                }
            }
            at += 1;
        }
        self.open(names, End::Brace);
        let mut depth = 0usize;
        let mut waiting = Vec::<(usize, Vec<(&'a str, String)>)>::new();
        let mut round = Vec::new();
        let mut ranged = None;
        loop {
            at += 1;
            let word = self.word(at);
            match word {
                "" => return at,
                "(" | "[" => depth += 1,
                ")" | "]" => {
                    self.close(depth);
                    depth = depth.saturating_sub(1);
                }
                "{" => {
                    let literal = self.records.contains(self.word(at - 1));
                    self.literals.push(literal);
                    if !literal {
                        self.close(depth);
                        if self.frames.last().is_some_and(|f| f.end == End::Head) {
                            self.frames.pop();
                        }
                        self.open(std::mem::take(&mut round), End::Brace);
                    }
                }
                "}" => {
                    if self.literals.pop() == Some(false) {
                        while self.frames.pop().is_some_and(|f| f.end != End::Brace) {}
                    }
                    if self.literals.is_empty() {
                        self.frames.clear();
                        return at;
                    }
                }
                "," | ";" => {
                    self.close(depth);
                    if word == ";" && waiting.last().is_some_and(|w| w.0 == self.literals.len()) {
                        let (_, names) = waiting.pop().expect("a binding");
                        let frame = self.frames.last_mut().expect("a block");
                        frame.names.extend(names);
                    }
                }
                _ if !self.literals.is_empty()
                    && (word == "let" || super::snapshot_binding(at, |k| self.word(k))) =>
                {
                    let mut names = Vec::new();
                    while !matches!(self.word(at + 1), "=" | ":" | ";" | "") {
                        at += 1;
                        if name(self.word(at)) && self.word(at) != "mut" {
                            names.push(self.bind(at));
                        }
                    }
                    waiting.push((self.literals.len(), names));
                }
                "for" | "together" if word == "for" || self.word(at + 2) == "in" => {
                    at += 1;
                    round.push(self.bind(at));
                }
                "changes" if name(self.word(at + 1)) => self.close(depth),
                "requires" | "ensures" | "decreases" | "stack" | "invariant" => {
                    self.close(depth);
                    let held = self.frames.last().is_some_and(|f| f.end == End::Head);
                    if matches!(word, "invariant" | "ensures") && !round.is_empty() && !held {
                        self.open(round.clone(), End::Head);
                    }
                }
                "forall" => {
                    at += 1;
                    ranged = Some(self.bind(at));
                }
                ":" if ranged.is_some() => {
                    self.open(ranged.take().into_iter().collect(), End::Clause(depth));
                }
                _ if name(word) => self.mention(at),
                _ => {}
            }
        }
    }

    fn close(&mut self, depth: usize) {
        let over = |f: &Frame| matches!(f.end, End::Clause(own) if depth <= own);
        while self.frames.last().is_some_and(over) {
            self.frames.pop();
        }
    }
}

pub(super) fn renamed(src: &str) -> Result<Option<String>, String> {
    scoped(src).map(|p| p.0)
}

pub(super) fn scoped(src: &str) -> Result<(Option<String>, bool), String> {
    let tokens = scan(src)?;
    let generic = tokens.windows(3).any(|w| w[0].1 == "fn" && w[2].1 == "[");
    if generic && !tokens.iter().any(|t| matches!(t.1, "pub" | "use")) {
        let text = super::module::expand(src, tokens)?;
        return Ok((Some(locals(&text, scan(&text)?)?.0.unwrap_or(text)), false));
    }
    locals(src, tokens)
}

fn locals<'a>(src: &'a str, tokens: Vec<Token<'a>>) -> Result<(Option<String>, bool), String> {
    let pairs = tokens.windows(2).filter(|w| w[0].1 == "struct");
    let mut pass = Pass {
        tokens: &tokens,
        numbered: None,
        next: HashMap::new(),
        records: pairs.map(|w| w[1].1).collect(),
        frames: Vec::new(),
        literals: Vec::new(),
        changes: BTreeMap::new(),
        plain: true,
    };
    pass.plain = pass.records.iter().all(|word| plain(word));
    let mut at = 0;
    while at < tokens.len() {
        if tokens[at].1 == "fn" && (at == 0 || !matches!(tokens[at - 1].1, "spec" | "system")) {
            at = pass.function(at);
        }
        at += 1;
    }
    if pass.changes.is_empty() {
        return Ok((None, pass.plain));
    }
    let mut out = String::with_capacity(src.len());
    let mut from = 0;
    for (at, text) in &pass.changes {
        let (_, old, place) = tokens[*at];
        out.push_str(&src[from..place]);
        out.push_str(text);
        from = place + old.len();
    }
    Ok((Some(out + &src[from..]), pass.plain))
}
