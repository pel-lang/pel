use crate::lex::{tokens, Token};
use crate::parse::{Reference, Role};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

type Result<T> = std::result::Result<T, String>;
pub(super) type Contracts = BTreeMap<String, Arc<str>>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Import(BTreeMap<String, String>),
    Namespace(String),
    Record,
    Signature,
    Function,
    Constant,
    Seal,
    Policy,
}

#[derive(Clone, Debug)]
pub(super) struct Member {
    pub implementation: bool,
    pub generic: bool,
    pub name: String,
    pub role: Role,
    pub public: bool,
    pub private: bool,
    pub begin: usize,
    pub label: usize,
    pub header: usize,
    pub end: usize,
}

#[derive(Debug)]
pub(super) struct Uses {
    pub sites: Vec<Reference>,
    pub names: BTreeSet<(String, Role)>,
    pub locals: BTreeSet<String>,
}

#[derive(Debug)]
pub(super) struct Item {
    pub kind: Kind,
    pub name: String,
    pub raw: Arc<str>,
    pub begin: usize,
    pub members: Vec<Member>,
    pub contracts: Contracts,
    uses: OnceLock<Result<Uses>>,
}

impl Item {
    pub(super) fn qualifier(&self) -> Option<&str> {
        match &self.kind {
            Kind::Namespace(name) => Some(name),
            Kind::Import(names) if names.is_empty() && crate::parse::qualifier(&self.name) => {
                Some(&self.name)
            }
            _ => None,
        }
    }
    pub fn bind(self: &Arc<Self>, supplied: Option<&Contracts>) -> Result<Arc<Self>> {
        let mut contracts = Contracts::new();
        for member in &self.members {
            let name = &member.name;
            match (
                member.implementation,
                supplied.and_then(|items| items.get(name)),
            ) {
                (true, Some(policy)) => {
                    contracts.insert(name.clone(), Arc::clone(policy));
                }
                (true, None) => return Err(format!("missing contract for impl '{name}'")),
                (false, Some(_)) => return Err(format!("binding requires impl '{name}'")),
                (false, None) => {}
            }
        }
        if contracts.is_empty() {
            return Ok(Arc::clone(self));
        }
        Ok(Arc::new(Self {
            kind: self.kind.clone(),
            name: self.name.clone(),
            raw: Arc::clone(&self.raw),
            begin: self.begin,
            members: self.members.clone(),
            contracts,
            uses: OnceLock::new(),
        }))
    }

    pub fn member(&self, name: &str) -> &Member {
        self.members.iter().find(|m| m.name == name).unwrap()
    }
    pub fn uses(&self) -> Result<&Uses> {
        self.uses
            .get_or_init(|| {
                let (sites, bindings) = crate::parse::references(&self.raw, &self.contracts)?;
                let names = sites
                    .iter()
                    .filter_map(|s| s.usage.role().map(|role| (s.name.clone(), role)))
                    .collect();
                let labels: BTreeSet<_> = sites
                    .iter()
                    .map(|s| s.label)
                    .chain(self.members.iter().map(|d| d.label))
                    .collect();
                let locals = tokens(&self.raw)?
                    .into_iter()
                    .filter(|t| {
                        t.text
                            .as_bytes()
                            .first()
                            .is_some_and(u8::is_ascii_uppercase)
                            && !labels
                                .contains(&(t.text.as_ptr() as usize - self.raw.as_ptr() as usize))
                    })
                    .map(|t| t.text.to_owned())
                    .chain(bindings)
                    .collect();
                Ok(Uses {
                    sites,
                    names,
                    locals,
                })
            })
            .as_ref()
            .map_err(Clone::clone)
    }
}

pub(super) fn identifier(text: &str) -> bool {
    text.as_bytes()
        .first()
        .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn names(ts: &[Token<'_>]) -> Result<BTreeMap<String, String>> {
    let mut names = BTreeMap::new();
    let mut i = 0;
    while i < ts.len() {
        if ts[i].text != (if i == 0 { ":" } else { "," }) {
            return Err("expected a colon and imported names".into());
        }
        let Some(source) = ts.get(i + 1).map(|t| t.text).filter(|s| identifier(s)) else {
            return Err("expected an imported name".into());
        };
        i += 2;
        let alias = if ts.get(i).is_some_and(|t| t.text == "as") {
            let Some(local) = ts.get(i + 1).map(|t| t.text).filter(|s| identifier(s)) else {
                return Err("expected an alias".into());
            };
            i += 2;
            local
        } else {
            source
        };
        if names.insert(alias.to_owned(), source.to_owned()).is_some() {
            return Err(format!("repeated imported name '{alias}'"));
        }
    }
    Ok(names)
}

struct Scan<'a> {
    text: &'a str,
    ts: Vec<Token<'a>>,
    at: usize,
    from: usize,
}

impl<'a> Scan<'a> {
    fn offset(&self, i: usize) -> usize {
        if self.ts[i].text.is_empty() {
            return self.text.len() - self.from;
        }
        self.ts[i].text.as_ptr() as usize - self.text.as_ptr() as usize - self.from
    }
    fn end(&self) -> usize {
        self.offset(self.at - 1) + self.ts[self.at - 1].text.len()
    }
    fn word(&self) -> &'a str {
        self.ts[self.at].text
    }
    fn eat(&mut self, word: &str) -> bool {
        if self.word() == word {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn name(&mut self) -> Result<String> {
        if !identifier(self.word()) {
            return Err(self.bad());
        }
        self.at += 1;
        Ok(self.ts[self.at - 1].text.to_owned())
    }
    fn bad(&self) -> String {
        format!(
            "line {}: expected a complete declaration",
            self.ts[self.at].line
        )
    }
    fn member(&mut self, seal: bool) -> Result<Member> {
        let begin = self.offset(self.at);
        let implementation = self.eat("impl");
        let private = !implementation && seal && self.eat("private");
        let generative = !implementation && seal && self.eat("generative");
        let native = !implementation && self.eat("unsafe");
        let host = !implementation && self.eat("extern");
        if native && !(host && (self.eat("\"C\"") || self.eat("\"posix\""))) {
            return Err(self.bad());
        }
        let public = implementation || host || self.eat("pub");
        let role = if implementation || self.eat("fn") {
            Role::Function
        } else if !seal && !public && self.eat("type") {
            Role::Signature
        } else if !seal && !public && self.eat("const") {
            Role::Constant
        } else {
            if private || public || generative {
                return Err(self.bad());
            }
            let affine = self.eat("affine");
            if !affine {
                self.eat("zero");
            }
            if !self.eat("struct") && (affine || !self.eat("enum")) {
                return Err(self.bad());
            }
            Role::Record
        };
        let label = self.offset(self.at);
        let name = self.name()?;
        let generic = role == Role::Function && self.word() == "[";
        if implementation && self.word() != "{" {
            return Err(self.bad());
        }
        if role == Role::Constant {
            while !matches!(
                self.word(),
                ";" | "" | "{" | "}" | "const" | "fn" | "seal" | "struct" | "enum" | "pub" | "use"
            ) {
                self.at += 1;
            }
            if !self.eat(";") {
                return Err(self.bad());
            }
            return Ok(Member {
                implementation,
                generic,
                name,
                role,
                public,
                private,
                begin,
                label,
                header: self.end(),
                end: self.end(),
            });
        }
        while !matches!(
            self.word(),
            "" | "{" | "}" | ";" | "struct" | "enum" | "use" | "pub"
        ) && (self.word() != "fn" || self.ts[self.at + 1].text == "(")
        {
            self.at += 1;
        }
        let header = self.offset(self.at);
        let mut depth = if host || role == Role::Signature {
            if !self.eat(";") {
                return Err(self.bad());
            }
            0
        } else if self.eat("{") {
            1
        } else {
            return Err(self.bad());
        };
        while depth != 0 {
            match self.word() {
                "" => return Err(self.bad()),
                "{" => depth += 1,
                "}" => depth -= 1,
                _ => {}
            }
            self.at += 1;
        }
        Ok(Member {
            implementation,
            generic,
            name,
            role,
            public,
            private,
            begin,
            label,
            header,
            end: self.end(),
        })
    }
}

fn split(text: &str) -> Result<(Vec<Arc<Item>>, usize)> {
    let mut s = Scan {
        text,
        ts: tokens(text)?,
        at: 0,
        from: 0,
    };
    let mut parts = Vec::new();
    let mut seen = false;
    while s.word() != "" {
        let begin = s.offset(s.at);
        let mut members = Vec::new();
        let (kind, name) = if s.eat("use") {
            if seen {
                return Err("imports must precede definitions".into());
            }
            let name = s.name()?;
            let kind = if s.eat("as") {
                let alias = s.name()?;
                if !crate::parse::qualifier(&alias) {
                    return Err(format!("invalid module alias '{alias}'"));
                }
                Kind::Namespace(alias)
            } else {
                let start = s.at;
                while !matches!(s.word(), ";" | "") {
                    s.at += 1;
                }
                Kind::Import(names(&s.ts[start..s.at])?)
            };
            if !s.eat(";") {
                return Err(s.bad());
            }
            (kind, name)
        } else {
            seen = true;
            let kind = if s.eat("seal") {
                if !s.eat("{") {
                    return Err(s.bad());
                }
                while !s.eat("}") {
                    members.push(s.member(true)?);
                }
                if members.is_empty() {
                    return Err("empty seal".into());
                }
                Kind::Seal
            } else {
                let member = s.member(false)?;
                let kind = match member.role {
                    Role::Record => Kind::Record,
                    Role::Signature => Kind::Signature,
                    Role::Function => Kind::Function,
                    Role::Constant => Kind::Constant,
                };
                members.push(member);
                kind
            };
            (kind, members[0].name.clone())
        };
        let end = s.from + s.end();
        parts.push(Arc::new(Item {
            kind,
            name,
            begin,
            members,
            raw: Arc::from(&text[s.from..end]),
            contracts: Contracts::new(),
            uses: OnceLock::new(),
        }));
        s.from = end;
    }
    Ok((parts, s.from))
}

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub changed: bool,
    pub reindexed: usize,
    pub bytes: usize,
}

struct Lengths(Vec<usize>);

impl Lengths {
    fn new(items: &[Arc<Item>]) -> Self {
        let mut lengths = Self(vec![0; items.len() + 1]);
        for (at, item) in items.iter().enumerate() {
            lengths.replace(at, 0, item.raw.len());
        }
        lengths
    }
    fn replace(&mut self, index: usize, old: usize, new: usize) {
        let mut k = index + 1;
        while let Some(n) = self.0.get_mut(k) {
            *n = *n - old + new;
            k += k.isolate_lowest_one();
        }
    }
    fn locate(&self, offset: usize) -> (usize, usize) {
        let mut step = self.0.len().next_power_of_two();
        let (mut at, mut sum) = (0, 0);
        while step > 0 {
            let next = at + step;
            if let Some(n) = self.0.get(next) {
                if sum + n <= offset {
                    at = next;
                    sum += n;
                }
            }
            step >>= 1;
        }
        (at, sum)
    }
    fn prefix(&self, index: usize) -> usize {
        let mut at = index;
        let mut sum = 0;
        while at > 0 {
            sum += self.0[at];
            at &= at - 1;
        }
        sum
    }
}
pub(super) struct Document {
    items: Vec<Arc<Item>>,
    lengths: Lengths,
    declarations: BTreeMap<String, usize>,
    imports: usize,
    tail: String,
    issue: Option<String>,
    pub policy: bool,
}

impl Document {
    fn parse(text: &str) -> Result<Self> {
        let (items, from) = split(text)?;
        let lengths = Lengths::new(&items);
        let mut declarations = BTreeMap::new();
        let mut imports = 0;
        for (i, item) in items.iter().enumerate() {
            if matches!(item.kind, Kind::Import(_) | Kind::Namespace(_)) {
                imports += 1;
            }
            for m in &item.members {
                if declarations.insert(m.name.clone(), i).is_some() {
                    return Err(format!("repeated definition '{}'", m.name));
                }
            }
        }
        Ok(Self {
            items,
            lengths,
            declarations,
            imports,
            tail: text[from..].to_owned(),
            issue: None,
            policy: false,
        })
    }
    pub fn new(text: &str, policy: bool) -> Self {
        let file = if policy {
            Self::interface(text)
        } else {
            Self::parse(text)
        };
        file.unwrap_or_else(|e| Self {
            items: Vec::new(),
            lengths: Lengths(vec![0]),
            declarations: BTreeMap::new(),
            imports: 0,
            tail: text.to_owned(),
            issue: Some(e),
            policy,
        })
    }
    fn interface(text: &str) -> Result<Self> {
        let name = crate::contracts::import(text)?.name;
        let member = Member {
            implementation: false,
            generic: false,
            name: name.clone(),
            role: Role::Function,
            public: true,
            private: false,
            begin: 0,
            label: 0,
            header: 0,
            end: text.len(),
        };
        let items = vec![Arc::new(Item {
            kind: Kind::Policy,
            name: name.clone(),
            raw: Arc::from(text),
            begin: 0,
            members: vec![member],
            contracts: Contracts::new(),
            uses: OnceLock::new(),
        })];
        Ok(Self {
            lengths: Lengths::new(&items),
            items,
            declarations: BTreeMap::from([(name, 0)]),
            imports: 0,
            tail: String::new(),
            issue: None,
            policy: true,
        })
    }
    pub fn status(&self) -> Result<()> {
        if let Some(error) = &self.issue {
            Err(error.clone())
        } else {
            Ok(())
        }
    }
    pub fn size(&self) -> usize {
        self.lengths.prefix(self.items.len()) + self.tail.len()
    }
    pub fn count(&self) -> usize {
        self.items.len()
    }
    pub fn imports(&self) -> &[Arc<Item>] {
        &self.items[..self.imports]
    }
    pub fn implementation(&self) -> Result<Option<&str>> {
        let mut bodies = self
            .items
            .iter()
            .flat_map(|item| &item.members)
            .filter(|m| m.implementation);
        let first = bodies.next();
        if bodies.next().is_some() {
            return Err("a component file takes one impl declaration".into());
        }
        Ok(first.map(|m| m.name.as_str()))
    }
    pub fn get(&self, name: &str) -> Option<(usize, &Arc<Item>)> {
        let &at = self.declarations.get(name)?;
        Some((self.lengths.prefix(at), &self.items[at]))
    }
    pub fn text(&self) -> String {
        let mut text = String::with_capacity(self.size());
        for item in &self.items {
            text.push_str(&item.raw);
        }
        text.push_str(&self.tail);
        text
    }
    pub fn identical(&self, text: &str) -> bool {
        if self.size() != text.len() {
            return false;
        }
        let mut rest = text;
        for item in &self.items {
            let Some(part) = rest.strip_prefix(item.raw.as_ref()) else {
                return false;
            };
            rest = part;
        }
        rest == self.tail
    }
    #[cfg(test)]
    pub fn edit(&mut self, range: Range<usize>, replacement: &str) -> Result<Change> {
        self.revise(range, replacement, |_, _| {})
    }
    pub fn revise(
        &mut self,
        range: Range<usize>,
        replacement: &str,
        changed: impl FnOnce(&Arc<Item>, &Arc<Item>),
    ) -> Result<Change> {
        if range.start > range.end || range.end > self.size() {
            return Err("invalid byte range".into());
        }
        let (at, start) = self.lengths.locate(range.start);
        if let Some(item) = self.items.get(at) {
            if range.end <= start + item.raw.len() {
                let local = range.start - start..range.end - start;
                let old = item
                    .raw
                    .get(local.clone())
                    .ok_or("edit splits a Unicode scalar")?;
                if old == replacement {
                    return Ok(Change::default());
                }
                if matches!(
                    item.kind,
                    Kind::Record | Kind::Signature | Kind::Function | Kind::Constant
                ) {
                    let mut raw = item.raw.to_string();
                    raw.replace_range(local, replacement);
                    if let Ok((mut parts, end)) = split(&raw) {
                        if end == raw.len()
                            && parts.len() == 1
                            && item.name == parts[0].name
                            && item.kind == parts[0].kind
                        {
                            changed(item, &parts[0]);
                            self.lengths.replace(at, item.raw.len(), end);
                            self.items[at] = parts.pop().unwrap();
                            return Ok(Change {
                                changed: true,
                                bytes: end,
                                reindexed: 1,
                            });
                        }
                    }
                }
            }
        }
        let mut whole = self.text();
        if whole
            .get(range.clone())
            .ok_or("edit splits a Unicode scalar")?
            == replacement
        {
            return Ok(Change::default());
        }
        whole.replace_range(range, replacement);
        *self = Self::new(&whole, self.policy);
        Ok(Change {
            changed: true,
            bytes: whole.len(),
            reindexed: self.items.len(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn updates_shift_later_offsets() {
        let mut text = (0..117)
            .map(|n| format!("fn item_{n}()->usize{{return {n};}}\n"))
            .collect::<String>();
        let mut doc = Document::new(&text, false);
        for k in 0..700 {
            let i = k * 71 % 117;
            let begin = text.find(&format!("fn item_{i}(")).unwrap();
            let start = begin + text[begin..].find("return ").unwrap() + 7;
            let end = start + text[start..].find(';').unwrap();
            let new = (k * 31 + 3000).to_string();
            let delta = doc.edit(start..end, &new).unwrap();
            assert_eq!(delta.reindexed, 1);
            text.replace_range(start..end, &new);
            assert!(doc.identical(&text));
            assert_eq!(doc.text(), text);
            assert_eq!(doc.size(), text.len());
            let (offset, item) = doc.get(&format!("item_{i}")).unwrap();
            assert_eq!(offset + item.begin, begin);
        }
    }

    #[test]
    fn structural_edits_preserve_all_bytes_and_mark_incomplete_input() {
        let mut src = "fn a()->usize{return 0;}\nfn b()->usize{return a();}\n".to_string();
        let mut d = Document::new(&src, false);
        let second = src.find("fn b").unwrap();
        let op = d
            .edit(second..second, "fn c()->bool{return true;}\n")
            .unwrap();
        assert_eq!(op.reindexed, 3);
        src.insert_str(second, "fn c()->bool{return true;}\n");
        assert!(d.identical(&src));
        d.edit(1..1, "£").unwrap();
        assert!(d.status().is_err());
        assert!(d.edit(2..3, "").is_err());
        d.edit(1..3, "").unwrap();
        assert!(d.identical(&src));
        d.edit(0..src.len(), "").unwrap();
        assert!(d.text().is_empty());
        assert_eq!(d.edit(0..0, "").unwrap(), Change::default());
    }
}
