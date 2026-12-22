use crate::{hex, library, Hash};
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

type Res<T> = Result<T, String>;

pub fn matching(used: &[(&String, String)]) -> Res<Vec<String>> {
    let keys: Vec<_> = used.iter().map(|(_, text)| library(text)).collect();
    check_keys(used, keys)
}

pub fn check_keys(used: &[(&String, String)], keys: Vec<String>) -> Res<Vec<String>> {
    let have: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
    for (path, text) in used {
        for line in text.lines().take_while(|l| l.starts_with("needs ")) {
            if !have.contains(&line[6..]) {
                return Err(format!("{path} was proved against a library that is missing or different"));
            }
        }
    }
    Ok(keys)
}

pub type Digest = [u8; 32];

pub struct Index<'a> {
    types: Vec<&'a str>,
    nodes: Vec<&'a str>,
    items: HashMap<(char, &'a str), &'a str>,
    type_hash: HashMap<usize, Digest>,
    node_hash: HashMap<usize, Digest>,
}

fn mix(parts: &[&str], subs: &[Digest]) -> Digest {
    let mut h = Hash::new();
    h.write(&(parts.len() as u64).to_be_bytes());
    for part in parts {
        h.field(part.as_bytes());
    }
    for sub in subs {
        h.write(sub);
    }
    h.finish()
}

fn prior(text: &str, upper: usize) -> Option<usize> {
    text.parse().ok().filter(|n| *n < upper)
}

impl<'a> Index<'a> {
    pub fn new(text: &'a str) -> Index<'a> {
        let mut x = Index { types: vec![], nodes: vec![], items: HashMap::default(), type_hash: HashMap::default(), node_hash: HashMap::default() };
        for line in text.lines() {
            let (head, rest) = line.split_once(' ').unwrap_or((line, ""));
            match head {
                "tv" | "ta" => x.types.push(line),
                "v" | "c" | "b" | "a" | "l" => x.nodes.push(line),
                "define" => {
                    x.items.insert(('d', rest.split(' ').next().unwrap_or("")), rest);
                }
                "deftype" => {
                    let mut words = rest.split(' ');
                    x.items.insert(('t', words.next().unwrap_or("")), rest);
                    for alias in words.take(2) {
                        x.items.insert(('d', alias), rest);
                    }
                }
                "fact" => {
                    x.items.insert(('f', rest.split(' ').next().unwrap_or("")), rest);
                }
                _ => {}
            }
        }
        x
    }

    fn ty(&mut self, n: usize) -> Option<Digest> {
        let mut todo = vec![n];
        while let Some(&k) = todo.last() {
            if self.type_hash.contains_key(&k) {
                todo.pop();
                continue;
            }
            let mut words = self.types.get(k)?.split(' ');
            let (kind, name) = (words.next()?, words.next()?);
            let mut args = vec![];
            for word in words {
                if kind != "ta" {
                    return None;
                }
                let id = prior(word, k)?;
                match self.type_hash.get(&id) {
                    Some(child) => args.push(*child),
                    None => todo.push(id),
                }
            }
            if todo.last() == Some(&k) {
                self.type_hash.insert(k, mix(&[kind, name], &args));
                todo.pop();
            }
        }
        self.type_hash.get(&n).copied()
    }

    fn node(&mut self, n: usize) -> Option<Digest> {
        let mut todo = vec![n];
        while let Some(&k) = todo.last() {
            if self.node_hash.contains_key(&k) {
                todo.pop();
                continue;
            }
            let mut words = self.nodes.get(k)?.split(' ');
            let kind = words.next()?;
            let h = match kind {
                "v" | "c" => {
                    let name = words.next()?;
                    let ty = self.ty(words.next()?.parse().ok()?)?;
                    mix(&[kind, name], &[ty])
                }
                "b" => {
                    let number = words.next()?;
                    number.parse::<usize>().ok()?;
                    mix(&[kind, number], &[])
                }
                "a" | "l" => {
                    let left = if kind == "a" {
                        let id = prior(words.next()?, k)?;
                        let Some(&f) = self.node_hash.get(&id) else {
                            todo.push(id);
                            continue;
                        };
                        f
                    } else {
                        words.next()?;
                        self.ty(words.next()?.parse().ok()?)?
                    };
                    let id = prior(words.next()?, k)?;
                    let Some(&right) = self.node_hash.get(&id) else {
                        todo.push(id);
                        continue;
                    };
                    mix(&[kind], &[left, right])
                }
                _ => return None,
            };
            if words.next().is_some() {
                return None;
            }
            self.node_hash.insert(k, h);
            todo.pop();
        }
        self.node_hash.get(&n).copied()
    }

    fn signature(&mut self, mut term: usize) -> Option<Digest> {
        let mut arguments = 0;
        let mut ty = loop {
            let mut row = self.nodes.get(term)?.split(' ');
            match row.next()? {
                "a" => {
                    let left = prior(row.next()?, term)?;
                    prior(row.next()?, term)?;
                    if row.next().is_some() {
                        return None;
                    }
                    term = left;
                    arguments += 1;
                }
                tag @ ("v" | "c" | "l") => {
                    row.next()?;
                    let ty = row.next()?.parse::<usize>().ok()?;
                    if tag == "l" {
                        prior(row.next()?, term)?;
                    }
                    if row.next().is_some() {
                        return None;
                    }
                    break ty;
                }
                _ => return None,
            }
        };
        for _ in 0..arguments {
            let mut row = self.types.get(ty)?.strip_prefix("ta fun ")?.split(' ');
            prior(row.next()?, ty)?;
            ty = prior(row.next()?, ty)?;
            if row.next().is_some() {
                return None;
            }
        }
        self.ty(ty)
    }

    pub fn declared(&self) -> impl Iterator<Item = (char, &'a str)> + '_ {
        self.items.keys().copied()
    }

    pub fn item(&mut self, kind: char, name: &str) -> Option<Digest> {
        let rest = *self.items.get(&(declaration(kind), name))?;
        let words: Vec<&str> = rest.split(' ').collect();
        let n = words.last()?.parse().ok()?;
        if kind == 'c' && words.len() == 2 {
            return Some(mix(&["constant"], &[self.signature(n)?]));
        }
        let root = self.node(n)?;
        match (kind, words.as_slice()) {
            ('d', [_, _]) => Some(mix(&["define"], &[root])),
            ('t' | 'd' | 'c', [ty, abs, rep, _]) => Some(mix(&["deftype", ty, abs, rep], &[root])),
            ('f', [_, simp @ ("true" | "false"), _]) => Some(mix(&["fact", simp], &[root])),
            _ => None,
        }
    }
}

pub fn declaration(kind: char) -> char {
    if kind == 'c' { 'd' } else { kind }
}

fn found(indexes: &mut [Index], kind: char, name: &str) -> Option<Digest> {
    let index = indexes.iter_mut().rev().find(|x| x.items.contains_key(&(declaration(kind), name)))?;
    index.item(kind, name)
}

pub fn input<'a, T>(name: &str, used: &'a [T]) -> Option<&'a T> {
    let i = name.parse::<usize>().ok()?;
    if i.to_string() != name {
        return None;
    }
    used.get(i)
}

pub fn summary(names: &BTreeSet<(char, String)>, used: &[(&String, String)]) -> String {
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut reads = String::new();
    let mut count = 0;
    for (kind, name) in names {
        let value = match *kind {
            'i' => input(name, used).map(|(_, t)| crate::interface(t)),
            _ => found(&mut indexes, *kind, name),
        };
        match value {
            Some(h) => {
                let _ = writeln!(reads, "read {kind} {name} {}", hex(&h));
            }
            None if matches!(*kind, 'f' | 'i') || indexes.iter().any(|x| x.items.contains_key(&(declaration(*kind), name))) => {
                let _ = writeln!(reads, "read ? {name} 0");
            }
            None => continue,
        }
        count += 1;
    }
    format!("reads v3 {count}\n{reads}")
}

pub fn needs(keys: &[String]) -> String {
    let mut out = String::new();
    for key in keys {
        let _ = writeln!(out, "needs {key}");
    }
    out
}

pub fn still(text: &str, used: &[(&String, String)], keys: &[String]) -> Res<String> {
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut declared = std::collections::HashSet::new();
    for index in indexes.iter().chain(std::iter::once(&Index::new(text))) {
        for &id in index.items.keys() {
            if !declared.insert(id) {
                return Err(format!("{} is declared in two libraries", id.1));
            }
        }
    }
    verify(text, keys, |kind, name| found(&mut indexes, kind, name))
}

pub fn verify(text: &str, keys: &[String], mut lookup: impl FnMut(char, &str) -> Option<Digest>) -> Res<String> {
    let mut lines = text.split_inclusive('\n').peekable();
    let mut start = 0;
    while let Some(line) = lines.next_if(|line| line.starts_with("needs ")) {
        start += line.len();
    }
    let count = lines.next().and_then(|line| line.strip_prefix("reads v3 "))
        .and_then(|s| s.strip_suffix('\n')?.parse::<usize>().ok())
        .ok_or("the library has no record of what it reads")?;
    let mut changed = vec![];
    let mut seen = BTreeSet::new();
    for _ in 0..count {
        let mut words = lines.next().and_then(|line| line.strip_prefix("read ")?.strip_suffix('\n'))
            .ok_or("missing library read")?.split(' ');
        let (kind, what) = match words.next() {
            Some("i") => ('i', "the import at index"),
            Some("f") => ('f', "the fact"),
            Some("c") => ('c', "the declaration of"),
            Some("d") => ('d', "the definition of"),
            Some("t") => ('t', "the type"),
            _ => return Err("unknown library read".into()),
        };
        let name = words.next().filter(|n| !n.is_empty()).ok_or("missing read name")?;
        let want = words.next().ok_or("missing read fingerprint")?;
        if words.next().is_some() || !seen.insert((kind, name)) {
            return Err("malformed or duplicate library read".into());
        }
        let actual = match kind {
            'i' => input(name, keys).cloned(),
            _ => lookup(kind, name).map(|h| hex(&h)),
        };
        match actual {
            Some(h) if h == want => {}
            Some(_) => changed.push(format!("{what} {name} changed")),
            None => changed.push(format!("{what} {name} is not there")),
        }
    }
    if lines.any(|s| s.starts_with("reads ") || s.starts_with("read ") || s.starts_with("needs ")) {
        return Err("unaccounted library read or dependency".into());
    }
    if !changed.is_empty() {
        let more = if changed.len() > 6 { format!(" and {} more", changed.len() - 6) } else { String::new() };
        changed.truncate(6);
        return Err(format!("{}{more}", changed.join("; ")));
    }
    Ok(needs(keys) + &text[start..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_imports_check_the_contents_and_order() -> Res<()> {
        let (p, q) = ("first".to_string(), "second".to_string());
        let first = "ta bool\nc one 0\ndefine yes 0\n";
        let second = "ta bool\nc two 0\ndefine no 0\n";
        let original = [(&p, first.to_owned()), (&q, second.to_owned())];
        let names = [('i', "0".to_string()), ('i', "1".to_string())].into();
        let text = summary(&names, &original);
        let check = |s: &str, used: &[(&String, String)]| still(s, used, &matching(used)?);
        check(&text, &original)?;
        check(&text, &[(&p, format!("reads v3 0\n{first}")), original[1].clone()])?;
        assert!(check(&text, &original[..1]).is_err());
        assert!(check(&text, &[original[1].clone(), original[0].clone()]).is_err());
        assert!(check(&text, &[original[0].clone(), (&q, second.replace("two", "other"))]).is_err());
        for invalid in ["00", "+0", "-1", "2", "invalid"] {
            assert!(check(&text.replace("read i 0 ", &format!("read i {invalid} ")), &original).is_err());
        }
        Ok(())
    }

    #[test]
    fn declaration_uses_the_result_after_every_argument() {
        let input = "ta bool\nta fun 0 0\nta fun 0 1\nc f 2\nc x 0\na 0 1\na 2 1\ndefine yes 3\n";
        let mut table = Index::new(input);
        assert_eq!(table.signature(0), table.ty(2));
        assert_eq!(table.signature(2), table.ty(1));
        assert_eq!(table.signature(3), table.ty(0));
        for text in ["a 0 0\n", "a 1 1\n", "c x 0\na 0 0\n", "l name 0 3\n"] {
            let mut invalid = Index::new(&text);
            assert!(invalid.signature(invalid.nodes.len() - 1).is_none());
        }
    }
}
