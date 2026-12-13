use crate::derive::fresh_name;
use crate::script::Script;
use crate::Res;
use pel_hol::term::{const_type, FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, events_from, Event};
use pel_hol::trace::external;
use std::collections::BTreeSet;
use pel_digest::{hex, library, Hash};
use std::fmt::Write;

#[derive(Default)]
struct Writer {
    out: String,
    types: FxMap<String, usize>,
    terms: FxMap<String, usize>,
}

impl Writer {
    fn ty(&mut self, t: &Type) -> usize {
        let text = match t {
            Type::Var(n) => format!("tv {n}"),
            Type::App(n, args) => {
                args.iter().fold(format!("ta {n}"), |text, a| format!("{text} {}", self.ty(a)))
            }
        };
        self.node(text, true)
    }

    fn node(&mut self, text: String, ty: bool) -> usize {
        let table = if ty { &mut self.types } else { &mut self.terms };
        if let Some(n) = table.get(&text) {
            return *n;
        }
        let n = table.len();
        let _ = writeln!(self.out, "{text}");
        table.insert(text, n);
        n
    }

    fn term(&mut self, t: &Term) -> usize {
        let text = match t.kind() {
            Kind::Var(n) => format!("v {n} {}", self.ty(t.ty())),
            Kind::Const(n) => format!("c {n} {}", self.ty(t.ty())),
            Kind::Bound(i) => format!("b {i}"),
            Kind::App(f, x) => format!("a {} {}", self.term(f), self.term(x)),
            Kind::Abs(hint, body) => {
                let ty = self.ty(t.ty());
                let hint = hint.split('%').next().unwrap_or("x");
                format!("l {hint} {ty} {}", self.term(body))
            }
        };
        self.node(text, false)
    }
}

pub fn matching(used: &[(&String, String)]) -> Res<Vec<String>> {
    let keys: Vec<_> = used.iter().map(|(_, text)| library(text)).collect();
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

type Digest = [u8; 32];

struct Index<'a> {
    types: Vec<&'a str>,
    nodes: Vec<&'a str>,
    items: FxMap<(char, &'a str), &'a str>,
    type_hash: FxMap<usize, Digest>,
    node_hash: FxMap<usize, Digest>,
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
    fn new(text: &'a str) -> Index<'a> {
        let mut x = Index { types: vec![], nodes: vec![], items: FxMap::default(), type_hash: FxMap::default(), node_hash: FxMap::default() };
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

    fn item(&mut self, kind: char, name: &str) -> Option<Digest> {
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

fn declaration(kind: char) -> char {
    if kind == 'c' { 'd' } else { kind }
}

fn found(indexes: &mut [Index], kind: char, name: &str) -> Option<Digest> {
    let index = indexes.iter_mut().rev().find(|x| x.items.contains_key(&(declaration(kind), name)))?;
    index.item(kind, name)
}

pub fn cert_names(path: &std::path::Path) -> Res<BTreeSet<(char, String)>> {
    use std::io::BufRead;
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeSet::new();
    let mut reader = std::io::BufReader::new(file);
    let mut buf = Vec::new();
    loop {
        buf.clear();
        if reader.read_until(b'\n', &mut buf).map_err(|e| e.to_string())? == 0 {
            break;
        }
        let line = buf.strip_suffix(b"\n").unwrap_or(&buf);
        let kind = match line.first() {
            Some(b'c') if line.starts_with(b"c ") => {
                let name = line[2..].split(|b| *b == b' ').next().unwrap_or_default();
                if !matches!(name, b"=" | b"@") {
                    out.insert(('c', String::from_utf8_lossy(name).into_owned()));
                }
                continue;
            }
            Some(b't') if line.starts_with(b"ta ") => {
                let name = line[3..].split(|b| *b == b' ').next().unwrap_or_default();
                if !matches!(name, b"bool" | b"ind" | b"fun") {
                    out.insert(('t', String::from_utf8_lossy(name).into_owned()));
                }
                continue;
            }
            Some(b'N') if line.starts_with(b"NAMED ") => ('f', 6),
            Some(b'D') if line.starts_with(b"DEF ") => ('d', 4),
            Some(b'A') if line.starts_with(b"ABSREP ") => ('t', 7),
            Some(b'R') if line.starts_with(b"REPABS ") => ('t', 7),
            _ => continue,
        };
        out.insert((kind.0, String::from_utf8_lossy(&line[kind.1..]).to_string()));
    }
    Ok(out)
}

fn summary(names: &BTreeSet<(char, String)>, used: &[(&String, String)]) -> String {
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut reads = String::new();
    let mut count = 0;
    for (kind, name) in names {
        match found(&mut indexes, *kind, name) {
            Some(h) => {
                let _ = writeln!(reads, "read {kind} {name} {}", hex(&h));
            }
            None if *kind == 'f' || indexes.iter().any(|x| x.items.contains_key(&(declaration(*kind), name))) => {
                let _ = writeln!(reads, "read ? {name} 0");
            }
            None => continue,
        }
        count += 1;
    }
    format!("reads v3 {count}\n{reads}")
}

fn needs(keys: &[String]) -> String {
    let mut out = String::new();
    for key in keys {
        let _ = writeln!(out, "needs {key}");
    }
    out
}

pub fn still(text: &str, used: &[(&String, String)], keys: &[String]) -> Res<String> {
    let mut lines = text.split_inclusive('\n').peekable();
    let mut start = 0;
    while let Some(line) = lines.next_if(|line| line.starts_with("needs ")) {
        start += line.len();
    }
    let count = lines.next().and_then(|line| line.strip_prefix("reads v3 "))
        .and_then(|s| s.strip_suffix('\n')?.parse::<usize>().ok())
        .ok_or("the library has no record of what it reads")?;
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut declared = std::collections::HashSet::new();
    for index in indexes.iter().chain(std::iter::once(&Index::new(text))) {
        for &id in index.items.keys() {
            if !declared.insert(id) {
                return Err(format!("{} is declared in two libraries", id.1));
            }
        }
    }
    let mut changed = vec![];
    let mut seen = BTreeSet::new();
    for _ in 0..count {
        let mut words = lines.next().and_then(|line| line.strip_prefix("read ")?.strip_suffix('\n'))
            .ok_or("missing library read")?.split(' ');
        let (kind, what) = match words.next() {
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
        match found(&mut indexes, kind, name) {
            Some(h) if hex(&h) == want => {}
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

pub fn save(s: &Script, known: &(BTreeSet<Name>, BTreeSet<Name>), used: &[(&String, String)],
            keys: &[String], names: &BTreeSet<(char, String)>) -> String {
    let mut w = Writer { out: needs(keys) + &summary(names, used), ..Writer::default() };
    for e in events_from(0) {
        match e {
            Event::Define(name, t) if !known.0.contains(&name) => {
                let t = w.term(&t);
                let _ = writeln!(w.out, "define {name} {t}");
            }
            Event::TypeDef { name, abs, rep, witness } if !known.1.contains(&name) => {
                let t = w.term(witness.concl());
                let _ = writeln!(w.out, "deftype {name} {abs} {rep} {t}");
            }
            _ => {}
        }
    }
    for (name, th, simp) in &s.statements {
        let t = w.term(th.concl());
        let _ = writeln!(w.out, "fact {name} {simp} {t}");
    }
    w.out
}

fn declarations<'a>(text: &'a str) -> impl Iterator<Item = (bool, &'a str)> {
    text.lines().filter_map(|line| {
        let (ty, tail) = if let Some(tail) = line.strip_prefix("define ") {
            (false, tail)
        } else {
            (true, line.strip_prefix("deftype ")?)
        };
        Some((ty, tail.split(' ').next()?))
    })
}

pub fn names(text: &str, out: &mut BTreeSet<Name>) {
    out.extend(declarations(text).map(|(_, name)| Name::from(name)));
}

pub fn kinds(text: &str, out: &mut (BTreeSet<Name>, BTreeSet<Name>)) {
    for (ty, name) in declarations(text) {
        let names = if ty { &mut out.1 } else { &mut out.0 };
        names.insert(name.into());
    }
}

pub fn load(s: &mut Script, text: &str) -> Res<()> {
    use pel_hol::term::table::Table;
    let mut types = Vec::<Type>::new();
    let mut nodes = Table::default();
    let rename = |hint: &str| fresh_name(hint).into();
    for line in text.lines() {
        let mut words = line.split(' ');
        let bad = || format!("bad line: {line}");
        let mut field = || words.next().filter(|w| !w.is_empty()).ok_or_else(bad);
        let num = |w: &str| w.parse::<usize>().map_err(|_| bad());
        let ty = |w: &str| types.get(num(w)?).cloned().ok_or_else(bad);
        match field()? {
            "needs" | "reads" | "read" => continue,
            "tv" => types.push(Type::Var(field()?.into())),
            "ta" => {
                let name = field()?.into();
                let args = words.by_ref().map(ty).collect::<Res<Vec<_>>>()?;
                types.push(Type::App(name, args.into()));
            }
            "v" => nodes.leaf(Term::var(field()?, ty(field()?)?)?)?,
            "c" => nodes.leaf(Term::constant(field()?, ty(field()?)?)?)?,
            "b" => nodes.bound(num(field()?)?)?,
            "a" => nodes.app(num(field()?)?, num(field()?)?)?,
            "l" => nodes.abs(field()?, ty(field()?)?, num(field()?)?)?,
            "define" => {
                let (name, n) = (field()?, num(field()?)?);
                if words.next().is_some() {
                    return Err(bad());
                }
                if const_type(name).is_none() {
                    crate::replay::remember(&define(name, &nodes.root(n, rename)?)?);
                }
            }
            "deftype" => {
                let (name, abs, rep) = (field()?, field()?, field()?);
                let n = num(field()?)?;
                if words.next().is_some() {
                    return Err(bad());
                }
                let t = nodes.root(n, rename)?;
                define_type(name, abs, rep, &external("witness", &t)?)?;
            }
            "fact" => {
                let name = field()?;
                let simp = field()?.parse::<bool>().map_err(|_| bad())?;
                let n = num(field()?)?;
                if words.next().is_some() {
                    return Err(bad());
                }
                let t = nodes.root(n, rename)?;
                s.admit(name, &external(name, &t)?, simp)?;
            }
            _ => return Err(bad()),
        }
        if words.next().is_some() {
            return Err(bad());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncated_and_ill_typed_terms_fail_before_import() {
        let mut s = Script::new().unwrap();
        let invalid = [
            "", "ta", "ta fun 0 4", "tv", "tv x y", "v x", "v  0", "c", "a 0 0", "b",
            "b 4294967295", "l x 1 0", "b 0\nl x 0 0", "b 0\nfact open false 0",
            "b 1\nl x 1 0\ndefine wrong 1", "v x 0\na 0 0\ndefine wrong 1",
            "v x 0\nl x 2 0\ndefine wrong 1", "define wrong", "deftype t mk",
            "fact wrong", "fact name invalid 0", "v x 0 trailing", "other", "a 0 18446744073709551615",
        ];
        for row in invalid {
            let text = format!("ta bool\nta fun 0 0\nta fun 0 1\n{row}\n");
            assert!(load(&mut s, &text).is_err(), "{row}");
        }
        assert!(const_type("wrong").is_none());
    }

    const BEFORE: &str = "ta bool\nta fun 0 0\nc one 0\nb 0\nl a 1 1\na 2 0\ndefine yes 0\ndeftype single make see 0\nfact claim false 3\nfact other true 0\n";
    const AFTER: &str = "ta other\nta bool\nta fun 1 1\nc unused 0\nc one 1\nb 0\nl b 2 2\na 3 1\ndefine yes 1\ndeftype single make see 1\nfact claim false 4\nfact other true 1\n";

    fn saved() -> String {
        let path = "before".to_string();
        let used = [(&path, BEFORE.to_string())];
        let keys = matching(&used).unwrap();
        let names = [('d', "yes".into()), ('t', "single".into()), ('f', "claim".into())].into();
        let summary = summary(&names, &used);
        assert!(summary.starts_with("reads v3 3\n"));
        needs(&keys) + &summary + "ta bool\nc one 0\nfact result false 0\n"
    }

    fn rebind(text: &str, input: &str) -> Res<String> {
        let path = "after".to_string();
        let used = [(&path, input.to_string())];
        still(text, &used, &matching(&used)?)
    }

    #[test]
    fn declaration_and_definition_dependencies_are_distinct() {
        let path = String::from("source");
        let source = [(&path, BEFORE.to_string())];
        let imported = |kind| summary(&[(kind, "yes".to_string())].into(), &source);
        let signature = imported('c');
        let body = imported('d');
        assert!(signature.contains("read c yes ") && body.contains("read d yes "));
        let application = BEFORE.replace("define yes 0", "define yes 3");
        assert!(rebind(&signature, &application).is_ok());
        assert!(rebind(&body, &application).is_err());
        let renamed = AFTER.replace("define yes 1", "define yes 4");
        assert!(rebind(&signature, &renamed).is_ok());
        for target in ["define yes 2", "define yes 1", "define other 0", "define yes 99"] {
            assert!(rebind(&signature, &BEFORE.replace("define yes 0", target)).is_err());
        }
        assert!(rebind(&signature.replace("reads v3", "reads v2"), BEFORE).is_err());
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

    #[test]
    fn only_a_change_to_a_reference_invalidates_the_exported_proof() {
        let saved = saved();
        assert_eq!(rebind(&saved, BEFORE).unwrap(), saved);
        let new = rebind(&saved, AFTER).unwrap();
        assert_ne!(library(BEFORE), library(AFTER));
        assert_eq!(new, saved.replace(&library(BEFORE), &library(AFTER)));
        assert!(rebind(&saved, &BEFORE.replace("fact other true 0", "fact other false 3")).is_ok());
        for (from, to) in [
            ("define yes 0", "define yes 3"),
            ("deftype single make", "deftype single wrap"),
            ("single make see 0", "single make see 3"),
            ("fact claim false 3", "fact claim false 0"),
            ("fact claim false 3", "fact claim true 3"),
            ("fact claim", "fact missing"),
            ("ta bool", "ta prop"),
            ("ta fun 0 0", "ta pair 0 0"),
            ("c one", "c two"),
            ("b 0", "b 1"),
            ("a 2 0", "a 0 2"),
            ("l a 1 1", "l a 1 2"),
            ("ta fun 0 0", "ta fun 1 1"),
            ("a 2 0", "a 2 900"),
        ] {
            assert!(rebind(&saved, &BEFORE.replace(from, to)).is_err(), "{from} to {to}");
        }
    }

    #[test]
    fn constructor_reads_and_introduced_names_are_checked_on_rebinding() {
        let path = "old".to_string();
        let libraries = [(&path, BEFORE.to_string())];
        let names = [('d', "make".into()), ('d', "see".into()), ('d', "yes".into())].into();
        let saved = summary(&names, &libraries) + "ta bool\nc yes 0\ndefine local 0\nfact result false 0\n";
        assert!(saved.starts_with("reads v3 3\n"));
        assert!(rebind(&saved, AFTER).is_ok());
        for other in [
            BEFORE.replace("define yes", "define another"),
            BEFORE.replace("deftype single make", "deftype other make"),
            BEFORE.replace("make see 0", "make see 3"),
            BEFORE.replace("make see", "create see"),
            BEFORE.replace("make see", "see make"),
            format!("{BEFORE}define local 0\n"),
            format!("{BEFORE}fact result false 0\n"),
            format!("{BEFORE}deftype project local reify 0\n"),
        ] {
            assert!(rebind(&saved, &other).is_err(), "{other}");
        }
    }

    #[test]
    fn missing_truncated_or_ambiguous_read_lists_fail() {
        let text = saved();
        let read = text.lines().find(|l| l.starts_with("read ")).unwrap();
        for bad in [
            text.replace("reads v3 3\n", ""),
            text.replace("reads v3 3", "reads 3"),
            text.replace("reads v3 3", "reads v3 2"),
            text.replace("reads v3 3", "reads v3 4"),
            text.replace("reads v3 3", "reads v3 3\nreads v3 3"),
            text.replace("reads v3 3", &format!("reads v3 4\n{read}")),
            text.replace(read, "read ? yes 0"),
            text.replace(read, "read f bad"),
            text.replace(read, &format!("{read} extra")),
            text.replace(read, "read f claim 0000000000000000"),
        ] {
            assert!(rebind(&bad, BEFORE).is_err());
        }
        assert!(still(&text, &[], &[]).is_err());
    }

    #[test]
    fn dependencies_follow_the_computed_library_identities() {
        let x = "base".to_string();
        let y = "import".to_string();
        assert!(matching(&[(&x, BEFORE.to_string()), (&y, saved())]).is_ok());
        assert!(matching(&[(&x, AFTER.to_string()), (&y, saved())]).is_err());
        assert!(matching(&[(&y, saved())]).is_err());
    }
}
