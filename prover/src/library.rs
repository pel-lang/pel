use crate::derive::fresh;
use crate::script::Script;
use crate::Res;
use pel_hol::term::{const_type, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, events_from, Event};
use pel_hol::trace::external;
use std::collections::{BTreeSet, HashMap};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::fmt::Write;

#[derive(Default)]
struct Writer {
    out: String,
    types: HashMap<String, usize>,
    terms: HashMap<String, usize>,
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

fn print(text: &str) -> String {
    let mut h = DefaultHasher::new();
    let kept: String = text.split_inclusive('\n').filter(|l| !l.starts_with("reads ") && !l.starts_with("read ")).collect();
    kept.hash(&mut h);
    format!("{:016x}", h.finish())
}

pub fn matching(used: &[(&String, String)]) -> Res<()> {
    let have: BTreeSet<String> = used.iter().map(|(_, text)| print(text)).collect();
    for (path, text) in used {
        for line in text.lines().take_while(|l| l.starts_with("needs ")) {
            if !have.contains(&line[6..]) {
                return Err(format!("{path} was proved against a library that is missing or different"));
            }
        }
    }
    Ok(())
}

struct Index<'a> {
    types: Vec<&'a str>,
    nodes: Vec<&'a str>,
    items: HashMap<(char, &'a str), &'a str>,
    type_hash: HashMap<usize, u64>,
    node_hash: HashMap<usize, u64>,
}

fn mix(parts: &[&str], subs: &[u64]) -> u64 {
    let mut h = DefaultHasher::new();
    parts.hash(&mut h);
    subs.hash(&mut h);
    h.finish()
}

impl<'a> Index<'a> {
    fn new(text: &'a str) -> Index<'a> {
        let mut x = Index { types: vec![], nodes: vec![], items: HashMap::new(), type_hash: HashMap::new(), node_hash: HashMap::new() };
        for line in text.lines() {
            let (head, rest) = line.split_once(' ').unwrap_or((line, ""));
            match head {
                "tv" | "ta" => x.types.push(line),
                "v" | "c" | "b" | "a" | "l" => x.nodes.push(line),
                "define" => {
                    x.items.insert(('d', rest.split(' ').next().unwrap_or("")), rest);
                }
                "deftype" => {
                    x.items.insert(('t', rest.split(' ').next().unwrap_or("")), rest);
                }
                "fact" => {
                    x.items.insert(('f', rest.split(' ').next().unwrap_or("")), rest);
                }
                _ => {}
            }
        }
        x
    }

    fn ty(&mut self, n: usize) -> u64 {
        if let Some(h) = self.type_hash.get(&n) {
            return *h;
        }
        let words: Vec<&str> = self.types.get(n).copied().unwrap_or("").split(' ').collect();
        let subs: Vec<u64> = match words.first() {
            Some(&"ta") => words.iter().skip(2).map(|w| self.ty(w.parse().unwrap_or(usize::MAX))).collect(),
            _ => vec![],
        };
        let h = mix(&words[..words.len().min(2)], &subs);
        self.type_hash.insert(n, h);
        h
    }

    fn node(&mut self, n: usize) -> u64 {
        let mut todo = vec![n];
        while let Some(&k) = todo.last() {
            if self.node_hash.contains_key(&k) {
                todo.pop();
                continue;
            }
            let words: Vec<&str> = self.nodes.get(k).copied().unwrap_or("").split(' ').collect();
            let at = |i: usize| words.get(i).and_then(|w| w.parse::<usize>().ok()).unwrap_or(usize::MAX);
            let below: Vec<usize> = match words.first() {
                Some(&"a") => vec![at(1), at(2)],
                Some(&"l") => vec![at(3)],
                _ => vec![],
            };
            let missing: Vec<usize> = below.iter().copied().filter(|b| !self.node_hash.contains_key(b) && *b < self.nodes.len()).collect();
            if !missing.is_empty() {
                todo.extend(missing);
                continue;
            }
            let subs: Vec<u64> = below.iter().map(|b| self.node_hash.get(b).copied().unwrap_or(0)).collect();
            let h = match words.first() {
                Some(&"v") | Some(&"c") => {
                    let t = self.ty(at(2));
                    mix(&words[..2], &[t])
                }
                Some(&"b") => mix(&words, &[]),
                Some(&"a") => mix(&["a"], &subs),
                Some(&"l") => {
                    let t = self.ty(at(2));
                    mix(&["l"], &[t, subs[0]])
                }
                _ => 0,
            };
            self.node_hash.insert(k, h);
            todo.pop();
        }
        self.node_hash.get(&n).copied().unwrap_or(0)
    }

    fn item(&mut self, kind: char, name: &str) -> Option<u64> {
        let rest = *self.items.get(&(kind, name))?;
        let words: Vec<&str> = rest.split(' ').collect();
        let at = |i: usize| words.get(i).and_then(|w| w.parse::<usize>().ok()).unwrap_or(usize::MAX);
        Some(match kind {
            'd' => self.node(at(1)),
            't' => {
                let w = self.node(at(3));
                mix(&words[1..3.min(words.len())], &[w])
            }
            _ => self.node(at(2)),
        })
    }
}

fn found(indexes: &mut [Index], kind: char, name: &str) -> Option<u64> {
    indexes.iter_mut().rev().find_map(|x| x.item(kind, name))
}

pub fn cert_names(path: &std::path::Path) -> Res<BTreeSet<(char, String)>> {
    use std::io::BufRead;
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeSet::new();
    for line in std::io::BufReader::new(file).split(b'\n') {
        let line = line.map_err(|e| e.to_string())?;
        let kind = match line.first() {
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

pub fn with_reads(text: &str, names: &BTreeSet<(char, String)>, used: &[(&String, String)]) -> String {
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut lines = vec![];
    for (kind, name) in names {
        match (found(&mut indexes, *kind, name), kind) {
            (Some(h), _) => lines.push(format!("read {kind} {name} {h:016x}")),
            (None, 'f') => lines.push(format!("read ? {name} 0")),
            _ => {}
        }
    }
    let mut out = String::new();
    let mut placed = false;
    for line in text.lines() {
        if !placed && !line.starts_with("needs ") {
            let _ = writeln!(out, "reads {}", lines.len());
            for l in &lines {
                let _ = writeln!(out, "{l}");
            }
            placed = true;
        }
        if !line.starts_with("read ") && !line.starts_with("reads ") {
            let _ = writeln!(out, "{line}");
        }
    }
    out
}

pub fn still(text: &str, used: &[(&String, String)]) -> Res<String> {
    if !text.lines().any(|l| l.starts_with("reads ")) {
        return Err("the library has no record of what it reads".into());
    }
    let mut indexes: Vec<Index> = used.iter().map(|(_, t)| Index::new(t)).collect();
    let mut changed = vec![];
    for line in text.lines().filter(|l| l.starts_with("read ")) {
        let words: Vec<&str> = line.split(' ').collect();
        let (kind, name, want) = (words[1].chars().next().unwrap_or('?'), words.get(2).copied().unwrap_or(""), words.get(3).copied().unwrap_or(""));
        let what = match kind {
            'f' => "the fact",
            'd' => "the definition of",
            't' => "the type",
            _ => "the outside fact",
        };
        match found(&mut indexes, kind, name) {
            Some(h) if format!("{h:016x}") == want => {}
            Some(_) => changed.push(format!("{what} {name} changed")),
            None => changed.push(format!("{what} {name} is not there")),
        }
    }
    if !changed.is_empty() {
        let more = if changed.len() > 6 { format!(" and {} more", changed.len() - 6) } else { String::new() };
        changed.truncate(6);
        return Err(format!("{}{more}", changed.join("; ")));
    }
    let mut out = String::new();
    for (_, t) in used {
        let _ = writeln!(out, "needs {}", print(t));
    }
    for line in text.lines().filter(|l| !l.starts_with("needs ")) {
        let _ = writeln!(out, "{line}");
    }
    Ok(out)
}

pub fn save(s: &Script, known: &(BTreeSet<Name>, BTreeSet<Name>), used: &[(&String, String)]) -> String {
    let mut w = Writer::default();
    for (_, text) in used {
        let _ = writeln!(w.out, "needs {}", print(text));
    }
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

enum Node {
    Leaf(Term),
    Bound(usize),
    App(usize, usize),
    Abs(String, Type, usize),
}

fn build(nodes: &[Node], n: usize, env: &mut Vec<Term>, memo: &mut HashMap<usize, Term>) -> Res<Term> {
    if let Some(t) = memo.get(&n).filter(|_| env.is_empty()) {
        return Ok(t.clone());
    }
    let t = match nodes.get(n).ok_or("bad term number")? {
        Node::Leaf(t) => t.clone(),
        Node::Bound(i) => {
            let at = env.len().checked_sub(i + 1).ok_or("bad bound variable")?;
            env[at].clone()
        }
        Node::App(f, x) => Term::app(&build(nodes, *f, env, memo)?, &build(nodes, *x, env, memo)?)?,
        Node::Abs(hint, ty, body) => {
            let x = fresh(hint, ty.dest_fun().ok_or("bad abstraction")?.0)?;
            env.push(x.clone());
            let body = build(nodes, *body, env, memo);
            env.pop();
            Term::abs(&x, &body?)?
        }
    };
    if env.is_empty() {
        memo.insert(n, t.clone());
    }
    Ok(t)
}

pub fn names(text: &str, out: &mut BTreeSet<Name>) {
    for line in text.lines() {
        let mut words = line.split(' ');
        if let (Some("define" | "deftype"), Some(name)) = (words.next(), words.next()) {
            out.insert(name.into());
        }
    }
}

pub fn kinds(text: &str, out: &mut (BTreeSet<Name>, BTreeSet<Name>)) {
    for line in text.lines() {
        let mut words = line.split(' ');
        match (words.next(), words.next()) {
            (Some("define"), Some(name)) => {
                out.0.insert(name.into());
            }
            (Some("deftype"), Some(name)) => {
                out.1.insert(name.into());
            }
            _ => {}
        }
    }
}

pub fn load(s: &mut Script, text: &str) -> Res<()> {
    let (mut types, mut nodes, mut memo) = (vec![], vec![], HashMap::new());
    for line in text.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| -> Res<usize> {
            words.get(i).and_then(|w| w.parse().ok()).ok_or_else(|| format!("bad line: {line}"))
        };
        let ty = |types: &[Type], i: usize| -> Res<Type> {
            types.get(num(i)?).cloned().ok_or_else(|| format!("bad line: {line}"))
        };
        match words[0] {
            "needs" | "reads" | "read" => {}
            "tv" => types.push(Type::Var(words[1].into())),
            "ta" => {
                let args: Res<Vec<Type>> = (2..words.len()).map(|i| ty(&types, i)).collect();
                types.push(Type::App(words[1].into(), args?.into()));
            }
            "v" => nodes.push(Node::Leaf(Term::var(words[1], ty(&types, 2)?)?)),
            "c" => nodes.push(Node::Leaf(Term::constant(words[1], ty(&types, 2)?)?)),
            "b" => nodes.push(Node::Bound(num(1)?)),
            "a" => nodes.push(Node::App(num(1)?, num(2)?)),
            "l" => nodes.push(Node::Abs(words[1].into(), ty(&types, 2)?, num(3)?)),
            "define" => {
                if const_type(words[1]).is_none() {
                    crate::replay::remember(&define(words[1], &build(&nodes, num(2)?, &mut vec![], &mut memo)?)?);
                }
            }
            "deftype" => {
                let t = build(&nodes, num(4)?, &mut vec![], &mut memo)?;
                define_type(words[1], words[2], words[3], &external("witness", &t)?)?;
            }
            "fact" => {
                let t = build(&nodes, num(3)?, &mut vec![], &mut memo)?;
                s.admit(words[1], &external(words[1], &t)?, words[2] == "true")?;
            }
            _ => return Err(format!("bad line: {line}")),
        }
    }
    Ok(())
}
