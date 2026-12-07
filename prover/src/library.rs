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
    text.hash(&mut h);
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
            "needs" => {}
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
