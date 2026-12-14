use crate::derive::fresh_name;
use crate::script::Script;
use crate::Res;
use pel_hol::term::{const_type, FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, events_from, Event};
use pel_hol::trace::external;
use std::collections::BTreeSet;
pub use pel_digest::reads::{matching, still};
use pel_digest::reads::{needs, summary};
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
    use pel_digest::library;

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
