mod cache;
mod imports;
pub use cache::{Cache, Prefix};
use crate::derive::fresh_name;
use crate::script::Script;
use crate::Res;
use pel_hol::term::{const_type, FxMap, Kind, Name, Term, Type};
use pel_hol::thm::{define, define_type, events_from, Event};
use pel_hol::trace::external;
use std::collections::BTreeSet;
use pel_digest::{hex, library};
pub use pel_digest::reads::{matching, still};
use pel_digest::reads::{check_keys, declaration, needs, Digest, Index};
use std::fmt::Write;

#[derive(PartialEq, Eq, Hash)]
enum Row<'a> {
    Var(&'a str, usize),
    Const(&'a str, usize),
    Bound(u32),
    App(usize, usize),
    Abs(&'a str, usize, usize),
}

#[derive(Default)]
struct Writer<'a> {
    out: String,
    types: FxMap<&'a Type, usize>,
    terms: FxMap<Row<'a>, usize>,
    seen: FxMap<*const Kind, usize>,
}

impl<'a> Writer<'a> {
    fn ty(&mut self, t: &'a Type) -> usize {
        if let Some(n) = self.types.get(t) {
            return *n;
        }
        match t {
            Type::Var(n) => {
                let _ = writeln!(self.out, "tv {n}");
            }
            Type::App(n, args) => {
                let mut text = format!("ta {n}");
                for a in args.iter() {
                    let _ = write!(text, " {}", self.ty(a));
                }
                let _ = writeln!(self.out, "{text}");
            }
        }
        let id = self.types.len();
        self.types.insert(t, id);
        id
    }

    fn term(&mut self, t: &'a Term) -> usize {
        let key = std::ptr::from_ref(t.kind());
        if let Some(n) = self.seen.get(&key) {
            return *n;
        }
        let row = match t.kind() {
            Kind::Var(n) => Row::Var(n, self.ty(t.ty())),
            Kind::Const(n) => Row::Const(n, self.ty(t.ty())),
            Kind::Bound(i) => Row::Bound(*i),
            Kind::App(f, x) => Row::App(self.term(f), self.term(x)),
            Kind::Abs(hint, body) => {
                let hint = hint.split('%').next().unwrap_or("x");
                Row::Abs(hint, self.ty(t.ty()), self.term(body))
            }
        };
        let next = self.terms.len();
        let id = *self.terms.entry(row).or_insert_with_key(|row| {
            let _ = match row {
                Row::Var(n, ty) => writeln!(self.out, "v {n} {ty}"),
                Row::Const(n, ty) => writeln!(self.out, "c {n} {ty}"),
                Row::Bound(i) => writeln!(self.out, "b {i}"),
                Row::App(f, x) => writeln!(self.out, "a {f} {x}"),
                Row::Abs(hint, ty, body) => writeln!(self.out, "l {hint} {ty} {body}"),
            };
            next
        });
        if self.seen.len() >= 16384 {
            self.seen.clear();
        }
        self.seen.insert(key, id);
        id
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

fn summary(names: &BTreeSet<(char, String)>, used: &[(&String, String)], cache: Option<&Cache>) -> String {
    let mut indexes = imports::Imports::new(used, cache);
    let mut reads = String::new();
    let mut count = 0;
    for (kind, name) in names {
        let value = match *kind {
            'i' => pel_digest::reads::input(name, used).map(|(_, t)| pel_digest::interface(t)),
            _ => indexes.get(*kind, name),
        };
        match value {
            Some(h) => {
                let _ = writeln!(reads, "read {kind} {name} {}", hex(&h));
            }
            None if matches!(*kind, 'f' | 'i') || indexes.has(*kind, name) => {
                let _ = writeln!(reads, "read ? {name} 0");
            }
            None => continue,
        }
        count += 1;
    }
    format!("reads v3 {count}\n{reads}")
}

pub fn still_with(text: &str, used: &[(&String, String)], keys: &[String], cache: Option<&Cache>) -> Res<String> {
    let mut indexes = imports::Imports::new(used, cache);
    if let Some(name) = indexes.duplicate(&Index::new(text)) {
        return Err(format!("{name} is declared in two libraries"));
    }
    pel_digest::reads::verify(text, keys, |kind, name| indexes.get(kind, name))
}

pub fn save(s: &Script, known: &(BTreeSet<Name>, BTreeSet<Name>), used: &[(&String, String)],
            keys: &[String], names: &BTreeSet<(char, String)>) -> String {
    save_with(s, known, used, keys, names, None)
}

pub fn save_with(s: &Script, known: &(BTreeSet<Name>, BTreeSet<Name>), used: &[(&String, String)],
                 keys: &[String], names: &BTreeSet<(char, String)>, cache: Option<&Cache>) -> String {
    let start = std::time::Instant::now();
    let events = events_from(0);
    let mut w = Writer { out: needs(keys) + &summary(names, used, cache), ..Writer::default() };
    crate::stats::add("summarize reads", start.elapsed());
    for e in &events {
        match e {
            Event::Define(name, t) if !known.0.contains(name) => {
                let t = w.term(t);
                let _ = writeln!(w.out, "define {name} {t}");
            }
            Event::TypeDef { name, abs, rep, witness } if !known.1.contains(name) => {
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

mod reader;
pub use reader::{load, Scope};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn serialization_preserves_distinct_binder_hints_and_reference_order() -> Res<()> {
        let id = |name| {
            let x = Term::var(name, Type::bool())?;
            Term::abs(&x, &x)
        };
        let x = id("x")?;
        let inner = id("x%1")?;
        let y = id("y")?;
        let f = Term::var("f", Type::bool())?;
        let app = Term::app(&y, &f)?;
        assert!(x == y && inner == x);
        let mut w = Writer::default();
        assert_eq!(w.term(&x), 1);
        assert_eq!(w.term(&inner), 1);
        assert_eq!(w.term(&y), 2);
        assert_eq!(w.term(&app), 4);
        assert_eq!(w.term(&app), 4);
        w.seen.clear();
        assert_eq!(w.term(&app), 4);
        assert_eq!(w.out, "ta bool\nta fun 0 0\nb 0\nl x 1 0\nl y 1 0\nv f 0\na 2 3\n");
        Ok(())
    }

    #[test]
    fn shared_subterms_are_visited_once_and_eviction_preserves_numbering() -> Res<()> {
        let mut layer = Term::var("b", Type::bool())?;
        for _ in 0..27 {
            layer = Term::eq(&layer, &layer)?;
        }
        let names: Vec<_> = (0..16400).map(|n| Term::var(&format!("v{n}"), Type::bool())).collect::<Res<_>>()?;
        let mut w = Writer::default();
        let root = w.term(&layer);
        assert!(root <= 55);
        for item in &names {
            w.term(item);
        }
        assert!(w.seen.len() <= 16384);
        let size = w.out.len();
        assert_eq!(w.term(&layer), root);
        assert_eq!(w.out.len(), size);
        Ok(())
    }

    #[test]
    fn a_scope_imports_signatures_and_only_the_selected_equations_and_laws() -> Res<()> {
        let mut s = Script::new()?;
        pel_hol::trace::prepare_imports()?;
        let mut scope = Scope::new("d.open f.open_def f.claim")?;
        scope.load(&mut s, "ta bool\nc T 0\nfact foundation false 0\n", false)?;
        let definitions = "ta bool\nc T 0\ndefine closed 0\ndefine open 0\nfact closed_def false 0\nfact open_def false 0\nfact claim false 0\nfact unlisted true 0\n";
        scope.load(&mut s, definitions, true)?;
        scope.load(&mut s, "ta bool\nc closed 0\nfact client false 0\n", false)?;
        for name in ["foundation", "client", "open_def", "claim"] {
            assert!(s.ctx.thms.contains_key(name));
        }
        for name in ["closed_def", "unlisted"] {
            assert!(!s.ctx.thms.contains_key(name));
        }
        let mut reads = BTreeSet::new();
        scope.include(&mut reads)?;
        assert_eq!(reads, [('i', "0"), ('c', "closed"), ('d', "open"), ('f', "claim"),
            ('f', "open_def"), ('f', "client")].map(|(k, v)| (k, v.into())).into());
        for item in [('d', "closed"), ('f', "closed_def"), ('f', "unlisted")] {
            let mut restricted = Scope::new("")?;
            restricted.load(&mut s, definitions, true)?;
            assert!(restricted.include(&mut [(item.0, item.1.into())].into()).is_err());
        }
        assert!(Scope::new("other").is_err());
        Ok(())
    }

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
            assert!(reader::Plan::parse(&text).and_then(|p| p.apply(&mut s)).is_err(), "{row}");
        }
        assert!(const_type("wrong").is_none());
    }

    const BEFORE: &str = "ta bool\nta fun 0 0\nc one 0\nb 0\nl a 1 1\na 2 0\ndefine yes 0\ndeftype single make see 0\nfact claim false 3\nfact other true 0\n";
    const AFTER: &str = "ta other\nta bool\nta fun 1 1\nc unused 0\nc one 1\nb 0\nl b 2 2\na 3 1\ndefine yes 1\ndeftype single make see 1\nfact claim false 4\nfact other true 1\n";

    #[test]
    fn worker_fingerprints_are_bound_to_the_exact_import_and_kind() {
        let source = "source".to_string();
        let path = "extra".to_string();
        let mut cache = Cache::default();
        let names = [
            ('c', "yes".into()), ('d', "yes".into()), ('c', "make".into()), ('d', "see".into()),
            ('t', "single".into()), ('f', "claim".into()), ('f', "yes".into()),
        ].into();
        let other = "ta bool\nc one 0\nfact yes true 0\n".to_string();
        let reference = summary(&names, &[(&source, BEFORE.into()), (&path, other.clone())], None);
        assert!(reference.starts_with("reads v3 7\n") && !reference.contains("read ?"));
        let different = BEFORE.replace("define yes 0", "define yes 3");
        let mut imports = [(&source, BEFORE.to_string()), (&path, other)];
        for input in [
            BEFORE.to_string(), AFTER.to_string(), different, BEFORE.replace("fact claim false 3", "fact claim false 0"),
            BEFORE.replace("make see 0", "see make 0"), BEFORE.replace("c one 0", "c two 0"),
            BEFORE.replace("define yes 0", "define yes 9"), BEFORE.to_string(),
        ] {
            imports[0].1 = input;
            let plain = summary(&names, &imports, None);
            assert_eq!(summary(&names, &imports, Some(&cache)), plain);
            let ok = still(&reference, &imports, &matching(&imports).unwrap()).is_ok();
            for _ in 0..2 {
                let keys = cache.prepare(&imports, &mut Default::default()).unwrap();
                assert_eq!(summary(&names, &imports, Some(&cache)), plain);
                assert_eq!(still_with(&reference, &imports, &keys, Some(&cache)).is_ok(), ok);
                assert_eq!(ok, reference == plain);
                imports.reverse();
            }
        }
    }

    #[test]
    fn worker_still_checks_collisions_between_local_and_imported_names() {
        let paths = ["a".to_string(), "b".to_string()];
        let mut cache = Cache::default();
        let mut inputs = [(&paths[0], BEFORE.to_string()), (&paths[1], String::new())];
        for duplicate in ["define make 0", "deftype single new old 0", "fact claim true 0"] {
            for which in 0..3 {
                let mut local = saved();
                inputs[1].1.clear();
                if which == 1 {
                    inputs[1].1 = format!("ta bool\nc one 0\n{duplicate}\n");
                } else if which == 2 {
                    local.push_str(&format!("{duplicate}\n"));
                }
                let keys = cache.prepare(&inputs, &mut Default::default()).unwrap();
                assert_eq!(still_with(&local, &inputs, &keys, Some(&cache)).is_ok(), which == 0);
            }
        }
    }

    fn saved() -> String {
        let path = "before".to_string();
        let used = [(&path, BEFORE.to_string())];
        let keys = matching(&used).unwrap();
        let names = [('d', "yes".into()), ('t', "single".into()), ('f', "claim".into())].into();
        let summary = summary(&names, &used, None);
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
        let imported = |kind| summary(&[(kind, "yes".to_string())].into(), &source, None);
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
        let saved = summary(&names, &libraries, None) + "ta bool\nc yes 0\ndefine local 0\nfact result false 0\n";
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
