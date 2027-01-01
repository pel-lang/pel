use super::*;
use std::sync::{Arc, OnceLock};

struct Book {
    text: Arc<str>,
    key: String,
    rows: Option<Arc<reader::Plan>>,
    entries: std::cell::OnceCell<Vec<imports::Entry>>,
    kinds: Vec<(bool, String)>,
}

impl Book {
    fn plan(&mut self) -> Res<&Arc<reader::Plan>> {
        if self.rows.is_none() {
            self.rows = Some(Arc::new(reader::Plan::parse(&self.text)?));
        }
        self.rows.as_ref().ok_or("missing library rows".into())
    }
}

#[derive(Default)]
pub struct Cache {
    books: std::collections::BTreeMap<String, Book>,
    bytes: usize,
}

#[derive(Clone)]
struct Header {
    vocabulary: Arc<pel_hol::trace::Vocabulary>,
    counter: usize,
}

#[derive(Clone, Default)]
enum Mode {
    #[default]
    Ordinary,
    Capture(Arc<OnceLock<Option<Header>>>),
    Restore(Header),
}

#[derive(Clone)]
pub struct Prefix(Vec<(String, Arc<str>, Arc<reader::Plan>)>, Mode);

impl Prefix {
    pub fn shared(&self, out: &str) -> Option<Self> {
        if matches!(self.1, Mode::Restore(_)) {
            return None;
        }
        let dir = std::path::Path::new(out).parent()?;
        let entries: Vec<_> = self.0.iter()
            .take_while(|(path,_,_)| std::path::Path::new(path).parent()!=Some(dir))
            .cloned().collect();
        (!entries.is_empty()).then_some(Self(entries, Mode::Ordinary))
    }

    pub fn stable(&self, previous: Option<&Self>) -> Option<Self> {
        if matches!(self.1, Mode::Restore(_)) {
            return None;
        }
        let mut local = false;
        let count = self.0.iter().enumerate().take_while(|(i, (path, text, _))| {
            local |= path.ends_with("_face.lib") || path.ends_with("_shape.lib");
            if !local {
                return true;
            }
            previous.and_then(|p| p.0.get(*i)).is_some_and(|(name, prior, _)| {
                path == name && (Arc::ptr_eq(text, prior) || text == prior)
            })
        }).count();
        (count != 0).then(|| Self(self.0[..count].to_vec(), Mode::Ordinary))
    }

    pub fn common(&self) -> Option<Self> {
        if matches!(self.1, Mode::Restore(_)) {
            return None;
        }
        let dir = std::path::Path::new(&self.0.first()?.0).parent()?;
        let entries: Vec<_> = self.0.iter()
            .take_while(|(path, _, _)| std::path::Path::new(path).parent() == Some(dir))
            .cloned().collect();
        (!entries.is_empty()).then_some(Self(entries, Mode::Ordinary))
    }

    pub fn weight(&self) -> usize {
        self.0.iter().map(|(path, text, _)| 128 + path.len() + text.len()).sum()
    }

    pub fn capture(mut self) -> Self {
        if self.weight() <= 4 << 20 && matches!(self.1, Mode::Ordinary) {
            self.1 = Mode::Capture(Default::default());
        }
        self
    }

    pub fn signature(&self) -> Option<Self> {
        self.select(None)
    }

    pub fn select(&self, reads: Option<&crate::tactic::Reads>) -> Option<Self> {
        if self.weight() > 4 << 20 {
            return None;
        }
        let mut rows = Vec::new();
        let header = match &self.1 {
            Mode::Capture(slot) => slot.get().and_then(Option::as_ref),
            _ => None,
        };
        let mut reduced = false;
        for (path, text, plan) in &self.0 {
            let mut signature = plan.select(reads, header.is_none())?;
            if rows.len() + 1 == self.0.len() {
                signature.counter = reads.map(|r| r.counter).or_else(|| header.map(|h| h.counter));
            }
            reduced |= signature.omits_facts();
            rows.push((path.clone(), text.clone(), Arc::new(signature)));
        }
        reduced.then(|| Self(rows, header.cloned().map(Mode::Restore).unwrap_or_default()))
    }

    pub fn prepare(&self) -> Res<Script> {
        pel_hol::trace::prepare_imports()?;
        let mut s = Script::new()?;
        if let Mode::Restore(header) = &self.1 {
            if !header.vocabulary.install() {
                return Err("changed import vocabulary".into());
            }
            s.ctx.thms.vocabulary = Some(header.vocabulary.clone());
            crate::stats::count("restore vocabulary");
        }
        for (_, _, plan) in &self.0 {
            plan.apply(&mut s)?;
        }
        if let Mode::Capture(slot) = &self.1 {
            let header = slot.get_or_init(|| {
                Some(Header {
                    vocabulary: Arc::new(pel_hol::trace::Vocabulary::capture()?),
                    counter: crate::derive::counter(),
                })
            });
            s.ctx.thms.vocabulary = header.as_ref().map(|h| h.vocabulary.clone());
        }
        Ok(s)
    }

    pub fn inputs<'a>(&self, mut paths: impl Iterator<Item = &'a str>) -> Option<Vec<String>> {
        self.0
            .iter()
            .map(|(path, text, _)| {
                if paths.next()? != path {
                    return None;
                }
                let actual = std::fs::read_to_string(path).ok()?;
                (actual == text.as_ref()).then_some(actual)
            })
            .collect()
    }
}

impl Cache {
    pub fn prefix<'a>(&mut self, paths: impl Iterator<Item = &'a str>) -> Option<Prefix> {
        let mut rows = vec![];
        for path in paths {
            let Some(book) = self.books.get_mut(path) else {
                break;
            };
            let plan = book.plan().ok()?.clone();
            rows.push((path.to_string(), book.text.clone(), plan));
        }
        (!rows.is_empty()).then_some(Prefix(rows, Mode::Ordinary))
    }

    pub(super) fn entries(
        &self,
        path: &str,
        text: &str,
    ) -> Option<&std::cell::OnceCell<Vec<imports::Entry>>> {
        self.books
            .get(path)
            .filter(|b| b.text.as_ref() == text)
            .map(|b| &b.entries)
    }

    pub fn apply(&mut self, s: &mut Script, path: &str, text: &str) -> Res<()> {
        let Some(book) = self.books.get_mut(path).filter(|b| b.text.as_ref() == text) else {
            return load(s, text);
        };
        book.plan()?.apply(s)
    }

    pub fn prepare(
        &mut self,
        used: &[(&String, String)],
        out: &mut (BTreeSet<Name>, BTreeSet<Name>),
    ) -> Res<Vec<String>> {
        let mut keys = Vec::with_capacity(used.len());
        const LIMIT: usize = 8 << 20;
        for (path, text) in used {
            if text.len() > LIMIT || self.books.len() >= 4096 {
                self.books.clear();
                self.bytes = 0;
            }
            if text.len() > LIMIT {
                kinds(text, out);
                keys.push(library(text));
                continue;
            }
            if !self
                .books
                .get(*path)
                .is_some_and(|book| book.text.as_ref() == text)
            {
                if let Some(old) = self.books.remove(*path) {
                    self.bytes -= old.text.len();
                }
                if self.bytes + text.len() > LIMIT {
                    self.books.clear();
                    self.bytes = 0;
                }
                self.bytes += text.len();
                self.books.insert(
                    (*path).clone(),
                    Book {
                        key: library(text),
                        rows: None,
                        entries: Default::default(),
                        text: Arc::from(text.as_str()),
                        kinds: declarations(text)
                            .map(|(is_type, n)| (is_type, n.to_string()))
                            .collect(),
                    },
                );
                crate::stats::count("new library");
            } else {
                crate::stats::count("same library");
            }
            let book = &self.books[*path];
            for (ty, name) in &book.kinds {
                let names = if *ty { &mut out.1 } else { &mut out.0 };
                names.insert(name.as_str().into());
            }
            keys.push(book.key.clone());
        }
        check_keys(used, keys)
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;

    #[test]
    fn preparation_stops_at_the_first_changed_local_input() {
        let names = ["model.lib", "vocab.lib", "a_face.lib", "a_shape.lib", "extra.lib"].map(String::from);
        let mut cache = Cache::default();
        let mut build = |paths: &[String], change: usize| {
            let data: Vec<_> = paths.iter().enumerate().map(|(i, s)| {
                let text = if i == change { "ta bool\n" } else { "" };
                (s, text.to_owned())
            }).collect();
            cache.prepare(&data, &mut Default::default()).unwrap();
            cache.prefix(paths.iter().map(String::as_str)).unwrap()
        };
        let first = build(&names, 9);
        assert_eq!(first.stable(None).unwrap().0.len(), 2);
        assert_eq!(first.stable(Some(&first)).unwrap().0.len(), 5);
        let other = build(&names, 3);
        assert_eq!(other.stable(Some(&first)).unwrap().0.len(), 3);
        let reverted = build(&names, 9);
        assert_eq!(reverted.stable(Some(&other)).unwrap().0.len(), 3);
        assert_eq!(reverted.stable(Some(&first)).unwrap().0.len(), 5);
        let short = build(&names[..3], 9);
        assert_eq!(first.stable(Some(&short)).unwrap().0.len(), 3);
        let mut swapped = names.clone();
        swapped.swap(2, 3);
        assert_eq!(build(&swapped, 9).stable(Some(&first)).unwrap().0.len(), 2);
        let local = build(&names[3..], 9);
        assert!(local.stable(None).is_none());
        assert!(local.stable(Some(&first)).is_none());
    }

    #[test]
    fn common_keeps_the_leading_inputs_of_the_first_directory() {
        let names = ["m/base.lib", "m/arm.lib", "e/vocab.lib", "m/late.lib"].map(String::from);
        let mut cache = Cache::default();
        let data: Vec<_> = names.iter().map(|s| (s, String::new())).collect();
        cache.prepare(&data, &mut Default::default()).unwrap();
        let prefix = cache.prefix(names.iter().map(String::as_str)).unwrap();
        let common = prefix.common().unwrap();
        assert_eq!(common.0.iter().map(|e| e.0.as_str()).collect::<Vec<_>>(), ["m/base.lib", "m/arm.lib"]);
        assert_eq!(common.common().unwrap().0.len(), 2);
    }

    #[test]
    fn selected_facts_keep_numbering_registrations_and_hidden_names() -> Res<()> {
        let text = std::thread::spawn(|| -> Res<_> {
            let _ = Script::new()?;
            let truth = crate::syntax::term("T")?;
            let pair = crate::syntax::term("!p q. ~((p /\\ ~p) = (q \\/ ~q))")?;
            let mut w = Writer::default();
            let t = w.term(&truth);
            let p = w.term(&pair);
            for name in ["used", "hidden", "arith_sample", "compute_not_f"] {
                writeln!(w.out, "fact {name} false {t}").unwrap();
            }
            writeln!(w.out, "fact regular true {t}\nfact different true {p}").unwrap();
            Ok(w.out)
        })
        .join()
        .unwrap()?;
        let name = "model.lib".to_owned();
        let mut cache = Cache::default();
        cache.prepare(&[(&name, text)], &mut Default::default())?;
        let prefix = cache.prefix([name.as_str()].into_iter()).unwrap();
        let full = prefix.clone();
        let reads = std::thread::spawn(move || -> Res<_> {
            let mut script = full.prepare()?;
            let _observation = script.ctx.observe();
            assert!(script.ctx.thms.get("used").is_some());
            Ok(script.ctx.reads().unwrap())
        })
        .join()
        .unwrap()?;
        let plan = prefix.select(Some(&reads)).unwrap();
        let script = plan.prepare()?;
        assert_eq!(crate::derive::counter(), reads.counter);
        assert_eq!(script.ctx.deferred.len(), 1);
        let facts = &script.ctx.thms;
        for name in ["used", "arith_sample", "compute_not_f", "regular"] {
            assert!(facts.get(name).is_some(), "{name}");
        }
        assert!(facts.contains_key("hidden") && facts.contains_key("different"));
        facts.check()?;
        assert!(facts.get("hidden").is_none());
        assert!(facts.check().is_err());
        Ok(())
    }

    #[test]
    fn a_projected_prefix_keeps_types_but_never_supplies_a_definition_proof() -> Res<()> {
        let text = "ta bool\nc T 0\ndefine hidden 0\nc hidden 0\nfact used false 1\nfact unused false 0\n";
        let path = "model.lib".to_owned();
        let mut cache = Cache::default();
        cache.prepare(&[(&path, text.into())], &mut Default::default())?;
        let prefix = cache.prefix([path.as_str()].into_iter()).unwrap().capture();
        let full = prefix.clone();
        let reads = std::thread::spawn(move || -> Res<_> {
            let mut script = full.prepare()?;
            let _observation = script.ctx.observe();
            assert!(script.ctx.thms.get("used").is_some());
            Ok(script.ctx.reads().unwrap())
        })
        .join()
        .unwrap()?;
        let plan = prefix.select(Some(&reads)).unwrap();
        assert!(matches!(plan.1, Mode::Restore(_)));
        assert!(plan.common().is_none());
        assert!(plan.shared("out/own.lib").is_none());
        assert!(plan.stable(None).is_none());
        let mut script = plan.prepare()?;
        assert_eq!(crate::derive::counter(), reads.counter);
        assert_eq!(const_type("hidden"), Some(Type::bool()));
        assert!(crate::replay::definition("hidden_def").is_none());
        assert!(script.ctx.thms.get("used").is_some());
        let _observation = script.ctx.observe();
        load(&mut script, "ta bool\nc T 0\ndefine later 0\n")?;
        let goal = crate::tactic::Goal { asms: Default::default(), concl: crate::syntax::term("T")? };
        assert!(script.ctx.lookup(&goal, "later_def").is_ok());
        script.ctx.thms.check()?;
        assert!(script.ctx.lookup(&goal, "hidden_def").is_err());
        assert!(script.ctx.thms.check().is_err());
        std::thread::spawn(move || -> Res<_> {
            let mut full = prefix.prepare()?;
            let _observation = full.ctx.observe();
            let goal = crate::tactic::Goal { asms: Default::default(), concl: crate::syntax::term("T")? };
            assert!(full.ctx.lookup(&goal, "hidden_def").is_ok());
            assert!(full.ctx.reads().is_none());
            full.ctx.thms.check()
        })
        .join()
        .unwrap()
    }

    #[test]
    fn exact_imports_and_transitive_keys() {
        let (a, b) = ("a".to_string(), "b".to_string());
        let mut cache = Cache::default();
        let data = "define old 0\n".to_string();
        let import = format!("needs {}\ndeclare\n", library(&data));
        let mut list = [(&a, data.clone()), (&b, import.clone())];
        let mut kinds = Default::default();
        let good = cache.prepare(&list, &mut kinds).unwrap();
        assert!(kinds.0.contains("old"));
        assert_eq!(good, matching(&list).unwrap());
        list[0].1 = "define new 0\n".to_string();
        assert!(cache.prepare(&list, &mut Default::default()).is_err());
        assert!(cache.prepare(&list[1..], &mut Default::default()).is_err());
        let mut kinds = Default::default();
        cache.prepare(&list[..1], &mut kinds).unwrap();
        assert!(kinds.0.contains("new") && !kinds.0.contains("old"));
        list[0].1 = data;
        assert_eq!(good, cache.prepare(&list, &mut Default::default()).unwrap());
        list.reverse();
        assert_eq!(
            matching(&list).unwrap(),
            cache.prepare(&list, &mut Default::default()).unwrap()
        );
    }
}
