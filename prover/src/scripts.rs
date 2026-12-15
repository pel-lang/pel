use super::{script_commands, Arg, Cmd, Res};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::mem::size_of;
use std::sync::Arc;

const LIMIT: usize = 24 << 20;
const ENTRIES: usize = 128;

struct Entry {
    source: Arc<str>,
    commands: Arc<Vec<Cmd>>,
    bytes: usize,
}

fn storage<T>(items: &Vec<T>, extra: impl Fn(&T) -> usize) -> usize {
    size_of::<T>() * items.capacity() + items.iter().map(extra).sum::<usize>()
}

fn weight(c: &Cmd) -> usize {
    match c {
        Cmd::Tac(name, args, _) => {
            name.capacity()
                + storage(args, |arg| match arg {
                    Arg::Id(s) | Arg::Str(s) => s.capacity(),
                    Arg::List(names) => storage(names, String::capacity),
                })
        }
        Cmd::Then(a, b) | Cmd::Or(a, b, _) => 2 * size_of::<Cmd>() + weight(a) + weight(b),
        Cmd::Repeat(l) | Cmd::Once(l) | Cmd::Block(l) | Cmd::Brief(l) => storage(l, weight),
        Cmd::Label(t, l) => t.capacity() + storage(l, weight),
    }
}

#[derive(Default)]
pub struct Scripts {
    entries: VecDeque<Entry>,
    bytes: usize,
}

thread_local! {
    static SYNTAX: RefCell<Option<Scripts>> = const { RefCell::new(None) };
}

impl Scripts {
    pub fn scoped<T>(&mut self, f: impl FnOnce() -> T) -> T {
        let saved = SYNTAX.replace(Some(std::mem::take(self)));
        let result = f();
        *self = SYNTAX.replace(saved).unwrap_or_default();
        result
    }

    fn lookup(&mut self, text: &str) -> Option<(Arc<str>, Arc<Vec<Cmd>>)> {
        let at = self
            .entries
            .iter()
            .rposition(|e| e.source.as_ref() == text)?;
        let e = self.entries.remove(at)?;
        let result = (e.source.clone(), e.commands.clone());
        self.entries.push_back(e);
        Some(result)
    }

    fn remember(&mut self, source: &Arc<str>, commands: &Arc<Vec<Cmd>>) {
        let bytes = size_of::<Entry>() + source.len() + storage(commands, weight);
        if bytes > LIMIT {
            return;
        }
        while self.entries.len() >= ENTRIES || self.bytes + bytes > LIMIT {
            self.bytes -= self.entries.pop_front().unwrap().bytes;
        }
        self.entries.push_back(Entry {
            source: source.clone(),
            commands: commands.clone(),
            bytes,
        });
        self.bytes += bytes;
    }
}

pub(super) fn parse(text: &str) -> Res<(Arc<str>, Arc<Vec<Cmd>>)> {
    SYNTAX.with_borrow_mut(|cache| {
        if let Some(found) = cache.as_mut().and_then(|c| c.lookup(text)) {
            crate::stats::count("reused tactic syntax");
            return Ok(found);
        }
        let commands = Arc::new(script_commands(text)?);
        let source = Arc::from(text);
        if let Some(cache) = cache {
            cache.remember(&source, &commands);
        }
        Ok((source, commands))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::{lex, Parser};
    use crate::tactic::{parse_cmds, parsed, written};

    fn compare(text: &str) {
        let reference = lex(&format!("{text}\nqed")).and_then(|tokens| {
            parse_cmds(
                &mut Parser {
                    toks: &tokens,
                    pos: 0,
                },
                "qed",
            )
        });
        let streamed = script_commands(text);
        assert_eq!(format!("{reference:?}"), format!("{streamed:?}"), "{text}");
        if let Ok(v) = reference {
            assert_eq!(written(&v), written(&streamed.unwrap()));
        }
    }

    #[test]
    fn stream_agrees_with_buffered_commands() {
        for text in [
            "",
            "-- end",
            "intro\r\nassumption -- note",
            "apply name \"two words\"",
            "label \"목표\" { simp [a,b] } | brief { take \"x\"; intro }",
            "conjs >> { arith | { assumption } | once { repeat { auto [] } } }",
            "intro; intro;\n;assumption",
            "qed\n\"open",
            "qed\n☃",
            "qed\na",
            "label\nbad",
            "label \"a\" {",
            "simp [x,\"bad\"]",
            "repeat",
            "a >> ;",
            "intro\u{2009}x",
            "lemma (",
            "intro |",
            "intro [",
            "a; -- comment\n\"",
        ] {
            compare(text);
        }
        compare(&"intro\nsimp [x,y]; apply a \"foo\"\n".repeat(2048));
    }

    #[test]
    fn shared_syntax_has_request_local_certificates() {
        let mut scripts = Scripts::default();
        let first = std::thread::spawn(move || {
            let entry = scripts.scoped(|| {
                let a = parsed("intro; arith").unwrap();
                assert!(std::rc::Rc::ptr_eq(&a, &parsed("intro; arith").unwrap()));
                a.commands.clone()
            });
            (scripts, entry)
        })
        .join()
        .unwrap();
        let (mut scripts, entry) = first;
        scripts.scoped(|| {
            let same = parsed("intro; arith").unwrap();
            assert!(Arc::ptr_eq(&entry, &same.commands));
            assert!(same.saved.get().is_none());
            let changed = parsed("intro; auto").unwrap();
            assert!(!Arc::ptr_eq(&entry, &changed.commands));
            assert!(parsed("intro; ☃").is_err());
        });
        assert_eq!(scripts.entries.len(), 2);
        assert!(!Arc::ptr_eq(&entry, &parse("intro; arith").unwrap().1));
    }

    #[test]
    fn eviction_follows_last_access_and_allocation_size() {
        let mut scripts = Scripts::default();
        scripts.scoped(|| {
            for i in 0..ENTRIES {
                parse(&format!("apply rule{i}")).unwrap();
            }
            parse("apply rule0").unwrap();
            parse("intro").unwrap();
        });
        assert_eq!(scripts.entries.len(), ENTRIES);
        assert!(scripts.lookup("apply rule0").is_some());
        assert!(scripts.lookup("apply rule1").is_none());
        let commands = Arc::new(vec![Cmd::Tac(String::with_capacity(LIMIT), vec![], 1)]);
        scripts.remember(&Arc::from("large"), &commands);
        assert!(scripts.lookup("large").is_none());
        assert_eq!(
            scripts.bytes,
            scripts.entries.iter().map(|e| e.bytes).sum::<usize>()
        );
        let commands = Arc::new(vec![Cmd::Tac(String::with_capacity(LIMIT / 2), vec![], 1)]);
        scripts.remember(&Arc::from("first"), &commands);
        scripts.remember(&Arc::from("last"), &commands);
        assert_eq!(scripts.entries.len(), 1);
        assert!(scripts.lookup("last").is_some());
        assert!(scripts.bytes <= LIMIT);
    }
}
