use std::collections::{HashMap, HashSet};
use std::io::BufRead;
use std::path::{Path, PathBuf};
use std::sync::{Arc, LazyLock, Mutex};

const OPTIONAL: [(&str, &str); 1] = [("reflect.lib", "reflect")];

struct Symbols {
    names: HashSet<String>,
    types: Vec<String>,
    fingerprint: String,
}

type Cached<T> = LazyLock<Mutex<HashMap<PathBuf, (crate::pool::Version, Arc<T>)>>>;

static SYMBOLS: Cached<Symbols> = LazyLock::new(Default::default);
static NEEDS: Cached<HashSet<String>> = LazyLock::new(Default::default);

fn cached<T>(store: &Cached<T>, path: &Path, load: impl FnOnce() -> Option<T>) -> Option<Arc<T>> {
    let version = crate::pool::version(&path.metadata().ok()?).ok()?;
    {
        let map = store.lock().ok()?;
        if let Some((_, value)) = map.get(path).filter(|(v, _)| *v == version) {
            return Some(value.clone());
        }
    }
    let value = Arc::new(load()?);
    store
        .lock()
        .ok()?
        .insert(path.to_owned(), (version, value.clone()));
    Some(value)
}

impl Symbols {
    fn read(path: &Path) -> Option<Self> {
        let text = std::fs::read_to_string(path).ok()?;
        let mut out = Symbols {
            names: HashSet::new(),
            types: vec![],
            fingerprint: crate::digest::library(&text),
        };
        for line in text.lines() {
            let mut words = line.split(' ');
            match words.next()? {
                "define" | "fact" => {
                    out.names.insert(words.next()?.to_owned());
                }
                "deftype" => {
                    out.types.push(words.next()?.to_owned());
                    out.names.insert(words.next()?.to_owned());
                    out.names.insert(words.next()?.to_owned());
                }
                _ => {}
            }
        }
        Some(out)
    }

    fn mentioned(&self, thy: &str, tactic: &str) -> bool {
        thy.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_' || ch == '\''))
            .any(|w| w == tactic || self.names.contains(w))
            || self.types.iter().any(|n| {
                [format!(":{n}"), format!("{n} ->"), format!("-> {n}")]
                    .iter()
                    .any(|p| thy.contains(p))
            })
    }
}

fn needs(path: &Path, fingerprint: &str) -> bool {
    cached(&NEEDS, path, || {
        let f = std::fs::File::open(path).ok()?;
        let mut ids = HashSet::new();
        for row in std::io::BufReader::new(f).lines() {
            let line = row.ok()?;
            let Some(id) = line.strip_prefix("needs ") else {
                break;
            };
            ids.insert(id.to_owned());
        }
        Some(ids)
    })
    .is_none_or(|ids| ids.contains(fingerprint))
}

pub fn trim(uses: &[PathBuf], thy: &str) -> Vec<PathBuf> {
    if std::env::var("PEL_TRIM_USES").is_ok_and(|v| v == "0") {
        return uses.to_vec();
    }
    let mut drop = vec![];
    for (file, tactic) in OPTIONAL {
        let Some(c) = uses
            .iter()
            .find(|u| u.file_name().is_some_and(|n| n == file))
        else {
            continue;
        };
        let Some(symbols) = cached(&SYMBOLS, c, || Symbols::read(c)) else {
            continue;
        };
        if !symbols.mentioned(thy, tactic)
            && !uses
                .iter()
                .filter(|u| *u != c)
                .any(|u| needs(u, &symbols.fingerprint))
        {
            drop.push(c);
        }
    }
    uses.iter().filter(|u| !drop.contains(u)).cloned().collect()
}
