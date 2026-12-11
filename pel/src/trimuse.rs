use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::BufRead;
use std::path::PathBuf;

const OPTIONAL: [(&str, &str); 1] = [("reflect.lib", "reflect")];

fn print(text: &str) -> String {
    let mut h = DefaultHasher::new();
    let kept: String = text.split_inclusive('\n').filter(|l| !l.starts_with("reads ") && !l.starts_with("read ")).collect();
    kept.hash(&mut h);
    format!("{:016x}", h.finish())
}

fn needs(path: &PathBuf) -> Vec<String> {
    let Ok(f) = std::fs::File::open(path) else { return vec![] };
    std::io::BufReader::new(f)
        .lines()
        .map_while(Result::ok)
        .take_while(|l| l.starts_with("needs "))
        .map(|l| l[6..].to_string())
        .collect()
}

pub fn trim(uses: &[PathBuf], thy: &str) -> Vec<PathBuf> {
    if std::env::var("PEL_TRIM_USES").is_ok_and(|v| v == "0") {
        return uses.to_vec();
    }
    let mut words: Option<HashSet<&str>> = None;
    let mut drop: Vec<PathBuf> = vec![];
    for (file, tactic) in OPTIONAL {
        let Some(c) = uses.iter().find(|u| u.file_name().is_some_and(|n| n == file)) else { continue };
        let Ok(text) = std::fs::read_to_string(c) else { continue };
        let words = words.get_or_insert_with(|| thy.split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_' || ch == '\'')).collect());
        if words.contains(tactic) {
            continue;
        }
        let typed = |n: &str| [format!(":{n}"), format!("{n} ->"), format!("-> {n}")].iter().any(|p| thy.contains(p.as_str()));
        let named = text.lines().any(|l| {
            let w: Vec<&str> = l.split(' ').collect();
            match w[0] {
                "define" | "fact" => w.get(1).is_some_and(|n| words.contains(n)),
                "deftype" => w.get(1).is_some_and(|n| typed(n)) || w.get(2..4).is_some_and(|x| x.iter().any(|n| words.contains(n))),
                _ => false,
            }
        });
        if named {
            continue;
        }
        let h = print(&text);
        if uses.iter().filter(|u| *u != c).any(|u| needs(u).contains(&h)) {
            continue;
        }
        drop.push(c.clone());
    }
    uses.iter().filter(|u| !drop.contains(u)).cloned().collect()
}
