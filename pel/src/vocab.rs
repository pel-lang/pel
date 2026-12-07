use crate::syntax::Item;
use crate::Res;
use std::collections::HashMap;

type File = (String, String, Vec<Item>);

fn defined(items: &[Item]) -> Vec<String> {
    items
        .iter()
        .filter_map(|i| match i {
            Item::Spec(d) => Some(d.name.clone()),
            Item::Type(t) => Some(t.name.clone()),
            Item::Fn(f) => Some(f.name.clone()),
            _ => None,
        })
        .collect()
}

fn used(text: &str) -> Vec<String> {
    let id = |c: &char| c.is_alphanumeric() || *c == '_';
    let mut out: Vec<String> = vec![];
    for line in text.lines() {
        let chars: Vec<char> = line.split("//").next().unwrap_or_default().chars().collect();
        let mut i = 0;
        while i < chars.len() {
            if !id(&chars[i]) {
                i += 1;
                continue;
            }
            let start = i;
            while i < chars.len() && id(&chars[i]) {
                i += 1;
            }
            let word: String = chars[start..i].iter().collect();
            let prev = chars[..start].iter().rev().find(|c| !c.is_whitespace());
            if prev != Some(&'.') && !out.contains(&word) {
                out.push(word);
            }
        }
    }
    out
}

pub(crate) fn by_use(files: Vec<File>, texts: &HashMap<String, (String, String)>) -> Res<Vec<File>> {
    let names: Vec<Vec<String>> = files.iter().map(|f| defined(&f.2)).collect();
    let needs: Vec<Vec<usize>> = files
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let words = texts.get(&format!("{}.peli", f.0)).map(|t| used(&t.1)).unwrap_or_default();
            (0..files.len()).filter(|j| *j != i && names[*j].iter().any(|n| words.contains(n))).collect()
        })
        .collect();
    let mut done: Vec<usize> = vec![];
    while done.len() < files.len() {
        let next = (0..files.len()).find(|i| !done.contains(i) && needs[*i].iter().all(|j| done.contains(j)));
        match next {
            Some(i) => done.push(i),
            None => {
                let left: Vec<usize> = (0..files.len()).filter(|i| !done.contains(i)).collect();
                let mut at = left[0];
                let mut path = vec![at];
                loop {
                    let Some(n) = needs[at].iter().copied().find(|j| !done.contains(j)) else { break };
                    if let Some(k) = path.iter().position(|p| *p == n) {
                        let ring: Vec<String> = path[k..].iter().chain(std::iter::once(&n)).map(|i| format!("{}.peli", files[*i].0)).collect();
                        return Err(format!(
                            "the vocabulary files use each other in a circle: {}; move what they share into one file",
                            ring.join(" uses ")
                        ));
                    }
                    path.push(n);
                    at = n;
                }
                return Err("the vocabulary files use each other in a circle".into());
            }
        }
    }
    let mut files: Vec<Option<File>> = files.into_iter().map(Some).collect();
    Ok(done.into_iter().filter_map(|i| files[i].take()).collect())
}
