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

fn used(text: &str) -> std::collections::HashSet<&str> {
    let id = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = std::collections::HashSet::new();
    for line in text.lines() {
        let mut rest = line.split("//").next().unwrap_or_default();
        let mut field = false;
        while !rest.is_empty() {
            let start = rest.find(id).unwrap_or(rest.len());
            if let Some(prev) = rest[..start].trim_end().chars().next_back() {
                field = prev == '.';
            }
            rest = &rest[start..];
            if rest.is_empty() {
                break;
            }
            let end = rest.find(|c| !id(c)).unwrap_or(rest.len());
            if !field {
                out.insert(&rest[..end]);
            }
            field = false;
            rest = &rest[end..];
        }
    }
    out
}

pub(crate) fn by_use(files: Vec<File>, texts: &HashMap<String, (String, String)>) -> Res<Vec<File>> {
    let mut owners: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, f) in files.iter().enumerate() {
        for name in defined(&f.2) {
            owners.entry(name).or_default().push(i);
        }
    }
    let mut users = vec![Vec::new(); files.len()];
    let mut needs = vec![Vec::new(); files.len()];
    let mut ready = std::collections::BTreeSet::new();
    for (i, f) in files.iter().enumerate() {
        if let Some((_, text)) = texts.get(&format!("{}.peli", f.0)) {
            for word in used(text) {
                if let Some(found) = owners.get(word) {
                    needs[i].extend(found.iter().copied().filter(|&j| j != i));
                }
            }
        }
        needs[i].sort_unstable();
        needs[i].dedup();
        for &j in &needs[i] {
            users[j].push(i);
        }
        if needs[i].is_empty() {
            ready.insert(i);
        }
    }
    let mut remaining: Vec<_> = needs.iter().map(Vec::len).collect();
    let mut done = vec![];
    while let Some(i) = ready.pop_first() {
        done.push(i);
        for &user in &users[i] {
            remaining[user] -= 1;
            if remaining[user] == 0 {
                ready.insert(user);
            }
        }
    }
    if let Some(mut at) = remaining.iter().position(|&n| n != 0) {
        let mut path = vec![at];
        while let Some(n) = needs[at].iter().copied().find(|&j| remaining[j] != 0) {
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
    let mut files: Vec<Option<File>> = files.into_iter().map(Some).collect();
    Ok(done.into_iter().filter_map(|i| files[i].take()).collect())
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vocabulary_ignores_field_names_and_line_comments() {
        let text = "x.part(y) + y . member // skip\n a_λ  Z.z\n .second + y";
        assert_eq!(used(text), ["x", "y", "a_λ", "Z"].into_iter().collect());
    }

    fn order(edges: &[(&str, &str)]) -> Res<Vec<String>> {
        let mut files = vec![];
        let mut texts = HashMap::new();
        for &(name, text) in edges {
            let items = crate::syntax::parse(&format!("spec fn {name}(a: nat) -> nat {{ a }}"))?;
            files.push((name.into(), name.into(), items));
            texts.insert(format!("{name}.peli"), (name.into(), text.into()));
        }
        Ok(by_use(files, &texts)?.into_iter().map(|f| f.0).collect())
    }

    #[test]
    fn first_ready_index_wins_and_cycles_have_a_stable_path() {
        let names = order(&[("left", "right right"), ("other", "right"), ("right", "x.left"), ("tail", "right")]).unwrap();
        assert_eq!(names, ["right", "left", "other", "tail"]);
        let bad = order(&[("head", "left"), ("left", "right"), ("right", "left")]).unwrap_err();
        assert!(bad.contains("left.peli uses right.peli uses left.peli"), "{bad}");
    }
}
