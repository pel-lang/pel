use crate::syntax::Item;
use crate::Res;
use std::collections::HashMap;

type File = (String, String, Vec<Item>);

pub(crate) fn proof_inputs(items: &[Item], names: &[String]) -> Res<String> {
    let mut allowed = std::collections::BTreeSet::new();
    for name in names {
        match items.iter().find(|i| match i {
            Item::Spec(d) => d.name == *name,
            Item::Fn(f) => f.ghost && f.name == *name,
            _ => false,
        }) {
            Some(Item::Spec(d)) => {
                allowed.insert(format!("d.spec_{name}"));
                allowed.insert(format!("f.spec_{name}_def"));
                if d.measure.is_some() {
                    allowed.insert(format!("d.spec_{name}_raw"));
                    for tag in ["exists", "raw_def", "zero", "next", "one", "pos"] {
                        allowed.insert(format!("f.spec_{name}_{tag}"));
                    }
                }
            }
            Some(Item::Fn(_)) => {
                allowed.insert(format!("f.lemma_{name}"));
                allowed.insert(format!("f.rule_{name}"));
            }
            _ => return Err(format!("using expects a shared spec fn or proof fn, found {name}")),
        }
    }
    Ok(allowed.into_iter().collect::<Vec<_>>().join(" "))
}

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

fn dependencies(files: &[File], texts: &HashMap<String, (String, String)>) -> Vec<Vec<usize>> {
    let mut owners: HashMap<String, Vec<usize>> = HashMap::new();
    for (i, f) in files.iter().enumerate() {
        for name in defined(&f.2) {
            owners.entry(name).or_default().push(i);
        }
    }
    let mut needs = vec![Vec::new(); files.len()];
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
    }
    needs
}

fn theory_names(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|token| token.starts_with("lemma_") || token.starts_with("spec_"))
}

pub(crate) fn independent(text: &str) -> bool {
    theory_names(text).next().is_none()
}

#[cfg(test)]
#[test]
fn public_definition_dependencies() {
    assert!(independent("pel_sum_spec_def pel_sum_spec_grows"));
    for text in ["(spec_size a)", "(lemma_arith)", "x=spec_n__pel_u32 y", "[lemma_t1_def]"] {
        assert!(!independent(text));
    }
}

pub(crate) struct Imports {
    pub paths: Vec<Vec<usize>>,
    pub levels: Vec<Vec<usize>>,
}

pub(crate) fn imports(files: &[File], theories: &[String], selected: &[usize]) -> Imports {
    let mut symbols = HashMap::<String, usize>::new();
    let mut paths: Vec<Vec<usize>> = Vec::with_capacity(selected.len());
    let mut levels: Vec<Vec<usize>> = vec![];
    let mut depth = vec![];
    let mut declarations = std::collections::BTreeSet::new();
    for (i, &file) in selected.iter().enumerate() {
        let mut direct = declarations.clone();
        for token in theory_names(&theories[file]) {
            let mut name = token;
            while let Some((stem, _)) = name.rsplit_once('_') {
                if let Some(&provider) = symbols.get(name) {
                    direct.insert(provider);
                }
                name = stem;
            }
        }
        let mut ancestors = direct.clone();
        for &j in &direct {
            ancestors.extend(paths[j].iter().copied());
        }
        let stage = direct.iter().map(|&j| depth[j] + 1).max().unwrap_or(0);
        if stage == levels.len() {
            levels.push(vec![]);
        }
        levels[stage].push(i);
        depth.push(stage);
        paths.push(ancestors.into_iter().collect());
        for item in &files[file].2 {
            let symbol = match item {
                Item::Spec(d) => format!("spec_{}", d.name),
                Item::Fn(d) => format!("lemma_{}", d.name),
                _ => {
                    declarations.insert(i);
                    continue;
                }
            };
            if let Some(another) = symbols.insert(symbol, i) {
                declarations.insert(another);
                declarations.insert(i);
            }
        }
    }
    Imports { paths, levels }
}

pub(crate) fn by_use(files: Vec<File>, texts: &HashMap<String, (String, String)>) -> Res<Vec<File>> {
    let needs = dependencies(&files, texts);
    let mut users = vec![Vec::new(); files.len()];
    let mut ready = std::collections::BTreeSet::new();
    for i in 0..files.len() {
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
    fn scoped_inputs_belong_to_the_body() -> Res<()> {
        let shared = crate::syntax::parse("spec fn value(x: nat) -> nat { x }
            spec fn values(x: nat) -> nat { x }
            proof fn law(x: nat) ensures value(x) == x {}")?;
        let body = |scope: &str| crate::syntax::parse(&format!(
            "pub fn main(x: usize) -> (r: usize) ensures r == x {scope} {{ return x; }}"
        ));
        let after_free = body("free r, using (value,)")?;
        assert_eq!(crate::modular::proof_scope(&[&after_free]).unwrap(), ["value"]);
        let code = body("using (value, law)")?;
        let sets = &[shared.as_slice(), code.as_slice()];
        let names = crate::modular::proof_scope(sets).unwrap();
        assert_eq!(proof_inputs(&shared, names)?, "d.spec_value f.lemma_law f.rule_law f.spec_value_def");
        assert_eq!(crate::modular::unfolds(sets), "spec_value_def, ");
        assert_eq!(crate::modular::unfolds(&[&shared, &body("using ()")?]), "");
        assert_eq!(crate::modular::unfolds(&[&shared, &body("")?]), "spec_value_def, spec_values_def, ");
        assert!(body("using (law, law)").is_err());
        assert!(body("using (law) using (value)").is_err());
        assert!(proof_inputs(&shared, &["other".into()]).is_err());
        Ok(())
    }

    #[test]
    fn proof_modules_import_their_emitted_names_and_transitive_suppliers() -> Res<()> {
        let inputs = [
            ("one", "spec fn value(a: nat) -> nat { a }", "define spec_value (v_a:num) = v_a;"),
            ("two", "proof fn first_step(a: nat) ensures value(a) == a {}", "note u1 spec_value_def"),
            ("unused", "proof fn different(value: nat) ensures value == value {}", "theorem lemma_different: !v_value. v_value = v_value"),
            ("three", "proof fn last(a: nat) ensures a == a { first_step(a); }", "note c1 lemma_first_step"),
        ];
        let files = inputs.iter().map(|&(key, text, _)| Ok((key.into(), key.into(), crate::syntax::parse(text)?))).collect::<Res<Vec<File>>>()?;
        let text = inputs.map(|(_, _, t)| t.to_owned());
        let full = imports(&files, &text, &[0, 1, 2, 3]);
        assert_eq!(full.paths, [vec![], vec![0], vec![], vec![0, 1]]);
        assert_eq!(full.levels, [vec![0, 2], vec![1], vec![3]]);
        let selected = imports(&files, &text, &[0, 1, 3]);
        assert_eq!(selected.paths, [vec![], vec![0], vec![0, 1]]);
        Ok(())
    }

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
