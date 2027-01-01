use std::collections::{BTreeSet, HashMap};

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|word| !word.is_empty())
}

pub(in crate::flow) fn execution_vectors(steps: &mut String) -> Result<(), String> {
    execution_imports(steps, super::vector::RULES, "lane_")
}

pub(in crate::flow) fn execution_imports(
    steps: &mut String,
    definitions: &str,
    prefix: &str,
) -> Result<(), String> {
    let mut needed = words(steps)
        .filter(|word| word.starts_with(prefix))
        .collect::<BTreeSet<_>>();
    let mut selected = Vec::new();
    for line in definitions.split_inclusive('\n').rev() {
        let Some((name, body)) = line.strip_prefix("define ").and_then(|s| s.split_once(' '))
        else {
            continue;
        };
        if needed.remove(name) {
            needed.extend(words(body));
            selected.push(line);
        }
    }
    if let Some(name) = needed.iter().find(|name| name.starts_with(prefix)) {
        return Err(format!("no execution definition is available for '{name}'"));
    }
    selected.reverse();
    steps.insert_str(0, &selected.concat());
    Ok(())
}

pub(super) fn local_definitions(out: &mut String, steps: &str) {
    let known = steps
        .split_inclusive('\n')
        .take_while(|line| line.starts_with("define "))
        .collect::<BTreeSet<_>>();
    if !known.is_empty() {
        *out = out
            .split_inclusive('\n')
            .filter(|line| !known.contains(line))
            .collect();
    }
}

fn declarations(text: &str) -> Option<Vec<(Option<&str>, &str)>> {
    let mut result = Vec::new();
    let mut start = 0;
    let mut name = None;
    let mut end = 0;
    for line in text.split_inclusive('\n') {
        if let Some(head) = line.strip_prefix("theorem ") {
            let (id, _) = head.split_once(':')?;
            if name.is_some() || words(id).next() != Some(id) {
                return None;
            }
            result.push((None, &text[start..end]));
            name = Some(id);
            start = end;
        }
        end += line.len();
        if line.split_whitespace().next_back() == Some("qed") {
            result.push((Some(name.take()?), &text[start..end]));
            start = end;
        }
    }
    result.push((None, &text[start..]));
    name.is_none().then_some(result)
}

pub(super) fn imports<'a>(libraries: &[&str], roots: impl IntoIterator<Item = &'a str>) -> String {
    let mut known = HashMap::new();
    let mut blocks = Vec::new();
    for text in libraries {
        let Some(parts) = declarations(text) else {
            return libraries.concat();
        };
        for (name, fragment) in parts {
            if let Some(name) = name {
                if known.insert(name, false).is_some() {
                    return libraries.concat();
                }
            }
            blocks.push((name, fragment));
        }
    }
    let mark = |text: &str, known: &mut HashMap<&str, bool>| {
        for word in words(text) {
            if let Some(wanted) = known.get_mut(word) {
                *wanted = true;
            }
        }
    };
    for root in roots {
        mark(root, &mut known);
    }
    let mut selected = Vec::new();
    for (name, text) in blocks.into_iter().rev() {
        if name.is_none_or(|name| known[name]) {
            mark(text, &mut known);
            selected.push(text);
        }
    }
    selected.reverse();
    selected.concat()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn execution_imports_only_the_reachable_vector_definitions() {
        use crate::flow::{behavior, compile, Goal};
        let source = "fn pair(a: &[u8], b: &[u8]) -> usize
            requires a.len() >= 16, b.len() >= 16
        {
            let v = a.read_u32x4(0).wrapping_add(b.read_u32x4(0));
            return v[2];
        }";
        let pinned = behavior(source).unwrap();
        let unit = compile(source, Goal::Execution).unwrap();
        assert_eq!(unit.reference, pinned.reference);
        assert_eq!(unit.demands, pinned.demands);
        assert_eq!(unit.image, compile(source, Goal::Image).unwrap().image);
        let (before, _) = pinned
            .reference
            .split_once("inductive follow [rules]:")
            .unwrap();
        let names = before
            .lines()
            .map(|line| line.split_whitespace().nth(1).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            names,
            ["vbyte", "vnum", "vlane", "lane_at", "vput", "lane_two", "lane_add"]
        );
        assert!(before.lines().all(|line| !unit.candidate.contains(line)));
        assert!(unit.candidate.contains("theorem vbyte_small:"));
        assert!(unit.candidate.contains("theorem step_add4:"));
        assert!(!unit.candidate.contains("theorem step_add_mul:"));
    }

    #[test]
    fn vector_references_require_whole_local_names() {
        let mut scalar = "inductive follow [rules]: spec_lane_look;\n".to_string();
        execution_vectors(&mut scalar).unwrap();
        assert_eq!(scalar, "inductive follow [rules]: spec_lane_look;\n");
        let mut late = "inductive follow [rules]: lane_look;\n".to_string();
        execution_vectors(&mut late).unwrap();
        assert!(late.contains("define lane_look "));
        assert!(late.contains("define vbyte "));
        assert!(!late.contains("theorem "));
        assert!(!late.contains("define lane_at "));
        let mut unknown = "inductive follow [rules]: lane_missing;\n".to_string();
        assert!(execution_vectors(&mut unknown).is_err());
    }

    #[test]
    fn definitions_and_transitive_imports_keep_their_order() {
        let earlier =
            "theorem first: A\nproof x qed\ndefine count = 0;\ntheorem other: B\nproof y qed\n";
        let later = "theorem second: C\nproof apply first qed\ntheorem last: D\nproof z qed\n";
        let scripts = [earlier, later];
        assert_eq!(
            imports(&scripts, ["unrelated", "use second, last_word"]),
            "theorem first: A\nproof x qed\ndefine count = 0;\ntheorem second: C\nproof apply first qed\n"
        );
        assert_eq!(imports(&scripts, ["first2"]), "define count = 0;\n");
        assert_eq!(imports(&scripts, scripts), scripts.concat());
        assert_eq!(imports(&[earlier, earlier], ["x"]), earlier.repeat(2));
        assert_eq!(imports(&["theorem first: A"], ["x"]), "theorem first: A");
    }

    #[test]
    fn bundled_theories_are_indexed_in_full() {
        for text in [
            super::super::FOREIGN,
            super::super::BATCHES,
            super::super::DIGITS,
            super::super::BITS,
            super::super::WORDS,
            super::super::PRODUCTS,
            super::super::ADDRESSES,
            super::super::vector::RULES,
            super::super::reduction::RULES,
            super::super::reduction::PACKED,
            super::super::reduction::marks::RULES,
            super::super::reduction::score::RULES[0],
            super::super::reduction::score::RULES[1],
            super::super::reduction::score::RULES[2],
            super::super::foreign::vector::RULES,
            include_str!("../../../proof/ratios.thy"),
        ] {
            let decls = declarations(text).unwrap();
            let count = decls.iter().filter(|(name, _)| name.is_some()).count();
            assert_eq!(count, text.matches("theorem ").count());
            assert!(count > 0);
            assert_eq!(imports(&[text], [text]), text);
            assert!(!imports(&[text], [""]).contains("theorem "));
        }
    }
}
