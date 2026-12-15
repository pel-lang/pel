use super::{config, unit_name};
use crate::{digest, evidence, syntax, Res};
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::sync::Arc;

pub(super) const SCHEMA: &str = "pel-edit-snapshot-1";
type Hash = [u8; 32];
type Tree = Option<Arc<Node>>;

fn hash(parts: &[&[u8]]) -> Hash {
    let mut h = digest::Hash::new();
    for part in parts {
        h.field(part);
    }
    h.finish()
}

fn bit(key: &Hash, index: u8) -> usize {
    ((key[usize::from(index / 8)] >> (7 - index % 8)) & 1) as usize
}

fn first_difference(a: &Hash, b: &Hash) -> Option<u8> {
    a.iter()
        .zip(b)
        .enumerate()
        .find_map(|(i, (x, y))| (x != y).then(|| i as u8 * 8 + (x ^ y).leading_zeros() as u8))
}

enum Kind {
    File(String),
    Branch(u8, [Arc<Node>; 2]),
}

struct Node {
    sample: Hash,
    id: Hash,
    kind: Kind,
}

fn branch(index: u8, left: Arc<Node>, right: Arc<Node>) -> Arc<Node> {
    Arc::new(Node {
        sample: left.sample,
        id: hash(&[b"node", &[index], &left.id, &right.id]),
        kind: Kind::Branch(index, [left, right]),
    })
}

fn update(root: &Tree, name: &str, contents: Option<&[u8]>) -> Res<Tree> {
    let key = digest::sha256(name.as_bytes());
    let leaf = contents.map(|text| {
        Arc::new(Node {
            sample: key,
            id: hash(&[b"file", name.as_bytes(), text]),
            kind: Kind::File(name.into()),
        })
    });
    let Some(mut node) = root.as_ref() else {
        return leaf
            .map(Some)
            .ok_or_else(|| format!("missing input {name}"));
    };
    let mut stack = Vec::new();
    let mut child = loop {
        match (&node.kind, first_difference(&node.sample, &key)) {
            (Kind::Branch(level, children), diff) if diff.is_none_or(|i| i >= *level) => {
                let side = bit(&key, *level);
                stack.push((*level, side, &children[1 - side]));
                node = &children[side];
            }
            (_, Some(level)) => {
                let other = leaf.ok_or_else(|| format!("missing input {name}"))?;
                break Some(if bit(&key, level) == 0 {
                    branch(level, other, node.clone())
                } else {
                    branch(level, node.clone(), other)
                });
            }
            (Kind::File(existing), None) if existing == name => break leaf,
            _ => return Err("snapshot key collision".into()),
        }
    };
    while let Some((level, side, sibling)) = stack.pop() {
        child = Some(match child {
            Some(value) if side == 0 => branch(level, value, sibling.clone()),
            Some(value) => branch(level, sibling.clone(), value),
            None => sibling.clone(),
        });
    }
    Ok(child)
}

fn identity(tree: &Tree) -> String {
    let value = tree.as_ref().map_or(&[][..], |node| &node.id[..]);
    digest::hex(&hash(&[SCHEMA.as_bytes(), value]))
}

fn validate(key: &str, value: Option<&str>) -> Res<()> {
    if !evidence::source_name(key)
        || !key
            .rsplit_once('.')
            .is_some_and(|(name, _)| unit_name(name))
    {
        return Err(format!("unsupported snapshot input {key}"));
    }
    if key.ends_with(".pel") || key.ends_with(".peli") {
        if let Some(text) = value.filter(|s| s.contains('"')) {
            if !syntax::given_files(text).is_empty() {
                return Err("external proofs need a disk edit session".into());
            }
        }
    }
    Ok(())
}

fn decode(text: &str) -> Res<String> {
    fn digit(n: u8) -> Res<u8> {
        match n {
            b'0'..=b'9' => Ok(n - b'0'),
            b'a'..=b'f' => Ok(n - b'a' + 10),
            _ => Err("expected lowercase hexadecimal source bytes".into()),
        }
    }
    if !text.len().is_multiple_of(2) {
        return Err("truncated source bytes".into());
    }
    let data = text
        .as_bytes()
        .chunks_exact(2)
        .map(|b| Ok(digit(b[0])? * 16 + digit(b[1])?))
        .collect::<Res<Vec<_>>>()?;
    String::from_utf8(data).map_err(|e| e.to_string())
}

pub(super) struct Snapshot {
    pub(super) project: syntax::inputs::Project,
    tree: Tree,
    pub(super) id: String,
}

impl Snapshot {
    pub(super) fn open(original: &Path, private: &Path) -> Res<Self> {
        if std::env::var_os("PEL_APPROVED").is_some() {
            return Err("approval requires a disk edit session".into());
        }
        fs::create_dir(private).map_err(|e| e.to_string())?;
        let mut tree = None;
        let mut project = syntax::inputs::Project::default();
        for (name, text) in super::super::STD {
            project.update(name, Some((format!("std/{name}"), text)));
        }
        if let Some(data) = config(original)? {
            std::str::from_utf8(&data).map_err(|e| e.to_string())?;
            tree = update(&tree, "pel.toml", Some(&data))?;
            fs::write(private.join("pel.toml"), data).map_err(|e| e.to_string())?;
        }
        for entry in fs::read_dir(original).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let name = path
                .file_name()
                .and_then(|n| n.to_str())
                .ok_or("invalid project filename")?;
            if [crate::approve::LOCK, crate::approve::TEXT, "main.law"].contains(&name)
                || name.ends_with(".labels")
            {
                return Err(format!("{name} requires a disk edit session"));
            }
            if evidence::source_name(name) {
                let text =
                    fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
                validate(name, Some(&text))?;
                tree = update(&tree, name, Some(text.as_bytes()))?;
                project.update(name, Some((name.into(), &text)));
            }
        }
        Ok(Self {
            project,
            id: identity(&tree),
            tree,
        })
    }

    pub(super) fn apply(&mut self, request: &str) -> Res<crate::syntax::inputs::Changes> {
        let mut fields = request.split('\t');
        let parent = fields.next().ok_or("missing snapshot parent")?;
        let expected = fields.next().ok_or("missing snapshot identity")?;
        if parent != self.id {
            return Err("snapshot parent changed".into());
        }
        let mut tree = self.tree.clone();
        let mut changes = Vec::new();
        let mut seen = HashSet::new();
        while let Some(key) = fields.next() {
            if !seen.insert(key) {
                return Err(format!("duplicate snapshot input {key}"));
            }
            let value = match fields.next().ok_or("missing source bytes")? {
                "-" => None,
                text => Some(decode(text)?),
            };
            validate(key, value.as_deref())?;
            tree = update(&tree, key, value.as_ref().map(|s| s.as_bytes()))?;
            changes.push((key, value));
        }
        if identity(&tree) != expected {
            return Err("snapshot digest mismatch".into());
        }
        let mut affected = crate::syntax::inputs::Changes::default();
        if expected == self.id {
            return Ok(affected);
        }
        for (key, value) in changes {
            let data = value
                .as_deref()
                .map(|text| (key.to_owned(), text))
                .or_else(|| {
                    super::super::STD
                        .iter()
                        .find(|(name, _)| *name == key)
                        .map(|(_, text)| (format!("std/{key}"), *text))
                });
            self.project.revise(key, data, Some(&mut affected));
        }
        self.tree = tree;
        self.id = expected.into();
        Ok(affected)
    }

    pub(super) fn check_config(&self, dir: &Path, saved: &Option<Vec<u8>>) -> Res<()> {
        if &config(dir)? != saved {
            return Err("snapshot configuration changed".into());
        }
        for item in fs::read_dir(dir).map_err(|e| e.to_string())? {
            if item.map_err(|e| e.to_string())?.file_name() != "pel.toml" {
                return Err("unexpected file in snapshot workspace".into());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn blank() -> Snapshot {
        Snapshot {
            project: Default::default(),
            tree: None,
            id: identity(&None),
        }
    }

    #[test]
    fn stable_digest_including_empty_files_and_configuration() {
        let empty = "fa3259bea4364ed858ecd4e3c5fa06ec9aa0bb082a7cd5304b7d5d09247316bb";
        let single = "2fcfd75808471874544f947050b047f75a2b7cb3d37e98191af157e9780e8bbe";
        let many = "61da9f4ad1050cfc459d74b7a0bb22e24ded3fb867996e98cc415be2208c9aea";
        let mut tree = None;
        assert_eq!(identity(&tree), empty);
        tree = update(&tree, "main.pel", Some(b"abc")).unwrap();
        let old = tree.clone();
        for (key, data) in [("a.pel", ""), ("z.peli", "q"), ("pel.toml", "x")] {
            tree = update(&tree, key, Some(data.as_bytes())).unwrap();
        }
        assert_eq!(identity(&tree), many);
        assert_eq!(identity(&old), single);
        for key in ["z.peli", "pel.toml", "a.pel"] {
            tree = update(&tree, key, None).unwrap();
        }
        assert_eq!(identity(&tree), single);
        tree = update(&tree, "main.pel", None).unwrap();
        assert_eq!(identity(&tree), empty);
    }

    #[test]
    fn stale_or_malformed_edits_are_atomic() {
        let mut s = blank();
        let old = s.id.clone();
        let main = identity(&update(&None, "main.pel", Some(b"abc")).unwrap());
        let good = format!("{old}\t{main}\tmain.pel\t616263");
        for bad in [
            format!("{good}\tmain.pel\t616263"),
            format!("{good}\ta.pel\tfff"),
            format!("{good}\ta.pel\tzz"),
            format!("{good}\ta.pel\tff"),
            format!("{good}\ta.pel\t-"),
            format!("{good}\ta.pel"),
            format!("{good}\t../x.pel\t"),
            format!("{good}\tpel.toml\t"),
            format!("{good}\tmain.law\t"),
            format!("{good}\tbad.labels\t"),
            format!("{old}\t{main}\tmain.pel\t616264"),
            format!("{main}\t{main}"),
        ] {
            assert!(s.apply(&bad).is_err(), "{bad}");
            assert_eq!(s.id, old);
            assert!(!s.project.has_main());
        }
        s.apply(&good).unwrap();
        assert_eq!(s.id, main);
        assert!(s.apply(&good).is_err());
        assert_eq!(s.project.sources(Some("main"))["main.pel"].1, "abc");
        s.apply(&format!("{main}\t{old}\tmain.pel\t-")).unwrap();
        assert!(!s.project.has_main());
        assert_eq!(s.id, old);
        assert!(validate("a.pel", Some("fn a() = \"bytes\" by \"external\"")).is_err());
    }

    #[test]
    fn point_update_preserves_the_other_subtree() {
        let mut first = None;
        for i in 0..257 {
            first = update(&first, &format!("item_{i}.pel"), Some(b"old")).unwrap();
        }
        let mut second = None;
        for i in (0..257).rev() {
            second = update(&second, &format!("item_{i}.pel"), Some(b"old")).unwrap();
        }
        assert_eq!(identity(&first), identity(&second));
        let changed = update(&first, "item_100.pel", Some(b"new")).unwrap();
        assert_ne!(identity(&first), identity(&changed));
        let Kind::Branch(level, before) = &first.as_ref().unwrap().kind else {
            panic!()
        };
        let Kind::Branch(_, after) = &changed.as_ref().unwrap().kind else {
            panic!()
        };
        let side = bit(&digest::sha256(b"item_100.pel"), *level);
        assert!(Arc::ptr_eq(&before[1 - side], &after[1 - side]));
        assert!(!Arc::ptr_eq(&before[side], &after[side]));
    }
}
