use super::{lex, Tok};
use std::collections::{HashMap, HashSet};
use std::path::Path;

#[derive(Default)]
struct File {
    text: String,
    names: HashSet<String>,
    literals: Vec<String>,
    uses: HashSet<String>,
    shared: bool,
    external: bool,
}

impl File {
    fn scan(text: &str) -> Self {
        let mut file = Self {
            text: text.to_string(),
            ..Default::default()
        };
        let Ok(tokens) = lex(text) else {
            file.shared = true;
            file.external = true;
            return file;
        };
        let mut declaration = false;
        let mut literal = false;
        let mut variant = false;
        let mut within_type = false;
        let mut depth = 0;
        for (token, _) in tokens {
            match token {
                Tok::Id(word) => {
                    if declaration || variant {
                        if literal && !variant {
                            if !file.names.contains(&word) {
                                file.literals.push(word.clone());
                            }
                        } else {
                            file.literals.retain(|name| name != &word);
                        }
                        file.names.insert(word.clone());
                        variant = false;
                    }
                    literal = word == "const";
                    declaration = literal || matches!(word.as_str(), "fn" | "type");
                    within_type |= word == "type";
                    file.shared |= matches!(word.as_str(), "layout" | "struct" | "enum");
                    if word == "read" {
                        file.uses.insert("stdin_read".into());
                    }
                    if word == "stdout" {
                        file.uses.insert("stdout_write".into());
                    }
                    if word == "stderr" {
                        file.uses.insert("stderr_write".into());
                    }
                    file.uses.insert(word);
                }
                Tok::Str(_) => file.external = true,
                Tok::Sym("{") if within_type => {
                    variant = true;
                    depth = 1;
                }
                Tok::Sym("}") if within_type => {
                    depth = 0;
                    within_type = false;
                    variant = false;
                }
                Tok::Sym("(" | "<") if depth > 0 => depth += 1,
                Tok::Sym(")" | ">") if depth > 1 => depth -= 1,
                Tok::Sym(",") if depth == 1 => variant = true,
                _ => {}
            }
        }
        file
    }
}

#[derive(Default)]
pub(crate) struct Index {
    files: HashMap<String, File>,
}

fn module(name: &str) -> &str {
    name.rsplit_once('.').map_or(name, |(stem, _)| stem)
}

impl Index {
    pub(crate) fn select(
        &mut self,
        root: &Path,
        name: &str,
        sources: &mut HashMap<String, (String, String)>,
    ) {
        self.files.retain(|k, _| sources.contains_key(k));
        for (key, (_, text)) in sources.iter() {
            if self.files.get(key).is_none_or(|f| f.text != *text) {
                self.files.insert(key.clone(), File::scan(text));
            }
        }
        let roots = vec![super::instance::template(name)];
        let opaque = |base: &str| root.join(format!("{base}.labels")).try_exists().unwrap_or(true);
        if let Some(reached) = self.reachable(roots, opaque, |_, _| false) {
            sources.retain(|key, _| reached.contains(super::instance::template(module(key))));
        }
    }

    fn reachable<'a>(
        &'a self,
        mut todo: Vec<&'a str>,
        opaque: impl Fn(&str) -> bool,
        independent: impl Fn(&str, &str) -> bool,
    ) -> Option<HashSet<&'a str>> {
        let mut providers = HashMap::<&str, Vec<&str>>::new();
        let mut members = HashMap::<&str, Vec<(&str, &File)>>::new();
        for (key, f) in &self.files {
            let base = module(key);
            if f.shared {
                todo.push(base);
            }
            members
                .entry(super::instance::template(base))
                .or_default()
                .push((key, f));
            if key.ends_with(".pel") {
                providers.entry(base).or_default().push(base);
            } else if key.ends_with(".peli") && !self.files.contains_key(&format!("{base}.pel")) {
                for id in &f.names {
                    providers.entry(id).or_default().push(base);
                }
            }
        }
        let mut reached = HashSet::new();
        while let Some(base) = todo.pop() {
            let base = super::instance::template(base);
            if !reached.insert(base) {
                continue;
            }
            if opaque(base) {
                return None;
            }
            for (key, f) in members.get(base).into_iter().flatten() {
                if f.external && !independent(key, &f.text) {
                    return None;
                }
                for word in &f.uses {
                    if let Some(found) = providers.get(word.as_str()) {
                        todo.extend(found);
                    }
                }
            }
        }
        Some(reached)
    }
}

pub(crate) fn unused_standard(
    sources: &crate::evidence::Sources,
    prelude: &str,
    proofs: &str,
    independent: impl Fn(&str, &str) -> bool,
) -> Vec<String> {
    let mut index = Index::default();
    let mut roots = Vec::new();
    let mut optional = Vec::new();
    for (key, (path, text)) in sources {
        let base = module(key);
        let file = File::scan(text);
        if path.strip_prefix("std/") != Some(key.as_str()) || key == prelude {
            roots.push(base);
        } else if key.ends_with(".peli") && !sources.contains_key(&format!("{base}.pel")) {
            if !proofs.is_empty() && (file.uses.contains("type") || file.names.iter().any(|name| {
                proofs.contains(&format!("spec_{name}")) || proofs.contains(&format!("lemma_{name}"))
            })) {
                roots.push(base);
            }
            optional.push(base);
        }
        index.files.insert(key.clone(), file);
    }
    let Some(reached) = index.reachable(roots, |_| false, |key, text| independent(&sources[key].0, text)) else {
        return Vec::new();
    };
    let mut unused: Vec<_> = optional
        .into_iter()
        .filter(|base| !reached.contains(base))
        .map(str::to_owned)
        .collect();
    unused.sort();
    unused
}

#[derive(Default)]
pub(crate) struct Changes {
    files: HashSet<String>,
    modules: HashSet<String>,
    providers: HashSet<String>,
    shared: bool,
}

#[derive(Default)]
pub(crate) struct Dependencies {
    modules: HashSet<String>,
    references: HashSet<String>,
}

impl Dependencies {
    pub(crate) fn unchanged(&self, changes: &Changes) -> bool {
        !changes.shared
            && self.modules.is_disjoint(&changes.modules)
            && self.references.is_disjoint(&changes.providers)
    }

    pub(crate) fn weight(&self) -> usize {
        self.modules
            .iter()
            .chain(&self.references)
            .map(|s| s.len() + 64)
            .sum()
    }
}

#[derive(Default)]
pub(crate) struct Project {
    files: HashMap<String, (String, File)>,
    providers: HashMap<String, HashSet<String>>,
    members: HashMap<String, HashSet<String>>,
    shared: HashSet<String>,
}

impl Project {
    fn visible(&self, key: &str) -> bool {
        let Some((path, _)) = self.files.get(key) else {
            return false;
        };
        if path.strip_prefix("std/") != Some(key) {
            return true;
        }
        let other = if let Some(base) = key.strip_suffix(".peli") {
            format!("{base}.pel")
        } else if key.ends_with(".pel") {
            format!("{key}i")
        } else {
            return true;
        };
        self.files.get(&other).is_none_or(|(path, _)| path.starts_with("std/"))
    }

    fn names(&self, base: &str) -> Vec<String> {
        if self.visible(&format!("{base}.pel")) {
            return vec![base.to_owned()];
        }
        self.files
            .get(&format!("{base}.peli"))
            .map(|(_, f)| f.names.iter().cloned().collect())
            .unwrap_or_default()
    }

    pub(crate) fn update(&mut self, key: &str, value: Option<(String, &str)>) {
        self.revise(key, value, None)
    }

    pub(crate) fn revise(
        &mut self,
        key: &str,
        value: Option<(String, &str)>,
        mut changes: Option<&mut Changes>,
    ) {
        let base = module(key);
        let owner = super::instance::template(base);
        let before = self.names(base);
        if let Some(changes) = changes.as_deref_mut() {
            changes.files.insert(key.into());
            changes.modules.insert(owner.into());
            changes.shared |= key == "main.pel" || self.shared.contains(key);
            changes.providers.extend(before.iter().cloned());
        }
        for name in before {
            if let Some(found) = self.providers.get_mut(&name) {
                found.remove(base);
                if found.is_empty() {
                    self.providers.remove(&name);
                }
            }
        }
        self.shared.remove(key);
        if let Some((path, text)) = value {
            let item = File::scan(text);
            if item.shared {
                self.shared.insert(key.into());
            }
            self.members
                .entry(owner.into())
                .or_default()
                .insert(key.into());
            self.files.insert(key.into(), (path, item));
        } else {
            self.files.remove(key);
            if let Some(files) = self.members.get_mut(owner) {
                files.remove(key);
                if files.is_empty() {
                    self.members.remove(owner);
                }
            }
        }
        let after = self.names(base);
        if let Some(changes) = changes {
            changes.shared |= self.shared.contains(key);
            changes.providers.extend(after.iter().cloned());
        }
        for name in after {
            self.providers.entry(name).or_default().insert(base.into());
        }
    }

    pub(crate) fn has_main(&self) -> bool {
        self.files.contains_key("main.pel")
    }

    #[cfg(test)]
    pub(crate) fn sources(&self, name: Option<&str>) -> crate::evidence::Sources {
        self.select(name).0
    }

    pub(crate) fn select(
        &self,
        name: Option<&str>,
    ) -> (crate::evidence::Sources, Option<Dependencies>) {
        let copy = |key: &String| {
            let (path, file) = &self.files[key];
            (key.clone(), (path.clone(), file.text.clone()))
        };
        let all = || self.files.keys().filter(|key| self.visible(key)).map(copy).collect();
        let Some(name) = name else {
            return (all(), None);
        };
        let mut links = Dependencies::default();
        let mut todo = vec![super::instance::template(name)];
        todo.extend(self.shared.iter().map(|key| module(key)));
        let mut selected = HashSet::new();
        let mut reached = HashSet::new();
        while let Some(base) = todo.pop() {
            if !reached.insert(base) {
                continue;
            }
            links.modules.insert(super::instance::template(base).into());
            for key in self
                .members
                .get(super::instance::template(base))
                .into_iter()
                .flatten()
            {
                if !self.visible(key) || !selected.insert(key) {
                    continue;
                }
                let (_, file) = &self.files[key];
                if file.external {
                    return (all(), None);
                }
                for word in &file.uses {
                    links.references.insert(word.clone());
                    if let Some(found) = self.providers.get(word) {
                        todo.extend(found.iter().map(String::as_str));
                    }
                }
            }
        }
        (
            selected.into_iter().map(copy).collect(),
            (links.weight() <= 1 << 20).then_some(links),
        )
    }
}

pub(crate) struct Boundary {
    pub(crate) frames: Vec<String>,
    target: String,
    key: String,
    keys: Vec<String>,
    providers: HashSet<String>,
    ordered: Vec<String>,
    calls: Vec<String>,
}

impl Boundary {
    pub(crate) fn preserved(&self, changes: &Changes) -> bool {
        changes.files.iter().all(|file| *file == self.key)
    }

    pub(crate) fn sources(
        &self,
        project: &Project,
        target: &str,
    ) -> Option<crate::evidence::Sources> {
        if self.target != target || self.providers != project.resolved(&self.key)? {
            return None;
        }
        self.keys
            .iter()
            .map(|key| {
                let (path, file) = project.files.get(key)?;
                Some((key.clone(), (path.clone(), file.text.clone())))
            })
            .collect()
    }

    pub(crate) fn imports(&self, name: &str, calls: &[String]) -> crate::Res<&[String]> {
        if self.target != name {
            return Ok(&[]);
        }
        if self.calls != calls {
            return Err("call graph changed during local checking".into());
        }
        Ok(&self.ordered)
    }
}

impl File {
    fn ordinary(&self, base: &str, interface: bool) -> bool {
        !self.shared
            && !self.external
            && self.names.len() == 1
            && self.names.contains(base)
            && super::instance::template(base) == base
            && self.uses.contains("fn")
            && (interface || !self.uses.contains("trust"))
            && ![
                "i8", "i16", "i32", "f64", "type", "const", "lemma", "spec", "opaque", "ghost", "import",
                "reads",
            ]
            .iter()
            .any(|word| self.uses.contains(*word))
    }
}

impl Project {
    fn resolved(&self, key: &str) -> Option<HashSet<String>> {
        let file = &self.files.get(key)?.1;
        if !file.ordinary(module(key), false) {
            return None;
        }
        Some(
            file.uses
                .iter()
                .flat_map(|word| self.providers.get(word).into_iter().flatten())
                .cloned()
                .collect(),
        )
    }

    pub(crate) fn declarations(&self, files: &[&String]) -> bool {
        files.iter().all(|key| self.files.get(*key).is_some_and(|(_, file)| {
            !file.shared && !file.external && !file.uses.iter().any(|w| {
                matches!(w.as_str(), "i8" | "i16" | "i32" | "import") || w.starts_with("f64")
            })
        }))
    }

    pub(crate) fn proof_modules(
        &self,
        order: &[String],
        declarations: &[&String],
    ) -> Option<HashSet<String>> {
        if order.is_empty() || !self.shared.is_empty() || !self.declarations(declarations) {
            return None;
        }
        let mut todo = Vec::new();
        for name in order {
            let body = &self.files.get(&format!("{name}.pel"))?.1;
            if !body.ordinary(name, false) {
                return None;
            }
            todo.push(body);
            if let Some((_, face)) = self.files.get(&format!("{name}.peli")) {
                if !face.ordinary(name, true) {
                    return None;
                }
                todo.push(face);
            }
        }
        let mut reached = HashSet::new();
        while let Some(file) = todo.pop() {
            for word in &file.uses {
                for base in self.providers.get(word).into_iter().flatten() {
                    if self.visible(&format!("{base}.pel")) || reached.contains(base) {
                        continue;
                    }
                    let key = format!("{base}.peli");
                    if declarations.binary_search(&&key).is_err() {
                        return None;
                    }
                    let provider = &self.files.get(&key)?.1;
                    if !provider.literals.contains(word) {
                        reached.insert(base.clone());
                        todo.push(provider);
                    }
                }
            }
        }
        (reached.len() < declarations.len()).then_some(reached)
    }

    pub(crate) fn boundary(
        &self,
        selected: &crate::evidence::Sources,
        order: &[String],
    ) -> Option<Boundary> {
        let (name, imports) = order.split_last()?;
        let key = format!("{name}.pel");
        let providers = self.resolved(&key)?;
        let mut keys = Vec::new();
        let mut count = 0;
        let mut bytes = 0;
        let keep: HashSet<_> = order.iter().map(String::as_str).collect();
        for file in selected.keys() {
            if let Some(base) = file.strip_suffix(".pel") {
                if !self.files.get(file)?.1.ordinary(base, false) {
                    return None;
                }
                if !keep.contains(base) {
                    continue;
                }
                count += 1;
            } else {
                let base = module(file);
                if selected.contains_key(&format!("{base}.pel")) {
                    if file.ends_with(".peli") && !self.files.get(file)?.1.ordinary(base, true) {
                        return None;
                    }
                    if !keep.contains(base) {
                        continue;
                    }
                }
            }
            bytes += file.len() + 64;
            if bytes > 1 << 20 {
                return None;
            }
            keys.push(file.clone());
        }
        if count != order.len() || keys.len() == selected.len() {
            return None;
        }
        let mut calls = imports.to_vec();
        calls.sort();
        Some(Boundary {
            frames: vec![],
            target: name.clone(),
            key,
            keys,
            providers,
            ordered: imports.to_vec(),
            calls,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_imports_stop_at_callee_bodies_and_follow_declarations() {
        let mut project = Project::default();
        for (file, text) in [
            ("call.pel", "pub fn call() { return f(); }"),
            ("f.pel", "pub fn f() { return g(); }"),
            ("f.peli", "pub fn f() ensures valid(NONE)"),
            ("g.pel", "pub fn g() { return private(); }"),
            ("lemma.peli", "spec fn valid(x: nat) -> bool { x == End }"),
            ("data.peli", "spec type Data { Start(nat), End }"),
            ("consts.peli", "const NONE: usize = 5; spec fn upper() -> nat { NONE }"),
            ("other.peli", "spec fn private() -> nat { 1 }"),
        ] {
            project.update(file, Some((file.into(), text)));
        }
        let order = ["f".into(), "call".into()];
        let files = ["consts.peli", "data.peli", "lemma.peli", "other.peli"].map(str::to_owned);
        let keys = files.iter().collect::<Vec<_>>();
        let required = project.proof_modules(&order, &keys).unwrap();
        assert_eq!(required, HashSet::from(["lemma".into(), "data".into()]));
        assert!(project.proof_modules(&order, &keys[1..]).is_none());
        let mut change = |path: &str, text| {
            project.update(path, Some((path.into(), text)));
            project.proof_modules(&order, &keys)
        };
        assert_eq!(change("other.peli", "spec fn valid(x: nat) -> bool { true }").unwrap().len(), 3);
        assert_eq!(change("other.peli", "spec fn private() -> nat { 1 }"), Some(required));
        assert_eq!(change("call.pel", "pub fn call() { return private(); }").unwrap().len(), 3);
        assert!(change("call.pel", "pub fn call() { return private() + upper(); }").is_none());
        assert!(change("call.pel", "trust fn call()").is_none());
        assert!(change("call.pel", "pub fn call() { read(\"path\"); }").is_none());
        assert_eq!(change("call.pel", "pub fn call() { return f(); }").unwrap().len(), 2);
        assert!(change("other.peli", "struct Pair { x: u8, y: u8 }").is_none());
    }

    fn chain() -> Project {
        let mut project = Project::default();
        for (key, data) in [
            ("main.pel", "pub fn main() { return left(right(N)); }"),
            ("left.pel", "pub fn left(x: usize) { return middle(x); }"),
            ("right.pel", "pub fn right(x: usize) { return middle(x); }"),
            ("middle.pel", "pub fn middle(x: usize) { return x; }"),
            ("vocab.peli", "const N: usize = 1;"),
            ("other.pel", "pub fn other() { return 1; }"),
        ] {
            project.update(key, Some((key.into(), data)));
        }
        project
    }

    fn boundary(p: &Project) -> Option<Boundary> {
        p.boundary(
            &p.sources(Some("main")),
            &["right".into(), "left".into(), "main".into()],
        )
    }

    #[test]
    fn standard_vocabulary_includes_implicit_calls_literals_and_proof_steps() {
        let mut files: crate::evidence::Sources = [
            ("base.peli", "spec fn base(x: nat) -> nat { x }"),
            ("stdout_write.pel", "pub fn stdout_write() { return 0; }"),
            ("stdout_write.peli", "pub fn stdout_write() requires fits(MAX);"),
            ("limits.peli", "const MAX: usize = 15;"),
            ("fits.peli", "spec fn fits(n: nat) -> bool { n <= 15 }"),
            ("bounds.peli", "proof fn below() ensures true {}"),
            ("extra.peli", "spec fn extra() -> bool { true }"),
        ]
        .into_iter()
        .map(|(name, text)| (name.into(), (format!("std/{name}"), text.into())))
        .collect();
        files.insert("main.pel".into(), ("main.pel".into(), "pub fn main() { stdout(); }".into()));
        files.insert("main.steps".into(), ("main.steps".into(), "at 1 open below()".into()));
        let unused = |sources: &crate::evidence::Sources| unused_standard(sources, "base.peli", "", |_, _| false);
        assert_eq!(unused(&files), ["extra"]);
        files.remove("main.steps");
        files.get_mut("main.pel").unwrap().1 = "pub fn main() { return 0; }".into();
        assert_eq!(unused(&files), ["bounds", "extra", "fits", "limits"]);
        files.get_mut("main.pel").unwrap().1 = "pub fn main() = \"external.thy\";".into();
        assert!(unused(&files).is_empty());
    }

    #[test]
    fn standard_vocabulary_changes_invalidate_reused_declarations() {
        let mut project = chain();
        project.update("vocab.peli", Some(("std/vocab.peli".into(), "const N: usize = 1;")));
        let cached = boundary(&project).unwrap();
        let (before, links) = project.select(Some("main"));
        let mut disk = Index::default();
        let mut full = project.sources(None);
        assert!(unused_standard(&full, "base.peli", "", |_, _| false).is_empty());
        disk.select(Path::new("unused-project"), "main", &mut full);
        assert_eq!(full, before);
        assert!(before.contains_key("vocab.peli"));
        let mut changes = Changes::default();
        project.revise(
            "main.pel",
            Some(("main.pel".into(), "pub fn main() { return left(right(1)); }")),
            Some(&mut changes),
        );
        assert!(!links.unwrap().unchanged(&changes));
        assert!(cached.sources(&project, "main").is_none());
        let mut full = project.sources(None);
        assert_eq!(unused_standard(&full, "base.peli", "", |_, _| false), ["vocab"]);
        disk.select(Path::new("unused-project"), "main", &mut full);
        assert_eq!(full, project.sources(Some("main")));
        assert!(!full.contains_key("vocab.peli"));
    }

    #[test]
    fn standard_vocabulary_shadows_are_reversible() {
        let mut project = Project::default();
        project.update("main.pel", Some(("main.pel".into(), "pub fn main() { return f(k()); }")));
        project.update("defs.peli", Some(("std/defs.peli".into(), "spec fn k() -> nat { 1 }")));
        project.update("f.pel", Some(("std/f.pel".into(), "pub fn f(x: usize) { return x; }")));
        project.update("defs.pel", Some(("defs.pel".into(), "pub fn defs() { return 0; }")));
        project.update("f.peli", Some(("f.peli".into(), "spec fn f(x: nat) -> nat { x }")));
        for target in [None, Some("main")] {
            let inputs = project.sources(target);
            assert!(inputs.contains_key("f.peli"));
            assert!(!inputs.contains_key("f.pel"));
            assert!(!inputs.contains_key("defs.peli"));
        }
        project.update("defs.pel", None);
        project.update("f.peli", None);
        let restored = project.sources(Some("main"));
        assert!(restored.contains_key("defs.peli"));
        assert!(restored.contains_key("f.pel"));
    }

    #[test]
    fn declaration_reuse_excludes_unrecorded_parser_state() {
        let mut p = chain();
        let key = "vocab.peli".to_string();
        assert!(p.declarations(&[&key]));
        for text in [
            "struct S { x: u64 }",
            "layout Red { }",
            "enum Choice { Red, Blue }",
            "spec fn val(x: i32) -> bool { true }",
            "spec fn bits(x: u64) -> u64 { f64_bits(f64_from(x)) }",
            "import declarations",
            "pub fn x() = \"file.thy\"",
            "pub fn bad() { \"",
        ] {
            p.update(&key, Some((key.clone(), text)));
            assert!(!p.declarations(&[&key]), "{text}");
        }
        p.update(&key, None);
        assert!(!p.declarations(&[&key]));
    }

    #[test]
    fn cached_contracts_keep_import_order_and_shared_declarations() {
        let mut p = chain();
        let b = boundary(&p).unwrap();
        let mut changes = Changes::default();
        p.revise(
            "main.pel",
            Some((
                "main.pel".into(),
                "pub fn main() { let n = N; return left(right(n)); }",
            )),
            Some(&mut changes),
        );
        assert!(b.preserved(&changes));
        assert!(b.sources(&p, "left").is_none());
        let files = b.sources(&p, "main").unwrap();
        assert_eq!(files.len(), 4);
        assert!(files.contains_key("vocab.peli"));
        assert!(!files.contains_key("middle.pel"));
        assert!(files["main.pel"].1.contains("let n"));
        assert_eq!(
            b.imports("main", &["left".into(), "right".into()]).unwrap(),
            ["right", "left"]
        );
        assert!(b.imports("main", &["left".into()]).is_err());
        assert!(b.imports("left", &["middle".into()]).unwrap().is_empty());
        p.revise("middle.pel", None, Some(&mut changes));
        assert!(!b.preserved(&changes));
    }

    #[test]
    fn changed_resolution_or_source_kind_invalidates_the_boundary() {
        for data in [
            "pub fn main() { return left(right(other())); }",
            "pub fn main() { return left(right(1)); }",
            "pub fn main() { let x: i32 = 1; return left(right(N)); }",
            "pub fn main() { return left(right(N)); } const K: usize = 2;",
            "pub fn main() = \"given.thy\"",
        ] {
            let mut p = chain();
            let b = boundary(&p).unwrap();
            p.update("main.pel", Some(("main.pel".into(), data)));
            assert!(b.sources(&p, "main").is_none(), "{data}");
        }
        let mut p = chain();
        p.update(
            "middle.peli",
            Some(("middle.peli".into(), "fn middle(x: usize);")),
        );
        let b = boundary(&p).unwrap();
        assert!(!b.sources(&p, "main").unwrap().contains_key("middle.peli"));
        p.update(
            "middle.peli",
            Some((
                "middle.peli".into(),
                "spec fn foo() -> nat { 0 } fn middle(x: usize);",
            )),
        );
        assert!(boundary(&p).is_none());
        p.update("middle.peli", None);
        p.update(
            "middle.pel",
            Some(("middle.pel".into(), "fn middle(x: i32) { return x; }")),
        );
        assert!(boundary(&p).is_none());
    }

    #[test]
    fn retained_dependencies_agree_with_full_selection_after_batches() {
        let mut project = Project::default();
        let mut sources = HashMap::new();
        for (key, raw) in [
            ("caller.pel", "fn caller() { return get::<u64>(V); }"),
            ("get.pel", "fn get<T>() { return side(); }"),
            ("side.pel", "fn side() { return MAX; }"),
            ("other.pel", "fn other() { return 1; }"),
        ] {
            project.update(key, Some((key.into(), raw)));
            sources.insert(key.to_owned(), (key.to_owned(), raw.to_owned()));
        }
        let patches = [
            ("v.peli", Some("const V: usize = 1;")),
            ("v.pel", Some("fn v() { return V; }")),
            ("v.pel", None),
            ("v.peli", Some("const MAX: usize = 2;")),
            ("more.peli", Some("spec type T { V, Last }")),
            ("more.peli", None),
            ("v.peli", None),
            ("get__pel_u64.hints", Some("hint")),
            ("get__pel_u64.hints", None),
            ("get.peli", Some("fn get<T>() ensures V > 0")),
            ("get.peli", None),
            ("side.pel", Some("fn side() { return other(); }")),
            ("side.pel", Some("fn side() { return MAX; }")),
            ("side.pel", None),
            ("glue.peli", Some("layout L { size: 8 }")),
            ("glue.peli", None),
            ("main.pel", Some("fn main() { return caller(); }")),
            ("main.pel", None),
            ("other.tests", Some("test")),
            ("other.tests", None),
            ("other.pel", Some("fn other() { return 2; }")),
            ("extra.pel", Some("fn extra() { return 3; }")),
            ("extra.pel", None),
        ];
        let mut state = 88u32;
        let mut retained = 0;
        let mut changed = 0;
        for step in 0..480 {
            let last = ["caller", "other", "get__pel_u64", "side"]
                .map(|name| (name, project.select(Some(name))));
            let mut impact = Changes::default();
            for _ in 0..=step % 3 {
                state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                let (key, value) = patches[state as usize % patches.len()];
                project.revise(key, value.map(|v| (key.into(), v)), Some(&mut impact));
                if let Some(raw) = value {
                    sources.insert(key.to_owned(), (key.to_owned(), raw.to_owned()));
                } else {
                    sources.remove(key);
                }
            }
            for (name, (before, deps)) in last {
                let mut after = sources.clone();
                Index::default().select(Path::new("unused-project"), name, &mut after);
                assert_eq!(project.sources(Some(name)), after, "{step} {name}");
                if deps.unwrap().unchanged(&impact) {
                    retained += 1;
                    assert_eq!(before, after, "stale {step} {name}");
                }
                changed += usize::from(before != after);
            }
        }
        assert!(retained > 300 && changed > 300, "{retained} {changed}");
    }

    #[test]
    fn revisions_match_a_new_index_when_providers_change() {
        let mut index = Project::default();
        let mut sources = HashMap::new();
        for (name, next) in [
            ("caller.pel", Some("pub fn caller() { return f(V); }")),
            ("defs.peli", Some("const V: usize = 3;")),
            ("more.peli", Some("const V: usize = 5;")),
            ("f.peli", Some("pub fn f(x: usize) -> (r: usize)")),
            ("side.pel", Some("pub fn side() { return V; }")),
            ("f.pel", Some("pub fn f(x: usize) { return side(); }")),
            ("other.pel", Some("layout G { size: 8 }")),
            ("more.pel", Some("pub fn more() { return 4; }")),
            ("side.hints", Some("lemma")),
            ("defs.peli", None),
            ("more.pel", None),
            ("f.pel", None),
            ("other.pel", None),
            ("f.peli", Some("pub fn g(x: usize) -> (r: usize)")),
            ("caller.pel", Some("pub fn caller() { return g(4); }")),
            ("more.peli", None),
        ] {
            index.update(name, next.map(|t| (name.to_owned(), t)));
            if let Some(text) = next {
                sources.insert(name.to_owned(), (name.to_owned(), text.to_owned()));
            } else {
                sources.remove(name);
            }
            let mut reference = sources.clone();
            Index::default().select(Path::new("unused-project"), "caller", &mut reference);
            assert_eq!(index.sources(Some("caller")), reference, "{name}");
            assert_eq!(index.sources(None), sources);
        }
    }

    fn closure(index: &mut Index, files: &[(&str, &str)]) -> Vec<String> {
        let mut sources = files
            .iter()
            .map(|(k, v)| (k.to_string(), (k.to_string(), v.to_string())))
            .collect();
        index.select(Path::new("unused-project"), "caller", &mut sources);
        let mut keys: Vec<_> = sources.into_keys().collect();
        keys.sort();
        keys
    }

    #[test]
    fn edits_follow_instances_contracts_ghost_code_and_type_declarations() {
        let mut files = [
            ("caller.pel", "pub fn caller() { return take::<u8>(); }"),
            ("take.pel", "pub fn take<T>() { return 1; }"),
            ("take.peli", "pub fn take<T>() ensures small(k)"),
            (
                "defs.peli",
                "spec fn small(k: nat) -> bool { valid(Last, k) && k < MAX }",
            ),
            ("limits.peli", "const MAX: usize = 1;"),
            (
                "more.peli",
                "spec fn valid(t: Tag, k: nat) -> bool { k < 32 }",
            ),
            ("tags.peli", "spec type Tag { First(nat, nat), Last }"),
            ("global.peli", "layout Record { size: 4 }"),
            ("other.pel", "pub fn other() { return 0; }"),
        ];
        let mut index = Index::default();
        assert_eq!(
            closure(&mut index, &files),
            [
                "caller.pel",
                "defs.peli",
                "global.peli",
                "limits.peli",
                "more.peli",
                "tags.peli",
                "take.pel",
                "take.peli"
            ]
        );
        files[2].1 = "pub fn take<T>() ensures r == 1";
        assert_eq!(
            closure(&mut index, &files),
            ["caller.pel", "global.peli", "take.pel", "take.peli"]
        );
        files[0].1 = "pub fn caller() { return other(); }";
        assert_eq!(
            closure(&mut index, &files),
            ["caller.pel", "global.peli", "other.pel"]
        );
        files[0].1 = "pub fn caller() = \"given.thy\"";
        assert_eq!(closure(&mut index, &files).len(), files.len());
    }
}
