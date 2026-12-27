use super::{identifier, Snapshot, Workspace};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, String>;

pub struct Project {
    pub request: Snapshot,
    pub components: BTreeMap<String, Snapshot>,
    files: BTreeMap<String, (PathBuf, String)>,
}

#[derive(Default)]
pub struct ProjectLoader {
    workspace: Workspace,
    reads: BTreeMap<PathBuf, Result<Vec<u8>>>,
    probes: BTreeMap<PathBuf, Result<bool>>,
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn exists(path: &Path) -> Result<bool> {
    path.try_exists().map_err(|e| e.to_string())
}

impl ProjectLoader {
    pub fn current(&self) -> bool {
        !self.reads.is_empty()
            && self.reads.iter().all(|(p, v)| read(p) == *v)
            && self.probes.iter().all(|(p, v)| exists(p) == *v)
    }

    fn bytes(&mut self, path: &Path) -> Result<&[u8]> {
        self.reads
            .entry(path.into())
            .or_insert_with(|| read(path))
            .as_deref()
            .map_err(Clone::clone)
    }

    fn text(&mut self, path: &Path) -> Result<String> {
        std::str::from_utf8(self.bytes(path)?)
            .map(str::to_owned)
            .map_err(|_| format!("{}: stream did not contain valid UTF-8", path.display()))
    }

    fn exists(&mut self, path: &Path) -> Result<bool> {
        self.probes
            .entry(path.into())
            .or_insert_with(|| exists(path))
            .clone()
    }

    fn source(&mut self, root: &Path, library: &Path, name: &str) -> Result<PathBuf> {
        let file = format!("{name}.pel");
        let local = root.join(&file);
        let standard = library.join(&file);
        if self.exists(&standard)? {
            if local != standard && self.exists(&local)? {
                return Err(format!(
                    "module '{name}' is both a standard module and a local file, rename {}",
                    local.display()
                ));
            }
            Ok(standard)
        } else {
            Ok(local)
        }
    }

    pub fn program(
        &mut self,
        path: &Path,
        library: &Path,
        links: &BTreeMap<String, (PathBuf, PathBuf)>,
    ) -> Result<Project> {
        self.reads.clear();
        self.probes.clear();
        let text = self.text(path)?;
        let mut imports = BTreeMap::new();
        for (name, (page, object)) in links {
            imports.insert(name.clone(), self.text(page)?);
            self.bytes(object)?;
        }
        self.load(path, text, library, imports, None)
    }

    fn load(
        &mut self,
        path: &Path,
        text: String,
        library: &Path,
        imports: BTreeMap<String, String>,
        selected: Option<(&str, &str)>,
    ) -> Result<Project> {
        let dir = path.parent().unwrap_or(Path::new("."));
        let entry = selected.map_or("main", |(name, _)| name);
        let root = path
            .file_stem()
            .and_then(|s| s.to_str())
            .filter(|s| identifier(s))
            .unwrap_or("_entry");
        if imports.contains_key(root) {
            return Err(format!("the entry module '{root}' cannot also be linked"));
        }
        let mut workspace = std::mem::take(&mut self.workspace);
        let mut files = BTreeMap::new();
        let mut paired = BTreeSet::new();
        let mut first = Some(text);
        let mut pending = vec![root.to_string()];
        let mut visited = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            if !identifier(&name) {
                return Err(format!("invalid module name '{name}'"));
            }
            if let Some(page) = imports.get(&name) {
                workspace.policy(workspace.revision(), &name, page)?;
                workspace.files[&name]
                    .status()
                    .map_err(|e| format!("{name}: {e}"))?;
                continue;
            }
            let (file, body) = if let Some(data) = first.take() {
                (path.to_path_buf(), data)
            } else {
                let file = self.source(dir, library, &name)?;
                let data = self.text(&file)?;
                (file, data)
            };
            workspace.set(workspace.revision(), &name, &body)?;
            let document = &workspace.files[&name];
            document
                .status()
                .map_err(|e| format!("{}: {e}", file.display()))?;
            pending.extend(
                document
                    .imports()
                    .iter()
                    .rev()
                    .map(|item| item.name.clone()),
            );
            if let Some((function, policy)) = selected.filter(|_| name == root) {
                workspace.bind(workspace.revision(), &name, function, policy)?;
            } else if selected.is_none() && name != root {
                if let Some(implementation) = document
                    .implementation()
                    .map_err(|e| format!("{}: {e}", file.display()))?
                {
                    let function = implementation.to_owned();
                    let page = file.with_extension("peli");
                    let policy = self.text(&page)?;
                    workspace.policy(workspace.revision(), &name, &policy)?;
                    let provided = &workspace.files[&name];
                    provided
                        .status()
                        .map_err(|e| format!("{}: {e}", page.display()))?;
                    if provided.get(&function).is_none() {
                        return Err(format!(
                            "{}: expected a contract for impl '{function}'",
                            page.display()
                        ));
                    }
                    paired.insert(name.clone());
                }
            }
            files.insert(name, (file, body));
        }
        let removed = workspace
            .files
            .keys()
            .filter(|name| !visited.contains(*name))
            .cloned()
            .collect::<Vec<_>>();
        for name in removed {
            workspace.remove(workspace.revision(), &name)?;
        }
        let request = workspace.snapshot(root, entry)?;
        let mut components = BTreeMap::new();
        let mut linked = BTreeSet::new();
        let mut todo = request.policies().to_vec();
        while let Some(page) = todo.pop() {
            let name = page.module;
            if !linked.insert(name.clone()) || !paired.contains(&name) {
                continue;
            }
            workspace.set(workspace.revision(), &name, &files[&name].1)?;
            workspace.bind(workspace.revision(), &name, &page.name, &page.text)?;
            let body = workspace.snapshot(&name, &page.name)?;
            workspace.unbind(workspace.revision(), &name, &page.name)?;
            workspace.policy(workspace.revision(), &name, &page.text)?;
            todo.extend_from_slice(body.policies());
            components.insert(name, body);
        }
        for name in imports.keys() {
            if !linked.contains(name) {
                return Err(format!("linked module '{name}' is unused by '{entry}'"));
            }
        }
        if let Some((function, policy)) = selected {
            if request.contracts().len() != 1
                || request.contracts()[0].name != function
                || &*request.contracts()[0].text != policy
            {
                return Err(format!(
                    "expected an impl body for '{function}' under the selected contract"
                ));
            }
        }
        self.workspace = workspace;
        Ok(Project {
            request,
            files,
            components,
        })
    }
}

impl Project {
    pub fn load(
        path: &Path,
        text: String,
        library: &Path,
        imports: BTreeMap<String, String>,
        selected: Option<(&str, &str)>,
    ) -> Result<Self> {
        ProjectLoader::default().load(path, text, library, imports, selected)
    }

    pub fn inputs(&self) -> impl Iterator<Item = (&str, &Path, &str)> {
        self.files
            .iter()
            .map(|(module, (path, text))| (module.as_str(), path.as_path(), text.as_str()))
    }

    pub fn diagnostic(&self, request: &Snapshot, reason: String) -> String {
        let Some((line, msg)) = reason
            .strip_prefix("line ")
            .and_then(|s| s.split_once(": "))
        else {
            return reason;
        };
        let Ok(index) = line.parse::<usize>() else {
            return reason;
        };
        let source = request.source();
        for item in request.declarations() {
            let start = source[..item.source.start]
                .bytes()
                .filter(|b| *b == b'\n')
                .count()
                + 1;
            if start > index {
                break;
            }
            let count = source[item.source.clone()].lines().count();
            if index >= start + count {
                continue;
            }
            let (path, text) = &self.files[&item.module];
            let original =
                text[..item.offset].bytes().filter(|b| *b == b'\n').count() + 1 + index - start;
            return format!("{}:{original}: {msg}", path.display());
        }
        reason
    }
}
