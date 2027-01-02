use super::{identifier, select, Document, Snapshot, Workspace};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, String>;

pub struct Project {
    pub request: Snapshot,
    pub components: BTreeMap<String, Snapshot>,
    files: BTreeMap<String, (PathBuf, String)>,
    pub module_paths: Option<ModulePaths>,
}

pub struct ModulePaths {
    pub text: String,
    pub directories: Vec<PathBuf>,
}

#[derive(Default)]
pub struct ProjectLoader {
    linux: bool,
    workspace: Workspace,
    bodies: BTreeMap<String, Document>,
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
    pub fn for_target(linux: bool) -> Self {
        Self {
            linux,
            ..Self::default()
        }
    }

    pub fn paths(&self) -> impl Iterator<Item = &Path> {
        self.reads
            .keys()
            .chain(self.probes.keys())
            .map(PathBuf::as_path)
    }

    pub fn loaded(&self) -> impl Iterator<Item = (&Path, &[u8])> {
        self.reads
            .iter()
            .filter_map(|(path, data)| Some((path.as_path(), data.as_ref().ok()?.as_slice())))
    }

    pub fn current(&self) -> bool {
        !self.reads.is_empty()
            && self.reads.iter().all(|(p, v)| read(p) == *v)
            && self.probes.iter().all(|(p, v)| exists(p) == *v)
    }

    pub fn bytes(&mut self, path: &Path) -> Result<&[u8]> {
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

    fn module_paths(&mut self, root: &Path) -> Result<Option<ModulePaths>> {
        let path = root.join("pel.paths");
        if !self.exists(&path)? {
            return Ok(None);
        }
        let text = self.text(&path)?;
        let mut directories = Vec::new();
        let mut seen = BTreeSet::new();
        for (i, line) in text.lines().enumerate() {
            let name = line.trim();
            if name.is_empty() {
                continue;
            }
            let error = |message: &str| format!("{}:{}: {message}", path.display(), i + 1);
            if Path::new(name).is_absolute() || name.contains('\0') {
                return Err(error("expected a relative directory"));
            }
            let relative = Path::new(name);
            let relative = relative.strip_prefix(".").unwrap_or(relative);
            if relative.as_os_str().is_empty() || !seen.insert(relative) {
                return Err(error(&format!("repeated module directory '{name}'")));
            }
            let dir = root.join(relative);
            if !self.exists(&dir.join(".")).map_err(|reason| {
                error(&format!("cannot use module directory '{name}': {reason}"))
            })? {
                return Err(error(&format!("module directory '{name}' does not exist")));
            }
            directories.push(dir);
        }
        Ok(Some(ModulePaths { text, directories }))
    }

    fn source(
        &mut self,
        root: &Path,
        extra: &[PathBuf],
        library: &Path,
        name: &str,
    ) -> Result<PathBuf> {
        let system = if self.linux { "linux" } else { "macos" };
        let mut select = |dir: &Path| -> Result<Option<PathBuf>> {
            let shared = dir.join(format!("{name}.pel"));
            let specific = dir.join(format!("{name}.{system}.pel"));
            match (self.exists(&shared)?, self.exists(&specific)?) {
                (true, true) => Err(format!(
                    "ambiguous module '{name}', found {} and {}",
                    shared.display(),
                    specific.display()
                )),
                (true, false) => Ok(Some(shared)),
                (false, true) => Ok(Some(specific)),
                (false, false) => Ok(None),
            }
        };
        let mut local = select(root)?;
        for directory in extra {
            if let Some(other) = select(directory)? {
                if let Some(first) = local {
                    return Err(format!(
                        "ambiguous module '{name}', found {} and {}",
                        first.display(),
                        other.display()
                    ));
                }
                local = Some(other);
            }
        }
        if root != library {
            if let Some(standard) = select(library)? {
                if let Some(local) = local {
                    return Err(format!(
                        "module '{name}' is both a standard module and a local file, rename {}",
                        local.display()
                    ));
                }
                return Ok(standard);
            }
        }
        if local.is_none() && !extra.is_empty() {
            return Err(format!(
                "cannot find module '{name}' beside the entry, in {} or in the standard library",
                root.join("pel.paths").display()
            ));
        }
        Ok(local.unwrap_or_else(|| root.join(format!("{name}.pel"))))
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

    pub fn load(
        &mut self,
        path: &Path,
        text: String,
        library: &Path,
        imports: BTreeMap<String, String>,
        selected: Option<(&str, &str)>,
    ) -> Result<Project> {
        let dir = path.parent().unwrap_or(Path::new("."));
        let module_paths = self.module_paths(dir)?;
        let extra = module_paths
            .as_ref()
            .map_or(&[][..], |p| p.directories.as_slice());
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
        if workspace
            .last
            .as_ref()
            .is_some_and(|(name, _, _)| name != root)
        {
            workspace = Workspace::default();
        }
        let mut files = BTreeMap::new();
        let mut paired = BTreeMap::new();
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
                let file = self.source(dir, extra, library, &name)?;
                let data = self.text(&file)?;
                (file, data)
            };
            if workspace
                .files
                .get(&name)
                .is_none_or(|d| d.policy || !d.identical(&body))
            {
                let source = self
                    .bodies
                    .remove(&name)
                    .filter(|d| d.identical(&body))
                    .unwrap_or_else(|| Document::new(&body, false));
                source
                    .status()
                    .map_err(|e| format!("{}: {e}", file.display()))?;
                let implementation = if selected.is_none() && name != root {
                    source
                        .implementation()
                        .map_err(|e| format!("{}: {e}", file.display()))?
                } else {
                    None
                };
                if let Some(function) = implementation {
                    let page = file.with_file_name(format!("{name}.peli"));
                    let policy = self.text(&page)?;
                    workspace.policy(workspace.revision(), &name, &policy)?;
                    let provided = &workspace.files[&name];
                    provided
                        .status()
                        .map_err(|e| format!("{}: {e}", page.display()))?;
                    if provided.get(function).is_none() {
                        return Err(format!(
                            "{}: expected a contract for impl '{function}'",
                            page.display()
                        ));
                    }
                    paired.insert(name.clone(), source);
                } else {
                    workspace.install(&name, source);
                }
            }
            let document = paired.get(&name).unwrap_or_else(|| &workspace.files[&name]);
            pending.extend(
                document
                    .imports()
                    .iter()
                    .rev()
                    .map(|item| item.name.clone()),
            );
            if let Some((function, policy)) = selected.filter(|_| name == root) {
                workspace.bind(workspace.revision(), &name, function, policy)?;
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
            let name = page.module.clone();
            if !linked.insert(name.clone()) {
                continue;
            }
            let Some(implementation) = paired.get(&name) else {
                continue;
            };
            let body = Snapshot {
                version: workspace.version.clone(),
                data: select::component(&workspace.files, implementation, &page)?,
            };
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
        self.bodies = paired;
        Ok(Project {
            request,
            module_paths,
            files,
            components,
        })
    }
}

impl Project {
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
            let mut words = msg.split('\'').map(str::to_owned).collect::<Vec<_>>();
            for name in words.iter_mut().skip(1).step_by(2) {
                if let Some(alias) = item.translation.alias(name) {
                    *name = alias.to_owned();
                } else if let Some(decl) =
                    request.declarations().iter().find(|d| d.resolved == *name)
                {
                    if decl.resolved != decl.name {
                        *name = format!("{}.{}", decl.module, decl.name);
                    }
                }
            }
            return format!("{}:{original}: {}", path.display(), words.join("'"));
        }
        reason
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    fn resolve(loader: &mut ProjectLoader, policy: &str, body: &str, helper: &str) -> Project {
        for (name, value) in [
            ("pick.peli", policy),
            ("pick.pel", body),
            ("math.pel", helper),
        ] {
            loader
                .reads
                .insert(Path::new("src").join(name), Ok(value.into()));
            loader.probes.insert(Path::new("lib").join(name), Ok(false));
        }
        loader
            .load(
                Path::new("src/main.pel"),
                "use pick: pick; fn main()->error {return pick(3);}".into(),
                Path::new("lib"),
                BTreeMap::new(),
                None,
            )
            .unwrap()
    }

    #[test]
    fn a_separate_body_keeps_the_callers_selection() {
        let mut loader = ProjectLoader::default();
        let page = "fn pick(x:usize)->usize stack 0 requires x<16 ensures result==x;";
        let lookup = "use math: plus; impl pick {return plus(x);}";
        let math = "fn plus(x:usize)->usize {return x;}";
        let a = resolve(&mut loader, page, lookup, math);
        let b = resolve(
            &mut loader,
            page,
            &lookup.replace("plus(x)", "plus(x + 1)"),
            math,
        );
        assert!(Arc::ptr_eq(&a.request.data, &b.request.data));
        assert!(!a.components["pick"].same_inputs(&b.components["pick"]));
        let c = resolve(
            &mut loader,
            page,
            lookup,
            &math.replace("return x;", "return x + 2;"),
        );
        assert!(!a.components["pick"].same_inputs(&c.components["pick"]));
        let d = resolve(&mut loader, &page.replace("16", "32"), lookup, math);
        assert!(!a.request.same_inputs(&d.request));
        assert!(!a.components["pick"].same_inputs(&d.components["pick"]));
        let e = resolve(
            &mut loader,
            page,
            "fn pick(x:usize)->usize {return x;}",
            math,
        );
        assert!(e.components.is_empty());
        assert!(e.request.policies().is_empty());
        let restored = resolve(&mut loader, page, lookup, math);
        assert!(a.request.same_inputs(&restored.request));
        assert!(a.components["pick"].same_inputs(&restored.components["pick"]));
    }
}
