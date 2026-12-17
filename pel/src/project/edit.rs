mod deferred;
pub(super) mod operands;
mod snapshot;
mod vocabulary;

pub(super) use vocabulary::Vocabulary;

pub(super) use deferred::Deferred;

use super::{cache_root, compile, forget, quoted, sweep};
use crate::syntax::inputs::{Boundary, Changes, Dependencies};
use crate::{digest, evidence, Res};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub(super) struct Parsed {
    pub items: Vec<crate::syntax::Item>,
    pub lemmas: Vec<crate::syntax::FnDef>,
    pub known: Vec<crate::syntax::Item>,
    pub definitions: Option<crate::lower::Definitions>,
}

pub(super) struct Prepared {
    pub parsed: Option<Parsed>,
    pub declarations: Option<crate::syntax::Declarations>,
    pub files: Vec<(String, String, Vec<crate::syntax::Item>)>,
    pub texts: Vec<String>,
    pub frames: Vec<String>,
    pub interfaces: super::Interfaces,
    pub vocabulary: Option<Vocabulary>,
}

pub(super) struct Request<'a> {
    pub name: &'a str,
    pub out: &'a Path,
    proofs: &'a mut Option<Proofs>,
    checker: Option<&'a mut Checker>,
    pub worker: super::worker::Service,
    pub deferred: Option<Deferred>,
    pub sources: evidence::Sources,
    pub project: Option<&'a crate::syntax::inputs::Project>,
    pub dependencies: Option<Dependencies>,
    pub index: &'a mut crate::syntax::inputs::Index,
    pub boundary: &'a mut Option<Boundary>,
    pub prepared: &'a mut Option<Prepared>,
    pub operands: &'a mut Option<operands::Previous>,
    pub retry: &'a mut bool,
    pub expanded: bool,
    pub detached: bool,
}

struct Proofs {
    path: PathBuf,
    body: String,
    face: String,
    machine: String,
    calls: String,
    layouts: Option<String>,
    imports: Option<String>,
    dependencies: Option<Dependencies>,
}

impl Request<'_> {
    pub(super) fn stage(&mut self, codes: &std::collections::HashMap<String, PathBuf>) -> Res<()> {
        let Some(checker) = self.checker.as_deref_mut() else { return Ok(()) };
        let Some(id) = checker.pending else { return Ok(()) };
        if checker.staged || std::env::var("PEL_EDIT_STAGE").as_deref() == Ok("0") {
            return Ok(());
        }
        if let Some(lib) = codes.get(self.name) {
            for kind in ["code", "draft"] {
                if *lib == self.out.join(format!("{}_{kind}.lib", self.name)) {
                    writeln!(checker.input, r#"["stage","{id}","{kind}"]"#).map_err(|e| e.to_string())?;
                    checker.staged = true;
                    break;
                }
            }
        }
        Ok(())
    }

    pub(super) fn finish(
        self,
        body: &Path,
        face: &Path,
        machine: &Path,
        calls: &[String],
        shared: &[&String],
    ) -> Res<()> {
        fn hash(lib: &Path) -> Res<String> {
            if lib.with_extension("stale").exists() {
                return Err(format!("{} has pending dependencies", lib.display()));
            }
            super::require_proof(lib)?;
            let proof = lib.with_extension("holproof");
            crate::pool::digest(&proof)
                .map(|d| digest::hex(&d))
                .map_err(|e| format!("{}: {e}", proof.display()))
        }

        *self.proofs = Some(Proofs {
            dependencies: self.dependencies,
            layouts: self.detached.then(crate::syntax::shared_layouts),
            imports: self.detached.then(|| {
                let mut files: std::collections::BTreeSet<_> = shared.iter().map(|s| s.to_string()).collect();
                for name in std::iter::once(self.name).chain(calls.iter().map(String::as_str)) {
                    files.insert(format!("{}.peli", crate::syntax::instance::template(name)));
                }
                files.iter().map(|f| quoted(f)).collect::<Vec<_>>().join(",")
            }),
            path: body.with_extension("holproof"),
            body: hash(body)?,
            face: hash(face)?,
            machine: hash(machine)?,
            calls: calls
                .iter()
                .map(|c| quoted(c))
                .collect::<Vec<_>>()
                .join(","),
        });
        Ok(())
    }
}

struct Checker {
    process: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    pending: Option<usize>,
    staged: bool,
}

impl Drop for Checker {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

impl Checker {
    fn start(stream: bool) -> Res<Self> {
        let program = std::env::current_exe()
            .map_err(|e| e.to_string())?
            .with_file_name("pel-check");
        let mut process = Command::new(&program)
            .arg("--edit")
            .env("PEL_EDIT_STREAM", if stream { "1" } else { "0" })
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("{}: {e}", program.display()))?;
        let input = process.stdin.take().ok_or("no checker input")?;
        let output = BufReader::new(process.stdout.take().ok_or("no checker output")?);
        Ok(Self {
            process,
            input,
            output,
            pending: None,
            staged: false,
        })
    }

    fn capture(&mut self, name: &str, out: &Path, id: usize) -> Res<()> {
        let body = out.join(format!("{name}_body.holproof"));
        let path = quoted(body.to_str().ok_or("non-UTF8 proof path")?);
        let name = quoted(name);
        writeln!(self.input, r#"["capture",{path},{name},"{id}"]"#).map_err(|e| e.to_string())?;
        self.pending = Some(id);
        self.staged = false;
        Ok(())
    }

    fn captured(&mut self) -> Res<()> {
        self.pending = None;
        let staged = std::mem::take(&mut self.staged);
        self.acknowledged("captured")?;
        if staged {
            self.acknowledged("staged")?;
        }
        Ok(())
    }

    fn acknowledged(&mut self, expected: &str) -> Res<()> {
        let mut reply = String::new();
        self.output
            .read_line(&mut reply)
            .map_err(|e| e.to_string())?;
        if reply != format!("\"{expected}\"\n") {
            return Err(format!(
                "invalid checker response for {expected}: {}",
                reply.trim()
            ));
        }
        Ok(())
    }

    fn check(&mut self, name: &str, files: &Proofs, capture: Option<usize>) -> Res<String> {
        let Proofs {
            path: proof,
            body: hash,
            face,
            machine,
            calls,
            ..
        } = files;
        let path = quoted(proof.to_str().ok_or("non-UTF8 proof path")?);
        let id = quoted(name);
        match capture {
            Some(tag) => writeln!(self.input, r#"["finish",{path},{id},"{tag}"]"#),
            None => writeln!(self.input, "[{path},{id}]"),
        }
        .map_err(|e| e.to_string())?;
        let mut reply = String::new();
        self.output
            .read_line(&mut reply)
            .map_err(|e| e.to_string())?;
        let expected = format!(
            r#"{{"OK":true,"Name":{id},"Proof":"{hash}","Face":"{face}","Machine":"{machine}","Calls":[{calls}],"#
        );
        if !reply.starts_with(&expected) || !reply.ends_with("}\n") {
            return Err(format!(
                "independent replay failed for {name}: {}",
                reply.trim()
            ));
        }
        Ok(reply.trim().to_owned())
    }
}

fn event(id: usize, name: &str, stage: &str, data: &str) -> Res<()> {
    let mut output = std::io::stdout().lock();
    writeln!(
        output,
        "pel-edit\t{{\"id\":{id},\"name\":{},\"stage\":\"{stage}\",{data}}}",
        quoted(name)
    )
    .and_then(|_| output.flush())
    .map_err(|e| e.to_string())
}

fn config(root: &Path) -> Res<Option<Vec<u8>>> {
    match std::fs::read(root.join("pel.toml")) {
        Ok(data) => Ok(Some(data)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("pel.toml: {e}")),
    }
}

pub(super) fn unit_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 200
        && !name.as_bytes()[0].is_ascii_digit()
        && name.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric())
}

fn tools() -> Res<Vec<crate::pool::Version>> {
    let me = std::env::current_exe().map_err(|e| e.to_string())?;
    ["pel", "pel-prover", "pel-check"]
        .iter()
        .map(|name| {
            let file = if *name == "pel" {
                me.clone()
            } else {
                me.with_file_name(name)
            };
            std::fs::metadata(&file)
                .and_then(|m| crate::pool::version(&m))
                .map_err(|e| format!("{}: {e}", file.display()))
        })
        .collect()
}

struct Workspace {
    private: PathBuf,
    lock: evidence::ProjectLock,
    temporary: bool,
}

impl Workspace {
    fn open(cache: &Path, project: &Path, keep: bool) -> Res<Self> {
        let parent = cache.join("edit-v1");
        std::fs::create_dir_all(&parent).map_err(|e| e.to_string())?;
        let parent = parent.canonicalize().map_err(|e| e.to_string())?;
        let private = if keep {
            let identity = digest::hex(&digest::sha256(project.as_os_str().as_encoded_bytes()));
            let path = parent.join(identity);
            std::fs::create_dir_all(&path).map_err(|e| e.to_string())?;
            path
        } else {
            let nonce = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_err(|e| e.to_string())?
                .as_nanos();
            let path = parent.join(format!("session-{}-{nonce}.noindex", std::process::id()));
            let mut dir = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                dir.mode(0o700);
            }
            dir.create(&path).map_err(|e| e.to_string())?;
            path
        };
        let lock = evidence::lock(&private)?;
        Ok(Self {
            private,
            lock,
            temporary: !keep,
        })
    }

    fn owned(&self) -> std::io::Result<bool> {
        let path = self.private.join("build/.pel-lock");
        Ok(path.canonicalize()? == path
            && crate::pool::version(&self.lock.metadata()?)?
                == crate::pool::version(&path.metadata()?)?)
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        if self.temporary && self.owned().unwrap_or(false) {
            if let Err(e) = std::fs::remove_dir_all(&self.private) {
                eprintln!(
                    "could not remove edit workspace {}: {e}",
                    self.private.display()
                );
            }
        }
    }
}

struct Verified {
    id: usize,
    input: String,
    name: String,
    answer: String,
    dependencies: Option<Dependencies>,
}

impl Verified {
    fn weight(&self) -> usize {
        self.name.len()
            + self.input.len()
            + self.answer.len()
            + self.dependencies.as_ref().map_or(0, Dependencies::weight)
    }

    fn reuse(&self, input: &str) -> String {
        format!(
            r#""inputs":"{input}",{},"reused_from":{},"reused_inputs":"{}""#,
            self.answer, self.id, self.input
        )
    }
}

#[derive(Default)]
struct History(std::collections::VecDeque<Verified>);

impl History {
    fn update(&mut self, input: &str, changes: &Changes) {
        self.0.retain(|v| {
            v.input == input
                || v.dependencies
                    .as_ref()
                    .is_some_and(|d| d.unchanged(changes))
        });
    }

    fn get(&self, name: &str) -> Option<&Verified> {
        self.0.iter().rev().find(|v| v.name == name)
    }

    fn insert(&mut self, result: Verified) {
        self.0.retain(|v| v.name != result.name);
        self.0.push_back(result);
        let mut budget = 4usize << 20;
        let count = self
            .0
            .iter()
            .rev()
            .take(16)
            .take_while(|v| {
                if let Some(rest) = budget.checked_sub(v.weight()) {
                    budget = rest;
                    true
                } else {
                    false
                }
            })
            .count()
            .max(1);
        self.0.drain(..self.0.len() - count);
    }

    fn clear(&mut self) {
        self.0.clear();
    }
}

#[derive(Default)]
struct Preparation {
    slots: usize,
    on_code: bool,
    pipeline: bool,
}

fn preparation(sealed: bool) -> Res<Preparation> {
    let mut mode = Preparation::default();
    if !sealed {
        return Ok(mode);
    }
    let available = crate::pool::jobs().saturating_sub(1);
    match std::env::var("PEL_EDIT_PREPARE").as_deref() {
        Err(std::env::VarError::NotPresent) | Ok("auto") => mode.pipeline = available > 0,
        Ok("code") => mode.on_code = available > 0,
        Ok("2") => mode.slots = 2.min(available),
        Ok("1") => mode.slots = 1.min(available),
        Ok("0") => (),
        _ => return Err("PEL_EDIT_PREPARE must be auto, code, 0, 1 or 2".into()),
    }
    Ok(mode)
}

struct Session {
    detached: bool,
    tokens: crate::syntax::TokenCache,
    slots: usize,
    pinned: Option<snapshot::Snapshot>,
    history: History,
    boundary: Option<Boundary>,
    prepared: Option<Prepared>,
    operands: Option<operands::Previous>,
    deferred: Option<Deferred>,
    temporary: bool,
    inputs: evidence::EditInputs,
    tools: Vec<crate::pool::Version>,
    worker: super::worker::Service,
    root: PathBuf,
    config: Option<Vec<u8>>,
    out: PathBuf,
    checker: Option<Checker>,
    index: crate::syntax::inputs::Index,
}

impl Session {
    fn compile(&mut self, name: &str, sources: evidence::Sources) -> Res<Proofs> {
        let mut retry = false;
        let result = self.attempt(name, sources, &mut retry, false);
        if result.is_err() && retry {
            self.boundary = None;
            self.prepared = None;
            crate::profile::mark("expanded");
            return self.attempt(name, evidence::Sources::new(), &mut false, true);
        }
        result
    }

    fn attempt(&mut self, name: &str, sources: evidence::Sources, retry: &mut bool, expanded: bool) -> Res<Proofs> {
        let mut proofs = None;
        let dir = self.root.to_str().ok_or("non-UTF8 project path")?;
        super::FAILED.store(false, std::sync::atomic::Ordering::Relaxed);
        super::SIGNED.lock().map_err(|e| e.to_string())?.take();
        crate::pool::new_request();
        crate::lower::reset_calls();
        crate::sepgen::new_request();
        crate::label::new_request();
        std::thread::scope(|scope| {
            let stack = if cfg!(target_os = "linux") {
                256 << 20
            } else {
                1 << 30
            };
            let tokens = &mut self.tokens;
            let req = Request {
                name,
                out: &self.out,
                proofs: &mut proofs,
                checker: self.checker.as_mut(),
                worker: self.worker.clone(),
                deferred: self.deferred.clone(),
                sources,
                index: &mut self.index,
                boundary: &mut self.boundary,
                prepared: &mut self.prepared,
                operands: &mut self.operands,
                retry,
                expanded,
                detached: self.detached,
                project: self.pinned.as_ref().map(|s| &s.project),
                dependencies: None,
            };
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(scope, move || {
                    tokens.scoped(|| compile(dir, None, None, Some(req), None))
                })
                .map_err(|e| e.to_string())?
                .join()
                .map_err(|_| "edit worker stopped")?
        })?;
        proofs.ok_or_else(|| "edit did not produce a checked function".to_string())
    }

    fn prove(&mut self, id: usize, name: &str) -> Res<String> {
        if tools()? != self.tools {
            return Err("compiler, prover or checker changed, restart the edit session".into());
        }
        let (input, sources) = if let Some(pinned) = &self.pinned {
            pinned.check_config(&self.root, &self.config)?;
            if let Some(prev) = self.history.get(name).filter(|_| std::env::var("PEL_EDIT_RETAIN").as_deref() != Ok("0")) {
                return Ok(prev.reuse(&pinned.id));
            }
            (pinned.id.clone(), evidence::Sources::new())
        } else {
            self.inputs.snapshot(&self.root)?
        };
        crate::profile::mark("inputs");
        if config(&self.root)? != self.config {
            return Err("pel.toml changed, restart the edit session".into());
        }
        let prepared = if self.slots > 0 {
            self.worker.prepare(name, self.slots)?
        } else {
            0
        };
        let capture = self.pinned.is_some() && crate::pool::jobs() > 1 && self.checker.is_some();
        if capture {
            let checker = self.checker.as_mut().ok_or("missing checker")?;
            if let Err(error) = checker.capture(name, &self.out, id) {
                self.checker = None;
                if prepared > 0 {
                    self.worker.prepare(name, 0)?;
                }
                return Err(error);
            }
        }
        let compiled = self.compile(name, sources);
        let stopped = if prepared > 0 || self.worker.on_code {
            self.worker.prepare(name, 0)
        } else {
            Ok(0)
        };
        if capture {
            let checker = self.checker.as_mut().ok_or("missing checker")?;
            if let Err(error) = checker.captured() {
                self.checker = None;
                return Err(error);
            }
        }
        stopped?;
        let files = compiled?;
        if tools()? != self.tools
            || (self.pinned.is_none() && self.inputs.current(&self.root)? != input)
        {
            return Err("project changed during proof generation".into());
        }
        let proof = &files.path;
        let calls = &files.calls;
        let mut details = format!(r#""calls":[{calls}],"linked":false"#);
        if let Some(imports) = &files.imports {
            details.push_str(&format!(r#","imports":[{imports}]"#));
        }
        if let Some(layouts) = &files.layouts {
            details.push_str(&format!(r#","layout":{layouts}"#));
        }
        if self.pinned.is_some() {
            details.push_str(&format!(
                r#","snapshot":"{}","applied":true"#,
                snapshot::SCHEMA
            ));
        }
        let scope = format!(r#""inputs":"{input}",{details}"#);
        if !self.detached {
            event(
                id,
                name,
                "generated",
                &format!(
                    "{scope},\"proof\":{},\"proof_sha256\":\"{}\",\"temporary\":{}",
                    quoted(&proof.to_string_lossy()),
                    files.body,
                    self.temporary
                ),
            )?;
        }
        crate::profile::mark("generated");
        if self.checker.is_none() {
            self.checker = Some(Checker::start(self.worker.enabled("PEL_EDIT_STREAM"))?);
        }
        let checked = self.checker.as_mut().ok_or("missing checker")?.check(
            name,
            &files,
            capture.then_some(id),
        );
        let report = match checked {
            Ok(value) => value,
            Err(error) => {
                self.checker = None;
                return Err(error);
            }
        };
        crate::profile::mark("checked");
        if tools()? != self.tools {
            return Err("tools changed during independent replay".into());
        }
        let reply = format!("{scope},\"checker\":{report}");
        if let Some(pinned) = &self.pinned {
            pinned.check_config(&self.root, &self.config)?;
            self.history.insert(Verified {
                id,
                input,
                name: name.into(),
                answer: format!(r#"{details},"checker":{report}"#),
                dependencies: files.dependencies,
            });
        } else {
            self.inputs.confirm(&self.root, &input)?;
        }
        crate::profile::mark("replayed");
        Ok(reply)
    }

    fn request(&mut self, id: usize, name: &str) -> Res<()> {
        crate::profile::mark("start");
        let (name, patch) = if self.pinned.is_some() {
            name.split_once('\t').unwrap_or((name, ""))
        } else {
            (name, "")
        };
        let mut accepted = false;
        let result = (|| {
            if !unit_name(name) {
                return Err("expected a function name".into());
            }
            if let Some(snapshot) = self.pinned.as_mut() {
                let changes = snapshot.apply(patch)?;
                self.history.update(&snapshot.id, &changes);
                if self
                    .boundary
                    .as_ref()
                    .is_some_and(|b| !b.preserved(&changes))
                {
                    self.boundary = None;
                    self.prepared = None;
                }
                accepted = true;
            }
            let result = self.prove(id, name);
            if self.deferred.is_none() {
                sweep(&self.out);
            }
            if result.is_err() {
                self.inputs = Default::default();
                forget(&self.out, &format!("{name}_body"));
            }
            result
        })();
        if let Some(deferred) = &self.deferred {
            deferred.finish(&self.out, result.is_ok());
        }
        crate::profile::mark("end");
        match result {
            Ok(data) => event(id, name, "checked", &data),
            Err(e) => {
                self.history.clear();
                self.operands = None;
                self.boundary = None;
                self.prepared = None;
                let mut fields = format!("\"linked\":false,\"error\":{}", quoted(&e));
                if let Some(pinned) = &self.pinned {
                    fields.push_str(&format!(
                        ",\"snapshot\":\"{}\",\"inputs\":\"{}\",\"applied\":{accepted}",
                        snapshot::SCHEMA,
                        pinned.id
                    ));
                }
                event(id, name, "rejected", &fields)?;
                Err(e)
            }
        }
    }
}

pub fn run(dir: &str, once: Option<&str>, keep: bool) -> Res<()> {
    serve(dir, once, keep, false, None)
}

pub fn snapshot(dir: &str) -> Res<()> {
    serve(dir, None, false, true, None)
}

pub fn unit(dir: &str, name: &str, output: &str) -> Res<()> {
    if !unit_name(name) {
        return Err("expected an implementation name".into());
    }
    let base = crate::syntax::instance::template(name);
    let source = format!("{base}.pel");
    if !Path::new(dir).join(&source).is_file() || !Path::new(dir).join(format!("{base}.peli")).is_file() {
        return Err(format!("expected {source} and its public interface {base}.peli"));
    }
    if std::env::var_os("PEL_ADMIT").is_some() {
        return Err("PEL_ADMIT is incompatible with separate compilation".into());
    }
    for entry in std::fs::read_dir(dir).map_err(|e| format!("{dir}: {e}"))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let key = entry.file_name();
        let k = key.to_str().ok_or("non-UTF8 unit input")?;
        if k.ends_with(".pel") && k != source {
            return Err(format!("a separate unit contains {source} only, supply {k} through its .peli interface"));
        }
        if k.ends_with(".labels") || k.ends_with(".tests") || k.ends_with(".steps") {
            return Err(format!("unit compilation does not check {k}"));
        }
        if (evidence::source_name(k) || k == "pel.toml") && !entry.file_type().map_err(|e| e.to_string())?.is_file() {
            return Err(format!("expected a regular file for {k}"));
        }
    }
    serve(dir, Some(name), false, false, Some(Path::new(output)))
}

fn serve(dir: &str, once: Option<&str>, keep: bool, sealed: bool, output: Option<&Path>) -> Res<()> {
    let root = Path::new(dir)
        .canonicalize()
        .map_err(|e| format!("{dir}: {e}"))?;
    if !root.is_dir() {
        return Err(format!("expected a project directory at {dir}"));
    }
    let mut space = if let Some(dest) = output {
        std::fs::create_dir(dest).map_err(|e| format!("{}: {e}", dest.display()))?;
        let private = dest.canonicalize().map_err(|e| e.to_string())?;
        let lock = evidence::lock(&private)?;
        Workspace { private, lock, temporary: true }
    } else {
        Workspace::open(&cache_root(), &root, keep)?
    };
    let out = space
        .private
        .join("build")
        .canonicalize()
        .map_err(|e| e.to_string())?;
    let (root, pinned) = if sealed {
        let private = space.private.join("inputs");
        let snapshot = snapshot::Snapshot::open(&root, &private)?;
        crate::exe::settings(&private)?;
        (private, Some(snapshot))
    } else {
        (root, None)
    };
    crate::proof_cache::enforce_budget();
    let mode = preparation(sealed)?;
    let mut session = Session {
        detached: output.is_some(),
        tokens: Default::default(),
        slots: mode.slots,
        pinned,
        history: Default::default(),
        boundary: None,
        prepared: None,
        operands: None,
        deferred: sealed.then(Deferred::default),
        temporary: space.temporary,
        inputs: Default::default(),
        config: config(&root)?,
        root,
        out,
        checker: None,
        tools: tools()?,
        worker: super::worker::Service::edit(sealed, mode.on_code, mode.pipeline)?,
        index: Default::default(),
    };
    if let Some(name) = once {
        if output.is_some() {
            let checked = session.prove(1, name)?;
            let record = format!(r#"{{"schema":"pel-unit-1","name":{},"conditional":true,{checked}}}"#, quoted(name));
            let path = space.private.join("unit.json");
            std::fs::write(&path, format!("{record}\n")).map_err(|e| e.to_string())?;
            space.temporary = false;
            println!("{record}");
            return Ok(());
        }
        return session.request(1, name);
    }
    let mut input = std::io::stdin().lock();
    let mut id = 0;
    while let Some(name) = crate::pool::await_command(&mut input).map_err(|e| e.to_string())? {
        id += 1;
        let _ = session.request(id, &name);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::unit_name;

    #[test]
    fn retention_limits_track_latest_success_for_each_target() {
        use super::{Changes, Dependencies, History, Verified};

        let mut history = History::default();
        let entry = |name: usize, id, size| Verified {
            id,
            input: id.to_string(),
            name: name.to_string(),
            answer: "a".repeat(size),
            dependencies: Some(Dependencies::default()),
        };
        for i in 0..20 {
            history.insert(entry(i, i, 20));
        }
        assert!(history.get("3").is_none());
        assert_eq!(history.get("4").unwrap().id, 4);
        history.insert(entry(4, 23, 1));
        assert_eq!(history.0.len(), 16);
        assert_eq!(history.get("4").unwrap().id, 23);
        history.insert(entry(7, 24, 3 << 20));
        history.insert(entry(3, 25, 2 << 20));
        assert_eq!(history.0.len(), 1);
        history.insert(entry(5, 26, 5 << 20));
        assert_eq!(history.0.len(), 1);
        assert_eq!(history.get("5").unwrap().id, 26);
        history.insert(entry(8, 27, 1));
        assert!(history.get("5").is_none());
        history.insert(Verified {
            dependencies: None,
            ..entry(9, 28, 1)
        });
        history.update("28", &Changes::default());
        assert_eq!(history.0.len(), 2);
        history.update("29", &Changes::default());
        assert!(history.get("9").is_none());
        assert_eq!(history.get("8").unwrap().id, 27);
        history.clear();
        assert!(history.get("8").is_none());
    }

    #[test]
    fn only_new_temporary_directories_are_removed() {
        let cache = std::env::temp_dir().join(format!("pel-edit-test-{}", std::process::id()));
        std::fs::create_dir(&cache).unwrap();
        let keep = super::Workspace::open(&cache, &cache, true).unwrap();
        let persistent = keep.private.join("kept");
        std::fs::write(&persistent, "kept").unwrap();
        let temp = super::Workspace::open(&cache, &cache, false).unwrap();
        let private = temp.private.clone();
        std::fs::write(private.join("scratch"), "temp").unwrap();
        drop(temp);
        assert!(!private.exists());
        let swapped = super::Workspace::open(&cache, &cache, false).unwrap();
        let other = swapped.private.clone();
        let lock = other.join("build/.pel-lock");
        std::fs::rename(&lock, lock.with_extension("previous")).unwrap();
        std::fs::write(&lock, "replacement").unwrap();
        drop(swapped);
        assert_eq!(std::fs::read_to_string(&lock).unwrap(), "replacement");
        drop(keep);
        assert_eq!(std::fs::read_to_string(persistent).unwrap(), "kept");
        std::fs::remove_dir_all(cache).unwrap();
    }

    #[test]
    fn only_local_names_can_select_output_files() {
        assert!(unit_name("copy__pel_u8"));
        assert!(unit_name("helper_12"));
        for bad in [
            "",
            "..",
            "../main",
            "main.pel",
            "name\\name",
            "a/b",
            "0_a",
            "a\tb",
            "a\nb",
            &"x".repeat(201),
        ] {
            assert!(!unit_name(bad));
        }
    }
}
