use crate::protocol;
use pel_prover::{library, request};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::io;
use std::thread;

fn unpack(
    mut message: Vec<String>,
) -> Result<(Vec<String>, HashMap<String, Option<String>>), String> {
    let count = message
        .first()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0 && n < message.len())
        .ok_or("invalid prover arguments")?;
    let mut options = HashMap::new();
    for entry in message.drain(count + 1..) {
        let (key, value) = match entry.split_once('=') {
            Some((key, value)) => (key, Some(value.to_owned())),
            None => (entry.as_str(), None),
        };
        let allowed = if request::Search::OPTIONS.contains(&key) {
            matches!(value.as_deref(), Some("0" | "1"))
        } else {
            matches!(
                key,
                "PEL_LABEL_RECORD"
                    | "PEL_LABEL_COMPACT"
                    | "PEL_FOCUS"
                    | "PEL_BRIEF_LOG"
                    | "PEL_CLAUSE_LOG"
                    | "PEL_LABEL_STEPS"
                    | "PEL_LABEL_CERT"
                    | "PEL_PLACES"
                    | "PEL_LABEL_GIVEN"
                    | "PEL_CERT_TOP"
                    | "PEL_ADMIT"
                    | "PEL_SKIP_FAILED"
                    | "PEL_GIVEN"
                    | "PEL_GIVEN_CHECK"
                    | "PEL_GOALS"
            )
        };
        if !allowed || options.insert(key.to_owned(), value).is_some() {
            return Err(format!("invalid prover option {key}"));
        }
    }
    message.remove(0);
    Ok((message, options))
}

type Options = HashMap<String, Option<String>>;
type Response = (Caches, [String; 3]);

#[derive(Default)]
struct Caches {
    imports: library::Cache,
    shelf: Option<pel_prover::resident::Shelf>,
    scripts: pel_prover::tactic::Scripts,
    tableaux: pel_prover::arith::Tableaux,
    choices: pel_prover::cert::Choices,
    fragments: pel_prover::fragments::Fragments,
    reads: Option<pel_prover::tactic::Reads>,
}

struct Job {
    args: Vec<String>,
    options: Options,
    cache: Caches,
}

impl Job {
    fn run(mut self, prepared: Option<super::Prepared>, retirement: &mut Option<super::Script>) -> Response {
        let compact = self.args.iter().any(|x| x == "--compact")
            && self.args.iter().any(|x| x == "--export")
            && !self.args.iter().any(|x| matches!(x.as_str(), "--units" | "--again" | "-v"))
            && self.options.is_empty();
        request::begin(self.options);
        pel_prover::stats::begin_request();
        pel_prover::tactic::clear_stats();
        let ok = self.cache.scripts.scoped(|| {
            self.cache.tableaux.scoped(|| {
                self.cache.choices.scoped(|| {
                    self.cache.fragments.scoped(|| {
                        let execute = || super::execute(self.args, Some(&mut self.cache.imports), prepared, retirement);
                        match &mut self.cache.shelf {
                            Some(shelf) => shelf.scoped(compact, execute),
                            None => execute(),
                        }
                    })
                })
            })
        });
        let (out, err) = request::finish();
        self.cache.reads = retirement.as_ref().and_then(|s| s.ctx.reads());
        let status = if ok { "ok" } else { "failed" };
        (self.cache, [status.to_string(), out, err])
    }

    fn script(&self) -> Option<(String, Option<String>)> {
        use pel_prover::syntax::{lex, Tok};
        let mut args = self.args.as_slice();
        while let [arg, path, rest @ ..] = args {
            if arg != "--use" {
                break;
            }
            if path.starts_with('-') {
                return None;
            }
            args = rest;
        }
        let [file, tail @ ..] = args else {
            return None;
        };
        let compact = self.cache.shelf.is_some();
        let tail = match tail {
            [flag, rest @ ..] if compact && flag == "--compact" => rest,
            _ if compact => return None,
            _ => tail,
        };
        let [save, library, export, proof, names @ ..] = tail else {
            return None;
        };
        if save != "--save"
            || export != "--export"
            || !self.options.is_empty()
            || [file, library, proof].iter().any(|p| p.starts_with('-'))
        {
            return None;
        }
        let info = std::fs::metadata(file).ok()?;
        if !info.is_file() || info.len() > 1 << 20 {
            return None;
        }
        let text = std::fs::read_to_string(file).ok()?;
        if let [name] = names {
            let start = text.trim_start();
            return ((compact || name.len() + text.len() <= 64 << 10)
                && !name.starts_with('-')
                && (start.starts_with("theorem ") || compact && start.starts_with("define ")))
            .then(|| (text, Some(name.clone())));
        }
        if compact || !names.is_empty() {
            return None;
        }
        let mut start = true;
        for (token, _) in lex(&text).ok()? {
            if start && !matches!(&token, Tok::Id(word) if word == "define") {
                return None;
            }
            start = matches!(token, Tok::Sym(word) if word == ";");
        }
        start.then_some((text, None))
    }

    fn fresh(self, stack: usize) -> Result<Response, String> {
        let (send, result) = std::sync::mpsc::sync_channel(1);
        let handle = thread::Builder::new()
            .stack_size(stack)
            .spawn(move || {
                let mut retirement = None;
                let response = self.run(None, &mut retirement);
                let _ = send.send(response);
                drop(retirement);
            })
            .map_err(|e| e.to_string())?;
        match result.recv() {
            Ok(response) => {
                retire(handle)?;
                Ok(response)
            }
            Err(_) => {
                let _ = handle.join();
                Err("proof worker panicked".to_string())
            }
        }
    }
}

thread_local! {
    static RETIRING: std::cell::RefCell<Option<thread::JoinHandle<()>>> = const { std::cell::RefCell::new(None) };
}

fn retire(handle: thread::JoinHandle<()>) -> Result<(), String> {
    match RETIRING.with_borrow_mut(|slot| slot.replace(handle)) {
        Some(old) => old.join().map_err(|_| "proof cleanup panicked".to_string()),
        None => Ok(()),
    }
}

fn retired() -> Result<(), String> {
    match RETIRING.with_borrow_mut(Option::take) {
        Some(old) => old.join().map_err(|_| "proof cleanup panicked".to_string()),
        None => Ok(()),
    }
}

type Inputs = (Vec<String>, Option<String>);

struct Pending {
    prefix: library::Prefix,
    tx: std::sync::mpsc::SyncSender<(Job, Inputs)>,
    result: std::sync::mpsc::Receiver<Response>,
    handle: thread::JoinHandle<()>,
}

fn imports(args: &[String]) -> impl Iterator<Item = &str> {
    args.windows(2)
        .filter(|w| w[0] == "--use")
        .map(|w| w[1].as_str())
}

impl Pending {
    fn start(prefix: library::Prefix, stack: usize) -> Option<Self> {
        let (tx, rx) = std::sync::mpsc::sync_channel::<(Job, Inputs)>(0);
        let (send, result) = std::sync::mpsc::sync_channel(1);
        let plan = prefix.clone();
        let handle = thread::Builder::new()
            .stack_size(stack)
            .spawn(move || {
                let Ok(mut script) = plan.prepare() else {
                    return;
                };
                let Ok((job, (inputs, source))) = rx.recv() else {
                    return;
                };
                let _observation = source
                    .as_ref()
                    .filter(|text| job.cache.shelf.is_some() || text.trim_start().starts_with("theorem "))
                    .map(|_| script.ctx.observe());
                let mut retirement = None;
                let response = job.run(Some((script, inputs, source)), &mut retirement);
                let _ = send.send(response);
                drop(retirement);
            })
            .ok()?;
        Some(Self { prefix, tx, result, handle })
    }

    fn stop(self) {
        drop(self.tx);
        let _ = self.handle.join();
    }

    fn run(
        self,
        job: Job,
        stack: usize,
        background: Option<&mut Option<thread::JoinHandle<()>>>,
    ) -> Result<Response, String> {
        let Some(inputs) = self.prefix.inputs(imports(&job.args)) else {
            self.stop();
            return job.fresh(stack);
        };
        self.dispatch(job, (inputs, None), stack, background, None)
    }

    fn dispatch(
        self,
        job: Job,
        inputs: Inputs,
        stack: usize,
        background: Option<&mut Option<thread::JoinHandle<()>>>,
        prepare: Option<&mut Option<Pending>>,
    ) -> Result<Response, String> {
        if let Err(e) = self.tx.send((job, inputs)) {
            self.stop();
            let (job, _) = e.0;
            return job.fresh(stack);
        }
        if let Some(slot) = prepare {
            *slot = self.prefix.signature().and_then(|plan| Pending::start(plan, stack));
        }
        let response = self.result.recv();
        if let (Some(previous), Ok((_, status))) = (background, &response) {
            if status[0] == "ok" {
                if let Some(old) = previous.replace(self.handle) {
                    old.join().map_err(|_| "proof cleanup panicked".to_string())?;
                }
                return response.map_err(|_| "proof worker stopped".into());
            }
        }
        match response {
            Ok(response) => {
                retire(self.handle)?;
                Ok(response)
            }
            Err(_) => {
                self.handle.join().map_err(|_| "proof worker panicked".to_string())?;
                Err("proof worker stopped".into())
            }
        }
    }
}

#[derive(Default)]
struct Lessons {
    scripts: Vec<(String, String)>,
    reads: BTreeSet<String>,
    full: Option<library::Prefix>,
}

impl Lessons {
    fn learn(
        &mut self,
        prefix: library::Prefix,
        script: Option<(String, String)>,
        mut reads: pel_prover::tactic::Reads,
    ) -> Option<library::Prefix> {
        if self.scripts.len() >= 8
            || self.reads.len() + reads.names.len() > 4096
            || self
                .reads
                .iter()
                .chain(&reads.names)
                .map(String::len)
                .sum::<usize>()
                > 1 << 20
        {
            return None;
        }
        reads.names.extend(self.reads.iter().cloned());
        if self.full.is_some() && reads.names.len() == self.reads.len() {
            self.scripts.extend(script);
            return None;
        }
        if script.is_none() {
            reads.retain_ordinary();
        }
        let selected = prefix.select(Some(&reads))?;
        self.full = Some(prefix);
        self.reads = reads.names;
        self.scripts.extend(script);
        Some(selected)
    }
}

#[derive(Default)]
struct Plans {
    pipeline: bool,
    retiring: Option<thread::JoinHandle<()>>,
    ready: Option<Pending>,
    definitions: Option<Pending>,
    proofs: Lessons,
    last: Option<library::Prefix>,
    prior: VecDeque<(&'static str, String, library::Prefix)>,
    pending: HashMap<&'static str, Pending>,
}

const ROLES: [&str; 2] = ["_body", "_code"];

fn output(args: &[String], pipeline: bool) -> Option<(&'static str, String, String)> {
    if args.iter().any(|a| a == "--still") || !args.iter().any(|a| a == "--export") {
        return None;
    }
    let saved = args.windows(2).find(|w| w[0] == "--save")?;
    let stem = std::path::Path::new(&saved[1]).file_stem()?.to_str()?;
    let extra = ["_face", "_shape", "_draft", "_rules", "_loading", "_operand"];
    ROLES.iter().chain(extra.iter().filter(|_| pipeline)).find_map(|&role| {
        stem.strip_suffix(role)
            .map(|n| (role, n.to_owned(), saved[1].clone()))
    })
}

impl Plans {
    fn stop(&mut self) {
        if let Some(handle) = self.retiring.take() {
            let _ = handle.join();
        }
        self.last = None;
        if let Some(item) = self.ready.take() {
            item.stop();
        }
        if let Some(item) = self.definitions.take() {
            item.stop();
        }
        self.proofs = Lessons::default();
        for (_, pending) in self.pending.drain() {
            pending.stop();
        }
    }

    fn remember(&mut self, role: &'static str, name: String, prefix: Option<library::Prefix>) {
        self.prior
            .retain(|(key, target, _)| *key != role || *target != name);
        if let Some(plan) = prefix {
            self.prior.push_back((role, name, plan));
        }
        let mut remaining = 16usize << 20;
        let count = self
            .prior
            .iter()
            .rev()
            .take(32)
            .take_while(|(_, target, plan)| {
                if let Some(rest) = remaining.checked_sub(target.len() + plan.weight()) {
                    remaining = rest;
                    true
                } else {
                    false
                }
            })
            .count();
        self.prior.drain(..self.prior.len() - count);
    }

    fn start(&mut self, name: &str, count: usize, stack: usize) {
        self.stop();
        for &role in &ROLES[..count] {
            let Some((_, _, prefix)) = self
                .prior
                .iter()
                .rev()
                .find(|(key, target, _)| *key == role && target == name)
            else {
                continue;
            };
            if let Some(ready) = Pending::start(prefix.clone(), stack) {
                self.pending.insert(role, ready);
            }
        }
    }

    fn ahead(&mut self, role: &'static str, name: &str, stack: usize) {
        if self.pending.contains_key(role) {
            return;
        }
        let Some((_, _, prefix)) = self.prior.iter().rev().find(|(key, target, _)| *key == role && target == name) else {
            return;
        };
        let Some(prefix) = prefix.common() else {
            return;
        };
        if let Some(ready) = Pending::start(prefix, stack) {
            self.pending.insert(role, ready);
        }
    }

    fn prepared(
        &mut self,
        ready: Pending,
        job: Job,
        inputs: Vec<String>,
        stack: usize,
    ) -> Result<Response, String> {
        let script = if !pel_prover::heap::tight() {
            job.script()
        } else {
            None
        };
        if let Some((source, Some(export))) = script {
            let key = (source, export);
            let compact = job.cache.shelf.is_some();
            let projected = if compact {
                self.proofs.full.is_some()
            } else {
                self.proofs.scripts.contains(&key)
            };
            let (ready, job, inputs) = if projected {
                let next = Pending::start(ready.prefix.clone(), stack);
                let args = job.args.clone();
                let result = ready.dispatch(
                    job,
                    (inputs, Some(key.0.clone())),
                    stack,
                    Some(&mut self.retiring),
                    None,
                )?;
                if result.1[0] == "ok" {
                    self.ready = next;
                    return Ok(result);
                }
                self.proofs.scripts.retain(|prior| prior != &key);
                let retry = Job {
                    args,
                    options: Default::default(),
                    cache: Caches { shelf: result.0.shelf, ..Default::default() },
                };
                let checked = next
                    .as_ref()
                    .and_then(|worker| worker.prefix.inputs(imports(&retry.args)));
                let same = matches!(retry.script(), Some((text, Some(name))) if text == key.0 && name == key.1);
                match (next, checked, same) {
                    (Some(worker), Some(inputs), true) => (worker, retry, inputs),
                    (worker, _, _) => {
                        if let Some(worker) = worker {
                            worker.stop();
                        }
                        self.stop();
                        return retry.fresh(stack);
                    }
                }
            } else {
                (ready, job, inputs)
            };
            let (worker, previous) = if let Some(full) = &self.proofs.full {
                let previous = ready.prefix.clone();
                ready.stop();
                let Some(worker) = Pending::start(full.clone(), stack) else {
                    return job.fresh(stack);
                };
                (worker, Some(previous))
            } else {
                (ready, None)
            };
            let prefix = worker.prefix.clone();
            let mut result = worker.dispatch(
                job,
                (inputs, Some(key.0.clone())),
                stack,
                Some(&mut self.retiring),
                None,
            )?;
            let learned = result
                .0
                .reads
                .take()
                .and_then(|reads| self.proofs.learn(prefix, (!compact).then_some(key), reads));
            if let Some(next) = learned.or(previous.filter(|_| !compact)) {
                self.ready = Pending::start(next, stack);
            }
            return Ok(result);
        }
        let source = script.map(|(text, _)| text);
        let (worker, prepare) =
            if let Some(light) = source.as_ref().and_then(|_| self.definitions.take()) {
                self.ready = Some(ready);
                self.definitions = Pending::start(light.prefix.clone(), stack);
                (light, false)
            } else if let Some(full) = &self.proofs.full {
                self.ready = Some(ready);
                if source.is_some() {
                    self.definitions = full
                        .signature()
                        .and_then(|plan| Pending::start(plan, stack));
                }
                return job.fresh(stack);
            } else {
                self.ready = Pending::start(ready.prefix.clone(), stack);
                (ready, source.is_some())
            };
        worker.dispatch(
            job,
            (inputs, source),
            stack,
            Some(&mut self.retiring),
            prepare.then_some(&mut self.definitions),
        )
    }

    fn preload(&mut self, job: Job, stack: usize, count: usize) -> Result<Response, String> {
        let paths: Vec<_> = imports(&job.args).take(count).map(str::to_owned).collect();
        let mut result = if let Some(ready) = self.ready.take() {
            if let Some(inputs) = ready.prefix.inputs(imports(&job.args)) {
                self.prepared(ready, job, inputs, stack)?
            } else {
                ready.stop();
                self.stop();
                job.fresh(stack)?
            }
        } else {
            job.fresh(stack)?
        };
        if result.1[0] != "ok" {
            if result.0.shelf.is_none() || self.ready.is_none() {
                self.stop();
            }
        } else if paths.len() == count && self.ready.is_none() {
            self.stop();
            let retain = result.0.shelf.is_none() && !pel_prover::heap::tight();
            self.ready = result.0.imports.prefix(paths.iter().map(String::as_str))
                .map(|prefix| if retain { prefix.capture() } else { prefix })
                .and_then(|prefix| Pending::start(prefix, stack));
        }
        Ok(result)
    }

    fn run(&mut self, job: Job, stack: usize) -> Result<Response, String> {
        let Some((role, name, file)) = output(&job.args, self.pipeline) else {
            return job.fresh(stack);
        };
        let paths: Vec<_> = imports(&job.args)
            .take_while(|path| {
                let stop: &[&str] = if self.pipeline && role == "_body" {
                    &["_code.lib", "_draft.lib"]
                } else {
                    &["_code.lib", "_draft.lib", "_face.lib", "_shape.lib"]
                };
                !stop.iter()
                    .any(|suffix| path.ends_with(suffix))
            })
            .map(str::to_owned)
            .collect();
        let next = if self.pipeline {
            self.ready.take()
        } else {
            self.pending.remove(role)
        };
        if self.pipeline && role != "_body" {
            self.ready = next
                .as_ref()
                .and_then(|p| {
                    let prefix = if role == "_face" || role == "_shape" {
                        p.prefix.stable(None)?
                    } else {
                        p.prefix.clone()
                    };
                    Pending::start(prefix, stack)
                });
        }
        let mut result = match next {
            Some(pending) => pending.run(job, stack, self.pipeline.then_some(&mut self.retiring))?,
            None => job.fresh(stack)?,
        };
        if result.1[0] == "ok" {
            if self.pipeline {
                if self.ready.is_none() {
                    self.ready = result
                        .0
                        .imports
                        .prefix(paths.iter().map(String::as_str))
                        .and_then(|prefix| {
                            if role == "_body" && prefix.weight() <= 16 << 20 {
                                let next = prefix.stable(self.last.as_ref());
                                self.last = Some(prefix);
                                next
                            } else {
                                prefix.shared(&file)
                            }
                        })
                        .and_then(|prefix| Pending::start(prefix, stack));
                }
            } else {
                let prefix = result.0.imports.prefix(paths.iter().map(String::as_str));
                self.remember(role, name.clone(), prefix);
                self.ahead(role, &name, stack);
            }
        } else if self.pipeline {
            self.stop();
        }
        Ok(result)
    }
}

impl Drop for Plans {
    fn drop(&mut self) {
        self.stop();
    }
}

pub enum Mode {
    Standard,
    Pipeline,
    Preload(usize),
    Resident(usize),
}

pub fn serve(stack: usize, mode: Mode) -> Result<(), String> {
    let pipeline = matches!(mode, Mode::Pipeline);
    let mut cache = Caches::default();
    if let Mode::Resident(count) = mode {
        cache.shelf = Some(pel_prover::resident::Shelf::new(count));
    }
    let mut plans = Plans::default();
    plans.pipeline = pipeline;
    let mut input = io::stdin().lock();
    let output = io::stdout();
    while let Some(message) = protocol::receive(&mut input).map_err(|e| e.to_string())? {
        let (args, options) = unpack(message)?;
        let response = if args.first().is_some_and(|a| a == "--prepare") {
            if !matches!(mode, Mode::Standard) {
                return Err("automatic preparation is already active".into());
            }
            let [_, name, count] = args.as_slice() else {
                return Err("invalid import preparation".into());
            };
            let count = count
                .parse::<usize>()
                .ok()
                .filter(|&n| n <= ROLES.len())
                .ok_or("invalid preparation count")?;
            plans.start(name, count, stack);
            ["ok".into(), plans.pending.len().to_string(), String::new()]
        } else {
            let job = Job { args, options, cache };
            let (next, response) = match mode {
                Mode::Preload(count) | Mode::Resident(count) => plans.preload(job, stack, count)?,
                _ => plans.run(job, stack)?,
            };
            cache = next;
            response
        };
        protocol::send(output.lock(), &response).map_err(|e| e.to_string())?;
    }
    retired()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn optional_roles_use_only_pipeline_slots() {
        for role in ["_face", "_draft", "_rules", "_shape", "_loading", "_operand", "_code", "_body"] {
            let file = format!("dir/other_code{role}.lib");
            let mut args = vec!["--save".to_string(), file.clone()];
            assert!(output(&args, true).is_none());
            args.extend(["--export".into(), "proof".into()]);
            assert_eq!(output(&args, true), Some((role, "other_code".into(), file)));
            assert_eq!(output(&args, false).is_some(), ROLES.contains(&role));
            args.push("--still".into());
            assert!(output(&args, true).is_none());
        }
    }

    #[test]
    fn stale_or_invalid_prepared_inputs_cannot_bypass_the_current_import() {
        let file = std::env::temp_dir().join(format!("pel-import-{}.lib", std::process::id()));
        std::fs::File::create_new(&file).unwrap();
        let path = file.to_str().unwrap().to_string();
        let mut cache = library::Cache::default();
        let stack = 16 << 20;
        let mut run = |prepared: &str, actual: &str| {
            cache.prepare(&[(&path, prepared.into())], &mut Default::default()).unwrap();
            let prefix = cache.prefix(std::iter::once(path.as_str())).unwrap();
            let pending = Pending::start(prefix, stack).unwrap();
            std::fs::write(&file, actual).unwrap();
            let job = Job {
                args: vec!["--use".to_string(), path.clone()],
                options: Default::default(), cache: Default::default(),
            };
            pending.run(job, stack, None).unwrap().1[0].clone()
        };
        let invalid = "a 1 999\n";
        let results = [run("", invalid), run(invalid, invalid), run(invalid, ""), run("", "")];
        std::fs::remove_file(file).unwrap();
        assert_eq!(results, ["failed", "failed", "ok", "ok"]);
    }

    #[test]
    fn preloading_rechecks_each_current_import_and_recovers() {
        let dir = std::env::temp_dir().join(format!("pel-preload-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let a = dir.join("a.lib");
        let b = dir.join("b.lib");
        let c = dir.join("c.lib");
        std::fs::write(&a, "").unwrap();
        std::fs::write(&b, "").unwrap();
        std::fs::write(&c, "a 1 999\n").unwrap();
        let mut plans = Plans::default();
        let mut cache = Caches::default();
        let mut run = |files: &[&std::path::Path]| {
            let args = files.iter().flat_map(|p| ["--use".into(), p.display().to_string()]).collect();
            let job = Job { args, options: Default::default(), cache: std::mem::take(&mut cache) };
            let (next, reply) = plans.preload(job, 16 << 20, 2).unwrap();
            cache = next;
            (reply[0] == "ok", plans.ready.is_some())
        };
        assert_eq!(run(&[&a]), (true, false));
        assert_eq!(run(&[&a, &b]), (true, true));
        assert_eq!(run(&[&a, &b]), (true, true));
        assert_eq!(run(&[&a, &c]), (false, false));
        assert_eq!(run(&[&a, &b]), (true, true));
        std::fs::write(&b, "a 1 999\n").unwrap();
        assert_eq!(run(&[&a, &b]), (false, false));
        std::fs::write(&b, "").unwrap();
        assert_eq!(run(&[&a, &b]), (true, true));
        assert_eq!(run(&[&a, &b, &c]), (false, false));
        assert_eq!(run(&[&a, &b]), (true, true));
        assert_eq!(run(&[&a]), (true, false));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn definition_jobs_leave_proof_imports_ready_and_recheck_input_bytes() {
        let folder = std::env::temp_dir().join(format!("pel-definitions-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let basis = folder.join("base.lib");
        let later = folder.join("later.lib");
        let file = folder.join("module.thy");
        let saved = folder.join("module.lib");
        let trace = folder.join("module.holproof");
        let text = "ta bool\nta fun 0 0\nc T 0\nfact claim false 0\nfact busy_def true 0\nb 0\nl x 1 1\nc T 0\na 2 3\ndefine known 4\n";
        std::fs::write(&basis, text).unwrap();
        std::fs::write(&later, "ta bool\nc T 0\nfact claim false 0\n").unwrap();
        let mut plans = Plans::default();
        let mut cache = Caches::default();
        let mut run = |source: &str, extra: bool| {
            std::fs::write(&file, source).unwrap();
            let mut args = vec!["--use".into(), basis.display().to_string()];
            if extra {
                args.extend(["--use".into(), later.display().to_string()]);
            }
            args.extend([
                file.display().to_string(), "--save".into(), saved.display().to_string(),
                "--export".into(), trace.display().to_string(),
            ]);
            let job = Job { args, options: Default::default(), cache: std::mem::take(&mut cache) };
            let prior = plans.ready.as_ref().map(|p| p.handle.thread().id());
            let (next, reply) = plans.preload(job, 16 << 20, 1).unwrap();
            cache = next;
            let same = prior.is_some_and(|id| plans.ready.as_ref().is_some_and(|p| p.handle.thread().id() == id));
            (reply, same, plans.definitions.is_some())
        };
        let definition = "define copy = known; define again = copy;";
        let outputs = || (std::fs::read(&saved).unwrap(), std::fs::read(&trace).unwrap());
        let proof = "define copy = known; theorem example: T proof apply claim qed";
        assert_eq!(run(proof, false).0[0], "ok");
        let (reply, same, lighter) = run(proof, false);
        assert_eq!(reply[0], "ok", "{reply:?}");
        assert!(!same && !lighter);
        let (reply, same, lighter) = run(definition, false);
        assert_eq!(reply[0], "ok", "{reply:?}");
        assert!(!same && lighter);
        let expected = outputs();
        let (reply, same, lighter) = run(definition, false);
        assert_eq!(reply[0], "ok", "{reply:?}");
        assert!(same && lighter);
        assert_eq!(outputs(), expected);
        let (reply, same, _) = run(proof, false);
        assert_eq!(reply[0], "ok", "{reply:?}");
        assert!(!same);
        let (reply, same, lighter) = run("define busy = known;", false);
        assert_eq!(reply[0], "failed");
        assert!(reply[2].contains("busy_def already exists"), "{reply:?}");
        assert!(!same && !lighter);
        assert_eq!(run(definition, false).0[0], "ok");
        assert!(run(definition, false).2);
        let (reply, _, lighter) = run(definition, true);
        assert_eq!(reply[0], "failed");
        assert!(reply[2].contains("claim already exists"), "{reply:?}");
        assert!(!lighter);
        assert_eq!(run(definition, false).0[0], "ok");
        assert!(run(definition, false).2);
        std::fs::write(&basis, text.replace("claim false 0", "claim false 9")).unwrap();
        let (reply, _, lighter) = run(definition, false);
        assert_eq!(reply[0], "failed");
        assert!(reply[2].contains("bad term number"), "{reply:?}");
        assert!(!lighter);
        std::fs::write(&basis, text).unwrap();
        assert_eq!(run(definition, false).0[0], "ok");
        assert_eq!(outputs(), expected);
        std::fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn preloaded_simplification_keeps_implicit_laws_and_rechecks_new_aliases() {
        let folder = std::env::temp_dir().join(format!("pel-apart-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let stack = 16 << 20;
        let args = |name: &str, script: &str, imports: &[&str]| {
            let path = |s: &str| folder.join(s).display().to_string();
            let file = path(&format!("{name}.thy"));
            std::fs::write(&file, script).unwrap();
            let mut args: Vec<_> = imports
                .iter()
                .flat_map(|p| ["--use".into(), path(p)])
                .collect();
            args.extend([
                file,
                "--save".into(),
                path(&format!("{name}.lib")),
                "--export".into(),
                path(&format!("{name}.proof")),
                name.into(),
            ]);
            args
        };
        let fresh = |args| {
            let job = Job {
                args,
                options: Default::default(),
                cache: Default::default(),
            };
            let (_, reply) = job.fresh(stack).unwrap();
            assert_eq!(reply[0], "ok", "{reply:?}");
        };
        let outputs = || {
            (
                std::fs::read(folder.join("answer.lib")).unwrap(),
                std::fs::read(folder.join("answer.proof")).unwrap(),
            )
        };
        let warm = |plans: &mut Plans, args: &[String]| {
            let job = Job {
                args: args.to_vec(),
                options: Default::default(),
                cache: Default::default(),
            };
            let (_, reply) = plans.preload(job, stack, 1).unwrap();
            assert_eq!(reply[0], "ok", "{reply:?}");
            outputs()
        };
        fresh(args("apart", "define marked (x:bool) = T; define hollow (x:bool) = F;
            theorem apart [simp]: !x y. ~(marked x = hollow y) proof simp [marked_def, hollow_def]; intro; taut qed
            theorem idle: !p. p ==> p proof intro; taut qed", &[]));
        let basis = ["apart.lib"];
        let proof = "theorem answer: ~(marked T = hollow F) proof simp qed";
        let implicit = args("answer", proof, &basis);
        fresh(implicit.clone());
        let expected = outputs();
        let mut plans = Plans::default();
        for _ in 0..4 {
            assert_eq!(warm(&mut plans, &implicit), expected);
        }
        assert!(plans.proofs.reads.contains("apart"));
        drop(plans);
        let mut plans = Plans::default();
        let explicit = args(
            "answer",
            &proof.replace("simp", "simp [other]"),
            &["apart.lib", "other.lib"],
        );
        for (script, used) in [
            (
                "theorem other: ~(marked T = hollow F) proof simp qed",
                false,
            ),
            (
                "theorem other: !u v. ~(marked u = hollow v) proof apply apart qed",
                true,
            ),
        ] {
            fresh(args("other", script, &basis));
            fresh(explicit.clone());
            let expected = outputs();
            for _ in 0..3 {
                assert_eq!(warm(&mut plans, &explicit), expected);
            }
            assert_eq!(plans.proofs.reads.contains("apart"), used);
        }
        std::fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn resident_imports_follow_new_scripts_and_current_bytes() {
        let dir = std::env::temp_dir().join(format!("pel-resident-imports-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let path = |name| dir.join(name).display().to_string();
        let basis = path("basis.lib");
        let source = path("module.thy");
        let trace = path("module.holproof");
        let saved = path("module.lib");
        let stack = 16 << 20;
        let install = |value: &str| {
            let input = path("basis.thy");
            let apart = if value == "F" {
                "theorem apart [simp]: !x y. ~(marked x = hollow y)
                    proof simp [marked_def, hollow_def]; intro; taut qed"
            } else {
                ""
            };
            let text = format!("define marked (x:bool) = T;
                define hollow (x:bool) = {value};
                theorem idle: T proof taut qed
                theorem idle_pair [simp]: !x y. ~((x /\\ ~x) = (y \\/ ~y)) proof intro; taut qed
                {apart}");
            std::fs::write(&input, text).unwrap();
            let job = Job {
                args: vec![input, "--save".into(), basis.clone(), "--export".into(), path("basis.proof")],
                options: Default::default(),
                cache: Default::default(),
            };
            let (_, reply) = job.fresh(stack).unwrap();
            assert_eq!(reply[0], "ok", "{reply:?}");
        };
        let mut plans = Plans::default();
        let mut cache = Caches {
            shelf: Some(pel_prover::resident::Shelf::new(1)),
            ..Default::default()
        };
        let mut run = |law: &str, compact: bool| {
            std::fs::write(&source, format!("define local = T; theorem done: {law} qed")).unwrap();
            let mut args = vec!["--use".into(), basis.clone(), source.clone()];
            if compact {
                args.push("--compact".into());
            }
            args.extend(["--save".into(), saved.clone(), "--export".into(), trace.clone(), "done".into()]);
            let job = Job {
                args,
                options: Default::default(),
                cache: std::mem::take(&mut cache),
            };
            let (next, reply) = plans.preload(job, stack, 1).unwrap();
            cache = next;
            assert!(cache.shelf.is_some());
            (reply, plans.proofs.reads.clone())
        };
        install("F");
        let idle = "T proof apply idle";
        let pair = "~(marked T = hollow F) proof simp";
        assert_eq!(run(idle, true).0[0], "ok");
        let (ok, reads) = run(idle, true);
        assert!(ok[0] == "ok" && reads.contains("idle") && !reads.contains("apart"));
        let (ok, reads) = run(pair, true);
        assert!(ok[0] == "ok" && reads.contains("apart") && !reads.contains("idle_pair"), "{ok:?} {reads:?}");
        let before = std::fs::read(&trace).unwrap();
        assert_eq!(run(idle, true).0[0], "ok");
        assert_eq!(run(pair, true).0[0], "ok");
        assert_eq!(std::fs::read(&trace).unwrap(), before);
        let (invalid, reads) = run("F proof taut", false);
        assert_eq!(invalid[0], "failed");
        assert!(reads.contains("apart"));
        install("T");
        assert_eq!(run(pair, true).0[0], "failed");
        assert_eq!(run(idle, true).0[0], "ok");
        install("F");
        assert_eq!(run(pair, true).0[0], "ok");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn proof_imports_follow_lookups_and_retry_even_if_an_alternative_succeeds() {
        let folder = std::env::temp_dir().join(format!("pel-proof-imports-{}", std::process::id()));
        std::fs::create_dir(&folder).unwrap();
        let basis = folder.join("base.lib");
        let later = folder.join("later.lib");
        let file = folder.join("module.thy");
        let saved = folder.join("module.lib");
        let trace = folder.join("module.holproof");
        let text = "ta bool\nc T 0\nfact second false 0\nfact safe false 0\nfact other false 0\nfact idle false 0\n";
        let suffix = "ta bool\nc T 0\nc F 0\nfact first false 0\n";
        let proof = "theorem result: T proof note known safe; { apply first | apply second | apply safe } qed";
        std::fs::write(&basis, text).unwrap();
        std::fs::write(&later, suffix).unwrap();
        let mut plans = Plans::default();
        let mut cache = Caches::default();
        let mut run = |source: &str| {
            std::fs::write(&file, source).unwrap();
            let args = vec![
                "--use".into(),
                basis.display().to_string(),
                "--use".into(),
                later.display().to_string(),
                file.display().to_string(),
                "--save".into(),
                saved.display().to_string(),
                "--export".into(),
                trace.display().to_string(),
                "result".into(),
            ];
            let job = Job {
                args,
                options: Default::default(),
                cache: std::mem::take(&mut cache),
            };
            let (next, reply) = plans.preload(job, 16 << 20, 1).unwrap();
            cache = next;
            (
                reply,
                plans.proofs.scripts.len(),
                plans.proofs.reads.clone(),
            )
        };
        let outputs = || {
            (
                std::fs::read_to_string(&saved).unwrap(),
                std::fs::read(&trace).unwrap(),
            )
        };
        let (answer, count, _) = run(proof);
        assert_eq!(answer[0], "ok", "{answer:?}");
        assert_eq!(count, 0);
        let first = outputs();
        let (answer, count, reads) = run(proof);
        assert_eq!(answer[0], "ok", "{answer:?}");
        assert_eq!(count, 1);
        assert!(reads.contains("safe") && !reads.contains("second"));
        assert_eq!(run(proof).1, 1);
        assert_eq!(outputs(), first);
        std::fs::write(&later, suffix.replace("first false 0", "first false 1")).unwrap();
        let (answer, count, reads) = run(proof);
        assert_eq!(answer[0], "ok", "{answer:?}");
        assert_eq!(count, 1);
        assert!(reads.contains("second") && reads.contains("safe"));
        let second = outputs();
        assert!(second.0.contains("read f second "), "{}", second.0);
        assert_ne!(first.1, second.1);
        std::fs::write(&later, suffix).unwrap();
        assert_eq!(run(proof).2, reads);
        assert_eq!(outputs(), first);
        std::fs::write(&later, suffix.replace("first false 0", "first false 1")).unwrap();
        assert_eq!(run(proof).2, reads);
        assert_eq!(outputs(), second);
        let changed = "theorem result: T proof apply other qed";
        assert_eq!(run(changed).1, 2);
        assert!(outputs().0.contains("read f other "));
        for n in 1..=8 {
            assert_eq!(
                run(&format!("{changed}{}", " ".repeat(n))).1,
                (n + 2).min(8)
            );
        }
        std::fs::write(&later, format!("{suffix}fact idle false 0\n")).unwrap();
        let (answer, count, _) = run(changed);
        assert_eq!(answer[0], "failed");
        assert!(answer[2].contains("idle already exists"), "{answer:?}");
        assert_eq!(count, 0);
        std::fs::write(&later, suffix).unwrap();
        assert_eq!(run(proof).0[0], "ok");
        assert_eq!(run(proof).1, 1);
        std::fs::write(&basis, text.replace("other false 0", "other false 9")).unwrap();
        let (answer, count, _) = run(proof);
        assert_eq!(answer[0], "failed");
        assert!(answer[2].contains("bad term number"), "{answer:?}");
        assert_eq!(count, 0);
        std::fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn successful_imports_are_bounded_by_role_and_target() {
        let mut plans = Plans::default();
        let mut cache = library::Cache::default();
        let path = "original.lib".to_string();
        cache
            .prepare(&[(&path, String::new())], &mut Default::default())
            .unwrap();
        let plan = cache.prefix(std::iter::once(path.as_str()));
        assert!(plan.is_some());
        for i in 0..34 {
            plans.remember("_body", format!("f{i}"), plan.clone());
        }
        assert_eq!(plans.prior.len(), 32);
        assert_eq!(plans.prior.front().unwrap().1, "f2");
        plans.remember("_code", "f4".into(), plan.clone());
        plans.remember("_body", "f4".into(), plan.clone());
        assert_eq!(plans.prior.back().unwrap().0, "_body");
        assert_eq!(plans.prior.len(), 32);
        plans.remember("_body", "f4".into(), None);
        assert_eq!(plans.prior.len(), 31);
        assert_eq!(plans.prior.back().unwrap().0, "_code");
        plans.remember("_code", "f4".into(), None);
        assert_eq!(plans.prior.len(), 30);
        let path = "large.lib".to_string();
        cache
            .prepare(&[(&path, "x".repeat(6 << 20))], &mut Default::default())
            .unwrap();
        let plan = cache.prefix(std::iter::once(path.as_str()));
        for target in ["a", "b", "c"] {
            plans.remember("_body", target.into(), plan.clone());
        }
        assert_eq!(plans.prior.len(), 2);
        assert_eq!(plans.prior.front().unwrap().1, "b");
    }

    #[test]
    fn worker_arguments_are_scoped_and_unambiguous() {
        let parse = |text: &[&str]| unpack(text.iter().map(|s| s.to_string()).collect());
        let (args, opts) = parse(&["1", "a=b", "PEL_PLACES=x=y", "PEL_FOCUS"]).unwrap();
        assert_eq!(args, ["a=b"]);
        assert_eq!(opts["PEL_PLACES"].as_deref(), Some("x=y"));
        assert_eq!(opts["PEL_FOCUS"], None);
        assert!(parse(&["1", "x", "PEL_PLACES", "PEL_PLACES=z"]).is_err());
        assert!(parse(&["1", "x", "PEL_COMPUTE=off"]).is_err());
        assert!(parse(&["1", "x", "PEL_LABEL_COMPACT=1"]).is_ok());
        assert!(parse(&["1", "x", "PEL_LABEL_COMPACT=1", "PEL_LABEL_COMPACT"]).is_err());
        for key in request::Search::OPTIONS {
            let entry = format!("{key}=1");
            assert!(parse(&["1", "x", &entry]).is_ok());
            assert!(parse(&["1", "x", &entry, &entry]).is_err());
            assert!(parse(&["1", "x", key]).is_err());
            assert!(parse(&["1", "x", &format!("{key}=2")]).is_err());
            assert!(parse(&["1", "x", &format!("{key}=0")]).is_ok());
        }
        assert!(parse(&["2", "x"]).is_err());
        assert!(parse(&["0"]).is_err());
        assert!(parse(&[]).is_err());
    }
}
