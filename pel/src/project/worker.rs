use crate::Res;
use std::io::{BufReader, BufWriter};
use std::process::{Child, Command, Stdio};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant};

#[path = "../../../prover/src/protocol.rs"]
mod protocol;

#[derive(Clone, Default)]
pub(super) struct Service {
    pool: Option<Arc<Mutex<Option<Worker>>>>,
    auxiliary: Option<Arc<Mutex<Option<Worker>>>>,
    pub on_code: bool,
    pub snapshot: bool,
    pipeline: bool,
}

struct Job {
    fields: Vec<String>,
    reply: mpsc::SyncSender<Res<Reply>>,
}

pub(super) struct Reply {
    pub ok: bool,
    pub stdout: String,
    pub stderr: String,
}

struct Worker {
    child: Child,
    jobs: mpsc::Sender<Job>,
}

pub(super) struct ClauseWatch {
    seconds: u64,
    clause: String,
    since: Instant,
}

pub(super) fn clause_budget(body: bool, limit: Option<u64>, value: Option<&str>) -> Option<u64> {
    value?.parse().ok().filter(|&seconds| seconds > 0 && (body || limit.is_some()))
}

impl ClauseWatch {
    pub(super) fn new(seconds: u64) -> Self {
        Self { seconds, clause: String::new(), since: Instant::now() }
    }

    pub(super) fn check(&mut self, path: &std::path::Path) -> Res<()> {
        self.observe(std::fs::read_to_string(path).unwrap_or_default(), Instant::now())
    }

    fn observe(&mut self, at: String, now: Instant) -> Res<()> {
        if at != self.clause {
            self.clause = at;
            self.since = now;
        } else if !self.clause.trim().is_empty() && now.duration_since(self.since).as_secs() >= self.seconds {
            return Err(format!("one clause took longer than {} seconds (PEL_CLAUSE_SECS)\n  it was showing {}", self.seconds, self.clause.trim()));
        }
        Ok(())
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn frame(command: &Command) -> Res<Vec<String>> {
    let text = |value: &std::ffi::OsStr| {
        value
            .to_str()
            .map(str::to_owned)
            .ok_or_else(|| "non-UTF8 prover argument".to_string())
    };
    let args = command.get_args();
    let mut fields = vec![args.len().to_string()];
    for arg in args {
        fields.push(text(arg)?);
    }
    for (key, value) in command.get_envs() {
        let mut key = text(key)?;
        if let Some(value) = value {
            key.push('=');
            key.push_str(&text(value)?);
        }
        fields.push(key);
    }
    Ok(fields)
}

fn launch(program: &std::ffi::OsStr, pipeline: bool, compact: bool) -> Command {
    let mut child = Command::new(program);
    child.arg("--worker").args(pipeline.then_some("--pipeline"))
        .stdin(Stdio::piped()).stdout(Stdio::piped());
    if compact {
        child.env("MallocNanoZone", "0").env("MallocMaxMagazines", "1");
    }
    child
}

fn compact_worker(macos: bool, configured: impl Fn(&str) -> bool) -> bool {
    macos && !["MallocNanoZone", "MallocMaxMagazines", "MallocSpaceEfficient"].into_iter().any(configured)
}

impl Worker {
    fn start(program: &std::ffi::OsStr, pipeline: bool) -> Res<Self> {
        let compact = compact_worker(cfg!(target_os = "macos"), |key| std::env::var_os(key).is_some());
        let child = launch(program, pipeline, compact)
            .spawn()
            .map_err(|e| format!("could not start pel-prover: {e}"))?;
        let (jobs, requests) = mpsc::channel::<Job>();
        let mut worker = Self { child, jobs };
        let mut input = BufWriter::new(worker.child.stdin.take().ok_or("missing prover input")?);
        let mut output = BufReader::new(worker.child.stdout.take().ok_or("missing prover output")?);
        std::thread::Builder::new()
            .spawn(move || {
                for job in requests {
                    let result = (|| {
                        protocol::send(&mut input, &job.fields).map_err(|e| e.to_string())?;
                        let response = protocol::receive(&mut output)
                            .map_err(|e| e.to_string())?
                            .ok_or("prover disconnected")?;
                        let [status, stdout, stderr]: [String; 3] =
                            response.try_into().map_err(|_| "invalid prover reply")?;
                        let ok = match status.as_str() {
                            "ok" => true,
                            "failed" => false,
                            _ => return Err("unknown prover reply".to_string()),
                        };
                        Ok(Reply { ok, stdout, stderr })
                    })();
                    let failed = result.is_err();
                    if job.reply.send(result).is_err() || failed {
                        break;
                    }
                }
            })
            .map_err(|e| format!("could not create prover communication thread: {e}"))?;
        Ok(worker)
    }

    fn call(&self, fields: Vec<String>, start: Instant, limit: Option<u64>, stall: Option<(&std::path::Path, u64)>) -> Res<Option<Reply>> {
        let (reply, result) = mpsc::sync_channel(1);
        self.jobs
            .send(Job { fields, reply })
            .map_err(|_| "proof worker stopped")?;
        Self::receive(result, start, limit, stall)
    }

    fn receive(result: mpsc::Receiver<Res<Reply>>, start: Instant, limit: Option<u64>, stall: Option<(&std::path::Path, u64)>) -> Res<Option<Reply>> {
        let answer = match (limit, stall) {
            (None, None) => result.recv().map_err(|_| "proof worker stopped")?,
            _ => {
                let mut watch = stall.map(|(path, seconds)| (path, ClauseWatch::new(seconds)));
                loop {
                    let remaining = limit.map_or(Duration::MAX, |s| Duration::from_secs(s).saturating_sub(start.elapsed()));
                    if remaining.is_zero() {
                        return Ok(None);
                    }
                    let slice = match stall {
                        Some(_) => remaining.min(Duration::from_millis(200)),
                        None => remaining,
                    };
                    match result.recv_timeout(slice) {
                        Ok(answer) => break answer,
                        Err(mpsc::RecvTimeoutError::Timeout) => {}
                        Err(mpsc::RecvTimeoutError::Disconnected) => {
                            return Err("proof worker stopped".to_string())
                        }
                    }
                    if let Some((path, clock)) = &mut watch {
                        clock.check(path)?;
                    }
                }
            }
        };
        answer.map(Some)
    }
}

#[path = "../../../prover/src/search.rs"]
mod search;

pub(super) use search::Search;

impl Search {
    pub fn kind(self, compact: bool, supplied: bool) -> u8 {
        let base = if compact { 2 } else { supplied as u8 };
        self.key().into_iter().enumerate().fold(base, |k, (i, flag)| k | (flag << (2 + i)))
    }

    pub fn set(self, cmd: &mut Command) {
        for (key, on) in Self::OPTIONS.into_iter().zip(self.key()) {
            cmd.env(key, if on == 1 { "1" } else { "0" });
        }
    }
}

impl Service {
    pub fn enabled(&self, key: &str) -> bool {
        std::env::var_os(key).map_or(self.snapshot, |v| v == "1")
    }

    pub fn edit(snapshot: bool, on_code: bool, pipeline: bool) -> Res<Self> {
        match std::env::var("PEL_EDIT_PROVER").as_deref() {
            Err(std::env::VarError::NotPresent) | Ok("worker") => Ok(Self {
                pool: Some(Default::default()),
                auxiliary: Some(Default::default()),
                on_code,
                snapshot: snapshot && !crate::proof_cache::isolated()
                    && std::env::var("PEL_FRESH").as_deref() != Ok("1")
                    && std::env::var("PEL_EDIT_GOALS").as_deref() != Ok("1"),
                pipeline,
            }),
            Ok("process") => Ok(Self::default()),
            _ => Err("PEL_EDIT_PROVER must be worker or process".to_string()),
        }
    }

    pub(super) fn auxiliary(&self) -> Self {
        Self { pool: self.auxiliary.clone(), snapshot: self.snapshot, ..Self::default() }
    }

    pub fn prepare(&self, name: &str, count: usize) -> Res<usize> {
        let Some(pool) = &self.pool else {
            return Ok(0);
        };
        let mut pool = pool.lock().map_err(|e| e.to_string())?;
        let Some(worker) = pool.as_ref() else {
            return Ok(0);
        };
        let request = vec![
            "3".into(),
            "--prepare".into(),
            name.into(),
            count.to_string(),
        ];
        let result = worker.call(request, Instant::now(), None, None);
        if let Ok(Some(reply)) = &result {
            if reply.ok {
                if let Ok(n) = reply.stdout.parse::<usize>() {
                    if n <= count {
                        return Ok(n);
                    }
                }
            }
        }
        pool.take();
        Err(result
            .err()
            .unwrap_or_else(|| "invalid import preparation response".to_string()))
    }

    pub fn handles(&self, name: &str) -> bool {
        self.pool.is_some()
            && ["_draft", "_code", "_body", "_face", "_shape", "_rules", "_operand", "_loading"]
                .iter()
                .any(|s| name.ends_with(s))
    }

    pub fn call(
        &self,
        command: &Command,
        start: Instant,
        limit: Option<u64>,
        stall: Option<(&std::path::Path, u64)>,
    ) -> Res<Option<Reply>> {
        let fields = frame(command)?;
        let mut worker = self
            .pool
            .as_ref()
            .ok_or("no proof worker")?
            .lock()
            .map_err(|e| e.to_string())?;
        if worker.is_none() {
            *worker = Some(Worker::start(command.get_program(), self.pipeline)?);
        }
        let result = worker
            .as_ref()
            .ok_or("no proof worker")?
            .call(fields, start, limit, stall);
        if !matches!(result, Ok(Some(_))) {
            worker.take();
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clause_budget_is_independent_of_the_overall_timeout() {
        assert_eq!(clause_budget(true, None, Some("25")), Some(25));
        assert_eq!(clause_budget(false, None, Some("25")), None);
        assert_eq!(clause_budget(false, Some(60), Some("25")), Some(25));
        for disabled in [None, Some("0"), Some("bad")] {
            assert_eq!(clause_budget(true, Some(60), disabled), None);
        }
    }

    #[test]
    fn stalled_worker_is_polled_even_when_the_request_has_no_deadline() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
        let (tx, rx) = mpsc::sync_channel(1);
        let (done, cancel) = mpsc::channel::<()>();
        let guard = std::thread::spawn(move || {
            let _ = cancel.recv_timeout(Duration::from_secs(5));
            drop(tx);
        });
        let result = Worker::receive(rx, Instant::now(), None, Some((&path, 0)));
        drop(done);
        guard.join().unwrap();
        assert!(matches!(result, Err(e) if e.contains("PEL_CLAUSE_SECS")));
    }

    #[test]
    fn clause_budget_counts_only_uninterrupted_work_on_the_same_goal() {
        let mut clock = ClauseWatch::new(2);
        let start = Instant::now();
        let at = |s| start + Duration::from_secs(s);
        clock.observe(String::new(), at(10)).unwrap();
        clock.observe("first".into(), at(11)).unwrap();
        clock.observe("second".into(), at(12)).unwrap();
        clock.observe(String::new(), at(13)).unwrap();
        clock.observe("second".into(), at(24)).unwrap();
        clock.observe("second".into(), at(25)).unwrap();
        let error = clock.observe("second".into(), at(26)).unwrap_err();
        assert!(error.contains("PEL_CLAUSE_SECS") && error.ends_with("showing second"));
    }

    #[test]
    fn compact_search_defaults_do_not_alias_normal_or_supplied_proofs() {
        let off = Search::read(|_| false);
        let on = Search::read(|_| true);
        assert_eq!(off.kind(false, false), 0);
        assert_eq!(off.kind(false, true), 1);
        assert_eq!(on.key(), [1; Search::OPTIONS.len()]);
        let mut kinds = std::collections::BTreeSet::new();
        for mask in 0..1 << Search::OPTIONS.len() {
            let mode = Search::read(|key| {
                let bit = Search::OPTIONS.iter().position(|&k| key == k).unwrap();
                mask & (1 << bit) != 0
            });
            for (compact, supplied) in [(false, false), (false, true), (true, false)] {
                assert!(kinds.insert(mode.kind(compact, supplied)));
            }
            let mut cmd = Command::new("unused");
            mode.set(&mut cmd);
            let fields = frame(&cmd).unwrap();
            for (bit, key) in Search::OPTIONS.iter().enumerate() {
                assert!(fields.contains(&format!("{key}={}", (mask >> bit) & 1)));
            }
        }
    }
}

#[cfg(test)]
mod allocator_tests {
    use super::*;

    #[test]
    fn defaults_only_for_unconfigured_macos_workers() {
        assert!(compact_worker(true, |_| false));
        assert!(!compact_worker(false, |_| false));
        for name in ["MallocNanoZone", "MallocMaxMagazines", "MallocSpaceEfficient"] {
            assert!(!compact_worker(true, |key| key == name));
        }
        for pipeline in [true, false] {
            let program = std::ffi::OsStr::new("pel-prover");
            let standard = launch(program, pipeline, false);
            let compact = launch(program, pipeline, true);
            assert!(standard.get_args().eq(compact.get_args()));
            assert!(standard.get_envs().next().is_none());
            let vars: Vec<_> = compact.get_envs().map(|(k, v)| (k.to_str().unwrap(), v.unwrap().to_str().unwrap())).collect();
            assert_eq!(vars, [("MallocMaxMagazines", "1"), ("MallocNanoZone", "0")]);
        }
    }
}
