use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, LazyLock, Mutex};
use std::time::SystemTime;

type Seen = (SystemTime, u64, [u8; 32]);

static DIGESTS: LazyLock<Mutex<HashMap<PathBuf, Seen>>> = LazyLock::new(Default::default);
static MADE: LazyLock<Mutex<HashSet<(PathBuf, String)>>> = LazyLock::new(Default::default);

pub fn digest(path: &Path) -> std::io::Result<[u8; 32]> {
    let at = |m: std::fs::Metadata| m.modified().map(|t| (t, m.len()));
    let now = at(std::fs::metadata(path)?)?;
    let old = DIGESTS.lock().unwrap_or_else(|e| e.into_inner()).get(path).copied();
    if let Some((_, _, d)) = old.filter(|o| (o.0, o.1) == now) {
        return Ok(d);
    }
    let d = crate::exe::sha256(&std::fs::read(path)?);
    DIGESTS.lock().unwrap_or_else(|e| e.into_inner()).insert(path.to_path_buf(), (now.0, now.1, d));
    Ok(d)
}

pub fn made(lib: &Path, key: &str) -> bool {
    MADE.lock().unwrap_or_else(|e| e.into_inner()).contains(&(lib.to_path_buf(), key.to_string()))
}

pub fn make(lib: &Path, key: &str) {
    MADE.lock().unwrap_or_else(|e| e.into_inner()).insert((lib.to_path_buf(), key.to_string()));
}

pub struct Slots {
    state: Mutex<(usize, BTreeSet<(std::cmp::Reverse<u64>, usize)>)>,
    turn: Condvar,
}

pub struct Slot<'a>(&'a Slots);

pub fn jobs() -> usize {
    std::env::var("PEL_JOBS").ok().and_then(|v| v.parse().ok()).unwrap_or(4).max(1)
}

pub fn resident_kib(pid: u32) -> Option<u64> {
    if cfg!(target_os = "linux") {
        let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
        let rss = status.lines().find_map(|line| line.strip_prefix("VmRSS:"))?;
        return rss.split_whitespace().next()?.parse().ok();
    }
    let output = std::process::Command::new("/bin/ps")
        .args(["-o", "rss=", "-p", &pid.to_string()])
        .output().ok()?;
    String::from_utf8_lossy(&output.stdout).trim().parse().ok()
}

pub fn each<T: Send>(n: usize, f: impl Fn(usize, usize) -> T + Sync) -> Vec<T> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut all: Vec<(usize, T)> = std::thread::scope(|scope| {
        let (next, f) = (&next, &f);
        let workers: Vec<_> = (0..n.min(jobs())).map(|slot| scope.spawn(move || {
            let mut mine = vec![];
            loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if i >= n {
                    break mine;
                }
                mine.push((i, f(i, slot)));
            }
        })).collect();
        workers.into_iter().flat_map(|w| w.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

impl Slots {
    pub fn new(weights: &[u64]) -> Slots {
        let waiting = weights.iter().enumerate().map(|(i, w)| (std::cmp::Reverse(*w), i)).collect();
        Slots { state: Mutex::new((jobs(), waiting)), turn: Condvar::new() }
    }

    pub fn take(&self, i: usize) -> Slot<'_> {
        let mut s = self.state.lock().unwrap_or_else(|e| e.into_inner());
        while !(s.0 > 0 && s.1.first().is_some_and(|f| f.1 == i)) {
            s = self.turn.wait(s).unwrap_or_else(|e| e.into_inner());
        }
        s.1.pop_first();
        s.0 -= 1;
        self.turn.notify_all();
        Slot(self)
    }
}

impl Drop for Slot<'_> {
    fn drop(&mut self) {
        let mut s = self.0.state.lock().unwrap_or_else(|e| e.into_inner());
        s.0 += 1;
        self.0.turn.notify_all();
    }
}
