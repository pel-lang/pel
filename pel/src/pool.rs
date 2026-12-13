use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Condvar, LazyLock, Mutex};
use std::time::SystemTime;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Version {
    modified: SystemTime,
    len: u64,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
}

pub(crate) fn version(m: &std::fs::Metadata) -> std::io::Result<Version> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    Ok(Version {
        modified: m.modified()?,
        len: m.len(),
        #[cfg(unix)]
        identity: (m.dev(), m.ino(), m.ctime(), m.ctime_nsec()),
    })
}

type Seen = (Version, [u8; 32]);

type Fingerprints = LazyLock<Mutex<HashMap<PathBuf, Seen>>>;
static DIGESTS: Fingerprints = LazyLock::new(Default::default);
static IMPORTS: Fingerprints = LazyLock::new(Default::default);
static MADE: LazyLock<Mutex<HashMap<PathBuf, String>>> = LazyLock::new(Default::default);

pub fn digest(path: &Path) -> std::io::Result<[u8; 32]> {
    fingerprint(&DIGESTS, path, crate::digest::file)
}

pub fn interface(path: &Path) -> std::io::Result<[u8; 32]> {
    fingerprint(&IMPORTS, path, |p| Ok(crate::digest::interface(&std::fs::read_to_string(p)?)))
}

fn fingerprint(cache: &Fingerprints, path: &Path, read: impl FnOnce(&Path) -> std::io::Result<[u8; 32]>) -> std::io::Result<[u8; 32]> {
    let now = version(&std::fs::metadata(path)?)?;
    let old = cache.lock().unwrap_or_else(|e| e.into_inner()).get(path).copied();
    if let Some((_, d)) = old.filter(|o| o.0 == now) {
        return Ok(d);
    }
    let d = read(path)?;
    if version(&std::fs::metadata(path)?)? != now {
        return Err(std::io::Error::other(format!("{} changed while being read", path.display())));
    }
    cache.lock().unwrap_or_else(|e| e.into_inner()).insert(path.to_path_buf(), (now, d));
    Ok(d)
}

pub(crate) fn canonical(path: &Path) -> std::io::Result<PathBuf> {
    static PATHS: LazyLock<Mutex<HashMap<PathBuf, (Version, PathBuf)>>> = LazyLock::new(Default::default);
    let now = version(&std::fs::metadata(path)?)?;
    if let Some((_, p)) = PATHS.lock().unwrap_or_else(|e| e.into_inner()).get(path).filter(|(stamp, _)| *stamp == now) {
        return Ok(p.clone());
    }
    let p = path.canonicalize()?;
    PATHS.lock().unwrap_or_else(|e| e.into_inner()).insert(path.to_owned(), (now, p.clone()));
    Ok(p)
}

pub fn made(lib: &Path, key: &str) -> bool {
    MADE.lock().unwrap_or_else(|e| e.into_inner()).get(lib).is_some_and(|s| s == key)
}

pub fn make(lib: &Path, key: &str) {
    MADE.lock().unwrap_or_else(|e| e.into_inner()).insert(lib.to_path_buf(), key.to_string());
}

pub fn unmake(lib: &Path) {
    MADE.lock().unwrap_or_else(|e| e.into_inner()).remove(lib);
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

pub(crate) fn write_generated(path: &Path, contents: impl AsRef<[u8]>) -> std::io::Result<()> {
    let bytes = contents.as_ref();
    if path.metadata().is_ok_and(|m| m.is_file() && m.len() == bytes.len() as u64)
        && std::fs::read(path).is_ok_and(|current| current == bytes)
    {
        return Ok(());
    }
    std::fs::write(path, bytes)
}

pub(crate) fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match path.symlink_metadata() {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        _ => {}
    }
    match std::fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}
