use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicUsize, Ordering::Relaxed};

pub const NAME: &str = "PEL_MEMORY_GB";
pub const ENDS: i32 = 86;
const USUAL: usize = 4 << 30;
const PART: usize = 4;

static LIVE: AtomicIsize = AtomicIsize::new(0);
static LIMIT: AtomicIsize = AtomicIsize::new(isize::MAX);
static SHARE: AtomicIsize = AtomicIsize::new(isize::MAX);
static PLACE: AtomicUsize = AtomicUsize::new(0);
static QUIET: AtomicBool = AtomicBool::new(false);
static ENDED: AtomicBool = AtomicBool::new(false);
static GAVE: AtomicBool = AtomicBool::new(false);

thread_local! {
    static OWN: Cell<isize> = const { Cell::new(0) };
    static FIRST: Cell<isize> = const { Cell::new(0) };
    static OVER: Cell<bool> = const { Cell::new(false) };
}

pub fn add(bytes: isize) -> bool {
    let live = LIVE.fetch_add(bytes, Relaxed) + bytes;
    let _ = OWN.try_with(|own| own.set(own.get() + bytes));
    let limit = LIMIT.load(Relaxed);
    bytes > 0 && live > limit.saturating_add(limit / 2) && !ENDED.swap(true, Relaxed)
}

pub fn limit(memory: usize, threads: usize) -> Result<(), String> {
    let asked = match std::env::var(NAME) {
        Err(_) => None,
        Ok(text) => {
            let n = text.parse::<f64>().ok().filter(|n| *n > 0.0 && *n < 1e6);
            let n = n.ok_or(format!(
                "{NAME} must be a number of gigabytes above 0, not '{text}'"
            ))?;
            Some((n * f64::from(1 << 30)) as usize)
        }
    };
    let usual = if memory == 0 { USUAL } else { memory / PART };
    let limit = isize::try_from(asked.unwrap_or(usual)).unwrap_or(isize::MAX);
    LIMIT.store(limit, Relaxed);
    SHARE.store(
        limit / (2 * isize::try_from(threads.max(1)).unwrap_or(1)),
        Relaxed,
    );
    Ok(())
}

pub fn begin() {
    FIRST.set(OWN.get());
    OVER.set(false);
}

pub fn over() -> bool {
    if LIVE.load(Relaxed) > LIMIT.load(Relaxed) && OWN.get() - FIRST.get() >= SHARE.load(Relaxed) {
        OVER.set(true);
        GAVE.store(true, Relaxed);
    }
    OVER.get()
}

pub fn start() {
    GAVE.store(false, Relaxed);
}

pub fn gave() -> bool {
    GAVE.load(Relaxed)
}

pub fn tight() -> bool {
    LIVE.load(Relaxed) > LIMIT.load(Relaxed) / 2
}

pub fn told() -> String {
    let size = gigabytes();
    format!("this needs more than {size} GB of memory; {NAME} sets another limit")
}

pub fn cause(message: &str) -> String {
    if message.contains(NAME) {
        return message.into();
    }
    let first = message.lines().next().unwrap_or_default();
    let place = first
        .split_once(": ")
        .filter(|(at, _)| at.starts_with("line "));
    match place {
        Some((_, goal)) if goal.starts_with("cannot prove ") => format!("{first}\n  {}", told()),
        Some((at, _)) => format!("{at}: {}", told()),
        None => told(),
    }
}

pub fn quiet() {
    QUIET.store(true, Relaxed);
}

pub fn loud() -> bool {
    !QUIET.load(Relaxed)
}

pub fn at(line: usize) {
    PLACE.store(line, Relaxed);
}

pub fn place() -> usize {
    PLACE.load(Relaxed)
}

pub fn gigabytes() -> String {
    let size = LIMIT.load(Relaxed) as f64 / f64::from(1 << 30);
    let text = format!("{size:.3}");
    text.trim_end_matches('0').trim_end_matches('.').to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cause_names_the_memory_and_no_condition() {
        let place = cause(
            "line 9: 'opened' may read outside its slice; state `1 <= n`\n  known:\n    n < 4",
        );
        assert_eq!(place, format!("line 9: {}", told()));
        let goal =
            cause("line 9 of a.pel: cannot prove invariant (n <= 4)\n  hint: state `n <= 4`");
        assert_eq!(
            goal,
            format!(
                "line 9 of a.pel: cannot prove invariant (n <= 4)\n  {}",
                told()
            )
        );
        assert_eq!(cause("no place"), told());
        assert_eq!(cause(&goal), goal);
    }
}
