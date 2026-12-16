use std::cell::RefCell;
use std::collections::BTreeMap;
use std::time::Duration;

thread_local! {
    static ROWS: RefCell<BTreeMap<String, (usize, Duration)>> = RefCell::new(BTreeMap::new());
}

pub fn on() -> bool {
    thread_local! {
        static ON: bool = std::env::var("PEL_STATS").is_ok();
    }
    ON.with(|o| *o)
}

pub fn add(key: &str, took: Duration) {
    if !on() {
        return;
    }
    ROWS.with(|r| {
        let mut r = r.borrow_mut();
        let row = r.entry(key.to_string()).or_insert((0, Duration::ZERO));
        row.0 += 1;
        row.1 += took;
    });
}

pub fn tac(name: &str, first: Option<&str>, took: Duration) {
    if !on() {
        return;
    }
    if std::env::var("PEL_STATS_ALL").is_ok() {
        add(&format!("tactic {name}"), took);
    }
    match (name, first) {
        ("run_to", _) => add("run_to", took),
        ("apply", Some(f @ ("load_word" | "place_word" | "dec_by"))) => add(&format!("apply {f}"), took),
        ("compute", _) => add("compute tactic", took),
        _ => {}
    }
}

pub fn dump(what: &str, secs: f64, trace: u64, before: u64) {
    let Ok(path) = std::env::var("PEL_STATS") else { return };
    let mut line = format!("{what} secs={secs:.2} cpu={:.2} made={} trace={trace}", cpu(), pel_hol::thm::made() - before);
    ROWS.with(|r| {
        for (k, (n, d)) in r.borrow().iter() {
            line += &format!(" [{k}] x{n} {:.3}s", d.as_secs_f64());
        }
    });
    line.push('\n');
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
        let _ = f.write_all(line.as_bytes());
    }
}

thread_local! {
    static START_CPU: std::cell::Cell<f64> = const { std::cell::Cell::new(0.0) };
}

pub fn begin_request() {
    if on() || std::env::var_os("PEL_PROFILE").is_some() {
        START_CPU.with(|s| s.set(cpu()));
    }
}

pub fn cpu() -> f64 {
    let out = std::process::Command::new("ps").args(["-o", "time=", "-p", &std::process::id().to_string()]).output();
    let text = out.map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_default();
    text.split(':').fold(0.0, |acc, part| acc * 60.0 + part.trim().parse::<f64>().unwrap_or(0.0)) - START_CPU.with(|s| s.get())
}

pub fn count(key: &str) {
    if on() {
        add(key, Duration::ZERO);
    }
}

thread_local! {
    static LOADED: std::cell::Cell<f64> = const { std::cell::Cell::new(0.0) };
}

pub fn loaded(took: Duration) {
    LOADED.with(|l| l.set(took.as_secs_f64()));
}

pub fn profile(what: &str, begun: (std::time::SystemTime, std::time::Instant), ok: bool) {
    let Ok(path) = std::env::var("PEL_PROFILE") else { return };
    let at = begun.0.duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0);
    let wall = begun.1.elapsed().as_secs_f64();
    let line = format!("prover\t{what}\t{at:.3}\t{wall:.3}\t{:.3}\t{:.2}\t{}\n", LOADED.with(|l| l.get()), cpu(), if ok { "ok" } else { "failed" });
    use std::io::Write;
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
        let _ = f.write_all(line.as_bytes());
    }
}
