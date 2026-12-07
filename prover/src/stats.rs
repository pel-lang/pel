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
    if on() && std::env::var("PEL_STATS_ALL").is_ok() {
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
    let mut line = format!("{what} secs={secs:.2} made={} trace={trace}", pel_hol::thm::made() - before);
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
