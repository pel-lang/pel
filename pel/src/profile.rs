use std::io::Write;

fn now() -> f64 {
    static ORIGIN: std::sync::LazyLock<(std::time::Instant, f64)> = std::sync::LazyLock::new(|| {
        let t = std::time::Instant::now();
        let epoch = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0);
        (t, epoch)
    });
    ORIGIN.1 + ORIGIN.0.elapsed().as_secs_f64()
}

fn put(line: String) {
    static LOG: std::sync::LazyLock<Option<std::fs::File>> = std::sync::LazyLock::new(|| {
        let path = std::env::var_os("PEL_PROFILE").or_else(|| std::env::var_os("PEL_EDIT_PROFILE"))?;
        std::fs::OpenOptions::new().create(true).append(true).open(path).ok()
    });
    if let Some(mut f) = LOG.as_ref() {
        let _ = f.write_all(line.as_bytes());
    }
}

pub fn mark(stage: &str) {
    put(format!("stage\t{stage}\t{:.3}\n", now()));
}

pub fn run(name: &str, from: std::time::Instant, status: &str) {
    let wall = from.elapsed().as_secs_f64();
    put(format!("run\t{name}\t{:.3}\t{wall:.3}\t{status}\n", now() - wall));
}

pub fn rebind(name: &str, from: std::time::Instant, kept: bool) {
    let wall = from.elapsed().as_secs_f64();
    let status = if kept { "kept" } else { "changed" };
    put(format!("rebind\t{name}\t{:.3}\t{wall:.6}\t{status}\n", now() - wall));
}

pub fn auxiliary(name: &str, from: std::time::Instant, status: &str) {
    let wall = from.elapsed().as_secs_f64();
    put(format!("aux\t{name}\t{:.3}\t{wall:.3}\t{status}\n", now() - wall));
}

pub fn proposal(name: &str, kind: &str, count: usize) {
    put(format!("proposal\t{name}\t{kind}\t{count}\n"));
}
