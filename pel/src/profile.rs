use std::io::Write;

fn now() -> f64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0)
}

fn put(line: String) {
    let Ok(path) = std::env::var("PEL_PROFILE") else { return };
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(&path) {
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
