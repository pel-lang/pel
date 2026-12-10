use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static LIVE: AtomicUsize = AtomicUsize::new(0);

pub fn took(n: usize) {
    LIVE.fetch_add(n, Relaxed);
}

pub fn gave(n: usize) {
    LIVE.fetch_sub(n, Relaxed);
}

pub fn live() -> usize {
    LIVE.load(Relaxed)
}

pub fn empty() {
    crate::arith::forget();
    crate::simp::forget();
    crate::labels::forget();
    crate::cert::forget();
}

pub fn room() {
    thread_local! {
        static CAP: usize = std::env::var("PEL_MEMO_MB").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(512) << 20;
        static LIMIT: Cell<usize> = const { Cell::new(0) };
    }
    let cap = CAP.with(|c| *c);
    let before = live();
    if before <= cap.max(LIMIT.with(|l| l.get())) {
        return;
    }
    empty();
    let after = live();
    LIMIT.with(|l| l.set(after + cap / 2));
    crate::stats::count("memo cleared");
    if std::env::var("PEL_MEM").is_ok() {
        eprintln!("MEMO cleared: {} MB to {} MB", before >> 20, after >> 20);
    }
}
