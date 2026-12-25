use pel_hol::node_bytes;
use std::cell::Cell;

pub fn empty() {
    crate::arith::forget();
    crate::simp::forget();
    crate::labels::forget();
    crate::cert::forget();
    crate::swift::forget();
}

pub fn room() {
    thread_local! {
        static CAP: usize = std::env::var("PEL_MEMO_MB").ok().and_then(|v| v.parse::<usize>().ok())
            .unwrap_or(512).saturating_mul(1 << 20);
        static LIMIT: Cell<usize> = const { Cell::new(0) };
    }
    let cap = CAP.with(|c| *c);
    let before = node_bytes();
    if before <= cap.max(LIMIT.with(|l| l.get())) {
        return;
    }
    empty();
    let after = node_bytes();
    LIMIT.with(|l| l.set(after.saturating_add(cap / 2)));
    crate::stats::count("memo cleared");
    if std::env::var("PEL_MEM").is_ok() {
        eprintln!("MEMO cleared: {} MiB to {} MiB of nodes", before >> 20, after >> 20);
    }
}
