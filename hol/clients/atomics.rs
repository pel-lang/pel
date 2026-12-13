use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Barrier;
use std::thread;
use std::time::{Duration, Instant};

extern "C" {
    fn pel_atomicfifo(cell: *mut u64, action: u64, item: u64) -> u64;
    fn pel_atomicrefs(cell: *mut u64, action: u64, generation: u64) -> u64;
}

fn fifo(cell: &AtomicU64, action: u64, item: u64) -> u64 {
    unsafe { pel_atomicfifo(cell.as_ptr(), action, item) }
}

fn refs(cell: &AtomicU64, action: u64, generation: u64) -> u64 {
    unsafe { pel_atomicrefs(cell.as_ptr(), action, generation) }
}

fn boundary() {
    let cell = AtomicU64::new(0);
    for state in [0, 1, 255, 256, 65535, 65536, 1 << 63, u64::MAX] {
        for command in [0, 1, 2, u64::MAX] {
            for arg in [0, 1, 255, 256, 65535, 65536, state >> 16, u64::MAX] {
                cell.store(state, Ordering::Relaxed);
                let observed = fifo(&cell, command, arg);
                let next = match command {
                    0 if state > 255 => state & 255,
                    0 => 0,
                    1 if state <= 255 && (1..=255).contains(&arg) => state * 256 + arg,
                    _ => state,
                };
                assert_eq!((observed, cell.load(Ordering::Acquire)), (state, next));
                cell.store(state, Ordering::Relaxed);
                let observed = refs(&cell, command, arg);
                let count = state & 65535;
                let next = match command {
                    0 if arg == state >> 16 && count > 0 => state - 1,
                    1 if arg == state >> 16 && (1..65535).contains(&count) => state + 1,
                    _ => state,
                };
                assert_eq!((observed, cell.load(Ordering::Acquire)), (state, next));
            }
        }
    }
}

struct Lease<'a> {
    count: &'a AtomicU64,
    tag: u64,
    last: &'a AtomicU64,
}

impl Lease<'_> {
    fn share(&self) -> Option<Lease<'_>> {
        let prior = refs(self.count, 1, self.tag);
        (prior >> 16 == self.tag && (1..65535).contains(&(prior & 65535))).then(|| Lease {
            count: self.count,
            tag: self.tag,
            last: self.last,
        })
    }
}

impl Drop for Lease<'_> {
    fn drop(&mut self) {
        let prior = refs(self.count, 0, self.tag);
        assert_eq!(prior >> 16, self.tag);
        assert_ne!(prior & 65535, 0);
        if prior & 65535 == 1 {
            self.last.fetch_add(1, Ordering::Relaxed);
        }
    }
}

fn lifetimes() {
    let count = AtomicU64::new(0);
    let last = AtomicU64::new(0);
    let barrier = Barrier::new(4);
    for tag in 1..=8 {
        count.store((tag << 16) + 1, Ordering::Relaxed);
        let owner = Lease {
            count: &count,
            last: &last,
            tag,
        };
        thread::scope(|scope| {
            for _ in 0..4 {
                let owner = &owner;
                let barrier = &barrier;
                scope.spawn(move || {
                    let held = owner.share().unwrap();
                    barrier.wait();
                    for _ in 0..1024 {
                        let temporary = held.share().unwrap();
                        let before = refs(temporary.count, 0, tag - 1);
                        assert_eq!(before >> 16, tag);
                        assert!((3..=9).contains(&(before & 65535)));
                    }
                });
            }
        });
        assert_eq!(count.load(Ordering::Acquire), (tag << 16) + 1);
        drop(owner);
        assert_eq!(last.load(Ordering::Relaxed), tag);
        assert_eq!(refs(&count, 1, tag), tag << 16);
        assert_eq!(refs(&count, 0, tag), tag << 16);
        assert_eq!(count.load(Ordering::Acquire), tag << 16);
    }
}

fn messages() {
    let cell = AtomicU64::new(0);
    let slots: [AtomicU64; 8] = std::array::from_fn(|_| AtomicU64::new(0));
    let start = Instant::now();
    thread::scope(|scope| {
        scope.spawn(|| {
            for i in 0..65536 {
                slots[i % 8].store(i as u64 + 1, Ordering::Relaxed);
                while fifo(&cell, 1, (i % 255 + 1) as u64) >= 256 {
                    assert!(start.elapsed() < Duration::from_secs(60));
                    thread::yield_now();
                }
            }
        });
        for i in 0..65536 {
            let observed = loop {
                let state = fifo(&cell, 0, 0);
                if state > 0 {
                    break state;
                }
                assert!(start.elapsed() < Duration::from_secs(60));
                thread::yield_now();
            };
            let item = if observed > 255 {
                observed >> 8
            } else {
                observed
            };
            assert_eq!(item, (i % 255 + 1) as u64);
            assert_eq!(slots[i % 8].load(Ordering::Relaxed), i as u64 + 1);
        }
    });
    assert_eq!(cell.load(Ordering::Acquire), 0);
}

fn main() {
    assert!(std::arch::is_aarch64_feature_detected!("lse"));
    boundary();
    lifetimes();
    messages();
    println!("65536 32768 8");
}
