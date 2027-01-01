use crate::heap;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::ffi::{c_int, c_long, c_void};
use std::ptr::{copy_nonoverlapping, null_mut};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

const STEP: usize = 16;
const MOST: usize = 1024;
const CHUNK: usize = 64 << 20;
const NOTE: isize = 1 << 20;
#[cfg(target_os = "macos")]
const PAGES: c_int = 200;
#[cfg(not(target_os = "macos"))]
const PAGES: c_int = 85;
#[cfg(target_os = "macos")]
const PAGE: c_int = 29;
#[cfg(not(target_os = "macos"))]
const PAGE: c_int = 30;

#[cfg(target_os = "macos")]
type Key = std::ffi::c_ulong;
#[cfg(not(target_os = "macos"))]
type Key = std::ffi::c_uint;

extern "C" {
    fn pthread_key_create(key: *mut Key, end: extern "C" fn(*mut c_void)) -> c_int;
    fn pthread_setspecific(key: Key, value: *const c_void) -> c_int;
    fn sysconf(name: c_int) -> c_long;
    fn write(file: c_int, text: *const c_void, size: usize) -> isize;
    fn _exit(status: c_int) -> !;
}

struct Room {
    free: [*mut u8; MOST / STEP + 1],
    at: usize,
    end: usize,
    near: isize,
    next: *mut Room,
}

struct Idle {
    busy: AtomicBool,
    first: Cell<*mut Room>,
    key: Cell<Option<Key>>,
}

unsafe impl Sync for Idle {}

static IDLE: Idle = Idle {
    busy: AtomicBool::new(false),
    first: Cell::new(null_mut()),
    key: Cell::new(None),
};
static CHUNKS: AtomicUsize = AtomicUsize::new(0);
static STARTED: AtomicBool = AtomicBool::new(false);

thread_local! {
    static OWN: Cell<*mut Room> = const { Cell::new(null_mut()) };
}

impl Idle {
    fn with<T>(&self, act: impl FnOnce(&Self) -> T) -> T {
        while self
            .busy
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            std::hint::spin_loop();
        }
        let out = act(self);
        self.busy.store(false, Ordering::Release);
        out
    }
}

extern "C" fn leave(room: *mut c_void) {
    let room = room as *mut Room;
    OWN.set(null_mut());
    IDLE.with(|idle| {
        unsafe { (*room).next = idle.first.get() };
        idle.first.set(room);
    });
}

#[cold]
unsafe fn enter() -> *mut Room {
    let (mut room, key) = IDLE.with(|idle| {
        let room = idle.first.get();
        if !room.is_null() {
            idle.first.set((*room).next);
        }
        if idle.key.get().is_none() {
            let mut key = 0;
            if pthread_key_create(&mut key, leave) == 0 {
                idle.key.set(Some(key));
            }
        }
        (room, idle.key.get())
    });
    if room.is_null() {
        room = System.alloc_zeroed(Layout::new::<Room>()) as *mut Room;
        if room.is_null() {
            return room;
        }
    }
    OWN.set(room);
    if let Some(key) = key {
        pthread_setspecific(key, room as *const c_void);
    }
    room
}

#[inline]
unsafe fn own() -> *mut Room {
    let room = OWN.get();
    if room.is_null() {
        enter()
    } else {
        room
    }
}

#[cold]
unsafe fn note(room: *mut Room) {
    let bytes = std::mem::take(&mut (*room).near);
    if heap::add(bytes) {
        let place = match heap::place() {
            0 => String::new(),
            line => format!("line {line}: "),
        };
        let text = format!("{place}{}\n", heap::told());
        if heap::loud() {
            write(2, text.as_ptr() as *const c_void, text.len());
        }
        _exit(heap::ENDS);
    }
}

#[inline]
unsafe fn count(room: *mut Room, bytes: isize) {
    (*room).near += bytes;
    if (*room).near.unsigned_abs() >= NOTE as usize {
        note(room);
    }
}

unsafe fn whole(bytes: isize) {
    if started() {
        let room = own();
        if !room.is_null() {
            count(room, bytes);
        }
    }
}

#[cold]
unsafe fn grow(room: *mut Room) -> bool {
    let start = System.alloc(Layout::from_size_align_unchecked(CHUNK, STEP)) as usize;
    if start == 0 {
        return false;
    }
    CHUNKS.fetch_add(1, Ordering::Relaxed);
    (*room).at = start;
    (*room).end = start + CHUNK;
    true
}

#[inline]
fn small(l: &Layout) -> bool {
    l.size() <= MOST && l.align() <= STEP && l.size() != 0
}

#[inline]
fn started() -> bool {
    STARTED.load(Ordering::Relaxed)
}

unsafe fn rounded(l: &Layout) -> Layout {
    Layout::from_size_align_unchecked(l.size().next_multiple_of(STEP), STEP)
}

pub struct Pool;

impl Pool {
    pub fn start(&self, threads: usize) -> Result<(), String> {
        let memory = unsafe { [PAGES, PAGE].map(|n| usize::try_from(sysconf(n)).unwrap_or(0)) };
        heap::limit(memory[0].saturating_mul(memory[1]), threads)?;
        STARTED.store(true, Ordering::Relaxed);
        Ok(())
    }
}

unsafe impl GlobalAlloc for Pool {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if !small(&l) {
            whole(l.size() as isize);
            return System.alloc(l);
        }
        if !started() {
            return System.alloc(rounded(&l));
        }
        let room = own();
        if room.is_null() {
            return null_mut();
        }
        let class = l.size().div_ceil(STEP);
        count(room, (class * STEP) as isize);
        let block = (*room).free[class];
        if !block.is_null() {
            (*room).free[class] = *(block as *mut *mut u8);
            return block;
        }
        let size = class * STEP;
        if (*room).end - (*room).at < size && !grow(room) {
            return null_mut();
        }
        let block = (*room).at;
        (*room).at += size;
        block as *mut u8
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, l: Layout) {
        if !small(&l) {
            whole(-(l.size() as isize));
            return System.dealloc(block, l);
        }
        if !started() {
            return System.dealloc(block, rounded(&l));
        }
        let room = own();
        if room.is_null() {
            return;
        }
        let class = l.size().div_ceil(STEP);
        count(room, -((class * STEP) as isize));
        *(block as *mut *mut u8) = (*room).free[class];
        (*room).free[class] = block;
    }

    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        if !small(&l) {
            whole(l.size() as isize);
            return System.alloc_zeroed(l);
        }
        let block = self.alloc(l);
        if !block.is_null() {
            block.write_bytes(0, l.size());
        }
        block
    }

    unsafe fn realloc(&self, block: *mut u8, l: Layout, size: usize) -> *mut u8 {
        let new = Layout::from_size_align_unchecked(size, l.align());
        match (small(&l), small(&new)) {
            (false, false) => {
                whole(size as isize - l.size() as isize);
                return System.realloc(block, l, size);
            }
            (true, true) if l.size().div_ceil(STEP) == size.div_ceil(STEP) => return block,
            _ => {}
        }
        let to = self.alloc(new);
        if !to.is_null() {
            copy_nonoverlapping(block, to, l.size().min(size));
            self.dealloc(block, l);
        }
        to
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layout(size: usize, align: usize) -> Layout {
        Layout::from_size_align(size, align).unwrap()
    }

    #[test]
    fn blocks_from_before_the_start_stay_whole() {
        let sizes = 1..1024_usize;
        let old = sizes
            .clone()
            .map(|n| (n, unsafe { Pool.alloc(layout(n, 8)) }))
            .collect::<Vec<_>>();
        old.iter()
            .for_each(|&(n, p)| unsafe { p.write_bytes(n as u8, n) });
        Pool.start(1).unwrap();
        let grown = old.into_iter().map(|(n, p)| {
            let size = n.next_multiple_of(STEP);
            let q = unsafe { Pool.realloc(p, layout(n, 8), size) };
            assert!((0..n).all(|i| unsafe { *q.add(i) } == n as u8));
            unsafe { q.write_bytes(!(n as u8), size) };
            (n, size, q)
        });
        let grown = grown.collect::<Vec<_>>();
        for (n, size, q) in grown {
            assert!((0..size).all(|i| unsafe { *q.add(i) } == !(n as u8)));
            unsafe { Pool.dealloc(q, layout(size, 8)) };
        }
        let new = sizes
            .map(|n| (n, unsafe { Pool.alloc(layout(n, 8)) }))
            .collect::<Vec<_>>();
        new.iter()
            .for_each(|&(n, p)| unsafe { p.write_bytes(n as u8, n) });
        assert!(new
            .iter()
            .all(|&(n, p)| (0..n).all(|i| unsafe { *p.add(i) } == n as u8)));
    }

    #[test]
    fn blocks_are_apart_and_keep_their_bytes() {
        Pool.start(1).unwrap();
        let mut held = vec![];
        for round in 0..3_usize {
            for size in 1..1100 {
                let align = 1 << (size % 8);
                let l = layout(size, align);
                let p = unsafe { Pool.alloc(l) };
                assert!(!p.is_null() && (p as usize).is_multiple_of(align));
                unsafe { p.write_bytes((size + round) as u8, size) };
                held.push((p, l, (size + round) as u8));
            }
            let (mut n, mut spans) = (0, vec![]);
            held.retain(|&(p, l, byte)| {
                assert!((0..l.size()).all(|i| unsafe { *p.add(i) } == byte));
                spans.push((p as usize, p as usize + l.size()));
                n += 1;
                if n % 2 == 0 {
                    unsafe { Pool.dealloc(p, l) };
                }
                n % 2 != 0
            });
            spans.sort_unstable();
            assert!(spans.windows(2).all(|w| w[0].1 <= w[1].0));
        }
        held.iter()
            .for_each(|&(p, l, _)| unsafe { Pool.dealloc(p, l) });
    }

    #[test]
    fn a_block_that_grows_or_shrinks_keeps_its_start() {
        Pool.start(1).unwrap();
        for from in [1, 15, 16, 17, 1008, 1024, 1025, 5000] {
            for to in [1, 16, 17, 1023, 1024, 1025, 9000] {
                unsafe {
                    let p = Pool.alloc(layout(from, 8));
                    (0..from).for_each(|i| *p.add(i) = i as u8);
                    let q = Pool.realloc(p, layout(from, 8), to);
                    assert!(
                        (0..from.min(to)).all(|i| *q.add(i) == i as u8),
                        "{from} to {to}"
                    );
                    Pool.dealloc(q, layout(to, 8));
                    let z = Pool.alloc_zeroed(layout(to, 8));
                    assert!((0..to).all(|i| *z.add(i) == 0));
                    Pool.dealloc(z, layout(to, 8));
                }
            }
        }
    }

    #[test]
    fn a_thread_leaves_its_room_to_the_next() {
        let thread = std::thread::current();
        let exact = ["--exact", thread.name().unwrap()];
        if std::env::args_os().skip(1).ne(exact) {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args(exact)
                .output()
                .unwrap();
            let report = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success() && report.contains("1 passed;"),
                "{output:?}"
            );
            return;
        }
        Pool.start(1).unwrap();
        let fill = || {
            let all = (0..200_000)
                .map(|_| unsafe { Pool.alloc(layout(96, 8)) } as usize)
                .collect::<Vec<_>>();
            assert!(all.iter().all(|&p| p != 0));
            all
        };
        let free = |all: Vec<usize>| {
            all.into_iter()
                .for_each(|p| unsafe { Pool.dealloc(p as *mut u8, layout(96, 8)) })
        };
        std::thread::spawn(move || free(fill())).join().unwrap();
        let before = CHUNKS.load(Ordering::Relaxed);
        for _ in 0..50 {
            let all = std::thread::spawn(fill).join().unwrap();
            std::thread::spawn(move || free(all)).join().unwrap();
        }
        let after = CHUNKS.load(Ordering::Relaxed);
        assert!(after <= before + 4, "chunks before {before}, after {after}");
    }
}
