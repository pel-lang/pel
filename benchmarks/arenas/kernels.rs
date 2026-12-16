#![no_std]

#[repr(C)]
pub struct Arena<T> {
    data: *mut T,
    len: usize,
    cap: usize,
}

#[no_mangle]
pub extern "C" fn arenas_take(a: &mut Arena<u8>, n: usize, k: usize) -> usize {
    if n > k || k > a.cap - a.len {
        return 0;
    }
    a.len += k;
    n + 1
}

#[no_mangle]
pub extern "C" fn arenas_grow(a: &mut Arena<u8>, n: usize, k: usize, m: usize) -> usize {
    let room = a.cap - a.len;
    if n > k || k > room {
        return 0;
    }
    let size = if m > k && m <= room { m } else { k };
    a.len += size;
    size
}

#[no_mangle]
pub extern "C" fn arenas_release_pair(a: &mut Arena<u8>, k: usize) -> usize {
    if k < a.cap - a.len { k + 1 } else { 0 }
}

#[no_mangle]
pub extern "C" fn arenas_rollback(a: &mut Arena<u8>, k: usize) -> usize {
    if k <= a.cap - a.len { a.len + k } else { 0 }
}

impl<T: Copy> Arena<T> {
    unsafe fn relocate(&mut self, n: usize, m: usize) -> usize {
        let base = self.len;
        self.len += n + 1;
        if m <= n || m > self.cap - self.len {
            return n;
        }
        self.data.add(base).copy_to_nonoverlapping(self.data.add(self.len), n);
        self.len += m;
        m
    }
}

#[no_mangle]
pub unsafe extern "C" fn arenas_relocate(a: &mut Arena<u8>, n: usize, m: usize) -> usize {
    a.relocate(n, m)
}

#[no_mangle]
pub unsafe extern "C" fn arenas_relocate_words(a: &mut Arena<u64>, n: usize, m: usize) -> usize {
    a.relocate(n, m)
}
