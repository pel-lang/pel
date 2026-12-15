#![no_std]

use core::ptr::copy_nonoverlapping;

#[no_mangle]
pub unsafe extern "C" fn resize_adjust8(s: *mut u8, cap: usize, n: usize, k: usize) -> usize {
    if k <= n {
        return k;
    }
    if k > cap - n - 1 {
        return n;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    k
}

#[no_mangle]
pub extern "C" fn resize_tail8(_s: *mut u8, cap: usize, p: usize, n: usize, k: usize) -> usize {
    if k <= cap - p {
        k
    } else {
        n
    }
}

#[no_mangle]
pub unsafe extern "C" fn resize_relocate8(
    s: *mut u8,
    _cap: usize,
    p: usize,
    n: usize,
    k: usize,
) -> usize {
    copy_nonoverlapping(s.add(p), s, n);
    k
}

#[no_mangle]
pub unsafe extern "C" fn resize_append8(s: *mut u8, cap: usize, n: usize, value: usize) -> usize {
    if n + 1 > cap - n - 1 {
        return n;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    *s.add(n + 1 + n) = value as u8;
    n + 1
}

#[no_mangle]
pub unsafe extern "C" fn resize_observe8(s: *mut u8, cap: usize, n: usize) -> usize {
    if n + 1 > cap - n - 1 {
        return *s as usize;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    *s.add(n + 1) as usize
}

#[no_mangle]
pub unsafe extern "C" fn resize_adjust64(s: *mut u64, cap: usize, n: usize, k: usize) -> usize {
    if k <= n {
        return k;
    }
    if k > cap - n - 1 {
        return n;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    k
}

#[no_mangle]
pub extern "C" fn resize_tail64(_s: *mut u64, cap: usize, p: usize, n: usize, k: usize) -> usize {
    if k <= cap - p {
        k
    } else {
        n
    }
}

#[no_mangle]
pub unsafe extern "C" fn resize_relocate64(
    s: *mut u64,
    _cap: usize,
    p: usize,
    n: usize,
    k: usize,
) -> usize {
    copy_nonoverlapping(s.add(p), s, n);
    k
}

#[no_mangle]
pub unsafe extern "C" fn resize_append64(s: *mut u64, cap: usize, n: usize, value: usize) -> usize {
    if n + 1 > cap - n - 1 {
        return n;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    *s.add(n + 1 + n) = value as u64;
    n + 1
}

#[no_mangle]
pub unsafe extern "C" fn resize_observe64(s: *mut u64, cap: usize, n: usize) -> usize {
    if n + 1 > cap - n - 1 {
        return *s as usize;
    }
    copy_nonoverlapping(s, s.add(n + 1), n);
    *s.add(n + 1) as usize
}
