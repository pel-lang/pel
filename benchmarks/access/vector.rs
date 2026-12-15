#![no_std]

use core::ptr::copy_nonoverlapping;

#[no_mangle]
pub unsafe extern "C" fn vector_push8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    k: usize,
    v: usize,
) -> usize {
    if n >= k {
        return n;
    }
    *s.add(n) = v as u8;
    n + 1
}

#[no_mangle]
pub extern "C" fn vector_truncate8(
    _s: *mut u8,
    _cap: usize,
    n: usize,
    _k: usize,
    m: usize,
) -> usize {
    m.min(n)
}

#[no_mangle]
pub extern "C" fn vector_reserve8(_s: *mut u8, cap: usize, n: usize, k: usize, m: usize) -> usize {
    if n <= m && m <= cap {
        m
    } else {
        k
    }
}

#[no_mangle]
pub unsafe extern "C" fn vector_relocate8(s: *mut u8, cap: usize, n: usize, k: usize) -> usize {
    if k + 1 > cap - (k + 1) {
        return k;
    }
    copy_nonoverlapping(s, s.add(k + 1), n);
    k + 1
}

#[no_mangle]
pub unsafe extern "C" fn vector_extend8(
    s: *mut u8,
    cap: usize,
    n: usize,
    k: usize,
    v: usize,
) -> usize {
    if k + 1 > cap - (k + 1) {
        return n;
    }
    copy_nonoverlapping(s, s.add(k + 1), n);
    *s.add(k + 1 + n) = v as u8;
    n + 1
}

#[no_mangle]
pub unsafe extern "C" fn vector_push64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    k: usize,
    v: usize,
) -> usize {
    if n >= k {
        return n;
    }
    *s.add(n) = v as u64;
    n + 1
}

#[no_mangle]
pub extern "C" fn vector_truncate64(
    _s: *mut u64,
    _cap: usize,
    n: usize,
    _k: usize,
    m: usize,
) -> usize {
    m.min(n)
}

#[no_mangle]
pub extern "C" fn vector_reserve64(
    _s: *mut u64,
    cap: usize,
    n: usize,
    k: usize,
    m: usize,
) -> usize {
    if n <= m && m <= cap {
        m
    } else {
        k
    }
}

#[no_mangle]
pub unsafe extern "C" fn vector_relocate64(s: *mut u64, cap: usize, n: usize, k: usize) -> usize {
    if k + 1 > cap - (k + 1) {
        return k;
    }
    copy_nonoverlapping(s, s.add(k + 1), n);
    k + 1
}

#[no_mangle]
pub unsafe extern "C" fn vector_extend64(
    s: *mut u64,
    cap: usize,
    n: usize,
    k: usize,
    v: usize,
) -> usize {
    if k + 1 > cap - (k + 1) {
        return n;
    }
    copy_nonoverlapping(s, s.add(k + 1), n);
    *s.add(k + 1 + n) = v as u64;
    n + 1
}
