#![no_std]

#[no_mangle]
pub unsafe extern "C" fn reserve_append8(
    s: *mut u8,
    cap: usize,
    n: usize,
    _k: usize,
    src: *const u8,
    count: usize,
) -> usize {
    let len = count.min(cap - n);
    core::ptr::copy_nonoverlapping(src, s.add(n), len);
    n + len
}

#[no_mangle]
pub unsafe extern "C" fn reserve_extend8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    _k: usize,
    m: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(n), m - n).fill(value as u8);
    m
}

#[no_mangle]
pub unsafe extern "C" fn reserve_insert8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    k: usize,
    _m: usize,
    value: usize,
) -> usize {
    core::ptr::copy_nonoverlapping(s, s.add(k + 1), n);
    s.add(k + 1 + n).write(value as u8);
    n + 1
}

#[no_mangle]
pub unsafe extern "C" fn reserve_reserve8(
    s: *mut u8,
    cap: usize,
    n: usize,
    k: usize,
    m: usize,
) -> usize {
    if m <= k || m > cap - (k + 1) {
        return k;
    }
    core::ptr::copy_nonoverlapping(s, s.add(k + 1), n);
    m
}

#[no_mangle]
pub unsafe extern "C" fn reserve_append64(
    s: *mut u64,
    cap: usize,
    n: usize,
    _k: usize,
    src: *const u64,
    count: usize,
) -> usize {
    let len = count.min(cap - n);
    core::ptr::copy_nonoverlapping(src, s.add(n), len);
    n + len
}

#[no_mangle]
pub unsafe extern "C" fn reserve_extend64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    _k: usize,
    m: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(n), m - n).fill(value as u64);
    m
}

#[no_mangle]
pub unsafe extern "C" fn reserve_insert64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    k: usize,
    _m: usize,
    value: usize,
) -> usize {
    core::ptr::copy_nonoverlapping(s, s.add(k + 1), n);
    s.add(k + 1 + n).write(value as u64);
    n + 1
}

#[no_mangle]
pub unsafe extern "C" fn reserve_reserve64(
    s: *mut u64,
    cap: usize,
    n: usize,
    k: usize,
    m: usize,
) -> usize {
    if m <= k || m > cap - (k + 1) {
        return k;
    }
    core::ptr::copy_nonoverlapping(s, s.add(k + 1), n);
    m
}
