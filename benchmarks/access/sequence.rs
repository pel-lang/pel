#![no_std]

#[no_mangle]
pub unsafe extern "C" fn sequence_append8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    k: usize,
    src: *const u8,
    count: usize,
) -> usize {
    let len = count.min(k - n);
    core::ptr::copy_nonoverlapping(src, s.add(n), len);
    n + len
}

#[no_mangle]
pub unsafe extern "C" fn sequence_fill8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    k: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(n), k - n).fill(value as u8);
    k
}

#[no_mangle]
pub unsafe extern "C" fn sequence_replace8(
    s: *mut u8,
    _cap: usize,
    n: usize,
    k: usize,
    m: usize,
    value: usize,
) -> usize {
    if m > n || m >= k {
        return n;
    }
    *s.add(m) = value as u8;
    m + 1
}

#[no_mangle]
pub unsafe extern "C" fn sequence_strip8(s: *mut u8, _cap: usize, n: usize, value: usize) -> usize {
    let items = core::slice::from_raw_parts(s, n);
    items
        .iter()
        .rposition(|x| *x != value as u8)
        .map_or(0, |i| i + 1)
}

#[no_mangle]
pub unsafe extern "C" fn sequence_append64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    k: usize,
    src: *const u64,
    count: usize,
) -> usize {
    let len = count.min(k - n);
    core::ptr::copy_nonoverlapping(src, s.add(n), len);
    n + len
}

#[no_mangle]
pub unsafe extern "C" fn sequence_fill64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    k: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(n), k - n).fill(value as u64);
    k
}

#[no_mangle]
pub unsafe extern "C" fn sequence_replace64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    k: usize,
    m: usize,
    value: usize,
) -> usize {
    if m > n || m >= k {
        return n;
    }
    *s.add(m) = value as u64;
    m + 1
}

#[no_mangle]
pub unsafe extern "C" fn sequence_strip64(
    s: *mut u64,
    _cap: usize,
    n: usize,
    value: usize,
) -> usize {
    let items = core::slice::from_raw_parts(s, n);
    items
        .iter()
        .rposition(|x| *x != value as u64)
        .map_or(0, |i| i + 1)
}
