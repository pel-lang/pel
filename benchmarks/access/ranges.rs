#![no_std]

#[no_mangle]
pub unsafe extern "C" fn ranges_from8(
    src: *const u8,
    _n: usize,
    start: usize,
    dst: *mut u8,
    _m: usize,
    at: usize,
    count: usize,
) -> usize {
    core::ptr::copy_nonoverlapping(src.add(start), dst.add(at), count);
    count
}

#[no_mangle]
pub unsafe extern "C" fn ranges_within8(
    s: *mut u8,
    _n: usize,
    src: usize,
    dst: usize,
    count: usize,
) -> usize {
    core::ptr::copy(s.add(src), s.add(dst), count);
    count
}

#[no_mangle]
pub unsafe extern "C" fn ranges_fill8(
    s: *mut u8,
    _n: usize,
    start: usize,
    count: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(start), count).fill(value as u8);
    count
}

#[no_mangle]
pub unsafe extern "C" fn ranges_from64(
    src: *const u64,
    _n: usize,
    start: usize,
    dst: *mut u64,
    _m: usize,
    at: usize,
    count: usize,
) -> usize {
    core::ptr::copy_nonoverlapping(src.add(start), dst.add(at), count);
    count
}

#[no_mangle]
pub unsafe extern "C" fn ranges_within64(
    s: *mut u64,
    _n: usize,
    src: usize,
    dst: usize,
    count: usize,
) -> usize {
    core::ptr::copy(s.add(src), s.add(dst), count);
    count
}

#[no_mangle]
pub unsafe extern "C" fn ranges_fill64(
    s: *mut u64,
    _n: usize,
    start: usize,
    count: usize,
    value: usize,
) -> usize {
    core::slice::from_raw_parts_mut(s.add(start), count).fill(value as u64);
    count
}
