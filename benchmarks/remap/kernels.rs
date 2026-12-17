#[no_mangle]
pub unsafe extern "C" fn remap_upper(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
) -> usize {
    let from = std::slice::from_raw_parts(src, n);
    let to = std::slice::from_raw_parts_mut(dst, n);
    for (out, &x) in to.iter_mut().zip(from) {
        *out = if x >= 97 && x <= 122 { x - 32 } else { x };
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_scale(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
) -> usize {
    let from = std::slice::from_raw_parts(src, n);
    let to = std::slice::from_raw_parts_mut(dst, n);
    for (out, &x) in to.iter_mut().zip(from) {
        *out = if x >= 5 && x <= 62 { x + 40 } else { x };
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_mark(src: *const u8, n: usize, dst: *mut u8, _size: usize) -> usize {
    let from = std::slice::from_raw_parts(src, n);
    let to = std::slice::from_raw_parts_mut(dst, n);
    for (out, &x) in to.iter_mut().zip(from) {
        *out = if x == 0 { 255 } else { x };
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_clip(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
    ceiling: usize,
) -> usize {
    let cap = ceiling as u8;
    let from = std::slice::from_raw_parts(src, n);
    let to = std::slice::from_raw_parts_mut(dst, n);
    for (out, &x) in to.iter_mut().zip(from) {
        *out = if x > cap { cap } else { x };
    }
    n
}
