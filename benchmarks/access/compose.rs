#![no_std]

#[no_mangle]
pub extern "C" fn compose_blend(x: usize, y: usize, scale: usize, base: usize) -> usize {
    (x + y) * scale + base
}

#[no_mangle]
pub extern "C" fn compose_difference(first: usize, last: usize, offset: usize) -> usize {
    last + offset - first
}

#[no_mangle]
pub extern "C" fn compose_longest(a: usize, b: usize) -> usize {
    a.max(b)
}

#[no_mangle]
pub extern "C" fn compose_pair_scale(x: usize, y: usize, scale: usize) -> usize {
    (x + y) * scale
}

#[no_mangle]
pub extern "C" fn compose_remaining(first: usize, last: usize, used: usize) -> usize {
    last - first - used
}

#[no_mangle]
pub extern "C" fn compose_row_at(offset: usize, row: usize, stride: usize) -> usize {
    offset + row * stride
}
