#[inline(always)]
unsafe fn condition(ok: bool) {
    if INFORMED {
        unsafe { std::hint::assert_unchecked(ok) }
    }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_index(x: usize, y: usize) -> usize {
    unsafe { condition(y <= 256) }
    if x < y { x % 256 } else { 0 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_index_edge(x: usize, y: usize) -> usize {
    unsafe { condition(y <= 257) }
    if x < y { x % 256 } else { 0 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_within(x: usize, y: usize) -> usize {
    unsafe { condition(y > 0) }
    if x < y { x.checked_div(y).unwrap_or(0) } else { 1 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_within_edge(x: usize, y: usize) -> usize {
    unsafe { condition(y > 0) }
    if x <= y { x.checked_div(y).unwrap_or(0) } else { 1 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_sorted(x: usize, y: usize, z: usize) -> usize {
    unsafe { condition(y < z) }
    if x <= y { x.checked_div(z).unwrap_or(0) } else { 1 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_clamped(x: usize, y: usize) -> usize {
    unsafe { condition(y < 256) }
    if x < y { x % 256 } else { y % 256 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_equal(x: usize, y: usize) -> usize {
    unsafe { condition(y < 256) }
    if x == y { x % 256 } else { 0 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_lower(x: usize, y: usize) -> usize {
    unsafe { condition(x < 512 && y >= 256) }
    if y <= x { (x - y) % 256 } else { 0 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_after(x: usize, y: usize) -> usize {
    unsafe { condition(x < 4096 && y <= 249) }
    if x <= y { (x + 6) % 256 } else { x / 256 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_nonzero(x: usize, y: usize) -> usize {
    unsafe { condition(y > 0) }
    if y == 0 { 0 } else { x.checked_div(y).unwrap_or(0) }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_bucket(x: usize, y: usize) -> usize {
    unsafe { condition(x < 256 && y >= 256) }
    if x < y { x % 256 } else { y }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_bump(x: usize, y: usize) -> usize {
    unsafe { condition(y <= 256) }
    if x < y { x % 256 + 1 } else { x }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_different(x: usize, y: usize) -> usize {
    unsafe { condition(y <= 255) }
    if x == y { x / 256 } else { 1 }
}

#[no_mangle]
pub unsafe extern "C" fn decisions_region(x: usize) -> usize {
    unsafe { condition(x >= 1099511627520 && x < 1099511627776) }
    x / 256
}

#[no_mangle]
pub unsafe extern "C" fn decisions_region_edge(x: usize) -> usize {
    unsafe { condition(x >= 1099511627520 && x <= 1099511627776) }
    x / 256
}

#[no_mangle]
pub unsafe extern "C" fn decisions_fixed(x: usize) -> usize {
    unsafe { condition(x == 18446744073634512888) }
    x + 7
}
