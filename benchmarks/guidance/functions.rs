#[inline(always)]
unsafe fn condition(ok: bool) {
    if INFORMED {
        unsafe { std::hint::assert_unchecked(ok) }
    }
}

#[no_mangle]
pub unsafe extern "C" fn guidance_split(x: usize) -> usize {
    unsafe { condition(x <= 255) }
    x % 256
}

#[no_mangle]
pub unsafe extern "C" fn guidance_quotient(x: usize, d: usize) -> usize {
    unsafe { condition(x < 1024 && d >= 1024) }
    x.checked_div(d).unwrap_or(0)
}

#[no_mangle]
pub unsafe extern "C" fn guidance_ordered(x: usize, pivot: usize, d: usize) -> usize {
    unsafe { condition(x <= pivot && pivot < d && x < d) }
    x.checked_div(d).unwrap_or(0)
}

#[no_mangle]
pub unsafe extern "C" fn guidance_bucket(x: usize) -> usize {
    unsafe { condition(512 <= x && x < 768) }
    x / 256
}

#[no_mangle]
pub unsafe extern "C" fn guidance_stride(x: usize, y: usize) -> usize {
    unsafe { condition(x <= 203 && y < 32) }
    (x * 5 + 7) % 1024 + y
}

#[no_mangle]
pub unsafe extern "C" fn guidance_offset(x: usize, base: usize) -> usize {
    unsafe { condition(4 <= x && x <= 67 && base < 4096) }
    base + (x - 4) % 64
}

#[no_mangle]
pub unsafe extern "C" fn guidance_select(x: usize, y: usize, flag: usize) -> usize {
    unsafe { condition(x < 32 && y <= 31) }
    (if flag != 0 { x } else { y }) % 32
}

#[no_mangle]
pub unsafe extern "C" fn guidance_edge(x: usize) -> usize {
    unsafe { condition(x <= 256) }
    x % 256
}

#[no_mangle]
pub extern "C" fn guidance_narrow(x: usize) -> usize {
    x % 256
}
