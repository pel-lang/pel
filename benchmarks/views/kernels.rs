#[no_mangle]
pub unsafe extern "C" fn views_extract(s: *const u8, _: usize, at: usize, count: usize) -> usize {
    let block = s.add(at);
    *block.add(count - 1) as usize
}

#[no_mangle]
pub extern "C" fn views_length(_: *const u8, _: usize, _: usize, count: usize) -> usize {
    count
}

#[no_mangle]
pub unsafe extern "C" fn views_limit(s: *const u8, _: usize, _: *const u8, count: usize) -> usize {
    *s.add(count - 1) as usize
}

#[no_mangle]
pub unsafe extern "C" fn views_patch(s: *mut u8, _: usize, at: usize, _: usize, value: usize) -> usize {
    s.add(at).replace(value as u8) as usize
}

#[no_mangle]
pub unsafe extern "C" fn views_put16(s: *mut u8, _: usize, at: usize, value: usize) -> usize {
    s.add(at).cast::<u16>().write_unaligned((value as u16).to_le());
    at + 2
}

#[no_mangle]
pub unsafe extern "C" fn views_replace(s: *mut u64, _: usize, at: usize, value: usize) -> usize {
    s.add(at).replace(value as u64) as usize
}
