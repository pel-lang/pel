#![no_std]

#[no_mangle]
pub unsafe extern "C" fn batch_join8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_join64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_push_all8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_push_all64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_gather8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
    start: usize,
    count: usize,
) -> usize {
    if start > length || count > length - start || count > cap - n {
        return n;
    }
    if count != 0 {
        core::ptr::copy_nonoverlapping(src.add(start), s.add(n), count);
    }
    n + count
}

#[no_mangle]
pub unsafe extern "C" fn batch_gather64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
    start: usize,
    count: usize,
) -> usize {
    if start > length || count > length - start || count > cap - n {
        return n;
    }
    if count != 0 {
        core::ptr::copy_nonoverlapping(src.add(start), s.add(n), count);
    }
    n + count
}

#[no_mangle]
pub unsafe extern "C" fn batch_window8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
    start: usize,
    count: usize,
) -> usize {
    if start > length || count > length - start || count > cap - n {
        return n;
    }
    if count != 0 {
        core::ptr::copy_nonoverlapping(src.add(start), s.add(n), count);
    }
    n + count
}

#[no_mangle]
pub unsafe extern "C" fn batch_window64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
    start: usize,
    count: usize,
) -> usize {
    if start > length || count > length - start || count > cap - n {
        return n;
    }
    if count != 0 {
        core::ptr::copy_nonoverlapping(src.add(start), s.add(n), count);
    }
    n + count
}

#[no_mangle]
pub unsafe extern "C" fn batch_grow_batch8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
    _k: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_grow_batch64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
    _k: usize,
) -> usize {
    if length > cap - n {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(n), length);
    }
    n + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_replace_tail8(
    s: *mut u8,
    cap: usize,
    n: usize,
    src: *const u8,
    length: usize,
    cut: usize,
) -> usize {
    if length > cap - cut {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(cut), length);
    }
    cut + length
}

#[no_mangle]
pub unsafe extern "C" fn batch_replace_tail64(
    s: *mut u64,
    cap: usize,
    n: usize,
    src: *const u64,
    length: usize,
    cut: usize,
) -> usize {
    if length > cap - cut {
        return n;
    }
    if length != 0 {
        core::ptr::copy_nonoverlapping(src, s.add(cut), length);
    }
    cut + length
}
