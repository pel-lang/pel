#[no_mangle]
pub unsafe extern "C" fn propagate_consume(
    data: *mut u8,
    _: usize,
    used: usize,
    stash: *mut u8,
    scratch: usize,
    at: usize,
) -> usize {
    if scratch == 0 {
        return usize::MAX;
    }
    if at >= used {
        return at;
    }
    *data.add(at) = *stash;
    *stash = 0;
    used
}

unsafe fn pair<T>(s: *mut T, len: usize, used: usize, first: T, last: T, partial: usize) -> usize {
    if used == len {
        return 0;
    }
    s.add(used).write(first);
    if used + 1 == len {
        return partial;
    }
    s.add(used + 1).write(last);
    used + 2
}

#[no_mangle]
pub unsafe extern "C" fn propagate_pair64(
    s: *mut u64,
    len: usize,
    used: usize,
    first: usize,
    last: usize,
    partial: usize,
) -> usize {
    pair(s, len, used, first as u64, last as u64, partial)
}

#[no_mangle]
pub unsafe extern "C" fn propagate_pair8(
    s: *mut u8,
    len: usize,
    used: usize,
    first: usize,
    last: usize,
    partial: usize,
) -> usize {
    pair(s, len, used, first as u8, last as u8, partial)
}
