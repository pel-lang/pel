#![no_std]

#[repr(C)]
pub struct Buffer<T> {
    data: *mut T,
    len: usize,
    cap: usize,
}

#[no_mangle]
pub unsafe extern "C" fn vectors_push8(v: &mut Buffer<u8>, x: usize) -> usize {
    if v.len < v.cap {
        v.data.add(v.len).write(x as u8);
        v.len += 1;
    }
    v.len
}

#[no_mangle]
pub unsafe extern "C" fn vectors_pop64(v: &mut Buffer<u64>, value: &mut u64, _: usize) -> usize {
    if v.len > 0 {
        v.len -= 1;
        *value = *v.data.add(v.len);
    }
    v.len
}

#[no_mangle]
pub unsafe extern "C" fn vectors_set8(v: &mut Buffer<u8>, i: usize, x: usize) -> usize {
    if let Some(cell) = core::slice::from_raw_parts_mut(v.data, v.len).get_mut(i) {
        *cell = x as u8;
    }
    v.len
}

#[no_mangle]
pub unsafe extern "C" fn vectors_get64(v: &mut Buffer<u64>, i: usize, value: &mut u64, _: usize) -> usize {
    if let Some(x) = core::slice::from_raw_parts(v.data, v.len).get(i) {
        *value = *x;
    }
    v.len
}

unsafe fn extend<T: Copy>(v: &mut Buffer<T>, src: *const T, n: usize) -> usize {
    if n <= v.cap - v.len {
        core::ptr::copy_nonoverlapping(src, v.data.add(v.len), n);
        v.len += n;
    }
    v.len
}

#[no_mangle]
pub unsafe extern "C" fn vectors_extend8(v: &mut Buffer<u8>, src: *const u8, n: usize) -> usize {
    extend(v, src, n)
}

#[no_mangle]
pub unsafe extern "C" fn vectors_extend64(v: &mut Buffer<u64>, src: *const u64, n: usize) -> usize {
    extend(v, src, n)
}

unsafe fn resize<T: Copy>(a: &mut Buffer<T>, base: usize, n: usize, k: usize, m: usize) -> usize {
    if m <= k {
        return k;
    }
    let start = if base + k == a.len { base } else { a.len };
    if m > a.cap - start {
        return k;
    }
    if start != base {
        core::ptr::copy_nonoverlapping(a.data.add(base), a.data.add(start), n);
    }
    a.len = start + m;
    m
}

#[no_mangle]
pub unsafe extern "C" fn vectors_reserve8(a: &mut Buffer<u8>, base: usize, n: usize, k: usize, m: usize) -> usize {
    resize(a, base, n, k, m)
}

#[no_mangle]
pub unsafe extern "C" fn vectors_reserve64(a: &mut Buffer<u64>, base: usize, n: usize, k: usize, m: usize) -> usize {
    resize(a, base, n, k, m)
}
