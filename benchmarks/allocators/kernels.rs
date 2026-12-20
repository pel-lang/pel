#![no_std]
use core::{ptr, slice};

#[inline(always)]
fn choose(tags: &[u64], old: core::ops::Range<usize>, n: usize) -> usize {
    if n == 0 || n >= tags.len() || tags[0] == u64::MAX { return 0; }
    let mut start = 1;
    for (i, &v) in tags.iter().enumerate().skip(1) {
        if v != 0 && !old.contains(&i) { start = i + 1; }
        if i + 1 - start == n { return start; }
    }
    0
}

#[inline(always)]
fn valid(tags: &[u64], p: usize, n: usize, id: u64) -> bool {
    p > 0 && n > 0 && p < tags.len() && n <= tags.len() - p &&
        id != 0 && id <= tags[0] && (p == 1 || tags[p - 1] != id) &&
        tags.get(p + n) != Some(&id) && tags[p..p + n].iter().all(|&v| v == id)
}

#[inline(always)]
unsafe fn issue(tags: &mut [u64], p: usize, n: usize) {
    tags[0] += 1;
    let next = tags[0];
    tags.get_unchecked_mut(p..p + n).fill(next);
}

#[no_mangle]
pub unsafe extern "C" fn extents_allocate8(t: *mut u64, len: usize, bytes: usize) -> usize {
    let tags = slice::from_raw_parts_mut(t, len);
    let n = bytes.div_ceil(64);
    let q = choose(tags, 0..0, n);
    if q != 0 { issue(tags, q, n); }
    q
}

#[no_mangle]
pub unsafe extern "C" fn extents_release8(t: *mut u64, len: usize, p: usize, bytes: usize, id: u64) -> usize {
    let tags = slice::from_raw_parts_mut(t, len);
    let n = bytes.div_ceil(64);
    if !valid(tags, p, n, id) { return 0; }
    tags.get_unchecked_mut(p..p + n).fill(0);
    1
}

#[no_mangle]
pub unsafe extern "C" fn extents_resize8(t: *mut u64, len: usize, a: *mut u8, capacity: usize,
                                         p: usize, bytes: usize, id: u64, request: usize) -> usize {
    let tags = slice::from_raw_parts_mut(t, len);
    let data = slice::from_raw_parts_mut(a, capacity);
    let (old, n) = (bytes.div_ceil(64), request.div_ceil(64));
    if !valid(tags, p, old, id) { return 0; }
    let q = choose(tags, p..p + old, n);
    if q == 0 { return 0; }
    tags.get_unchecked_mut(p..p + old).fill(0);
    issue(tags, q, n);
    if p != q {
        let start = data.as_mut_ptr();
        ptr::copy(start.add((p - 1) * 64), start.add((q - 1) * 64), bytes.min(request));
    }
    q
}
