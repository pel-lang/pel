#![no_std]

use core::{ptr, slice};

extern "C" {
    fn memchr(p: *const u8, key: i32, len: usize) -> *const u8;
}

#[no_mangle]
pub extern "C" fn bench_madd(a: usize, b: usize, c: usize) -> usize {
    a * b + c
}

#[no_mangle]
pub extern "C" fn bench_smax(a: usize, b: usize) -> usize {
    (a as i64).max(b as i64) as usize
}

fn together(a: usize, b: usize) -> usize {
    a + b
}

fn triple(a: usize, b: usize, c: usize) -> usize {
    together(together(a, b), c)
}

#[no_mangle]
pub extern "C" fn bench_sum_six(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize) -> usize {
    triple(a, b, c) + triple(d, e, f)
}

#[no_mangle]
pub unsafe extern "C" fn bench_read32(p: *const u8, n: usize, i: usize, fallback: usize) -> usize {
    if i > n || n - i < 4 {
        fallback
    } else {
        u32::from_be(ptr::read_unaligned(p.add(i).cast())) as usize
    }
}

#[no_mangle]
pub unsafe extern "C" fn bench_find_byte(p: *const u8, n: usize, key: usize) -> usize {
    if key > u8::MAX.into() {
        return n;
    }
    let found = memchr(p, key as i32, n);
    if found.is_null() {
        n
    } else {
        found.offset_from(p) as usize
    }
}

#[no_mangle]
pub unsafe extern "C" fn bench_common_prefix(a: *const u8, n: usize, b: *const u8, m: usize) -> usize {
    let left = slice::from_raw_parts(a, n);
    let right = slice::from_raw_parts(b, m);
    left.iter()
        .zip(right)
        .position(|(x, y)| x != y)
        .unwrap_or(n.min(m))
}

#[no_mangle]
pub unsafe extern "C" fn bench_sum_bytes(p: *const u8, n: usize) -> usize {
    slice::from_raw_parts(p, n).iter().map(|x| *x as usize).sum()
}

#[no_mangle]
pub unsafe extern "C" fn bench_copy(p: *const u8, n: usize, dst: *mut u8, _: usize) -> usize {
    ptr::copy_nonoverlapping(p, dst, n);
    n
}

#[no_mangle]
pub unsafe extern "C" fn bench_upper(p: *const u8, n: usize, dst: *mut u8, _: usize) -> usize {
    let input = slice::from_raw_parts(p, n);
    let output = slice::from_raw_parts_mut(dst, n);
    for (out, value) in output.iter_mut().zip(input) {
        *out = value.to_ascii_uppercase();
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn bench_fill(p: *mut u64, n: usize, value: usize) -> usize {
    slice::from_raw_parts_mut(p, n).fill(value as u64);
    n
}

#[no_mangle]
pub unsafe extern "C" fn bench_reverse(p: *mut u64, n: usize) -> usize {
    slice::from_raw_parts_mut(p, n).reverse();
    n
}
