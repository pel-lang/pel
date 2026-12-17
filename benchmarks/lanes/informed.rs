use std::arch::aarch64::{vceqq_u8, vld1q_u8, vminq_u8, vminvq_u8};

#[no_mangle]
pub unsafe extern "C" fn probes_first_zero(data: *const u8, n: usize) -> usize {
    let mut i = 0;
    while n - i >= 16 && vminvq_u8(vld1q_u8(data.add(i))) != 0 {
        i += 16;
    }
    while i < n && *data.add(i) != 0 {
        i += 1;
    }
    i
}

#[no_mangle]
pub unsafe extern "C" fn probes_common_prefix(
    a: *const u8,
    n: usize,
    b: *const u8,
    m: usize,
) -> usize {
    let end = n.min(m);
    let mut i = 0;
    while end - i >= 16 && vminvq_u8(vceqq_u8(vld1q_u8(a.add(i)), vld1q_u8(b.add(i)))) != 0 {
        i += 16;
    }
    while i < end && *a.add(i) == *b.add(i) {
        i += 1;
    }
    i
}

#[no_mangle]
pub unsafe extern "C" fn probes_first_zero_from(data: *const u8, n: usize, start: usize) -> usize {
    let mut i = start.min(n);
    while n - i >= 16 && vminvq_u8(vld1q_u8(data.add(i))) != 0 {
        i += 16;
    }
    while i < n && *data.add(i) != 0 {
        i += 1;
    }
    i
}

#[no_mangle]
pub unsafe extern "C" fn probes_common_nonzero(
    a: *const u8,
    n: usize,
    b: *const u8,
    m: usize,
) -> usize {
    let end = n.min(m);
    let mut i = 0;
    while end - i >= 16 {
        let left = vld1q_u8(a.add(i));
        let equal = vceqq_u8(left, vld1q_u8(b.add(i)));
        if vminvq_u8(vminq_u8(left, equal)) == 0 {
            break;
        }
        i += 16;
    }
    while i < end && *a.add(i) != 0 && *a.add(i) == *b.add(i) {
        i += 1;
    }
    i
}
