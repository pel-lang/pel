use std::arch::aarch64::*;

#[no_mangle]
pub unsafe extern "C" fn remap_upper(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
) -> usize {
    let mut i = 0;
    while n - i >= 16 {
        let x = vld1q_u8(src.add(i));
        let range = vsubq_u8(x, vdupq_n_u8(97));
        let mask = vcleq_u8(range, vdupq_n_u8(25));
        vst1q_u8(dst.add(i), vaddq_u8(x, vandq_u8(mask, vdupq_n_u8(224))));
        i += 16;
    }
    while i < n {
        let x = *src.add(i);
        *dst.add(i) = if x >= 97 && x <= 122 { x - 32 } else { x };
        i += 1;
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_scale(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
) -> usize {
    let mut i = 0;
    while n - i >= 16 {
        let x = vld1q_u8(src.add(i));
        let range = vsubq_u8(x, vdupq_n_u8(5));
        let mask = vcleq_u8(range, vdupq_n_u8(57));
        vst1q_u8(dst.add(i), vaddq_u8(x, vandq_u8(mask, vdupq_n_u8(40))));
        i += 16;
    }
    while i < n {
        let x = *src.add(i);
        *dst.add(i) = if x >= 5 && x <= 62 { x + 40 } else { x };
        i += 1;
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_mark(src: *const u8, n: usize, dst: *mut u8, _size: usize) -> usize {
    let mut i = 0;
    while n - i >= 16 {
        let x = vld1q_u8(src.add(i));
        vst1q_u8(dst.add(i), vorrq_u8(x, vceqq_u8(x, vdupq_n_u8(0))));
        i += 16;
    }
    while i < n {
        let x = *src.add(i);
        *dst.add(i) = if x == 0 { 255 } else { x };
        i += 1;
    }
    n
}

#[no_mangle]
pub unsafe extern "C" fn remap_clip(
    src: *const u8,
    n: usize,
    dst: *mut u8,
    _size: usize,
    ceiling: usize,
) -> usize {
    let cap = ceiling as u8;
    let mut i = 0;
    while n - i >= 16 {
        let x = vld1q_u8(src.add(i));
        vst1q_u8(dst.add(i), vminq_u8(x, vdupq_n_u8(cap)));
        i += 16;
    }
    while i < n {
        let x = *src.add(i);
        *dst.add(i) = if x > cap { cap } else { x };
        i += 1;
    }
    n
}
