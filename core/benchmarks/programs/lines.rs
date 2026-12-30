use std::arch::aarch64::*;

#[inline]
pub fn positions(chunk: &[u8; 64]) -> u64 {
    unsafe {
        let bits = vreinterpretq_u8_u64(vdupq_n_u64(0x8040201008040201));
        let marked = |i| {
            let bytes = vld1q_u8(chunk.as_ptr().add(i));
            vandq_u8(vceqq_u8(bytes, vdupq_n_u8(b'\n')), bits)
        };
        let ab = vpaddq_u8(marked(0), marked(16));
        let cd = vpaddq_u8(marked(32), marked(48));
        let four = vpaddq_u8(ab, cd);
        let eight = vpadd_u8(vget_low_u8(four), vget_high_u8(four));
        vget_lane_u64::<0>(vreinterpret_u64_u8(eight))
    }
}
