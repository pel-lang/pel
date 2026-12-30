#include <arm_neon.h>

static inline uint8x16_t marked(const unsigned char *p) {
    const uint8x16_t bits = vreinterpretq_u8_u64(vdupq_n_u64(UINT64_C(0x8040201008040201)));
    return vandq_u8(vceqq_u8(vld1q_u8(p), vdupq_n_u8('\n')), bits);
}

static inline uint64_t positions(const unsigned char *p) {
    uint8x16_t ab = vpaddq_u8(marked(p), marked(p + 16));
    uint8x16_t cd = vpaddq_u8(marked(p + 32), marked(p + 48));
    uint8x16_t four = vpaddq_u8(ab, cd);
    uint8x8_t eight = vpadd_u8(vget_low_u8(four), vget_high_u8(four));
    return vget_lane_u64(vreinterpret_u64_u8(eight), 0);
}
