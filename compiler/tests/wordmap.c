#include <string.h>

W toggle(uint8_t *, W, W);
W clear_bits(uint8_t *, W, W, W, W);
W apply_bits(uint16_t *, W, W, W);
W toggle_bits(uint32_t *, W, W, W);
W filter_words(W *, W, const W *, W, W);
W copy_flags(uint8_t *, W, const uint8_t *, W, W, W);
W move_bits(uint8_t *, W, W, W, W, W, W);

static W seed(W i) {
    return i * UINT64_C(0x94d049bb133111eb) + UINT64_C(0x887f00fe2780a511);
}

static int shifted(W from, W to, W lo, W end, W mask) {
    uint8_t data[172], expected[172];
    for (W i = 0; i < 172; ++i) data[i] = expected[i] = (uint8_t)seed(i);
    W error = 0;
    for (W i = lo; i < end; ++i) {
        if (i > UINT64_MAX - to || i > UINT64_MAX - from) { error = 75; break; }
        if (from + i >= 161 || mask > 255 || to + i >= 161) { error = 34; break; }
        expected[3 + to + i] = expected[3 + from + i] ^ mask;
    }
    return move_bits(data + 3, 161, from, to, lo, end, mask) != error ||
           memcmp(data, expected, sizeof(data));
}

static int widths(W n, W mask) {
    uint8_t input[107], output[107];
    uint16_t halves[107];
    uint32_t ints[107];
    W source[107], words[107];
    for (W i = 0; i < 107; ++i) {
        input[i] = (uint8_t)seed(i);
        output[i] = 0x1d;
        halves[i] = (uint16_t)seed(i);
        ints[i] = (uint32_t)seed(i);
        source[i] = seed(i);
        words[i] = ~source[i];
    }
    if (apply_bits(halves + 1, 97, n, mask) != (n && (n > 97 || mask > UINT16_MAX) ? 34 : 0)) return 1;
    if (toggle_bits(ints + 1, 97, n, (uint32_t)mask) != (n > 97 ? 34 : 0)) return 2;
    if (filter_words(words, 101, source, 93, n) != (n > 93 ? 34 : 0)) return 3;
    if (copy_flags(output + 3, 95, input, 99, n, mask) != (n && (n > 95 || mask > 255) ? 34 : 0)) return 15;
    for (W i = 0; i < 107; ++i) {
        W x = seed(i);
        int active = i && i <= n && i <= 97;
        if (halves[i] != (uint16_t)(active && mask <= UINT16_MAX ? x | mask : x)) return 4;
        if (ints[i] != (uint32_t)(active ? x ^ mask : x)) return 5;
        if (source[i] != x || words[i] != (i < n && i < 93 ? x & UINT64_C(0x87f900ff031f40c5) : ~x)) return 6;
        int changed = i >= 3 && i - 3 < n && i - 3 < 95 && mask <= 255;
        if (input[i] != (uint8_t)x || output[i] != (changed ? input[i - 3] | mask : 0x1d)) return 16;
    }
    return 0;
}

int main(void) {
    const W masks[] = {0, 1, 0x80, 0xff, 0x100, 0x478a, 0xffff, 0x10000, 0x8a3c1751,
                       UINT64_C(0x8374792619b043e7), UINT64_MAX};
    for (W m = 0; m < sizeof(masks) / sizeof(*masks); ++m) {
        W mask = masks[m];
        for (W n = 0; n < 120; ++n) {
            int status = widths(n, mask);
            if (status) return status;
            W offset = n % 16;
            W lo = m + 1;
            uint8_t a[144], b[144];
            for (W i = 0; i < 144; ++i) a[i] = b[i] = (uint8_t)seed(i);
            if (toggle(a + offset, 121, n) != n) return 7;
            if (clear_bits(b + offset, 99, lo, n, mask) != (n > 99 ? 34 : 0)) return 8;
            for (W i = 0; i < 144; ++i) {
                uint8_t x = (uint8_t)seed(i);
                if (a[i] != (i >= offset && i - offset < n ? x ^ 0x5a : x)) return 9;
                if (b[i] != (i >= offset + lo && i - offset < n && i - offset < 99 ? x & mask : x)) return 10;
            }
            if (shifted(17, 0, lo, n, mask)) return 11;
        }
    }
    for (W from = 0; from <= 40; from += 5)
        for (W to = 0; to <= 40; ++to)
            for (W n = 0; n <= 170; ++n)
                if (shifted(from, to, n % 5, n, 0xd3)) return 12;
    if (shifted(0, UINT64_MAX, 1, 77, 1) || shifted(UINT64_MAX, 1, 1, 77, 1) ||
        shifted(3, 0, 0, UINT64_MAX, 0xff) || shifted(0, 2, UINT64_MAX, 5, 7) ||
        shifted(161, UINT64_MAX, 1, 64, UINT64_MAX) || shifted(0, 0, 0, 0, 256)) return 13;
    uint8_t short_view[64] = {0};
    signal(SIGTRAP, trapped);
    toggle(short_view, 63, 64);
    return 14;
}
