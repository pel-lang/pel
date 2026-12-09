#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ROTL(a, b) (((a) << (b)) | ((a) >> (32 - (b))))
#define QR(a, b, c, d) (a += b, d ^= a, d = ROTL(d, 16), c += d, b ^= c, b = ROTL(b, 12), a += b, d ^= a, d = ROTL(d, 8), c += d, b ^= c, b = ROTL(b, 7))

static uint32_t le32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

static void block(const uint32_t in[16], uint8_t out[64]) {
    uint32_t x[16];
    memcpy(x, in, sizeof(x));
    for (int i = 0; i < 10; i++) {
        QR(x[0], x[4], x[8], x[12]);
        QR(x[1], x[5], x[9], x[13]);
        QR(x[2], x[6], x[10], x[14]);
        QR(x[3], x[7], x[11], x[15]);
        QR(x[0], x[5], x[10], x[15]);
        QR(x[1], x[6], x[11], x[12]);
        QR(x[2], x[7], x[8], x[13]);
        QR(x[3], x[4], x[9], x[14]);
    }
    for (int i = 0; i < 16; i++) {
        uint32_t v = x[i] + in[i];
        out[4 * i] = v;
        out[4 * i + 1] = v >> 8;
        out[4 * i + 2] = v >> 16;
        out[4 * i + 3] = v >> 24;
    }
}

int main(void) {
    static uint8_t in[1 << 20], out[1 << 20];
    size_t n = fread(in, 1, sizeof(in), stdin);
    if (n < 48) return 0;
    size_t m = n - 48;
    uint32_t s[16] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574};
    for (int i = 0; i < 8; i++) s[4 + i] = le32(in + 4 * i);
    s[12] = le32(in + 44);
    for (int i = 0; i < 3; i++) s[13 + i] = le32(in + 32 + 4 * i);
    uint8_t ks[64];
    for (size_t i = 0; i < m; i++) {
        if (i % 64 == 0) {
            block(s, ks);
            s[12]++;
        }
        out[i] = in[48 + i] ^ ks[i % 64];
    }
    fwrite(out, 1, m, stdout);
    return 0;
}
