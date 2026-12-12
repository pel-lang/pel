#include "packet.h"

static int pel_main(void) {
    for (size_t a = 0; a < 65536; a++) {
        size_t b = (a * 40507 + 97) % 65536;
        size_t w = a * 65536 + b;
        uint8_t data[5] = {0, a >> 8, a, b >> 8, b};
        const uint8_t *p = data + 1;
        uint64_t out[4] = {5, 6, 7, 8};
        if (packet_get16(data, 5, 1, SIZE_MAX) != a || packet_get16(p, 4, 2, 0) != b) return 1;
        if (packet_get32(data, 5, 1, SIZE_MAX) != w) return 2;
        if (packet_get16(p, 4, 3, w) != w || packet_get32(p, 3, 0, a) != a) return 3;
        if (packet_get16(p, 4, SIZE_MAX, b) != b || packet_get32(p, 4, SIZE_MAX - 1, a) != a) return 4;
        if (packet_swap(a) != (a % 256) * 256 + a / 256) return 5;
        for (size_t k = 0; k < 4; k++) if (packet_octet(w, k) != p[k]) return 6;
        if (packet_octet(w, 4) != 256) return 7;
        if (packet_unpack16(p, 4, out + 1, 2) != 2 || out[1] != a || out[2] != b) return 8;
        if (packet_unpack32(p, 4, out + 1, 1) != 1 || out[1] != w || out[2] != b) return 9;
        if (out[0] != 5 || out[3] != 8) return 10;
    }
    return 0;
}

#include "pel_main.h"
