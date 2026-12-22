#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern size_t write_header(uint8_t *, size_t, size_t, size_t, size_t);
extern size_t exchange_word(uint8_t *, size_t, size_t, size_t);
extern size_t patch_field(uint8_t *, size_t, size_t, size_t);
extern size_t try_encode(uint8_t *, size_t, const uint8_t *, size_t);
extern size_t record_size(const uint8_t *, size_t, size_t);
extern size_t records(const uint8_t *, size_t);

static void little(uint8_t *p, size_t width, uint64_t value) {
    for (size_t i = 0; i < width; ++i)
        p[i] = (uint8_t)(value >> (8 * i));
}

static uint64_t read_value(const uint8_t *p, size_t width) {
    uint64_t v = 0;
    while (width)
        v = (v << 8) | p[--width];
    return v;
}

static int fields(void) {
    uint8_t bytes[64], expected[64];
    const size_t values[] = {0, 1, 255, 256, 65535, 65536, UINT32_MAX,
                             UINT64_C(1) << 32, UINT64_C(0x8070605040302010), UINT64_MAX};
    for (size_t start = 0; start < 16; ++start) {
        for (size_t j = 0; j < sizeof values / sizeof *values; ++j) {
            size_t v = values[j];
            for (size_t n = 0; n <= 23; ++n) {
                size_t flags = j % 3 ? v & 65535 : v;
                memset(bytes, 0xAB, sizeof bytes);
                memcpy(expected, bytes, sizeof bytes);
                size_t count = n >= 14 && flags <= UINT16_MAX && v <= UINT32_MAX ? 14 : 0;
                if (count) {
                    little(expected + start, 2, flags);
                    little(expected + start + 2, 4, v);
                    little(expected + start + 6, 8, ~v);
                }
                if (write_header(bytes + start, n, flags, v, ~v) != count ||
                    memcmp(bytes, expected, sizeof bytes))
                    return 1;
            }
            for (size_t at = 0; at < 24; ++at) {
                uint8_t *p = expected + start + at;
                uint64_t old = read_value(p, 8);
                little(p, 8, v);
                if (exchange_word(bytes + start, 32, at, v) != old ||
                    memcmp(bytes, expected, sizeof bytes))
                    return 2;
                little(p + 1, 2, ~v);
                if (patch_field(bytes + start, 32, at, (~v) & 65535) != read_value(p, 4) ||
                    memcmp(bytes, expected, sizeof bytes))
                    return 3;
            }
        }
    }
    return 0;
}

static int round_trip(void) {
    uint8_t data[520], payload[513], expected[520];
    for (size_t j = 0; j < sizeof payload; ++j)
        payload[j] = (uint8_t)(j * 167 + 3);
    for (size_t n = 0; n <= sizeof payload; ++n) {
        size_t bounds[] = {0, 3, n + 3, n + 4, sizeof data - 1};
        for (size_t b = 0; b < sizeof bounds / sizeof *bounds; ++b) {
            size_t cap = bounds[b], len = cap >= n + 4 ? n + 4 : 0;
            memset(data, 0xD3, sizeof data);
            memcpy(expected, data, sizeof data);
            if (len) {
                little(expected + 1, 4, n);
                memcpy(expected + 5, payload, n);
            }
            if (try_encode(data + 1, cap, payload, n) != len ||
                memcmp(data, expected, sizeof data) || record_size(data + 1, cap, 0) != len)
                return 4;
        }
    }
    size_t end = 0;
    for (size_t n = 0; end + 4 + n <= sizeof data; ++n) {
        size_t size = try_encode(data + end, sizeof data - end, payload, n);
        if (size != n + 4 || record_size(data, end + size, end) != size)
            return 5;
        for (size_t cut = 0; cut < size; ++cut)
            if (records(data, end + cut) != end || record_size(data, end + cut, end))
                return 6;
        end += size;
    }
    return records(data, end) == end ? 0 : 7;
}

int main(void) {
    int result = fields();
    if (!result)
        result = round_trip();
    if (result)
        return result;
    puts("writers passed");
    return 0;
}
