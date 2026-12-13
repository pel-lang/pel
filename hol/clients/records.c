#include "records.h"
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint8_t state;
    uint16_t flags;
    uint32_t total;
    uint64_t stamp;
    uint16_t samples[3];
} __attribute__((aligned(16))) Reading;

typedef struct __attribute__((packed)) {
    uint8_t tag;
    uint32_t count;
    uint16_t sequence;
} Frame;

_Static_assert(sizeof(Reading) == 32 && _Alignof(Reading) == 16, "Reading");
_Static_assert(offsetof(Reading, flags) == 2 && offsetof(Reading, total) == 4, "Reading prefix");
_Static_assert(offsetof(Reading, stamp) == 8 && offsetof(Reading, samples) == 16, "Reading data");
_Static_assert(sizeof(Frame) == 7 && _Alignof(Frame) == 1, "Frame");
_Static_assert(offsetof(Frame, count) == 1 && offsetof(Frame, sequence) == 5, "Frame data");

static int unchanged(const uint8_t *before, const uint8_t *after, size_t n, size_t at, size_t width) {
    for (size_t j = 0; j < n; ++j) {
        if ((j < at || j >= at + width) && before[j] != after[j]) return 0;
    }
    return 1;
}

static int pel_main(void) {
    Reading records[2];
    Frame packets[3];
    uint8_t *data = (uint8_t *)&records;
    uint8_t *wire = (uint8_t *)&packets;
    uint8_t initial[sizeof(records)], saved[sizeof(packets)];
    for (size_t i = 0; i < 65536; ++i) {
        size_t k = i % 2, j = i % 3;
        size_t at = k * sizeof(Reading), off = j * sizeof(Frame);
        uint64_t word = i == 65535 ? UINT64_MAX : i * UINT64_C(0xd1b54a32d192ed03);
        for (size_t x = 0; x < sizeof(records); ++x) {
            initial[x] = data[x] = (uint8_t)(i * 43 + x * 73);
        }
        for (size_t x = 0; x < sizeof(packets); ++x) {
            saved[x] = wire[x] = (uint8_t)(i * 67 + x * 17);
        }
        if (records_read_stamp(data, sizeof(records), at) != records[k].stamp) return 1;
        if (records_read_sample(data, sizeof(records), at, j) != records[k].samples[j]) return 2;
        if (records_read_count(wire, sizeof(packets), off) != __builtin_bswap32(packets[j].count)) return 3;
        if (records_write_stamp(data, sizeof(records), at, word) != at + sizeof(Reading)) return 4;
        if (records[k].stamp != word || !unchanged(initial, data, sizeof(records), at + 8, 8)) return 5;
        for (size_t x = 8; x < 16; ++x) initial[at + x] = data[at + x];
        if (records_write_sample(data, sizeof(records), at, j, i) != at + sizeof(Reading)) return 6;
        if (records[k].samples[j] != i || !unchanged(initial, data, sizeof(records), at + 16 + 2 * j, 2)) return 7;
        if (records_write_count(wire, sizeof(packets), off, (uint32_t)word) != off + sizeof(Frame)) return 8;
        if (packets[j].count != __builtin_bswap32((uint32_t)word)) return 9;
        if (!unchanged(saved, wire, sizeof(packets), off + 1, 4)) return 10;
    }
    return 0;
}

#include "pel_main.h"
