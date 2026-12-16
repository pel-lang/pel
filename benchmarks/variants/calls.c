#include "../access/access.h"
#include "variants.h"

enum { FLOOR, COUNT, SELECT, SET_COUNT, CODE, STATUS, ASSIGN };
const operation jobs[] = {{"floor", 0, 0}, {"count", 2, 0}, {"select", 2, 0}, {"set_count", 2, 0},
                          {"code", 1, 0}, {"status", 1, 0}, {"assign", 4, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);
static const size_t aligned[] = {0, 4, 60, 224}, packed[] = {0, 3, 62, 247};

size_t capacity(size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return 256;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)n;
    (void)layout;
    return jobs[id].width;
}

static void tags(size_t id, uint8_t *p, size_t layout, size_t row) {
    size_t a = aligned[layout], b = packed[layout];
    switch (id) {
        case COUNT: p[a] = layout & 1 ? 42 : 7; break;
        case SET_COUNT: p[a] = 7; break;
        case CODE: p[a + 4 + row * 8] = layout & 1 ? 1 : 255; break;
        case STATUS:
            p[b] = layout == 1 ? 1 : 2;
            p[b + 1] = layout == 3 ? 42 : 0;
            break;
        case ASSIGN: p[b] = 2; break;
        default: break;
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t x = in->values[0], a = aligned[layout], b = packed[layout];
    size_t row = x % 3, col = (x >> 8) % 3;
    uint8_t *p = in->a;
    tags(id, p, layout, row);
    switch (id) {
        case FLOOR: return x;
        case COUNT: return layout & 1 ? 65536 : p[a + 4] + 256 * (size_t)p[a + 5];
        case SELECT:
        case SET_COUNT:
            p[a + 4] = x;
            p[a + 5] = x >> 8;
            if (id == SELECT) p[a] = 7;
            return a + 8;
        case CODE: return layout & 1 ? 256 : p[a + 8 + 8 * row + col];
        case STATUS: return layout == 1 ? 257 : layout == 3 ? 256 : p[b + 5];
        case ASSIGN:
            for (size_t i = 0; i < 4; ++i) p[b + 5 + i] = x >> (24 - 8 * i);
            p[b + 1] = 42;
            return b + 9;
        default: abort();
    }
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], x = in->values[0], a = aligned[layout], b = packed[layout];
    size_t row = x % 3, col = (x >> 8) % 3, sum = 0;
    uint8_t *p = in->a;
    tags(id, p, layout, row);
    switch (id) {
        case FLOOR:
            for (size_t t = 0; t < passes; ++t) sum += bench_floor(x, a, b);
            break;
        case COUNT:
            for (size_t t = 0; t < passes; ++t) sum += variants_count(p, 256, a);
            break;
        case SELECT:
            for (size_t t = 0; t < passes; ++t) sum += variants_select(p, 256, a, (uint16_t)x);
            break;
        case SET_COUNT:
            for (size_t t = 0; t < passes; ++t) sum += variants_set_count(p, 256, a, (uint16_t)x);
            break;
        case CODE:
            for (size_t t = 0; t < passes; ++t) sum += variants_code(p, 256, a, row, col);
            break;
        case STATUS:
            for (size_t t = 0; t < passes; ++t) sum += variants_status(p, 256, b);
            break;
        case ASSIGN:
            for (size_t t = 0; t < passes; ++t) sum += variants_assign(p, 256, b, (uint32_t)x);
            break;
        default: abort();
    }
    return sum;
}
