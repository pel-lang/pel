#include "../access/access.h"
#include "remap.h"

enum { FLOOR, UPPER, SCALE, MARK, CLIP };

const operation jobs[] = {{"floor", 0, 0}, {"upper", 2, 0}, {"scale", 2, 0}, {"mark", 2, 0}, {"clip", 2, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n + 32;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)layout;
    return n * jobs[id].width;
}

static void prepare(size_t id, const inputs *in, size_t layout) {
    if (layout != 2 || id == FLOOR) return;
    for (size_t i = 0; i < in->n; ++i) {
        uint8_t byte = in->a[i + layout];
        if (id == UPPER) byte = 64 + (byte & 63);
        if (id == SCALE) byte &= 127;
        if (id == MARK) byte &= 1;
        in->a[i + layout] = byte;
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    prepare(id, in, layout);
    if (id == FLOOR) return in->n;
    for (size_t i = 0; i < in->n; ++i) {
        const uint8_t x = in->a[i + layout];
        uint8_t y = x;
        if (id == UPPER && x >= 97 && x <= 122) y -= 32;
        if (id == SCALE && x >= 5 && x <= 62) y += 40;
        if (id == MARK && !x) y = 255;
        if (id == CLIP && x > (uint8_t)in->values[0]) y = (uint8_t)in->values[0];
        in->b[i + layout * 3] = y;
    }
    return in->n;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    static int ready;
    size_t layout = in->values[1], n = in->n;
    if (!ready) {
        prepare(id, in, layout);
        ready = 1;
    }
    const uint8_t *src = in->a + layout;
    uint8_t *dst = in->b + layout * 3;
    const uint8_t cap = (uint8_t)in->values[0];
    size_t total = 0;
    switch (id) {
        case FLOOR:
            for (size_t j = 0; j < passes; ++j) total += bench_floor(n, n, n);
            break;
        case UPPER:
            for (size_t j = 0; j < passes; ++j) total += remap_upper(src, n, dst, n);
            break;
        case SCALE:
            for (size_t j = 0; j < passes; ++j) total += remap_scale(src, n, dst, n);
            break;
        case MARK:
            for (size_t j = 0; j < passes; ++j) total += remap_mark(src, n, dst, n);
            break;
        case CLIP:
            for (size_t j = 0; j < passes; ++j) total += remap_clip(src, n, dst, n, cap);
            break;
        default:
            abort();
    }
    return total;
}
