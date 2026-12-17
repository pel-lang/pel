#include "../../access/access.h"
#include "entries.h"
#include <string.h>

enum { FLOOR, PUSHITEM, GETITEM, SETITEM, PUSHWIRE, GETWIRE, SETWIRE, KEYITEM, KEYWIRE };
const operation jobs[] = {
    {"floor", 0, 0}, {"pushitem", 16, 0}, {"getitem", 16, 0}, {"setitem", 16, 0},
    {"pushwire", 5, 0}, {"getwire", 5, 0}, {"setwire", 5, 0},
    {"keyitem", 4, 0}, {"keywire", 4, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    return n + layout + 24;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)n;
    if (layout == 3 && (id == PUSHITEM || id == PUSHWIRE)) return 0;
    return jobs[id].width;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (id == FLOOR) return layout;
    size_t i = layout + (layout > 1);
    uint8_t *base = in->a + layout;
    if (id == KEYITEM || id == KEYWIRE) {
        size_t x = 0;
        for (size_t k = 0; k < 4; ++k)
            x = (x << 8) | base[id == KEYITEM ? 16 * i + 7 - k : 5 * i + 1 + k];
        return x;
    }
    size_t size = jobs[id].width;
    uint8_t *page = base + i * size;
    uint8_t *value = in->b + 3 - layout;
    if (id == GETITEM || id == GETWIRE) {
        memcpy(value, page, size);
        return size;
    }
    if (id == SETITEM || id == SETWIRE) {
        memcpy(page, value, size);
        return size;
    }
    if (layout == 3) return i;
    memcpy(page, value, size);
    return i + 1;
}

#define RUN(expr) \
    do { \
        size_t total = 0; \
        for (size_t pass = 0; pass < passes; ++pass) total += (expr); \
        return total; \
    } while (0)

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], i = layout + (layout > 1), size = jobs[id].width;
    size_t n = (i + 1) * size;
    uint8_t *a = in->a + layout, *b = in->b + 3 - layout;
    switch (id) {
        case FLOOR: RUN(bench_floor(layout, n, i));
        case PUSHITEM: RUN(entries_pushitem(a, n - (layout == 3), i, b, size));
        case PUSHWIRE: RUN(entries_pushwire(a, n - (layout == 3), i, b, size));
        case GETITEM: RUN(entries_getitem(a, n, i, b, size + layout));
        case GETWIRE: RUN(entries_getwire(a, n, i, b, size + layout));
        case SETITEM: RUN(entries_setitem(a, n, i, b, size));
        case SETWIRE: RUN(entries_setwire(a, n, i, b, size));
        case KEYITEM: RUN(entries_keyitem(a, (i + 1) * 16, i * 16));
        case KEYWIRE: RUN(entries_keywire(a, (i + 1) * 5, i * 5));
        default: abort();
    }
}
