#include "../access/access.h"
#include "fields.h"

enum { FLOOR, BYTES, WORDS };

const operation jobs[] = {{"floor", 0, 0}, {"line_extend", 1, 0}, {"history_extend", 8, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n + 16;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    return layout < 2 ? n * jobs[id].width : 0;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (id == FLOOR) return in->n;
    if (layout >= 2) return 3;
    size_t width = jobs[id].width;
    size_t prefix = layout == 0 ? 0 : 3;
    for (size_t i = 0; i < width * in->n; ++i)
        in->a[(prefix + layout) * width + i] = in->b[width + i];
    return prefix + in->n;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t layout = in->values[1], n = in->n;
    size_t before = layout == 0 ? 0 : 3;
    size_t cap = before + n + (layout == 0 ? 4 : 0) - (layout == 2);
    size_t count = layout == 3 ? 0 : n;
    size_t offset = layout & 1;
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(n, cap, count);
            break;
        case BYTES: {
            uint8_t *out = in->a + offset;
            const uint8_t *src = in->b + 1;
#ifdef REGISTER_ABI
            for (size_t i = 0; i < passes; ++i) sum += fields_line_extend(out, cap, before, src, count);
#else
            Line s = {{out, before, cap}, 17};
            for (size_t i = 0; i < passes; ++i) {
                s.text.len = before;
                sum += fields_line_extend(&s, src, count);
            }
            if (s.text.data != out || s.text.cap != cap || s.cut != 17 || sum != s.text.len * passes) abort();
#endif
            break;
        }
        case WORDS: {
            uint64_t *out = (uint64_t *)in->a + offset;
            const uint64_t *src = (const uint64_t *)in->b + 1;
#ifdef REGISTER_ABI
            for (size_t i = 0; i < passes; ++i) sum += fields_history_extend(out, cap, before, src, count);
#else
            History s = {17, {out, before, cap}};
            for (size_t i = 0; i < passes; ++i) {
                s.text.len = before;
                sum += fields_history_extend(&s, src, count);
            }
            if (s.text.data != out || s.text.cap != cap || s.cut != 17 || sum != s.text.len * passes) abort();
#endif
            break;
        }
        default: abort();
    }
    return sum;
}
