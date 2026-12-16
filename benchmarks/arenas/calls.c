#include "../access/access.h"
#include "arenas.h"

enum { FLOOR, TAKE, GROW, RELEASE_PAIR, ROLLBACK, RELOCATE, RELOCATE_WORDS };
const operation jobs[] = {{"floor", 0, 0}, {"take", 1, 0}, {"grow", 1, 0}, {"release_pair", 1, 0},
                          {"rollback", 1, 0}, {"relocate", 1, 0}, {"relocate_words", 8, 0}};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n * 2 + 32;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    return id >= RELOCATE && layout < 2 ? n * jobs[id].width : 0;
}

size_t reference(size_t id, inputs *in, size_t layout) {
    size_t n = in->n, start = layout ? 3 : 0;
    if (id == FLOOR) return n;
    if (layout >= 2) return id == GROW || id >= RELOCATE ? n : 0;
    if (id == ROLLBACK) return start + n + 1;
    if (id >= RELOCATE) {
        size_t w = jobs[id].width, from = (start + layout) * w;
        for (size_t i = 0; i < n * w; ++i) in->a[from + (n + 1) * w + i] = in->a[from + i];
    }
    return n + 1;
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t n = in->n, layout = in->values[1], before = layout ? 3 : 0;
    size_t room = layout < 2 ? 2 * n + 2 + (layout ? 0 : 8) : n + (id >= RELOCATE);
    size_t cap = before + room, offset = layout & 1;
    size_t m = layout == 3 ? SIZE_MAX : n + 1;
    size_t end = before, sum = 0;
    uint8_t *bytes = in->a + offset;
    uint64_t *words = (uint64_t *)in->a + offset;
    Arena a = {bytes, before, cap};
    Words w = {words, before, cap};
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; ++i) sum += bench_floor(n, cap, m);
            break;
        case TAKE:
            if (layout < 2) end += m;
            for (size_t i = 0; i < passes; ++i) {
                a.len = before;
                sum += arenas_take(&a, n, m);
            }
            break;
        case GROW:
            end += layout < 2 ? m : n;
            for (size_t i = 0; i < passes; ++i) {
                a.len = before;
                sum += arenas_grow(&a, n, n, m);
            }
            break;
        case RELEASE_PAIR:
            for (size_t i = 0; i < passes; ++i) {
                a.len = before;
                sum += arenas_release_pair(&a, layout == 3 ? SIZE_MAX : n);
            }
            break;
        case ROLLBACK:
            for (size_t i = 0; i < passes; ++i) {
                a.len = before;
                sum += arenas_rollback(&a, m);
            }
            break;
        case RELOCATE:
            end += n + 1 + (layout < 2 ? m : 0);
            for (size_t i = 0; i < passes; ++i) {
                a.len = before;
                sum += arenas_relocate(&a, n, m);
            }
            break;
        case RELOCATE_WORDS:
            end += n + 1 + (layout < 2 ? m : 0);
            for (size_t i = 0; i < passes; ++i) {
                w.len = before;
                sum += arenas_relocate_words(&w, n, m);
            }
            break;
        default:
            abort();
    }
    if (a.data != bytes || a.cap != cap || w.data != words || w.cap != cap ||
        (id == RELOCATE_WORDS ? w.len : a.len) != end) abort();
    return sum;
}
