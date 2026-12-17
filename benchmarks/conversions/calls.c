#include "../access/access.h"
#include "conversions.h"

enum { FLOOR, EXTEND8, EXTEND16, BITS8, BITS16, LOW8, LOW16, PLUS8, MINUS16, NEXT8, PREV16, CHECKED8, CHECKED16, BUMP8, BUMP16 };
const operation jobs[] = {
    {"floor", 0, 0},
    {"extend8", 0, 0},
    {"extend16", 0, 0},
    {"bits8", 0, 0},
    {"bits16", 0, 0},
    {"low8", 0, 0},
    {"low16", 0, 0},
    {"plus8", 0, 0},
    {"minus16", 0, 0},
    {"next8", 0, 0},
    {"prev16", 0, 0},
    {"checked8", 0, 0},
    {"checked16", 0, 0},
    {"bump8", 0, 0},
    {"bump16", 0, 0},
};
const size_t job_count = sizeof(jobs) / sizeof(*jobs);

size_t capacity(size_t n, size_t layout) {
    (void)layout;
    return n;
}

size_t traffic(size_t id, size_t n, size_t layout) {
    (void)id;
    (void)n;
    (void)layout;
    return 0;
}

static size_t sample_value(const inputs *in) {
    switch (in->values[1]) {
        case 0: return 0x7fff;
        case 1: return 0x8080;
        case 2: return SIZE_MAX;
        case 3: return in->values[0];
    }
    abort();
}

static int32_t signed_value(size_t x, unsigned width) {
    int64_t span = INT64_C(1) << width;
    int64_t v = (int64_t)(x & (size_t)(span - 1));
    return (int32_t)(v < span / 2 ? v : v - span);
}

static int32_t argument(size_t id, size_t x) {
    switch (id) {
        case CHECKED8: return signed_value(x, 8);
        case CHECKED16: return signed_value(x, 16);
        case BUMP8: return (int32_t)(x % 255) - 128;
        case BUMP16: return (int32_t)(x % 65535) - 32768;
        default: return signed_value(x, 32);
    }
}

size_t reference(size_t id, inputs *in, size_t layout) {
    if (layout != in->values[1]) abort();
    size_t x = sample_value(in);
    int32_t a = argument(id, x);
    switch (id) {
        case FLOOR: return x;
        case EXTEND8:
        case BITS8: return (uint32_t)signed_value(x, 8);
        case EXTEND16:
        case BITS16: return (uint32_t)signed_value(x, 16);
        case LOW8: return x % 256;
        case LOW16: return x % 65536;
        case PLUS8: return (uint32_t)(signed_value(x, 8) + 1);
        case MINUS16: return (uint32_t)(signed_value(x, 16) - 7);
        case NEXT8: return (uint32_t)signed_value(x + 1, 8);
        case PREV16: return (uint32_t)signed_value(x - 1, 16);
        case CHECKED8: if (-128 <= a && a <= 127) return (uint32_t)a; break;
        case CHECKED16: if (-32768 <= a && a <= 32767) return (uint32_t)a; break;
        case BUMP8: if (-128 <= a && a < 127) return (uint32_t)(a + 1); break;
        case BUMP16: if (-32768 <= a && a < 32767) return (uint32_t)(a + 1); break;
    }
    abort();
}

size_t execute(size_t id, const inputs *in, size_t passes) {
    size_t x = sample_value(in);
    int32_t a = argument(id, x);
    size_t sum = 0;
    switch (id) {
        case FLOOR:
            for (size_t i = 0; i < passes; i++) sum += bench_floor(x, 0, 0);
            break;
        case EXTEND8:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_extend8(x);
            break;
        case EXTEND16:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_extend16(x);
            break;
        case BITS8:
            for (size_t i = 0; i < passes; i++) sum += conversions_bits8(x);
            break;
        case BITS16:
            for (size_t i = 0; i < passes; i++) sum += conversions_bits16(x);
            break;
        case LOW8:
            for (size_t i = 0; i < passes; i++) sum += conversions_low8(a);
            break;
        case LOW16:
            for (size_t i = 0; i < passes; i++) sum += conversions_low16(a);
            break;
        case PLUS8:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_plus8(x);
            break;
        case MINUS16:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_minus16(x);
            break;
        case NEXT8:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_next8(x);
            break;
        case PREV16:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_prev16(x);
            break;
        case CHECKED8:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_checked8(a);
            break;
        case CHECKED16:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_checked16(a);
            break;
        case BUMP8:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_bump8(a);
            break;
        case BUMP16:
            for (size_t i = 0; i < passes; i++) sum += (uint32_t)conversions_bump16(a);
            break;
        default: abort();
    }
    return sum;
}
