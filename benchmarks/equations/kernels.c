#include "compose.h"

size_t compose_pair_scale(size_t a, size_t b, size_t scale) {
    return (a + b) * scale;
}

size_t compose_row_at(size_t offset, size_t row, size_t stride) {
    return offset + row * stride;
}

size_t compose_blend(size_t x, size_t y, size_t scale, size_t base) {
    return (x + y) * scale + base;
}

size_t compose_remaining(size_t first, size_t last, size_t used) {
    return last - first - used;
}

size_t compose_difference(size_t first, size_t last, size_t offset) {
    return last + offset - first;
}

size_t compose_longest(size_t x, size_t y) {
    return x > y ? x : y;
}
