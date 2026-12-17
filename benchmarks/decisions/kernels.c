#include "decisions.h"

#ifndef CONDITION
#define CONDITION(c) ((void)sizeof(c))
#endif

size_t decisions_index(size_t x, size_t y) {
    CONDITION(y <= 256);
    return x < y ? x % 256 : 0;
}

size_t decisions_index_edge(size_t x, size_t y) {
    CONDITION(y <= 257);
    return x < y ? x % 256 : 0;
}

size_t decisions_within(size_t x, size_t y) {
    CONDITION(y > 0);
    return x < y ? x / y : 1;
}

size_t decisions_within_edge(size_t x, size_t y) {
    CONDITION(y > 0);
    return x <= y ? x / y : 1;
}

size_t decisions_sorted(size_t x, size_t y, size_t z) {
    CONDITION(y < z);
    return x <= y ? x / z : 1;
}

size_t decisions_clamped(size_t x, size_t y) {
    CONDITION(y < 256);
    return x < y ? x % 256 : y % 256;
}

size_t decisions_equal(size_t x, size_t y) {
    CONDITION(y < 256);
    return x == y ? x % 256 : 0;
}

size_t decisions_lower(size_t x, size_t y) {
    CONDITION(x < 512 && y >= 256);
    return y <= x ? (x - y) % 256 : 0;
}

size_t decisions_after(size_t x, size_t y) {
    CONDITION(x < 4096 && y <= 249);
    return x <= y ? (x + 6) % 256 : x / 256;
}

size_t decisions_nonzero(size_t x, size_t y) {
    CONDITION(y > 0);
    return y == 0 ? 0 : x / y;
}

size_t decisions_bucket(size_t x, size_t y) {
    CONDITION(x < 256 && y >= 256);
    return x < y ? x % 256 : y;
}

size_t decisions_bump(size_t x, size_t y) {
    CONDITION(y <= 256);
    return x < y ? x % 256 + 1 : x;
}

size_t decisions_different(size_t x, size_t y) {
    CONDITION(y <= 255);
    return x == y ? x / 256 : 1;
}

size_t decisions_region(size_t x) {
    CONDITION(x >= 1099511627520 && x < 1099511627776);
    return x / 256;
}

size_t decisions_region_edge(size_t x) {
    CONDITION(x >= 1099511627520 && x <= 1099511627776);
    return x / 256;
}

size_t decisions_fixed(size_t x) {
    CONDITION(x == UINT64_C(18446744073634512888));
    return x + 7;
}
