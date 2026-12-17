#include "guidance.h"

#ifndef CONDITION
#define CONDITION(c) ((void)sizeof(c))
#endif

size_t guidance_split(size_t x) {
    CONDITION(x <= 255);
    return x % 256;
}

size_t guidance_quotient(size_t x, size_t d) {
    CONDITION(x < 1024 && d >= 1024);
    return d ? x / d : 0;
}

size_t guidance_ordered(size_t x, size_t pivot, size_t d) {
    CONDITION(x <= pivot && pivot < d && x < d);
    return d ? x / d : 0;
}

size_t guidance_bucket(size_t x) {
    CONDITION(512 <= x && x < 768);
    return x / 256;
}

size_t guidance_stride(size_t x, size_t y) {
    CONDITION(x <= 203 && y < 32);
    return (x * 5 + 7) % 1024 + y;
}

size_t guidance_offset(size_t x, size_t base) {
    CONDITION(4 <= x && x <= 67 && base < 4096);
    return base + (x - 4) % 64;
}

size_t guidance_select(size_t x, size_t y, size_t flag) {
    CONDITION(x < 32 && y <= 31);
    return (flag ? x : y) % 32;
}

size_t guidance_edge(size_t x) {
    CONDITION(x <= 256);
    return x % 256;
}

size_t guidance_narrow(size_t x) {
    return x % 256;
}
