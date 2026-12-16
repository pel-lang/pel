#include "vecuse.h"

enum { PAD = 2, MAX = 4, SIZE = MAX + 2 * PAD };

static int sequence(size_t k, size_t n, size_t bits, size_t path) {
    uint64_t w[SIZE], model[SIZE];
    uint8_t b[SIZE];
    for (size_t j = 0; j < SIZE; ++j) {
        uint64_t x = j + 23;
        if (PAD <= j && j < PAD + n) x = bits >> (j - PAD) & 1 ? UINT64_MAX : 0;
        w[j] = model[j] = x;
        b[j] = (uint8_t)x;
    }
    Pel_vecuse_Record_ByteStack a = {{b + PAD, n, k}};
    Pel_vecuse_Record_WordStack z = {{w + PAD, n, k}};
    for (size_t j = 0; j < 4; ++j) {
        size_t op = path % 7;
        path /= 7;
        size_t index = op == 6 ? (n ? n - 1 : SIZE_MAX) : op == 5 ? SIZE_MAX : op;
        uint64_t x = UINT64_C(0xffff00000000ff00) + 19 * j + op;
        uint64_t v64[3] = {13, 29, 97};
        uint8_t v8[3] = {13, 29, 97};
        uint64_t old = 29;
        if (index < n) {
            old = model[PAD + index];
            model[PAD + index] = x;
        }
        size_t rb, rw;
        if (op == 6) {
            rb = vecuse_replace8(&a, (uint8_t)x, v8 + 1, 1);
            rw = vecuse_replace64(&z, x, v64 + 1, 1);
        } else {
            rb = vecuse_exchange8(&a, index, (uint8_t)x, v8 + 1, 1);
            rw = vecuse_exchange64(&z, index, x, v64 + 1, 1);
        }
        if (rb != n || rw != n || v8[1] != (uint8_t)old || v64[1] != old) return 1;
        if (v64[0] != 13 || v8[0] != 13 || v64[2] != 97 || v8[2] != 97) return 2;
        if (a.field_stack.data != b + PAD || z.field_stack.data != w + PAD ||
            a.field_stack.cap != k || z.field_stack.cap != k ||
            a.field_stack.len != n || z.field_stack.len != n) return 3;
        for (size_t i = 0; i < SIZE; ++i)
            if (w[i] != model[i] || b[i] != (uint8_t)model[i]) return 4;
    }
    return 0;
}

static int grow(size_t cap, size_t used, size_t base, size_t n) {
    uint64_t w[SIZE + 2 * PAD], model[SIZE + 2 * PAD];
    uint8_t b[SIZE + 2 * PAD];
    for (size_t j = 0; j < SIZE + 2 * PAD; ++j) {
        uint64_t x = UINT64_C(0x9e34000000000013) * (j + 1);
        w[j] = model[j] = x;
        b[j] = (uint8_t)x;
    }
    Pel_vecuse_Record_PelArenaU8 a = {{b + PAD, used, cap}};
    Pel_vecuse_Record_PelArenaU64 z = {{w + PAD, used, cap}};
    for (size_t step = 0; step < 6; ++step) {
        uint64_t x = UINT64_MAX - 101 * step;
        size_t left = vecuse_grow_push8(&a, base, n, (uint8_t)x);
        size_t right = vecuse_grow_push64(&z, base, n, x);
        size_t dest = base + n == used ? base : used;
        size_t result = 0;
        if (n < cap - dest) {
            if (dest != base)
                for (size_t j = 0; j < n; ++j) model[PAD + dest + j] = model[PAD + base + j];
            base = dest;
            model[PAD + base + n++] = x;
            used = base + n;
            result = base + 1;
        }
        if (left != result || right != result) return 5;
        if (a.field_storage.data != b + PAD || z.field_storage.data != w + PAD ||
            a.field_storage.cap != cap || z.field_storage.cap != cap ||
            a.field_storage.len != used || z.field_storage.len != used) return 6;
        for (size_t i = 0; i < SIZE + 2 * PAD; ++i)
            if (w[i] != model[i] || b[i] != (uint8_t)model[i]) return 7;
    }
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= SIZE; ++cap)
        for (size_t used = 0; used <= cap; ++used)
            for (size_t base = 0; base <= used; ++base)
                for (size_t n = 0; n <= used - base; ++n) {
                    int result = grow(cap, used, base, n);
                    if (result) return result;
                }
    for (size_t k = 0; k <= MAX; ++k)
        for (size_t n = 0; n <= k; ++n)
            for (size_t bits = 0; bits < ((size_t)1 << n); ++bits)
                for (size_t path = 0; path < 2401; ++path) {
                    int result = sequence(k, n, bits, path);
                    if (result) return result;
                }
    return 0;
}

#include "pel_main.h"
