#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;

static U seed = 88172645463325252u;

static U draw(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed * 2685821657736338717u;
}

static U pick(int bits) {
    U most = ~0ull >> (64 - bits), r = draw();
    U special[] = {0, 1, 2, most, most - 1, most >> 1, (most >> 1) + 1, most / 3};
    return r % 3 ? draw() & most : special[draw() % 8];
}

#define TEST(W, N)                                                                               \
    U lanes_##W(uint##W##_t *, U, const uint##W##_t *, U, U *, U, U);                            \
    static int test_##W(void) {                                                                  \
        typedef uint##W##_t T;                                                                   \
        T given[3 * N], out[28 * N], want[28 * N];                                               \
        U sums[18], total = 0, largest = 0, base = (U)pick(8);                                   \
        const T on = (T)~0ull;                                                                   \
        for (int i = 0; i < 3 * N; i++) given[i] = (T)(draw() % 4 ? pick(W) : base);             \
        T k = (T)pick(W);                                                                        \
        memset(out, 0, sizeof out);                                                              \
        memset(want, 0, sizeof want);                                                            \
        lanes_##W(out, 28 * N, given, 3 * N, sums, 18, k);                                       \
        for (int i = 0; i < N; i++) {                                                            \
            T x = given[i], y = given[N + i], z = given[2 * N + i];                              \
            U a = x, b = y, c = z;                                                               \
            T r[24] = {(T)(a + b), (T)(a - b), x & y, x | y, x ^ y, x == y ? on : 0,             \
                       x < y ? on : 0, x <= y ? on : 0, x > y ? on : 0, x >= y ? on : 0,         \
                       (T)((z & x) | (~z & y)), x < y ? y : z, k, (T)(a << 1),                   \
                       (T)(a << (W - 1)), x >> 1, x >> (W - 1), (T)(a + k)};                     \
            T s[6] = {(T)(a * b), x < y ? x : y, x > y ? x : y, (T)(c + a * b), (T)(c - a * b),  \
                      (T)(a * k)};                                                               \
            for (int j = 0; j < 6; j++) r[18 + j] = W < 64 ? s[j] : x;                           \
            for (int j = 0; j < 24; j++) want[j * N + i] = r[j];                                 \
            for (int j = 0; j < 4 && W == 32; j++)                                               \
                want[(24 + j) * N + i] = (T)(c + a * given[N + j % N] - b * given[j % N]);       \
            total += x;                                                                          \
            if (x > largest) largest = x;                                                        \
            if (sums[i] != x) return printf("lane %d of %d bits\n", i, W);                       \
        }                                                                                        \
        if (W < 64 && (sums[16] != total || sums[17] != largest))                                \
            return printf("sum or largest of %d bits\n", W);                                     \
        for (int i = 0; i < 28 * N; i++)                                                         \
            if (out[i] != want[i]) return printf("%d bits, row %d\n", W, i / N);                 \
        return 0;                                                                                \
    }

TEST(8, 16)
TEST(16, 8)
TEST(32, 4)
TEST(64, 2)

U swaps(uint32_t *, U, U);
U over_vector(const uint32_t *, U, U, U);
U lanes_bytes(uint8_t *, U, const uint8_t *, U, U);

static int test_swaps(void) {
    uint32_t x[12], y[12], t[4];
    for (int i = 0; i < 12; i++) x[i] = y[i] = (uint32_t)draw();
    U n = draw() % 9;
    for (U i = 0; i < n; i++) {
        memcpy(t, y, 16);
        memmove(y, y + 4, 32);
        memcpy(y + 8, t, 16);
        if (i & 1) {
            memcpy(t, y, 16);
            memcpy(y, y + 4, 16);
            memcpy(y + 4, t, 16);
        }
    }
    swaps(x, 12, n);
    return memcmp(x, y, 48) ? printf("swaps\n") : 0;
}

static U inner(const uint32_t *x, uint32_t k) {
    U s = 0;
    for (int i = 0; i < 4; i++) s += (x[i] * k) ^ (x[4 + i] + x[i] * k);
    return s;
}

static U busy(const uint32_t *x, U a, U b, U c, U d) {
    U s = 0, p = a & 255, q = b & 255, r = c & 255, t = d & 255, e = p ^ q, f = q ^ r, g = r ^ t;
    U h = t ^ p, m = p ^ r, n = q ^ t, o = 1, u = 2, v = 3, w = 4;
    for (U i = 0; i < 8; i++) {
        s = (s + x[i] + p + q + r + t + e + f + g + h + m + n + o + u + v + w) & 65535;
        p = q ^ i, q = r ^ s, r = t ^ i, t = e ^ i, e = f, f = g ^ i, g = h;
        h = m ^ i, m = n, n = o ^ i, o = u, u = v ^ i, v = w, w = p;
    }
    return s;
}

static int test_calls(void) {
    uint32_t x[16], acc[4] = {0}, k = (uint32_t)draw();
    for (int i = 0; i < 16; i++) x[i] = (uint32_t)draw();
    U n = draw() % 9, s = 0;
    for (U i = 0; i < n; i++) {
        s = (s + inner(x, k) + busy(x, i, k, s, n)) & 1048575;
        for (int j = 0; j < 4; j++) acc[j] = (acc[j] + (x[8 + j] ^ x[12 + j])) * 3;
    }
    U want = s + x[14];
    for (int j = 0; j < 4; j++) want += (U)acc[j] + x[8 + j];
    return over_vector(x, 16, k, n) == want ? 0 : printf("calls\n");
}

static int test_bytes(void) {
    uint8_t x[64], y[64] = {0}, z[64] = {0};
    for (int i = 0; i < 64; i++) x[i] = (uint8_t)draw();
    U at = draw() % 49, sum = 0;
    for (U i = 0; i < 4; i++) {
        uint32_t a, b;
        memcpy(&a, x + at + 4 * i, 4);
        memcpy(&b, x + 4 * i, 4);
        a += b;
        memcpy(z + at + 4 * i, &a, 4);
    }
    for (U i = 0; i < 8; i++) sum += (U)x[at + 2 * i] | (U)x[at + 2 * i + 1] << 8;
    U got = lanes_bytes(y, 64, x, 64, at);
    return got != sum || memcmp(y, z, 64) ? printf("bytes\n") : 0;
}

U lanes_first(U *, U, const uint8_t *, U);
U lanes_join(uint8_t *, U, U, U);

static int test_join(void) {
    U a = draw(), b = draw(), out[10], want[10] = {a, b, b, a, a, a, a, b, b, 0};
    lanes_join((uint8_t *)out, 80, a, b);
    return memcmp(out, want, 80) ? printf("join\n") : 0;
}

static U lane(const uint8_t *x, int size, int i) {
    U v = 0;
    memcpy(&v, x + size * i, size);
    return v;
}

static int test_first(void) {
    static U seen[4][4][17];
    uint8_t x[48];
    U found[16], none = draw() % 4;
    for (int i = 0; i < 48; i++) x[i] = draw() % (none ? 8 : 2) ? 0 : (uint8_t)(1 << draw() % 8);
    if (draw() % 2) memcpy(x + 16, x, 16 - draw() % 17);
    for (int i = 0; i < 16; i++) x[16 + i] ^= draw() % 5 ? 0 : 1;
    lanes_first(found, 16, x, 48);
    for (int w = 0; w < 4; w++) {
        int size = 1 << w, n = 16 / size, want[4] = {n, n, n, n};
        for (int i = n - 1; i >= 0; i--) {
            U a = lane(x, size, i), b = lane(x + 16, size, i), c = lane(x + 32, size, i);
            int set[4] = {a != 0, a == b, a < b && a >= c, (a & b) != 0};
            for (int k = 0; k < 4; k++)
                if (set[k]) want[k] = i;
        }
        for (int k = 0; k < 4; k++) {
            if (found[4 * w + k] != (U)want[k]) return printf("first %d of %d bytes\n", k, size);
            seen[w][k][want[k]]++;
        }
    }
    static int count;
    if (++count == 100000)
        for (int w = 0; w < 4; w++)
            for (int k = 0; k < 4; k++)
                for (int i = 0; i <= 16 >> w; i++)
                    if (!seen[w][k][i]) return printf("never %d, %d of %d\n", i, k, w);
    return 0;
}

int main(int argc, char **argv) {
    int count = argc > 1 ? atoi(argv[1]) : 100000;
    for (int i = 0; i < count; i++)
        if (test_8() || test_16() || test_32() || test_64() || test_swaps() || test_calls() ||
            test_bytes() || test_first() || test_join())
            return 1;
    puts("ok");
    return 0;
}
