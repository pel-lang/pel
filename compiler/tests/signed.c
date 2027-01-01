#include <inttypes.h>
#include <stdio.h>

typedef int64_t I;
typedef struct { W value, error; } Result;

Result arithmetic(W, I, I);
Result narrow(I);
Result unsigned_word(I);
Result signed_word(W);
Result signed_byte(W);
I widen(I, I);
Result guarded(I, I);
W ordered_bits(W, W);
W ordered_values(I, I);

static void check(Result r, W value, W error, W op, I a, I b) {
    if (r.error != error || (!error && r.value != value)) {
        fprintf(stderr, "operation %" PRIu64 " on %" PRId64 ", %" PRId64
                " returned (%" PRIu64 ", %" PRIu64 "), expected (%" PRIu64 ", %" PRIu64 ")\n",
                op, a, b, r.value, r.error, value, error);
        exit(1);
    }
}

static I extend(W n, W bits) {
    W sign = (W)1 << (bits - 1);
    return (I)(n & (sign - 1)) - (I)(n & sign);
}

static void exercise(I a, I b) {
    __int128 x = a, y = b;
    W u = a, v = b;
    if (ordered_bits(u, v) != (u < v ? (a < b ? 1 : 2) : 3)) exit(1);
    if (ordered_values(a, b) != (a >= b ? (v <= u ? 1 : 2) : 3)) exit(1);
    __int128 wide[] = {x + y, x - y, x * y, y ? x / y : 0, y ? x % y : 0, -x};
    for (W op = 0; op < 6; ++op) {
        int div = op == 3 || op == 4;
        int overflow = wide[op] < INT64_MIN || wide[op] > INT64_MAX;
        if (div && a == INT64_MIN && b == -1) overflow = 1;
        check(arithmetic(op, a, b), (W)wide[op], div && !b ? 33 : overflow ? 75 : 0, op, a, b);
    }
    W right = v >= 64 ? 0 : a < 0 ? ~(~u >> v) : u >> v;
    check(arithmetic(6,a,b), right, v >= 64 ? 75 : 0, 6,a,b);
    check(arithmetic(7,a,b), v >= 64 ? 0 : u << v, v >= 64 ? 75 : 0, 7,a,b);
    check(arithmetic(8,a,b), u + v, 0, 8,a,b);
    check(arithmetic(9,a,b), u - v, 0, 9,a,b);
    check(arithmetic(10,a,b), u * v, 0, 10,a,b);
    check(arithmetic(11,a,b), ~(u & v) ^ (u | v), 0, 11,a,b);
    for (W op = 12; op <= 13; ++op)
        check(arithmetic(op,a,b), u + 1, a == INT64_MAX ? 75 : 0, op,a,b);
    check(arithmetic(14,a,b), extend(u,8) + extend(v,16), 0, 14,a,b);
    check(arithmetic(15,a,b), extend(u,32) - extend(v,32), 0, 15,a,b);
    check(arithmetic(16,a,b), u ? __builtin_clzll(u) : 64, 0, 16,a,b);
    check(arithmetic(17,a,b), u ? __builtin_ctzll(u) : 64, 0, 17,a,b);
    check(arithmetic(18,a,b), INT64_MIN, 0, 18,a,b);
    check(arithmetic(19,a,b), (a > b) - (a < b), 0, 19,a,b);
    check(narrow(a), u, a < -128 || a > 127 ? 34 : 0, 20,a,b);
    check(unsigned_word(a), u, a < 0 ? 34 : 0, 21,a,b);
    check(signed_word(u), u, u > INT64_MAX ? 34 : 0, 22,a,b);
    check(signed_byte(u), u, u > 127 ? 34 : 0, 23,a,b);
    if (widen(extend(u,16), extend(v,32)) != extend(u,16) - extend(v,32)) exit(2);
    check(guarded(a,b), !b || x / y > 0 ? -1 : a, a == INT64_MIN && b == -1 ? 75 : 0, 24,a,b);
}

int main(void) {
    I limits[] = {
        INT64_MIN, INT64_MIN + 1, INT32_MIN, -32768, -129, -128, -127,
        -2, -1, 0, 1, 2, 32, 63, 64, 127, 128, 255, 32767, INT32_MAX, INT64_MAX
    };
    W n = sizeof(limits) / sizeof(*limits);
    for (W i = 0; i < n; ++i)
        for (W j = 0; j < n; ++j)
            exercise(limits[i], limits[j]);
    W state = 31;
    for (W i = 0; i < 16384; ++i) {
        state = state * 6364136223846793005ULL + 1;
        exercise((I)state, (I)(state * 2862933555777941757ULL + 37));
        exercise((I)state, (I)(i % 137) - 65);
    }
    return 0;
}
