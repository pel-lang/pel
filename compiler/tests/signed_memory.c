#include <assert.h>
#include <string.h>

typedef struct { int64_t value; W error; } Result;
typedef struct { int8_t scale; uint8_t tag; int16_t offset; int32_t sample; int64_t total; } Reading;
_Static_assert(sizeof(Reading) == 16, "reading stride");

Result packed(uint8_t *, W, W, W, W, int64_t);
int64_t both_views(const uint16_t *, W, W);
Result low_half(const uint8_t *, W, W);
typedef Result Replace(void *, W, W, int64_t);
extern Replace replace8, replace16, replace32, replace64;
Result retain_reading(Reading *, W, W);

static void check(Result r, W want, W error) {
    assert(r.error == error);
    assert((W)r.value == want);
}

static W read_bits(const uint8_t *p, W width, int big) {
    W word = 0, sign = UINT64_C(1) << (8 * width - 1);
    for (W j = 0; j < width; ++j)
        word = (word << 8) | p[big ? j : width - j - 1];
    return (word ^ sign) - sign;
}

static void write_bits(uint8_t *p, W width, int big, W word) {
    for (W j = 0; j < width; ++j)
        p[big ? width - j - 1 : j] = (uint8_t)(word >> (8 * j));
}

static int fits(int64_t value, W width) {
    if (width == 8) return 1;
    int64_t limit = INT64_C(1) << (8 * width - 1);
    return -limit <= value && value < limit;
}

enum { capacity = 48 };

static void reset(uint8_t *data, uint8_t *ref, W seed) {
    for (W j = 0; j < capacity; ++j)
        data[j] = ref[j] = (uint8_t)(77 * j + 17 + 37 * seed);
}

static void exercise(W width, Replace *replace) {
    _Alignas(8) uint8_t data[capacity];
    uint8_t ref[capacity];
    const int64_t values[] = {
        INT64_MIN, -0x123456789abcdefLL, -2147483649LL, INT32_MIN, -32769, INT16_MIN,
        -129, INT8_MIN, -1, 0, 1, INT8_MAX, 128, INT16_MAX, 32768, INT32_MAX,
        2147483648LL, INT64_MAX
    };
    for (W k = 0; k < sizeof values / sizeof values[0]; ++k) {
        int64_t x = values[k];
        for (W j = 0; j <= 25; ++j) {
            W at = j == 25 ? UINT64_MAX : j;
            for (W op = 0; op < 4; ++op) {
                reset(data, ref, k);
                int valid = at <= 24 - width && (op < 2 || fits(x, width));
                W want = 0;
                if (valid) {
                    uint8_t *p = ref + 8 + at;
                    if (op >= 2) write_bits(p, width, op & 1, (W)x);
                    want = read_bits(p, width, op & 1);
                }
                check(packed(data + 8, 24, width, at, op, x), want, valid ? 0 : 34);
                assert(!memcmp(data, ref, sizeof data));
            }
        }
        for (W i = 0; i <= 4; ++i) {
            reset(data, ref, k);
            int valid = i < 3 && fits(x, width);
            uint8_t *p = ref + 8 + i * width;
            W old = valid ? read_bits(p, width, 0) : 0;
            if (valid) write_bits(p, width, 0, (W)x);
            check(replace(data + 8, 3, i, x), old, valid ? 0 : 34);
            assert(!memcmp(data, ref, sizeof data));
        }
    }
    reset(data, ref, 0);
    for (W off = 0; off < 8; ++off) {
        for (W n = 0; n <= 24; ++n) {
            for (W i = 0; i <= n / width; ++i) {
                W error = n && (off % width || n % width) ? 22 : i == n / width ? 34 : 0;
                W want = error ? 0 : read_bits(ref + off + i * width, width, 0);
                check(packed(data + off, n, width, i, 4, 0), want, error);
            }
        }
    }
    assert(!memcmp(data, ref, sizeof data));
}

int main(void) {
    const uint16_t words[] = {0, 32767, 32768, 65535};
    for (W i = 0; i < 4; ++i) {
        int64_t value = words[i] < 32768 ? words[i] : words[i] - 65536;
        assert(both_views(words, 4, i) == value + words[i]);
    }
    const uint8_t packed_words[] = {0, 1, 128, 0, 0};
    check(low_half(packed_words, 5, 1), (W)-32767, 0);
    check(low_half(packed_words, 4, 1), 0, 34);
    Replace *replace[] = {replace8, replace16, replace32, replace64};
    for (W i = 0; i < 4; ++i) exercise(1u << i, replace[i]);
    Reading sample = {-121, 193, -23456, -123456789, INT64_MIN};
    int64_t fields[] = {sample.scale, sample.offset, sample.sample, sample.total};
    for (W i = 0; i < 4; ++i) {
        Reading rows[] = {sample, {0}, sample, sample};
        Reading expected[] = {sample, sample, {0}, sample};
        check(retain_reading(rows, 3, i), (W)fields[i], 0);
        assert(!memcmp(rows, expected, sizeof rows));
    }
    return 0;
}
