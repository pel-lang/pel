#include "host.h"

typedef uint64_t W;
typedef struct { W size, error; } Answer;
extern Answer transcode(const uint8_t *, W, uint8_t *, W);

static uint8_t input[160000], copy[160000], result[90000], expected[90000], empty[90000];
static W n, k, cases, failures, bad_provider, calls, salt;

W frame_sum(const uint8_t *data, W length) {
    require(length <= 65535);
    ++calls;
    W sum = 0;
    for (W i = 0; i < length; ++i) sum += data[i];
    return bad_provider ? 256 : sum & 255;
}

static void begin(void) {
    n = k = 0;
    memset(input, 0x37, sizeof(input));
    memset(empty, 0xdb, sizeof(empty));
    memcpy(expected, empty, sizeof(empty));
}

static void frame(W count, W seed) {
    require(count <= 65535 && n + count * 2 + 32 < sizeof(input) && k + count + 32 < sizeof(result));
    uint8_t *src = input + 7, *out = expected + 11;
    src[n++] = count & 255;
    src[n++] = count >> 8;
    out[k++] = count % 256;
    out[k++] = count / 256;
    W check = k++, sum = 0, i = 0;
    while (i < count) {
        W run = 1 + (seed * 13 + i * 3) % 255;
        if (run > count - i) run = count - i;
        W value = (seed + i * 37) % 256;
        src[n++] = run;
        src[n++] = value;
        memset(out + k, (int)value, run);
        k += run;
        sum += run * value;
        i += run;
    }
    out[check] = (sum % 256) ^ salt;
}

static void verify(W capacity, W status, int inject) {
    memcpy(copy, input, sizeof(input));
    W trials = 0;
    for (W f = 0; f <= trials; ++f) {
        reset(f);
        memcpy(result, empty, sizeof(result));
        Answer got = transcode(n ? input + 7 : NULL, n, capacity ? result + 11 : NULL, capacity);
        require(got.error == (f ? 12 : status));
        require(got.size == (f || status ? 0 : k));
        require(!memcmp(input, copy, sizeof(input)));
        require(!memcmp(result, f || status ? empty : expected, sizeof(result)));
        require(!f || f == attempts);
        clean();
        if (!f && inject) trials = attempts;
        failures += f != 0;
    }
    ++cases;
}

int main(int argc, char **argv) {
    salt = argc > 1 ? strtoul(argv[1], NULL, 10) : 0;
    begin();
    verify(0, 0, 1);
    frame(0, 42);
    frame(1, 255);
    frame(65535, 13);
    verify(k, 0, 1);
    verify(k-1, 28, 1);
    bad_provider = 1;
    verify(k, 74, 1);
    bad_provider = 0;
    --n;
    verify(k, 22, 1);
    for (W i = 0; i < 97; ++i) {
        begin();
        for (W j = 0; j <= i % 17; ++j) frame((i * 129 + 211 * j) % 995, i * j + j);
        verify(k+i%9, 0, i % 9 == 0);
        verify(k-1, 28, 0);
        input[n++ + 7] = 88;
        verify(k, 22, 0);
    }
    begin();
    frame(1, 0);
    input[9] = 0;
    verify(k, 22, 1);
    input[9] = 2;
    verify(k, 22, 1);
    require(calls > 0);
    printf("%llu packet transcodes, %llu acquisition failures, %llu provider calls\n",
        (unsigned long long)cases, (unsigned long long)failures, (unsigned long long)calls);
}
