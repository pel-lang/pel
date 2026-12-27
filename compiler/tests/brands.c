#include "host.h"

typedef uint64_t W;
typedef struct { W n, error; } Answer;
extern Answer recycle(W, W);
extern Answer transport(W, W);
extern Answer pending_frames(W, W);
extern Answer stripe(const uint8_t *, W, W, uint8_t *, W);
extern Answer schedule(const W *, W, W *, W);
extern Answer archive(const W *, W, W *, W);

static W streams, probes, faults;

static void check(Answer got, W wanted, W status, W failure) {
    require(got.error == (failure ? 12 : status));
    require(got.n == (failure ? 0 : wanted));
    require(!failure || attempts == failure);
    clean();
    faults += failure != 0;
}

static void unit(Answer (*fn)(W, W), W a, W b, W wanted, W status) {
    reset(0);
    check(fn(a, b), wanted, status, 0);
    ++probes;
    W count = attempts;
    for (W i = 1; i <= count; ++i) {
        reset(i);
        check(fn(a, b), 0, status, i);
    }
}

static void word(uint8_t *dest, W value) {
    for (W i = 0; i < 8; ++i) dest[i] = (uint8_t)(value >> (8*i));
}

static uint8_t input[17000], original[17000], output[30000], expected[30000], empty[30000];

static void frame(W n, W width, W short_output, W inject) {
    uint8_t *src = input + 1 + n%13;
    W off = 2 + width%15, at = 8;
    memset(input, 0x53, sizeof(input));
    memset(empty, 0xe7, sizeof(empty));
    memcpy(expected, empty, sizeof(empty));
    for (W i = 0; i < n; ++i) src[i] = (uint8_t)(i*179 + n);
    memcpy(original, input, sizeof(input));
    if (width) {
        for (W lane = 0; lane < 2; ++lane) {
            W block = 0;
            for (W i = 0; i < n; ++block) {
                W count = width > n-i ? n-i : width;
                if (block%2 == lane) {
                    require(off+at+8+count < sizeof(expected));
                    word(expected+off+at, count);
                    memcpy(expected+off+at+8, src+i, count);
                    at += 8+count;
                }
                i += count;
            }
            if (!lane) word(expected+off, at-8);
        }
    }
    W cap = short_output ? at-1 : at+7;
    W error = !width ? 22 : short_output ? 28 : 0;
    W tries = 0;
    ++streams;
    for (W fail = 0; fail <= tries; ++fail) {
        reset(fail);
        memcpy(output, empty, sizeof(empty));
        Answer result = stripe(n ? src : NULL, n, width, output+off, cap);
        check(result, error ? 0 : at, error, fail);
        require(!memcmp(input, original, sizeof(input)));
        require(!memcmp(output, error || fail ? empty : expected, sizeof(output)));
        if (!fail && inject) tries = attempts;
    }
}

static void clients(void) {
    W queue[] = {0,8,0,7,1,1,0,4,1,1,2,0,3,0,4,2};
    W expected_queue[] = {1,8,2,7,1,8,3,4,0,0,2,7,3,4,2,7};
    W items[] = {0,42,0,0,8,1,5,1,1,1,1,255,2,1,0,3,3,0,4,1,0};
    W expected_items[] = {1,42,0,2,8,0,0,0,0,1,42,1,3,42,1,3,42,255,0,0,0};
    W result[24];
    reset(0);
    check(schedule(queue, 16, result, 24), 16, 0, 0);
    require(!memcmp(result, expected_queue, sizeof(expected_queue)));
    reset(0);
    check(archive(items, 21, result, 24), 21, 0, 0);
    require(!memcmp(result, expected_items, sizeof(expected_items)));
}

int main(void) {
    clients();
    unit(recycle, 0, 0, 1, 0);
    unit(recycle, 65538, 0, 65539, 0);
    for (W mode = 1; mode <= 3; ++mode) unit(recycle, 9, mode, 0, 2);
    unit(transport, 0, 0, 0, 0);
    unit(transport, 1025, 4097, 4097, 0);
    unit(pending_frames, 0, 0, 0, 16);
    unit(pending_frames, 33, 0, 0, 16);
    unit(pending_frames, 0, 1, 8, 0);
    unit(pending_frames, 257, 1, 265, 0);
    unit(pending_frames, UINT64_MAX, 1, 0, 75);
    frame(0, 1, 0, 1);
    frame(45, 0, 0, 1);
    frame(4096, UINT64_MAX, 0, 1);
    frame(16385, 521, 0, 1);
    frame(170, 1, 0, 0);
    for (W i = 0; i < 97; ++i) {
        W n = (i*43)%131;
        W width = 1+((i*11)%29);
        frame(n, width, 0, i%7 == 0);
        frame(n, width, 1, 0);
    }
    printf("%llu binary stripe cases, %llu resource probes, %llu forced acquisitions failed\n",
           (unsigned long long)streams, (unsigned long long)probes, (unsigned long long)faults);
}
