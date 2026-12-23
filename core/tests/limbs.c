#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 Wide;
typedef uint64_t Words[85];

uint64_t multiply(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t square(uint64_t *, uint64_t, uint64_t, uint64_t);
uint64_t scaled(uint64_t *, uint64_t, uint64_t, uint64_t);
uint64_t minus(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t finish(uint8_t *, uint64_t, const uint64_t *, uint64_t, uint64_t);

enum { ROOM = 85 };
#define LIMB ((1ull << 51) - 1)
#define TAME ((1ull << 53) - 1)
#define BRIEF ((1ull << 51) + (1ull << 24) - 1)

static uint64_t seed = 88172645463325252u;

static uint64_t draw(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static uint64_t limb(uint64_t most) {
    switch (draw() >> 7 & 7) {
    case 0: return most;
    case 1: return most - (draw() >> 9) % 40;
    case 2: return 0;
    case 3: return LIMB - (draw() >> 9) % 40;
    case 4: return LIMB + 1;
    default: return (draw() >> 3) % (most + 1);
    }
}

static void reduce(uint64_t *out, const Wide *in) {
    Wide t[5];
    memcpy(t, in, sizeof t);
    for (int k = 0; k < 4; k++) {
        for (int i = 0; i < 4; i++) t[i + 1] += t[i] >> 51, t[i] &= LIMB;
        t[0] += 19 * (t[4] >> 51), t[4] &= LIMB;
    }
    int whole = t[0] >= LIMB - 18;
    for (int i = 1; i < 5; i++) whole &= t[i] == LIMB;
    for (int i = 0; i < 5; i++) out[i] = whole ? (i ? 0 : (uint64_t)t[0] - (LIMB - 18)) : (uint64_t)t[i];
}

static void same(const uint64_t *got, const Wide *want, const char *what) {
    Wide wide[5];
    uint64_t a[5], b[5];
    for (int i = 0; i < 5; i++) {
        wide[i] = got[i];
        if (got[i] > (strcmp(what, "minus") ? BRIEF : TAME)) printf("%s: limb %d too large\n", what, i), exit(1);
    }
    reduce(a, wide), reduce(b, want);
    if (memcmp(a, b, 40)) printf("%s: wrong value\n", what), exit(1);
}

static void product(Wide *t, const uint64_t *a, const uint64_t *b) {
    memset(t, 0, 5 * sizeof *t);
    for (int i = 0; i < 5; i++)
        for (int j = 0; j < 5; j++) t[(i + j) % 5] += (Wide)a[i] * b[j] * (i + j > 4 ? 19 : 1);
}

int main(void) {
    for (int n = 0; n < 300000; n++) {
        Words w, old;
        Wide t[5];
        uint64_t most = n & 1 ? TAME : BRIEF;
        for (int i = 0; i < ROOM; i++) w[i] = i < 10 ? limb(most) : draw();
        memcpy(old, w, sizeof w);
        uint64_t o = 5 * (draw() >> 9) % 70;
        o -= o % 5;
        multiply(w, ROOM, o, 0, 5);
        product(t, old, old + 5), same(w + o, t, "multiply");
        memcpy(w + o, old + o, 40);
        if (memcmp(w, old, sizeof w)) return puts("multiply: wrote elsewhere"), 1;
        square(w, ROOM, o, 5);
        product(t, old + 5, old + 5), same(w + o, t, "square");
        memcpy(w + o, old + o, 40);
        scaled(w, ROOM, o, 5);
        for (int i = 0; i < 5; i++) t[i] = (Wide)old[5 + i] * 121665;
        same(w + o, t, "scaled");
        memcpy(w + o, old + o, 40);
        if (most != BRIEF) continue;
        minus(w, ROOM, o, 0, 5);
        for (int i = 0; i < 5; i++) t[i] = (Wide)old[i] + 4 * (LIMB - (i ? 0 : 18)) - old[5 + i];
        same(w + o, t, "minus");
        memcpy(w + o, old + o, 40);
        uint64_t out[4], r[5];
        for (int i = 0; i < 5; i++) t[i] = old[i];
        reduce(r, t);
        uint64_t any = finish((uint8_t *)out, 32, w, ROOM, 0);
        uint64_t want[4] = {r[0] | r[1] << 51, r[1] >> 13 | r[2] << 38, r[2] >> 26 | r[3] << 25, r[3] >> 39 | r[4] << 12};
        if (memcmp(out, want, 32)) return puts("finish: wrong value"), 1;
        if ((any == 0) != ((r[0] | r[1] | r[2] | r[3] | r[4]) == 0)) return puts("finish: wrong answer"), 1;
    }
    return 0;
}
