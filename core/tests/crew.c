#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

enum { REGION = 131072, REGIONS = 24, OUTS = 40 };

uint64_t sum_four(const uint64_t *, uint64_t, void *, uint64_t);
uint64_t mix_parts(uint64_t *, uint64_t, uint32_t *, uint64_t, const uint64_t *, uint64_t, void *, uint64_t);
uint64_t gather(uint8_t *, uint64_t, const uint32_t *, uint64_t, const uint64_t *, uint64_t, void *, uint64_t);
uint64_t spans(uint64_t *, uint64_t, const uint64_t *, uint64_t, uint64_t *, uint64_t, void *, uint64_t);
uint64_t taps(uint64_t *, uint64_t, const uint64_t *, uint64_t, void *, uint64_t);
uint64_t jumps(uint64_t *, uint64_t, uint64_t, void *, uint64_t);
uint64_t names(uint64_t *, uint64_t, uint64_t, void *, uint64_t);
uint64_t halves(uint64_t *, uint64_t, uint64_t, void *, uint64_t);
uint64_t dive_parts(uint64_t *, uint64_t, uint64_t *, uint64_t, void *, uint64_t);
uint64_t kept(char *, uint64_t, void *, void *, uint64_t *);
int64_t real_spawn(char *, uint64_t, void *);
void real_finish(char *);
int64_t start_part(char *, uint64_t, void *);
void end_part(char *);

static char *room;
static uint64_t refused, asked, out, last;
static int broken;

int64_t start_part(char *region, uint64_t number, void *entry) {
    uint64_t k = (region - room) / REGION;
    asked++;
    if (number <= last && k == 0) broken = 1;
    if (k == 0) last = number;
    if (refused >> k & 1) return 1;
    uint64_t failed = 0;
    if (kept(region, number, entry, (void *)real_spawn, &failed)) broken = 1;
    if (failed) return 1;
    out |= (uint64_t)1 << k;
    return 0;
}

void end_part(char *region) {
    uint64_t k = (region - room) / REGION;
    if (!(out >> k & 1)) broken = 1;
    out &= ~((uint64_t)1 << k);
    uint64_t unused;
    if (kept(region, 0, 0, (void *)real_finish, &unused)) broken = 1;
}

static void check(int good, const char *what) {
    if (good && !out && !broken) return;
    printf("wrong: %s\n", what);
    exit(1);
}

static uint64_t mixed(uint32_t *own, uint64_t n, const uint64_t *shared, uint64_t m, uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                      uint64_t e, uint64_t f, uint64_t g, uint64_t h, uint64_t i) {
    static const uint64_t weights[] = {3, 5, 7, 11};
    uint64_t all = weights[a % 4] * b + c;
    for (uint64_t k = 0; k < n; k++) own[k] += a + d;
    for (uint64_t k = 0; k < m; k++) all = all * 31 + shared[k];
    uint64_t rest[] = {e, f, g, h, i};
    for (int k = 0; k < 5; k++) all = all * 31 + rest[k];
    own[0] = all;
    return all;
}

static uint64_t deep(uint64_t n, uint64_t under) {
    uint64_t all = 0;
    if (!n) return under;
    for (uint64_t i = 0; i < 256; i++) all += i + n;
    return deep(n - 1, all) * 3 + all;
}

static void mix(uint64_t count, uint64_t regions) {
    uint64_t shared[5] = {9, 8, 7, 6, 5}, got[OUTS] = {0}, want[OUTS] = {0};
    uint32_t a[8 * OUTS + 8], b[8 * OUTS + 8];
    for (int k = 0; k < 8 * OUTS + 8; k++) a[k] = b[k] = k * 2654435761u;
    check(mix_parts(got, count, a, 8 * OUTS, shared, 5, room, regions * (REGION / 8)) == 18, "result");
    for (uint64_t round = 0; round < 2; round++) {
        for (uint64_t i = 0; i < count; i++)
            want[i] = mixed(b + 8 * i, 8, shared, 5, i, 9, 200, 3 * i, i + 1, i + 2, i + 3, 65535, round);
        for (uint64_t j = 0; j < count; j++) mixed(b + 8 * j + 1, 4, want, count, j, 1, 2, 3, 4, 5, 6, 7, 8);
    }
    check(!memcmp(got, want, sizeof got) && !memcmp(a, b, sizeof a), "mixed arguments");
}

static void gathered(uint64_t count, uint64_t regions, uint32_t odd) {
    uint8_t got[OUTS + 1];
    uint32_t w[OUTS];
    uint64_t p[OUTS];
    for (uint32_t k = 0; k < OUTS; k++) w[k] = (k + 1) * 2654435761u, p[k] = (k + 5) * 0x9e3779b97f4a7c15u;
    w[0] = 6 + (odd & 1), w[1] = 8 + (odd >> 1);
    got[count] = 77;
    check(gather(got, count, w, OUTS, p, OUTS, room, regions * (REGION / 8)) == 0 && got[count] == 77, "result");
    for (uint64_t i = 0; i < count; i++) {
        uint64_t from = w[1] & 1 ? count - i - 1 : i, at = from + 9;
        uint64_t x = p[from] * w[from] + w[at % 5] + w[at % OUTS];
        check(got[i] == (uint8_t)(w[0] & 1 ? x >> 3 : x), "values of the block");
    }
}

static uint64_t seed = 88172645463325252u;

static uint64_t draw(uint64_t n) {
    seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
    return seed % n;
}

static void span(uint64_t count, uint64_t regions) {
    uint64_t at[2 * OUTS + 1], got[200], want[200], sizes[OUTS], sums[OUTS], end = 0, slow = 0;
    uint64_t *counter = (uint64_t *)(room + 264), before = *counter, shuffled = draw(4) == 0, *place = at + count + 1;
    for (uint64_t i = 0; i <= count; i++) at[i] = end, end += draw(3) ? draw(200 / OUTS) : 0;
    for (uint64_t i = 0; i < count; i++) place[i] = i;
    if (count > 1 && shuffled) {
        uint64_t i = draw(count), j = draw(count), was = place[i];
        place[i] = place[j], place[j] = was, slow = i != j;
    }
    for (uint64_t k = 0; k < 200; k++) got[k] = want[k] = k * 77;
    for (uint64_t i = 0; i < OUTS; i++) sizes[i] = sums[i] = 5;
    for (uint64_t i = 0; i < count; i++)
        for (uint64_t k = at[i]; k < at[i + 1]; k++) want[k] = want[k] * 31 + 100 * i + k - at[i] + at[i + 1] - at[i];
    for (uint64_t i = 0; i < count; i++) {
        uint64_t all = 0;
        for (uint64_t k = at[i]; k < at[i + 1]; k++) all += want[k];
        sums[place[i]] = all;
    }
    asked = 0;
    check(spans(got, 200, at, 2 * count + 1, sizes, OUTS, room, regions * (REGION / 8)) == 0, "result");
    check(!memcmp(got, want, sizeof got) && !memcmp(sizes, sums, sizeof sums), "pieces compared at run time");
    uint64_t most = count ? count - 1 : 0, each = most < regions ? most : regions;
    check(asked == each * (slow ? 1 : 2) && *counter == before + (slow && regions), "the plain order");
}

static void odd(int good, uint64_t len, uint64_t a, uint64_t b, uint64_t c, uint64_t d, const char *what) {
    uint64_t at[] = {a, b, c, d}, got[8], want[8], *counter = (uint64_t *)(room + 264), before = *counter;
    for (int k = 0; k < 8; k++) got[k] = want[k] = k;
    for (uint64_t i = 0; i < 2; i++)
        if (at[2 * i] != at[2 * i + 1]) want[at[2 * i] % 8] = want[at[2 * i] % 8] * 31 + i + 1;
    asked = 0;
    check(taps(got, len, at, 4, room, 4 * (REGION / 8)) == 0 && !memcmp(got, want, sizeof got), what);
    check(asked == (uint64_t)good && *counter == before + !good, what);
}

static void turned(int good, uint64_t n, const char *what) {
    uint64_t got[80], want[80], *counter = (uint64_t *)(room + 264), before = *counter;
    for (int k = 0; k < 80; k++) got[k] = want[k] = k;
    for (uint64_t i = 0; i < 8; i++) want[i * (n + 1)] = want[i * (n + 1)] * 31 + i + 1;
    asked = 0;
    check(jumps(got, 80, n, room, 8 * (REGION / 8)) == 0 && !memcmp(got, want, sizeof got), what);
    check(asked == (good ? 7 : 0) && *counter == before + !good, what);
}

static void halved(int good, uint64_t n, const char *what) {
    uint64_t got[80], want[80], *counter = (uint64_t *)(room + 264), before = *counter;
    for (int k = 0; k < 80; k++) got[k] = want[k] = k + 1;
    for (uint64_t i = 0; i < 4; i++) {
        want[2 * i + 1] = want[2 * i + 1] * 31 + want[0] + i;
        want[2 * i + 2] = want[2 * i + 2] * 31 + want[2 * i + 1];
        want[9 + n + i] = want[9 + n + i] * 31 + want[2 * i + 2];
    }
    asked = 0;
    check(halves(got, 80, n, room, 8 * (REGION / 8)) == 0 && !memcmp(got, want, sizeof got), what);
    check(asked == (good ? 3 : 0) && *counter == before + !good, what);
}

int main(void) {
    static uint64_t data[5000];
    room = mmap(0, REGIONS * REGION, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (room == MAP_FAILED) return 1;
    for (int k = 0; k < REGIONS; k++)
        if (mprotect(room + k * REGION + 16384, 16384, PROT_NONE)) return 1;
    for (int k = 0; k < 5000; k++) data[k] = k * 0x9e3779b97f4a7c15u;
    for (refused = 0; refused < 8; refused++)
        for (uint64_t regions = 0; regions <= 4; regions++)
            for (uint64_t n = 0; n <= 5000; n = n < 9 ? n + 1 : n * 3) {
                uint64_t want = 0;
                for (uint64_t k = 0; k < n; k++) want += data[k];
                asked = 0;
                check(sum_four(data, n, room, regions * (REGION / 8) + 5) == want, "sum");
                uint64_t most = regions < 3 ? regions : 3, tries = 0;
                while (tries < most && !(refused >> tries++ & 1));
                check(asked == tries, "number of threads");
            }
    for (uint64_t count = 0; count <= OUTS; count += count < 6 ? 1 : 17)
        for (refused = 0; refused < 4000000; refused = refused * 7 + 6) {
            mix(count, REGIONS);
            mix(count, 3);
            for (uint32_t odd = 0; odd < 4; odd++) gathered(count, REGIONS, odd);
        }
    refused = 0;
    for (int round = 0; round < 4000; round++) span(draw(OUTS + 1), draw(REGIONS + 1));
    const uint64_t far = (uint64_t)1 << 61;
    turned(1, 0, "neighbours");
    turned(1, 9, "ten apart");
    turned(0, UINT64_MAX, "a product that overflows to nothing");
    turned(0, far - 1, "a product that is the same address");
    turned(0, 4 * far - 1, "a product that overflows");
    uint64_t own[8] = {0};
    check(names(own, 8, 8, room, 8 * (REGION / 8)) == 528, "names after a block");
    for (int k = 0; k < 8; k++) check(own[k] == 2 * (uint64_t)k + 1, "names in a block");
    halved(1, 0, "two halves");
    halved(1, 60, "two halves far apart");
    halved(0, UINT64_MAX - 1, "a second half that reaches the first");
    halved(0, UINT64_MAX - 8, "a second half that reaches the shared element");
    odd(1, 8, 0, 3, 3, 8, "pieces up to the end");
    odd(1, 8, 0, 3, 5, 6, "a gap between two pieces");
    odd(1, 8, 0, 0, 0, 0, "only empty pieces");
    odd(1, 8, 8, 8, 8, 8, "empty pieces at the end");
    odd(1, 8, 0, 8, 8, 8, "an empty piece behind the last");
    odd(0, 8, 0, 3, 2, 8, "one element in two pieces");
    odd(0, 8, 3, 8, 0, 3, "pieces in the wrong order");
    odd(0, 8, 5, 3, 5, 8, "a piece whose start lies behind its end");
    odd(0, 8, 0, 3, 5, 3, "a later piece whose start lies behind its end");
    odd(0, 7, 0, 3, 3, 8, "a piece that ends beyond the slice");
    odd(0, 8, 0, 1, far, far + 1, "an address that wraps");
    odd(0, 8, 0, 1, 1 - far, 2 - far, "a bound that wraps");
    uint64_t *numbers = (uint64_t *)(room + 256), kept = *numbers, sum = 0;
    for (int k = 0; k < 5000; k++) sum += data[k];
    *numbers = UINT64_MAX;
    asked = 0;
    check(sum_four(data, 5000, room, 4 * (REGION / 8)) == sum && asked == 0 && *numbers == UINT64_MAX, "the last number");
    *numbers = kept;
    uint64_t got[8], cells[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    for (int round = 0; round < 20; round++) {
        uint64_t want[8], under[8];
        for (int k = 0; k < 8; k++) under[k] = cells[k];
        check(dive_parts(got, 8, cells, 8, room, REGIONS * (REGION / 8)) == 4, "blocks in loops and recursion");
        uint64_t bottom = 0;
        for (uint64_t i = 0; i < 256; i++) bottom += i + 1;
        for (int k = 0; k < 8; k++) want[k] = deep(28, bottom);
        for (int n = 8; n; n /= 2)
            for (int turn = 0; turn < 3; turn++)
                for (int k = 0; k < n; k++) {
                    want[k] = want[k] * 7 + turn;
                    for (int j = k; j < n; j++) want[k] += under[j];
                }
        check(!memcmp(got, want, sizeof got), "a deep part");
    }
    for (int k = 0; k < 7; k++) {
        uint64_t used = 0;
        for (uint64_t at = 32768; at < REGION && !*(uint64_t *)(room + k * REGION + at); at += 8) used = at;
        check(used < REGION - 57344 && used >= REGION - 65536 - 16, "use of the stack");
    }
    puts("parts of a block run on threads");
    return 0;
}
