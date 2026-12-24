#include "zstd.h"

enum { ROOM = 1 << 20, INPUT = 1 << 16 };
static uint8_t file[INPUT], text[ROOM];

static Reply whole(const uint8_t *s, size_t size, size_t space, int low) {
    uint8_t *from = low ? in.from : in.to - size;
    memcpy(from, s, size);
    Reply r = zstd_decompress((uint64_t *)state.from, CELLS, room.from, LITERALS,
                              low ? out.from : out.to - space, space, from, size);
    if (r.code == OK) tables((uint64_t *)state.from);
    sound((uint64_t *)state.from, space, "decompress");
    return r;
}

static uint64_t turned(uint64_t x, int n) { return x << n | x >> (64 - n); }

static uint32_t sum_of(const uint8_t *s, size_t n) {
    const uint64_t a = 0x9e3779b185ebca87u, b = 0xc2b2ae3d27d4eb4fu, c = 0x165667b19e3779f9u;
    const uint64_t d = 0x85ebca77c2b2ae63u, e = 0x27d4eb2f165667c5u;
    uint64_t h = e, x, lane[4] = {a + b, b, 0, 0 - a}, all = n;
    uint32_t y;
    for (; n >= 32; n -= 32)
        for (int k = 0; k < 4; k++, s += 8) {
            memcpy(&x, s, 8);
            lane[k] = turned(lane[k] + x * b, 31) * a;
        }
    if (all >= 32) {
        h = turned(lane[0], 1) + turned(lane[1], 7) + turned(lane[2], 12) + turned(lane[3], 18);
        for (int k = 0; k < 4; k++) h = (h ^ turned(lane[k] * b, 31) * a) * a + d;
    }
    h += all;
    for (; n >= 8; s += 8, n -= 8) {
        memcpy(&x, s, 8);
        h = turned(h ^ turned(x * b, 31) * a, 27) * a + d;
    }
    if (n >= 4) {
        memcpy(&y, s, 4);
        h = turned(h ^ y * a, 23) * b + c;
        s += 4, n -= 4;
    }
    for (; n; s++, n--) h = turned(h ^ *s * e, 11) * a;
    h = (h ^ h >> 33) * b;
    h = (h ^ h >> 29) * c;
    return (uint32_t)(h ^ h >> 32);
}

static size_t frame(uint8_t *to, const uint8_t *s, size_t n, size_t told, size_t times) {
    static const uint8_t magic[] = {0x28, 0xb5, 0x2f, 0xfd, 0x24};
    uint8_t *p = to;
    memcpy(p, magic, 5);
    p[5] = (uint8_t)told;
    p += 6;
    for (size_t k = 1; k <= times; k++, p += 3 + n) {
        uint32_t head = (uint32_t)n << 3 | (k == times);
        memcpy(p, &head, 3);
        memcpy(p + 3, s, n);
    }
    uint32_t sum = sum_of(s, n);
    memcpy(p, &sum, 4);
    return (size_t)(p + 4 - to);
}

static void dropped(void) {
    enum { SPACE = 4096 };
    uint64_t *t = (uint64_t *)state.from;
    uint8_t *to = out.to - SPACE;
    for (int k = 0; k < 256; k++) text[k] = (uint8_t)(k * 7 + 1);
    for (size_t a = 0; a < 32; a++) {
        for (size_t b = 0; b < 32; b++) {
            for (size_t times = 1; times < 12; times += 5) {
                size_t first = frame(file, text, a, a, 1);
                size_t size = first + frame(file + first, text + a, b, b, times);
                int right = times == 1 || b == 0;
                for (size_t cut = 0; cut <= size; cut++) {
                    uint8_t *from = in.to - cut;
                    memcpy(from, file, cut);
                    zstd_open(t, CELLS, 1 << 20);
                    Reply r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, cut);
                    size_t i = r.at;
                    if (r.code == MORE) {
                        zstd_drop(t, CELLS, to, SPACE);
                        sound(t, SPACE, "dropped");
                        from = in.to - (size - i);
                        memcpy(from, file + i, size - i);
                        r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, size - i);
                        i += r.at;
                    }
                    need(right ? r.code == MORE && i == size && !t[2] : r.code == SIZE, "after a drop", "dropped", cut);
                }
            }
        }
    }
}

static void emptied(void) {
    static const uint8_t hollow[] = {0x28, 0xb5, 0x2f, 0xfd, 0x20, 0, 1, 0, 0};
    enum { SPACE = 4096, HEAD = 6 };
    uint64_t *t = (uint64_t *)state.from;
    uint8_t *to = out.to - SPACE;
    for (int k = 0; k < 256; k++) text[k] = (uint8_t)(k * 7 + 1);
    for (size_t a = 0; a < 32; a++) {
        size_t first = frame(file, text, a, a, 1), size = first + sizeof hollow;
        memcpy(file + first, hollow, sizeof hollow);
        size_t cut = first + HEAD, all = size + frame(file + size, text + a, 5, 5, 1);
        uint8_t *from = in.to - cut;
        memcpy(from, file, cut);
        zstd_open(t, CELLS, 1 << 20);
        Reply r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, cut);
        need(r.code == MORE && r.at == cut && t[0] == a, "before a drop", "emptied", a);
        zstd_drop(t, CELLS, to, SPACE);
        need(!t[0] && !t[5] && !t[6], "place after a drop", "emptied", a);
        from = in.to - (all - cut);
        memcpy(from, file + cut, all - cut);
        r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, all - cut);
        need(r.code == MORE && r.at == all - cut && !t[2] && t[0] == 5 && !memcmp(to, text + a, 5),
             "after a drop", "emptied", a);
    }
}

static void skipped(void) {
    static const uint8_t hollow[] = {0x50, 0x2a, 0x4d, 0x18, 9, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
    enum { SPACE = 4096 };
    uint64_t *t = (uint64_t *)state.from;
    uint8_t *to = out.to - SPACE;
    for (int k = 0; k < 256; k++) text[k] = (uint8_t)(k * 7 + 1);
    for (size_t a = 0; a < 200; a += 7) {
        size_t first = frame(file, text, a, a, 1), next = first + sizeof hollow;
        memcpy(file + first, hollow, sizeof hollow);
        size_t all = next + frame(file + next, text + a, 5, 5, 1);
        for (size_t cut = first; cut <= next; cut++) {
            uint8_t *from = in.to - cut;
            memcpy(from, file, cut);
            zstd_open(t, CELLS, 1 << 20);
            Reply r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, cut);
            size_t i = r.at;
            need(r.code == MORE && t[0] == a, "before a drop", "skipped", cut);
            zstd_drop(t, CELLS, to, SPACE);
            sound(t, SPACE, "skipped");
            size_t was = t[0];
            from = in.to - (all - i);
            memcpy(from, file + i, all - i);
            r = zstd_read(t, CELLS, room.from, LITERALS, to, SPACE, from, all - i);
            need(r.code == MORE && i + r.at == all && !t[2] && t[0] == was + 5 && !memcmp(to + was, text + a, 5),
                 "after a drop", "skipped", cut);
        }
    }
}

int main(int count, char **names) {
    seed = 88172645463325252u;
    state = edge(CELLS * 8), room = edge(LITERALS), in = edge(INPUT), out = edge(ROOM);
    room.from = room.to - LITERALS;
    emptied();
    dropped();
    skipped();
    zstd_open((uint64_t *)state.from, CELLS, 0);
    for (int a = 1; a < count; a++) {
        const char *name = names[a];
        FILE *f = fopen(name, "rb");
        if (!f) return 2;
        size_t size = fread(file, 1, INPUT, f), made;
        fclose(f);
        Reply r = whole(file, size, ROOM, 1);
        need(r.code == OK, "refused", name, r.at);
        size_t n = r.at;
        memcpy(text, out.from, n);
        uint8_t *kept = malloc(n + 1);
        memcpy(kept, text, n);
        for (int low = 0; low < 2; low++) {
            r = whole(file, size, n, low);
            need(r.code == OK && r.at == n && !memcmp(low ? out.from : out.to - n, kept, n), "exact room", name, r.at);
        }
        if (n) need(whole(file, size, n - 1, 0).code == FULL, "short room", name, n);
        for (size_t cut = 0; cut < size; cut += size < 4500 ? 1 : 1 + draw(9)) {
            r = whole(file, cut, n, 0);
            need(r.code == MORE || (r.code == OK && r.at <= n && !memcmp(out.to - n, kept, r.at)), "cut", name, cut);
        }
        for (int k = 0; k < 40; k++) {
            size_t bound = 1 << 20 >> draw(2) * 10;
            size_t space = bound > 1024 ? ROOM : 2048 + 131072 + draw(9999);
            zstd_open((uint64_t *)state.from, CELLS, bound);
            r = pieces(file, size, space, draw(2) ? 5000 : 40, text, ROOM, &made);
            if (r.code == WINDOW && bound == 1024) continue;
            need(r.code == OK && made == n && !memcmp(text, kept, n), "pieces", name, r.code);
        }
        zstd_open((uint64_t *)state.from, CELLS, 0);
        static uint8_t hurt[INPUT];
        for (int k = 0; k < 2000; k++) {
            memcpy(hurt, file, size);
            for (uint64_t each = 1 + draw(3); each--;) {
                size_t at = draw(2) ? draw(size) : draw(size < 40 ? size : 40);
                hurt[at] = draw(2) ? hurt[at] ^ (uint64_t)1 << draw(8) : draw(256);
            }
            size_t space = draw(3) ? n : draw(n + 5000);
            r = whole(hurt, size, space, draw(2));
            need(r.code != OK || r.at <= space, "changed", name, r.at);
        }
        free(kept);
    }
    return 0;
}
