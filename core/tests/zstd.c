#include "zstd.h"

enum { ROOM = 1 << 20, INPUT = 1 << 16 };
static uint8_t file[INPUT], text[ROOM];

static Reply whole(const uint8_t *s, size_t size, size_t space, int low) {
    uint8_t *from = low ? in.from : in.to - size;
    memcpy(from, s, size);
    Reply r = zstd_decompress((uint64_t *)state.from, CELLS, room.from, LITERALS,
                              low ? out.from : out.to - space, space, from, size);
    if (r.code == OK) tables((uint64_t *)state.from);
    return r;
}

int main(int count, char **names) {
    seed = 88172645463325252u;
    state = edge(CELLS * 8), room = edge(LITERALS), in = edge(INPUT), out = edge(ROOM);
    room.from = room.to - LITERALS;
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
