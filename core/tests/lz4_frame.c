#include "lz4.h"

Reply lz4_read(uint64_t *t, uint64_t words, uint8_t *out, uint64_t room, const uint8_t *src,
               uint64_t size);
uint64_t lz4_open(uint64_t *t, uint64_t words, uint64_t dictionary);
uint64_t lz4_drop(uint64_t *t, uint64_t words, uint8_t *out, uint64_t room);
uint64_t xxh32(const uint8_t *s, uint64_t size);
Reply lz4_block(uint8_t *out, uint64_t room, uint64_t start, const uint8_t *src, uint64_t size);
enum { MORE, DRAIN, HEADER, BLOCK, SUM, SIZE };
enum { AT, NEED, PHASE, MOST = 4, FLOOR, HASHED, REST = 15, DICT, WORDS = 24 };

static uint32_t turn(uint32_t x, int n) { return x << n | x >> (32 - n); }

static uint32_t word(const uint8_t *s) {
    return s[0] | s[1] << 8 | s[2] << 16 | (uint32_t)s[3] << 24;
}

static uint32_t plain(const uint8_t *s, size_t n) {
    const uint32_t a = 2654435761u, b = 2246822519u, c = 3266489917u, d = 668265263u, e = 374761393u;
    uint32_t v[4] = {a + b, b, 0, 0 - a}, h = e;
    size_t i = 0;
    if (n >= 16) {
        for (; i + 16 <= n; i += 16)
            for (int k = 0; k < 4; k++) v[k] = turn(v[k] + word(s + i + 4 * k) * b, 13) * a;
        h = turn(v[0], 1) + turn(v[1], 7) + turn(v[2], 12) + turn(v[3], 18);
    }
    h += (uint32_t)n;
    for (; i + 4 <= n; i += 4) h = turn(h + word(s + i) * c, 17) * d;
    for (; i < n; i++) h = turn(h + s[i] * e, 11) * a;
    h = (h ^ h >> 15) * b;
    h = (h ^ h >> 13) * c;
    return h ^ h >> 16;
}

static size_t number(uint8_t *s, size_t i, uint64_t x, int n) {
    for (; n--; x >>= 8) s[i++] = (uint8_t)x;
    return i;
}

enum { BIG = 5 << 20 };
static uint8_t *file, *text, *made, *room, *input, *piece;
static uint64_t *state;
static uint8_t book[65536];
static size_t length_of_text, books;

static size_t legacy(uint8_t *s) {
    size_t i = number(s, 0, 0x184c2102, 4);
    for (size_t k = draw(4); k--;) {
        size_t n = produce(piece, 0, draw(30), 300);
        Reply r = model(text + length_of_text, SPACE, 0, piece, n);
        i = number(s, i, n, 4);
        memcpy(s + i, piece, n);
        i += n, length_of_text += r.at;
    }
    return i;
}

static size_t frame(uint8_t *s, int whole) {
    if (!draw(8)) {
        size_t n = draw(300), i = number(s, 0, 0x184d2a50 + draw(16), 4);
        return number(s, i, n, 4) + n;
    }
    if (!whole && !draw(12)) return legacy(s);
    size_t from = length_of_text, most = 65536;
    int flags = 64 | (int)draw(64), shape = 64;
    flags &= ~2;
    if (!draw(6)) shape = 80, most = 262144;
    size_t i = number(s, 0, 0x184d2204, 4), sized = 0;
    s[i++] = (uint8_t)flags, s[i++] = (uint8_t)shape;
    if (flags & 8) sized = i, i += 8;
    if (flags & 1) i = number(s, i, draw(1u << 31), 4);
    size_t check = i++;
    for (size_t k = draw(6); k--;) {
        size_t before = flags & 32 ? 0 : length_of_text - from, start = books + before, n, size;
        memcpy(piece, book, books);
        memcpy(piece + books, text + length_of_text - before, before);
        size_t cut = start > 70000 ? start - 70000 : 0;
        start -= cut;
        memcpy(made, piece + cut, start);
        if (draw(4)) {
            n = produce(piece, start, draw(40), draw(5) ? 300 : 3000);
            Reply r = model(made, start + most, start, piece, n);
            if (r.code != OK) continue;
            size = r.at - start;
            memcpy(text + length_of_text, made + start, size);
            i = number(s, i, n, 4);
        } else {
            n = size = draw(3) ? draw(2000) : draw(most + 1);
            if (!n) continue;
            for (size_t j = 0; j < n; j++) piece[j] = (uint8_t)draw(256);
            memcpy(text + length_of_text, piece, n);
            i = number(s, i, n | 1u << 31, 4);
        }
        memcpy(s + i, piece, n);
        i += n, length_of_text += size;
        if (flags & 16) i = number(s, i, plain(piece, n), 4);
    }
    i = number(s, i, 0, 4);
    if (flags & 4) i = number(s, i, plain(text + from, length_of_text - from), 4);
    if (sized) number(s, sized, length_of_text - from, 8);
    s[check] = (uint8_t)(plain(s + 4, check - 4) >> 8);
    return i;
}

static int fits(const uint64_t *t, size_t size) {
    int carried = !t[REST] || t[DICT] || t[PHASE] == 0 || t[PHASE] == 2;
    return t[AT] <= size && t[FLOOR] <= t[HASHED] && t[HASHED] <= t[AT] &&
           t[AT] < t[HASHED] + 16 && t[PHASE] <= 3 && t[MOST] <= 8 << 20 && t[REST] < 16 &&
           t[DICT] <= 65536 && (!t[DICT] || 16 + t[DICT] <= t[AT]) && carried;
}

static Reply decode(size_t n, size_t space, size_t *all) {
    uint8_t *out = room + BIG - space;
    size_t from = 0, have = 0;
    *all = 0;
    if (!fits(state, lz4_open(state, WORDS, books))) exit(5);
    if (books) memcpy(out + 16, book, books);
    for (;;) {
        size_t more = draw(3) ? draw(200) : draw(100000);
        if (more > n - have) more = n - have;
        have += more;
        uint8_t *s = input + BIG - (have - from);
        memcpy(s, file + from, have - from);
        for (;;) {
            size_t was = state[AT];
            Reply r = lz4_read(state, WORDS, out, space, s, have - from);
            size_t at = state[AT];
            if (!fits(state, space)) exit(5);
            if (r.at > have - from || at < was || at > space) exit(4);
            from += r.at, s += r.at;
            if (*all + at - was <= BIG) memcpy(made + *all, out + was, at - was);
            *all += at - was;
            if (r.code == DRAIN || !draw(4)) lz4_drop(state, WORDS, out, space);
            if (!fits(state, space)) exit(5);
            if (r.code == DRAIN && state[AT] == at) return r;
            if (r.code > DRAIN) return r;
            if (r.code == MORE) break;
        }
        if (have == n) return (Reply){MORE, from};
        if (from + state[NEED] > n) return (Reply){SIZE + 1, from};
    }
}

int main(int argc, char **argv) {
    size_t rounds = argc > 1 ? strtoull(argv[1], 0, 10) : 1500, good = 0, bad = 0, same = 0;
    seed = argc > 2 ? strtoull(argv[2], 0, 10) : 88172645463325252u;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    state = (uint64_t *)(edge(page) + page) - WORDS;
    room = edge(BIG), input = edge(BIG);
    file = malloc(BIG), text = malloc(BIG), made = malloc(BIG), piece = malloc(BIG);
    for (size_t n = 0; n < 700; n++) {
        for (size_t i = 0; i < n; i++) piece[i] = (uint8_t)draw(256);
        memcpy(input + BIG - n, piece, n);
        if (xxh32(input + BIG - n, n) != plain(piece, n)) return printf("hash of %zu bytes\n", n), 1;
    }
    for (size_t k = 0; k < 4000; k++) {
        size_t start = draw(200), n = produce(piece, start, draw(30), 600);
        if (!draw(3)) piece[draw(n)] ^= (uint8_t)(1u << draw(8));
        for (size_t i = 0; i < start; i++) text[i] = (uint8_t)draw(256);
        size_t space = start + draw(20000);
        Reply want = model(text, space, start, piece, n);
        memcpy(room + BIG - space, text, start), memcpy(input + BIG - n, piece, n);
        Reply got = lz4_block(room + BIG - space, space, start, input + BIG - n, n);
        if (got.code != want.code || got.at != want.at ||
            (got.code == OK && memcmp(room + BIG - space, text, got.at)))
            return printf("block %zu\n", k), 1;
    }
    lz4_open(state, WORDS, 0);
    state[PHASE] = 1, state[REST] = 15;
    if (fits(state, 8)) return printf("a carried rest without room fits\n"), 1;
    for (size_t r = 0; r < rounds; r++) {
        size_t n = 0, all, ends[4], count = 1 + draw(3);
        books = draw(2) ? 0 : 1 + draw(draw(2) ? 65536 : 100);
        for (size_t k = 0; k < books; k++) book[k] = (uint8_t)draw(256);
        length_of_text = 0;
        for (size_t k = 0; k < count; k++) ends[k] = n += frame(file + n, k + 1 < count);
        Reply got = decode(n, 2 * 65536 + 16 + 262144 + draw(1000), &all);
        if (got.code != MORE || got.at != n || (state[PHASE] != 0 && state[PHASE] != 3) ||
            all != length_of_text || memcmp(made, text, all)) {
            printf("round %zu: %zu at %zu of %zu, %zu of %zu bytes\n", r, (size_t)got.code,
                   (size_t)got.at, n, all, length_of_text);
            return 1;
        }
        good++;
        size_t cut = draw(n);
        got = decode(cut, 2 * 65536 + 16 + 262144, &all);
        int edge_of_frame = !cut;
        for (size_t k = 0; k < count; k++) edge_of_frame |= cut == ends[k];
        int complete = got.code == MORE && got.at == cut && state[PHASE] == 0;
        if (complete != edge_of_frame && state[PHASE] != 3) return printf("cut at %zu\n", cut), 1;
        if (all > length_of_text || memcmp(made, text, all)) return printf("cut changes text\n"), 1;
        for (int k = 0; k < 6; k++) {
            size_t at = draw(3) ? draw(n) : draw(n < 40 ? n : 40);
            uint8_t was = file[at];
            file[at] ^= (uint8_t)(1u << draw(8));
            got = decode(n, draw(2) ? 2 * 65536 + 16 + 262144 : 65552 + draw(100000), &all);
            if (got.code == MORE) same++;
            else bad++;
            file[at] = was;
        }
    }
    printf("%zu files, %zu damaged files refused, %zu accepted\n", good, bad, same);
    return 0;
}
