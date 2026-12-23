#include "zstd.h"

#include <zdict.h>
#include <zstd.h>

enum { MOST = 3 << 20, ROOM = 2 * MOST, BOOKS = 40000 };
typedef struct { uint8_t bits[2048], letter[2048]; int log; } Tree;
static uint8_t raw[MOST], back[ROOM], mine[ROOM], made[MOST + MOST / 100 + 4096], book[BOOKS];
static size_t books;
static int deep;

static uint64_t peek(const uint8_t *s, size_t n, size_t bit) {
    uint64_t x = 0;
    for (int k = 0; k < 24; k++, bit++) x |= (uint64_t)(bit / 8 < n && s[bit / 8] >> bit % 8 & 1) << k;
    return x;
}

typedef struct { const uint8_t *s; int64_t left; } Bits;
static int from_end(Bits *b, const uint8_t *s, size_t n) {
    if (!n || !s[n - 1]) return 0;
    int top = 7;
    while (!(s[n - 1] >> top & 1)) top--;
    *b = (Bits){s, (int64_t)(8 * (n - 1)) + top};
    return 1;
}
static unsigned take(Bits *b, int n) {
    unsigned x = 0;
    for (; n--;) b->left--, x = x << 1 | (b->left >= 0 && b->s[b->left / 8] >> b->left % 8 & 1);
    return x;
}

static int packed(const uint8_t *s, size_t n, uint8_t *weights) {
    int log = (s[0] & 15) + 5, left = 1 << log, count[256], k = 0, high = 1 << log, at = 0;
    size_t bit = 4;
    if (log > 6) return 0;
    while (left > 0 && k < 256) {
        int width = 0;
        while (left + 1 >> width) width++;
        int spare = (1 << width) - 1 - (left + 1), low = (int)(peek(s, n, bit) & ((1u << (width - 1)) - 1));
        int full = (int)(peek(s, n, bit) & ((1u << width) - 1)), value;
        if (low < spare) value = low, bit += (size_t)width - 1;
        else value = full >= 1 << (width - 1) ? full - spare : full, bit += (size_t)width;
        count[k++] = value - 1;
        left -= value ? value - 1 : 1;
        if (value == 1)
            for (int more = 3; more == 3;) {
                more = (int)(peek(s, n, bit) & 3), bit += 2;
                for (int j = 0; j < more && k < 256; j++) count[k++] = 0;
            }
    }
    size_t used = (bit + 7) / 8;
    if (left || used > n) return 0;
    int cell[64], next[256], size = 1 << log;
    for (int j = 0; j < k; j++) next[j] = count[j] < 0 ? 1 : count[j];
    for (int j = 0; j < k; j++) if (count[j] < 0) cell[--high] = j;
    for (int j = 0; j < k; j++)
        for (int c = 0; c < count[j]; c++) {
            cell[at] = j;
            do at = (at + (size >> 1) + (size >> 3) + 3) & (size - 1); while (at >= high);
        }
    int width[64], base[64];
    for (int j = 0; j < size; j++) {
        int x = next[cell[j]]++, w = log;
        while (x >> (log - w + 1)) w--;
        width[j] = w, base[j] = (x << w) - size;
    }
    Bits b;
    if (!from_end(&b, s + used, n - used)) return 0;
    unsigned state[2] = {take(&b, log), 0};
    state[1] = take(&b, log);
    int m = 0;
    for (int turn = 0; m < 254; turn ^= 1) {
        unsigned x = state[turn];
        weights[m++] = (uint8_t)cell[x];
        state[turn] = (unsigned)base[x] + take(&b, width[x]);
        if (b.left < 0) {
            weights[m++] = (uint8_t)cell[state[!turn]];
            return m;
        }
    }
    return 0;
}

static size_t plant(Tree *t, const uint8_t *s, size_t n) {
    uint8_t weights[256] = {0};
    int count = 0, sum = 0, at = 0, log = 0, last = 0;
    size_t used = 1 + (size_t)s[0];
    if (s[0] < 128) count = used <= n ? packed(s + 1, s[0], weights) : 0;
    else {
        count = s[0] - 127, used = 1 + (size_t)(count + 1) / 2;
        for (int k = 0; k < count && used <= n; k++) weights[k] = k & 1 ? s[1 + k / 2] & 15 : s[1 + k / 2] >> 4;
    }
    if (!count || used > n) return 0;
    for (int k = 0; k < count; k++) sum += 1 << weights[k] >> 1;
    while (sum >> log) log++;
    deep = log == 12;
    if (log > 11) return 0;
    while (1 << last < (1 << log) - sum) last++;
    weights[count++] = (uint8_t)(last + 1);
    for (int w = 1; w <= log; w++)
        for (int k = 0; k < count; k++)
            for (int c = 0; weights[k] == w && c < 1 << (w - 1); c++, at++)
                t->bits[at] = (uint8_t)(log + 1 - w), t->letter[at] = (uint8_t)k;
    t->log = log;
    return used;
}

static int uneven(const Tree *t, const uint8_t *s, size_t n, size_t count) {
    Bits b;
    if (!from_end(&b, s, n)) return 0;
    while (count--) {
        Bits ahead = b;
        b.left -= t->bits[take(&ahead, t->log)];
        if (b.left < 0) return 1;
    }
    return b.left != 0;
}

static int reserved(const uint8_t *b, size_t n) {
    uint64_t h = 0;
    for (size_t k = 0; k < 5 && k < n; k++) h |= (uint64_t)b[k] << 8 * k;
    size_t form = h >> 2 & 3, at;
    if ((h & 3) < 2) {
        size_t head = form == 1 ? 2 : form == 3 ? 3 : 1;
        size_t size = head == 1 ? h >> 3 & 31 : h >> 4 & ((1u << (8 * head - 4)) - 1);
        at = head + ((h & 3) == 1 ? 1 : size);
    } else {
        size_t wide = form < 2 ? 10 : form == 2 ? 14 : 18;
        at = (form < 2 ? 3 : form + 2) + (h >> (4 + wide) & ((1u << wide) - 1));
    }
    if (at >= n || !b[at]) return 0;
    at += b[at] < 128 ? 1 : b[at] < 255 ? 2 : 3;
    return at < n && b[at] & 3;
}

static int stricter(const uint8_t *s, size_t size, size_t stop) {
    static Tree t;
    memset(&t, 0, sizeof t);
    if (books && !memcmp(book, "\x37\xa4\x30\xec", 4)) plant(&t, book + 8, books - 8);
    static const size_t names[] = {0, 1, 2, 4}, sizes[] = {0, 2, 4, 8};
    int single = s[4] >> 5 & 1;
    size_t i = 6 - (size_t)single + names[s[4] & 3] + (s[4] >> 6 ? sizes[s[4] >> 6] : (size_t)single);
    while (i + 3 <= size && i <= stop) {
        size_t head = s[i] | s[i + 1] << 8 | (size_t)s[i + 2] << 16, n = head >> 3;
        const uint8_t *b = s + i + 3;
        size_t here = i;
        i += 3 + ((head >> 1 & 3) == 1 ? 1 : n);
        if ((head >> 1 & 3) == 2 && i <= size && here == stop && reserved(b, n)) return 1;
        if ((head >> 1 & 3) != 2 || i > size || n < 5 || (b[0] & 3) < 2) continue;
        uint64_t h = b[0] | b[1] << 8 | b[2] << 16 | (uint64_t)b[3] << 24 | (uint64_t)b[4] << 32;
        int form = b[0] >> 2 & 3, wide = form < 2 ? 10 : form == 2 ? 14 : 18;
        size_t at = form < 2 ? 3 : (size_t)form + 2, count = h >> 4 & ((1u << wide) - 1);
        size_t end = at + (h >> (4 + wide) & ((1u << wide) - 1));
        if (end > n) return 0;
        if ((b[0] & 3) == 2) {
            size_t used = plant(&t, b + at, end - at);
            if (!used) return here == stop && deep;
            at += used;
        }
        if (here != stop) continue;
        if (!form) return uneven(&t, b + at, end - at, count);
        size_t from = at + 6, part = (count + 3) / 4;
        for (int k = 0; k < 4; k++) {
            size_t length = k < 3 ? b[at + 2 * k] | (size_t)b[at + 2 * k + 1] << 8 : end - from;
            if (from + length > end) return 0;
            if (uneven(&t, b + from, length, k < 3 ? part : count - 3 * part)) return 1;
            from += length;
        }
    }
    return 0;
}

static size_t text(void) {
    size_t n, k = 0;
    switch (draw(8)) {
    case 0: n = draw(20); break;
    case 1: n = draw(300); break;
    case 2: n = draw(MOST); break;
    case 3: n = 131072 * (1 + draw(3)) + draw(5) - 2; break;
    case 4: case 5: n = draw(5000); break;
    default: n = draw(200000);
    }
    while (k < n) {
        size_t run = 1 + draw(draw(3) ? 200 : 100000);
        if (run > n - k) run = n - k;
        uint64_t top = 1 + draw(256), kind = draw(7), v = draw(1 << 30);
        size_t far = k ? 1 + draw(draw(2) || k < 70 ? k : 70) : 0;
        for (size_t j = 0; j < run; j++, k++) switch (kind) {
            case 0: raw[k] = (uint8_t)draw(top); break;
            case 1: raw[k] = (uint8_t)top; break;
            case 2: raw[k] = (uint8_t)('a' + (draw(top % 40 + 1) * draw(top % 40 + 1) >> 5)); break;
            case 3: raw[k] = (uint8_t)(j & 3 ? v >> 8 * (j & 3) : j / 4 + v); break;
            case 4: raw[k] = books ? book[(v + j) % books] : (uint8_t)j; break;
            default: raw[k] = far ? raw[k - far] : 0;
            }
    }
    return n;
}

static size_t check(size_t code) {
    if (!ZSTD_isError(code)) return code;
    printf("reference: %s\n", ZSTD_getErrorName(code));
    exit(1);
}

static size_t pack(ZSTD_CCtx *c, size_t n) {
    ZSTD_CCtx_reset(c, ZSTD_reset_session_and_parameters);
    check(ZSTD_CCtx_setParameter(c, ZSTD_c_compressionLevel, draw(4) ? (int)draw(n > 300000 ? 14 : 23) : -(int)draw(60)));
    check(ZSTD_CCtx_setParameter(c, ZSTD_c_checksumFlag, (int)draw(2)));
    check(ZSTD_CCtx_setParameter(c, ZSTD_c_contentSizeFlag, (int)draw(2)));
    check(ZSTD_CCtx_setParameter(c, ZSTD_c_dictIDFlag, (int)draw(2)));
    if (!draw(4)) check(ZSTD_CCtx_setParameter(c, ZSTD_c_windowLog, 10 + (int)draw(12)));
    if (!draw(6)) check(ZSTD_CCtx_setParameter(c, ZSTD_c_enableLongDistanceMatching, 1));
    if (!draw(6)) check(ZSTD_CCtx_setParameter(c, ZSTD_c_minMatch, 3 + (int)draw(5)));
    check(ZSTD_CCtx_loadDictionary(c, book, books));
    ZSTD_outBuffer o = {made, sizeof made, 0};
    size_t at = 0, rest = 1, whole = draw(2);
    while (at < n || rest) {
        size_t part = whole ? n - at : draw(60000);
        if (part > n - at) part = n - at;
        ZSTD_inBuffer i = {raw + at, part, 0};
        ZSTD_EndDirective how = at + part == n ? ZSTD_e_end : draw(3) ? ZSTD_e_continue : ZSTD_e_flush;
        rest = check(ZSTD_compressStream2(c, &o, &i, how));
        at += i.pos;
    }
    return o.pos;
}

static Reply unpack(const uint8_t *s, size_t size, size_t space, size_t *n) {
    uint64_t *t = (uint64_t *)state.from;
    if (!books && draw(3)) {
        uint8_t *from = draw(2) ? in.from : in.to - size, *to = draw(2) ? out.from : out.to - space;
        memcpy(from, s, size);
        Reply r = zstd_decompress(t, CELLS, room.from, LITERALS, to, space, from, size);
        if (r.code == OK) memcpy(mine, to, *n = r.at);
        return r;
    }
    zstd_open(t, CELLS, (uint64_t)1 << 32);
    uint8_t *from = in.to - books;
    memcpy(from, book, books);
    size_t held = 2 * MOST + (size_t)(1 << 17) + books;
    need(!books || zstd_book(t, CELLS, out.to - held, held, from, books) == OK, "dictionary", "peer", books);
    return pieces(s, size, held, draw(2) ? 200000 : 3000, mine, space, n);
}

static void train(void) {
    static uint8_t samples[200000];
    size_t sizes[200], at = 0;
    for (int k = 0; k < 200; k++) {
        sizes[k] = 200 + draw(700);
        for (size_t j = 0; j < sizes[k]; j++) samples[at++] = (uint8_t)("etaoin shrdlu"[draw(13)] + (j % 7 == draw(9)));
        if (k) memcpy(samples + at - 150, samples + draw(at - 400), 150);
    }
    books = ZDICT_trainFromBuffer(book, 5000 + draw(BOOKS - 5000), samples, sizes, 200);
    if (ZDICT_isError(books)) books = 0;
}

int main(int count, char **args) {
    int rounds = count > 1 ? atoi(args[1]) : 40, harm = count > 3 ? atoi(args[3]) : 10;
    seed = (count > 2 ? strtoull(args[2], 0, 10) + 1 : 1) * 0x9e3779b97f4a7c15u | 1;
    state = edge(CELLS * 8), room = edge(LITERALS), in = edge(sizeof made), out = edge(ROOM + (1 << 18));
    room.from = room.to - LITERALS;
    zstd_open((uint64_t *)state.from, CELLS, 0);
    ZSTD_CCtx *c = ZSTD_createCCtx();
    ZSTD_DCtx *d = ZSTD_createDCtx();
    check(ZSTD_DCtx_setParameter(d, ZSTD_d_windowLogMax, 31));
    long both = 0, known = 0, older = 0, torn = 0, trips = 0;
    static uint8_t hurt[sizeof made];
    for (int r = 0; r < rounds; r++) {
        books = 0;
        if (!draw(4)) train();
        ZSTD_CDict *fit = books ? ZSTD_createCDict(book, books, 3) : 0;
        if (!fit) books = 0;
        ZSTD_freeCDict(fit);
        if (!books && !draw(8))
            for (size_t k = books = 9 + draw(3000); k--;) book[k] = (uint8_t)draw(200);
        if (books && !(r & 1)) {
            uint8_t *from = in.to - books;
            for (int k = 0; k < harm; k++, torn++) {
                memcpy(from, book, books);
                from[draw(3) ? 8 + draw(books - 8 < 150 ? books - 8 : 150) : draw(books)] = (uint8_t)draw(256);
                zstd_open((uint64_t *)state.from, CELLS, 0);
                uint64_t ours = zstd_book((uint64_t *)state.from, CELLS, out.to - books, books, from, books);
                ZSTD_DDict *held = ZSTD_createDDict(from, books);
                deep = 0;
                if (ours && held) plant(&(Tree){0}, from + 8, books - 8);
                if ((ours == OK) != (held != 0) && !deep) {
                    FILE *f = count > 4 ? fopen(args[4], "wb") : 0;
                    if (f) fwrite(from, 1, books, f), fclose(f);
                    need(0, ours ? "changed dictionary refused" : "changed dictionary accepted", "peer", (uint64_t)r);
                }
                ZSTD_freeDDict(held);
            }
            zstd_open((uint64_t *)state.from, CELLS, 0);
        }
        size_t n = text(), size = pack(c, n), got = 0;
        Reply q = unpack(made, size, n, &got);
        if (q.code != OK || got != n || memcmp(mine, raw, n)) {
            printf("round %d: code %d at %llu, %zu of %zu bytes, dictionary %zu\n", r, (int)q.code, (unsigned long long)q.at, got, n, books);
            return 1;
        }
        trips++;
        for (int h = 0; h < harm; h++) {
            size_t cut = size, space = draw(4) ? n : draw(n + 1);
            memcpy(hurt, made, size);
            uint64_t kind = draw(5);
            if (!kind) cut = draw(size + 1);
            else for (uint64_t k = 1 + draw(3); k--;) {
                size_t at = draw(3) ? draw(size) : draw(size < 60 ? size : 60);
                hurt[at] = (uint8_t)(kind == 1 ? draw(256) : kind == 2 ? hurt[at] + 1u : hurt[at] ^ (1u << draw(8)));
            }
            q = unpack(hurt, cut, space, &got);
            size_t w = ZSTD_decompress_usingDict(d, back, space, hurt, cut, book, books);
            if (q.code == OK && !ZSTD_isError(w)) {
                need(got == w && !memcmp(mine, back, w), "content", "peer", (uint64_t)r);
                both++;
            } else if ((q.code == OK) != !ZSTD_isError(w)) {
                if (q.code == BLOCK && stricter(hurt, cut, q.at)) { known++; continue; }
                if (q.code == BLOCK && ZSTD_versionNumber() < 10600) { older++; continue; }
                printf("round %d.%d: code %d at %llu, reference %s, %zu bytes, room %zu of %zu, dictionary %zu\n", r, h, (int)q.code,
                       (unsigned long long)q.at, ZSTD_isError(w) ? ZSTD_getErrorName(w) : "accepts", cut, space, n, books);
                for (size_t k = 0; cut < 300 && k < cut; k++) printf("%02x%s", hurt[k], k + 1 < cut ? "" : "\n");
                FILE *f = count > 4 ? fopen(args[4], "wb") : 0;
                if (f) fwrite(hurt, 1, cut, f), fclose(f);
                return 1;
            }
        }
    }
    printf("libzstd %s: %ld round trips, %ld changed inputs, %ld accepted by both, %ld refused by the RFC only, %ld accepted only by this older library, %ld changed dictionaries\n",
           ZSTD_versionString(), trips, trips * harm, both, known, older, torn);
    return 0;
}
