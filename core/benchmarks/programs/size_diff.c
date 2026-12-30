#include "files.h"

typedef struct { Span name; uint64_t bytes[2]; } Row;
typedef struct { uint64_t hash; size_t index; } Slot;
typedef struct {
    Slot *slots;
    Row *rows;
    size_t count, capacity;
} Table;

static uint16_t u16(const Byte *p) {
    uint16_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static uint32_t u32(const Byte *p) {
    uint32_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

static bool fits(size_t total, size_t at, size_t len) {
    return at <= total && len <= total - at;
}

static bool contents(Span file, const Byte *section, Span *out) {
    size_t at = u64(section + 24), n = u64(section + 32);
    if (!fits(file.len, at, n)) return false;
    *out = (Span){file.ptr + at, n};
    return true;
}

static bool reserve(Table *t, size_t added) {
    if (added > SIZE_MAX - t->count) return false;
    size_t need = t->count + added;
    if (need <= t->capacity) return true;
    size_t cap = 16;
    while (cap < need) {
        if (cap > SIZE_MAX / sizeof(Row) / 2) return false;
        cap *= 2;
    }
    Slot *slots = calloc(2 * cap, sizeof(Slot));
    if (!slots) return false;
    Row *rows = realloc(t->rows, cap * sizeof(Row));
    if (!rows) {
        free(slots);
        return false;
    }
    for (size_t i = 0; i < 2 * t->capacity; ++i) {
        Slot s = t->slots[i];
        if (!s.index) continue;
        size_t j = s.hash & (2 * cap - 1);
        while (slots[j].index) j = (j + 1) & (2 * cap - 1);
        slots[j] = s;
    }
    free(t->slots);
    t->slots = slots;
    t->rows = rows;
    t->capacity = cap;
    return true;
}

static bool record(Table *t, Span names, size_t start, unsigned side, uint64_t size) {
    uint64_t hash = UINT64_C(14695981039346656037);
    size_t end = start;
    for (; end < names.len && names.ptr[end]; ++end) {
        unsigned c = names.ptr[end];
        if (c < 32 || c > 126) return false;
        hash = (hash ^ c) * UINT64_C(1099511628211);
    }
    if (end >= names.len || start == end) return false;
    hash ^= hash >> 32;
    Span key = {names.ptr + start, end - start};
    size_t mask = 2 * t->capacity - 1;
    size_t at = hash & mask;
    while (t->slots[at].index) {
        Slot slot = t->slots[at];
        if (slot.hash == hash) {
            Row *row = &t->rows[slot.index - 1];
            if (row->name.len == key.len && !memcmp(key.ptr, row->name.ptr, key.len)) {
                if (UINT64_MAX - row->bytes[side] < size) return false;
                row->bytes[side] += size;
                return true;
            }
        }
        at = (at + 1) & mask;
    }
    Row *row = &t->rows[t->count++];
    *row = (Row){key, {0, 0}};
    row->bytes[side] = size;
    t->slots[at] = (Slot){hash, t->count};
    return true;
}

static bool parse(Table *t, Span file, unsigned side) {
    const Byte *h = file.ptr;
    if (file.len < 64 || memcmp(h, "\177ELF\2\1\1", 7) ||
        u16(h+16) != 1 || u16(h+18) != 183 || u32(h+20) != 1 ||
        u16(h+52) != 64 || u16(h+58) != 64) return false;
    size_t off = u64(h+40), count = u16(h+60);
    if (off < 64 || !count || !fits(file.len, off, count*64)) return false;
    const Byte *sections = h + off;
    for (size_t i = 0; i < count; ++i) {
        const Byte *s = sections + 64*i;
        if (u32(s+4) != 2) continue;
        Span symbols, names;
        size_t link = u32(s+40);
        if (link >= count || !contents(file, s, &symbols) ||
            u64(s+56) != 24 || symbols.len % 24) return false;
        const Byte *strings = sections + 64*link;
        if (u32(strings+4) != 3 || !contents(file, strings, &names) ||
            !reserve(t, symbols.len / 24)) return false;
        for (size_t j = 0; j < symbols.len; j += 24) {
            const Byte *sym = symbols.ptr+j;
            unsigned index = u16(sym+6);
            if ((sym[4]&15) != 2 || !index || index >= 0xff00) continue;
            if (index >= count) return false;
            const Byte *section = sections + 64*index;
            if (!(u64(section+8)&4)) continue;
            Span code;
            uint64_t size = u64(sym+16);
            if (u32(section+4) != 1 || !contents(file, section, &code) ||
                !fits(code.len, u64(sym+8), size) ||
                !record(t, names, u32(sym), side, size)) return false;
        }
    }
    return true;
}

static uint64_t change(Row row) {
    uint64_t a = row.bytes[0], b = row.bytes[1];
    return a > b ? a-b : b-a;
}

static bool sort_rows(Table *t) {
    if (t->count < 2) return true;
    uint64_t bits = 0;
    for (size_t i = 0; i < t->count; ++i) bits |= change(t->rows[i]);
    if (!bits) return true;
    Row *other = malloc(t->count * sizeof(Row));
    if (!other) return false;
    for (unsigned shift = 0; bits; shift += 8, bits >>= 8) {
        if (!(bits & 255)) continue;
        size_t offset[256] = {0};
        for (size_t i = 0; i < t->count; ++i)
            ++offset[(change(t->rows[i]) >> shift) & 255];
        size_t next = 0;
        for (int k = 255; k >= 0; --k) {
            size_t n = offset[k];
            offset[k] = next;
            next += n;
        }
        for (size_t i = 0; i < t->count; ++i) {
            Row row = t->rows[i];
            size_t key = (change(row) >> shift) & 255;
            other[offset[key]++] = row;
        }
        Row *prev = t->rows;
        t->rows = other;
        other = prev;
    }
    free(other);
    return true;
}

static Byte *number(Byte *p, uint64_t n) {
    Byte temp[20];
    size_t count = 0;
    do {
        temp[count++] = (Byte)('0' + n%10);
        n /= 10;
    } while (n);
    while (count) *p++ = temp[--count];
    *p++ = '\t';
    return p;
}

static bool report(const Table *t) {
    static const Byte heading[] = "before\tafter\tname\n";
    size_t cap = sizeof heading-1;
    for (size_t i = 0; i < t->count; ++i) {
        if (cap > SIZE_MAX-43 || t->rows[i].name.len > SIZE_MAX-43-cap) return false;
        cap += t->rows[i].name.len + 43;
    }
    Byte *out = malloc(cap);
    if (!out) return false;
    memcpy(out, heading, sizeof heading-1);
    Byte *p = out + sizeof heading-1;
    for (size_t i = 0; i < t->count; ++i) {
        Row row = t->rows[i];
        p = number(number(p, row.bytes[0]), row.bytes[1]);
        memcpy(p, row.name.ptr, row.name.len);
        p += row.name.len;
        *p++ = '\n';
    }
    bool ok = write_all(1, out, (size_t)(p-out));
    free(out);
    return ok;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        static const Byte usage[] = "usage: size_diff BEFORE.o AFTER.o\n";
        write_all(2, usage, sizeof usage-1);
        return 1;
    }
    Table table = {0};
    Span input[2] = {{0}};
    bool ok = read_file(argv[1], &input[0]) && parse(&table, input[0], 0) &&
              read_file(argv[2], &input[1]) && parse(&table, input[1], 1);
    free(table.slots);
    if (ok) ok = sort_rows(&table) && report(&table);
    free(table.rows);
    free((void *)input[0].ptr);
    free((void *)input[1].ptr);
    return ok ? 0 : 1;
}
