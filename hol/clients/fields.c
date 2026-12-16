#include "fields.h"

enum { GUARD = 4, ROOM = 24 };

static int trial(size_t cap, size_t len, size_t n, int moving) {
    uint8_t text[ROOM], other[ROOM], src[ROOM];
    uint64_t words[ROOM], input[ROOM], model[ROOM];
    size_t seed = (cap * 17 + len) * 19 + n;
    for (size_t i = 0; i < ROOM; ++i) {
        words[i] = model[i] = (i + seed) * UINT64_C(0x9e3779b97f4a7c15);
        text[i] = (uint8_t)words[i];
        other[i] = (uint8_t)(seed + i);
        input[i] = ~words[i];
        src[i] = (uint8_t)input[i];
    }
    uint8_t *b = text + GUARD;
    uint64_t *w = words + GUARD;
    Pel_fields_Record_Line x = { { b, len, cap }, seed };
    Pel_fields_Record_Line y = { { other + GUARD, cap, cap }, ~seed };
    Pel_fields_Record_History h = { seed, { w, len, cap } };
    if (fields_line_len(&x) != len) return 1;
    size_t i = n + len <= cap ? n : 0;
    size_t used = len + i;
    for (size_t j = 0; j < i; ++j) model[GUARD + len + j] = input[j];
    if (moving) {
        if (fields_line_append(&x, src, n) != used || fields_history_append(&h, input, n) != used) return 2;
    } else {
        if (fields_line_extend(&x, src, n) != used || fields_history_extend(&h, input, n) != used) return 3;
    }
    if (x.field_text.len != used || h.field_text.len != used) return 4;
    size_t ok = used < cap;
    if (fields_line_push(&x, (uint8_t)seed) != ok || fields_history_push(&h, seed) != ok) return 5;
    if (ok) model[GUARD + used++] = seed;
    if (fields_line_len(&x) != used || fields_exchange(&x, &y) != used) return 6;
    if (x.field_cut != ~seed || y.field_cut != seed || h.field_cut != seed) return 7;
    if (x.field_text.data != b || x.field_text.len != used || x.field_text.cap != cap ||
        h.field_text.data != w || h.field_text.len != used || h.field_text.cap != cap ||
        y.field_text.data != other + GUARD || y.field_text.len != cap || y.field_text.cap != cap) return 8;
    for (size_t j = 0; j < used; ++j)
        if (fields_line_get(&x, j) != (uint8_t)model[GUARD + j]) return 9;
    if (fields_line_clear(&x) != used || x.field_cut != used || x.field_text.len != 0) return 10;
    if (fields_line_flush(&x, 255) != (cap > 0) || x.field_cut != (cap > 0) || x.field_text.len) return 11;
    if (fields_line_push(&x, 42) != (cap > 0)) return 12;
    Pel_fields_Record_Pair pair = { x.field_text, h.field_text };
    if (fields_pair_len(&pair) != (cap > 0) || fields_pair_reset(&pair) != (cap > 0)) return 13;
    if (pair.field_low.len || pair.field_high.len || pair.field_low.data != b || pair.field_high.data != w ||
        pair.field_low.cap != cap || pair.field_high.cap != cap) return 14;
    for (size_t j = 0; j < ROOM; ++j) {
        uint8_t expected = j == GUARD && cap ? 42 : (uint8_t)model[j];
        uint64_t original = (j + seed) * UINT64_C(0x9e3779b97f4a7c15);
        if (words[j] != model[j] || text[j] != expected || other[j] != (uint8_t)(seed + j) ||
            input[j] != ~original || src[j] != (uint8_t)~original) return 15;
    }
    return 0;
}

static int pel_main(void) {
    for (size_t cap = 0; cap <= 12; ++cap)
        for (size_t len = 0; len <= cap; ++len)
            for (size_t n = 0; n <= 14; ++n)
                for (int k = 0; k < 2; ++k) {
                    int status = trial(cap, len, n, k);
                    if (status) return status;
                }
    return 0;
}

#include "pel_main.h"
