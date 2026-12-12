#ifndef PEL_COMMANDS_H
#define PEL_COMMANDS_H
#include "pel_ledger.h"
#include "pel_text.h"

static inline size_t pel_command(pel_ledger *l, const uint8_t *line, size_t n, uint8_t out[16]) {
    size_t pos = 3;
    uint8_t k, x, g;
    if (!pel_byte(line, n, &pos, &k)) return pel_text(out, "invalid");
    if (line[0] == 'g' && line[1] == 'e' && line[2] == 't' && pos == n) {
        size_t result = pel_ledger_get(l, k, 0);
        if (!result) return pel_text(out, "missing");
        size_t i = pel_text(out, "value");
        i += pel_number(out + i, (uint8_t)(result >> 8));
        return i + pel_number(out + i, (uint8_t)result);
    }
    if (line[0] == 'p' && line[1] == 'u' && line[2] == 't' &&
        pel_byte(line, n, &pos, &x) && pos == n) {
        size_t epoch = pel_ledger_put(l, k, x);
        if (epoch == 256) return pel_text(out, "full");
        if (epoch == 257) return pel_text(out, "retired");
        g = (uint8_t)epoch;
    } else if (line[0] == 'd' && line[1] == 'e' && line[2] == 'l' &&
               pel_byte(line, n, &pos, &g) && pos == n) {
        return pel_text(out, pel_ledger_erase(l, k, g) ? "gone" : "stale");
    } else if (line[0] == 'c' && line[1] == 'a' && line[2] == 's' &&
               pel_byte(line, n, &pos, &g) && pel_byte(line, n, &pos, &x) && pos == n) {
        if (!pel_ledger_change(l, k, g, x)) return pel_text(out, "stale");
    } else {
        return pel_text(out, "invalid");
    }
    size_t i = pel_text(out, "ok");
    return i + pel_number(out + i, g);
}
#endif
