#include "pel_store.h"
#include "pel_lines.h"
#include "pel_text.h"

static pel_store store;

static int matches(const uint8_t *line, size_t n, const char *word) {
    size_t i = 0;
    while (i < n && word[i] && line[i] == (uint8_t)word[i]) i++;
    return i == n && !word[i];
}

static int answer(const uint8_t *line, size_t n) {
    uint8_t out[16];
    size_t pos = 3;
    uint8_t key, value;
    int status;
    if (matches(line, n, "sync")) {
        status = pel_store_sync(&store);
    } else if (matches(line, n, "close")) {
        status = pel_store_close(&store);
        if (pel_reply(out, pel_text(out, status ? "error" : "closed"))) return 1;
        return status ? 1 : 2;
    } else if (n <= 255 && pel_byte(line, n, &pos, &key)) {
        if (matches(line, 3, "get") && pos == n) {
            int got = pel_store_get(&store, key);
            if (got == PEL_STORE_MISSING) return pel_reply(out, pel_text(out, "missing"));
            if (got < 0) return 1;
            size_t end = pel_text(out, "value");
            end += pel_number(out + end, (uint8_t)got);
            return pel_reply(out, end);
        }
        if (matches(line, 3, "put") && pel_byte(line, n, &pos, &value) && pos == n) {
            status = pel_store_put(&store, key, value);
        } else if (matches(line, 3, "del") && pos == n) {
            status = pel_store_delete(&store, key);
        } else {
            return pel_reply(out, pel_text(out, "invalid"));
        }
    } else {
        return pel_reply(out, pel_text(out, "invalid"));
    }
    return pel_reply(out, pel_text(out, status ? "error" : "ok")) || status;
}

static int pel_main(void) {
    if (pel_store_open(&store, "pel-store.log")) return 1;
    int status = pel_lines(answer);
    if (status == 2) return 0;
    if (store.state[0] && pel_store_close(&store)) return 1;
    return status;
}

#include "pel_main.h"
