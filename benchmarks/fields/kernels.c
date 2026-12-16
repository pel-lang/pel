#include <string.h>
#include "fields.h"

size_t fields_line_extend(Line *restrict x, const uint8_t *restrict src, size_t count) {
    Buffer8 *b = &x->text;
    if (count <= b->cap - b->len) {
        memcpy(b->data + b->len, src, count);
        b->len += count;
    }
    return b->len;
}

size_t fields_history_extend(History *restrict x, const uint64_t *restrict src, size_t count) {
    Buffer64 *b = &x->text;
    if (count <= b->cap - b->len) {
        memcpy(b->data + b->len, src, count * sizeof(*src));
        b->len += count;
    }
    return b->len;
}
