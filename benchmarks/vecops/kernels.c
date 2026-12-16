#include "../vectors/vectors.h"
#include <string.h>

#define OPS(B, T, W) \
    size_t vectors_insert##W(B *a, size_t i, size_t value) { \
        if (i <= a->len && a->len < a->cap) { \
            memmove(a->data + i + 1, a->data + i, sizeof(T) * (a->len - i)); \
            a->data[i] = (T)value; \
            ++a->len; \
        } \
        return a->len; \
    } \
    size_t vectors_remove##W(B *a, size_t i, T *value, size_t count) { \
        (void)count; \
        if (i < a->len) { \
            *value = a->data[i]; \
            memmove(a->data + i, a->data + i + 1, sizeof(T) * (a->len - i - 1)); \
            --a->len; \
        } \
        return a->len; \
    } \
    size_t vectors_push##W(B *a, size_t value) { \
        if (a->len < a->cap) a->data[a->len++] = (T)value; \
        return a->len; \
    } \
    size_t vectors_extend##W(B *a, const T *src, size_t n) { \
        if (n <= a->cap - a->len) { \
            memcpy(a->data + a->len, src, sizeof(T) * n); \
            a->len += n; \
        } \
        return a->len; \
    }

OPS(Bytes, uint8_t, 8)
OPS(Words, uint64_t, 64)
