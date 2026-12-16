#include <stdint.h>
#include <string.h>

typedef struct {
    void *data;
    size_t capacity;
    size_t length;
} buffer;

static inline size_t append(buffer b, const void *source, size_t count, size_t width) {
    if (count <= b.capacity - b.length) {
        memcpy((uint8_t *)b.data + b.length * width, source, count * width);
        b.length += count;
    }
    return b.length;
}

size_t handoff_push_all8(uint8_t *restrict data, size_t cap, size_t n, const uint8_t *restrict src, size_t count) {
    return append((buffer){data, cap, n}, src, count, sizeof(*data));
}

size_t handoff_push_all64(uint64_t *restrict data, size_t cap, size_t n, const uint64_t *restrict src, size_t count) {
    return append((buffer){data, cap, n}, src, count, sizeof(*data));
}
