#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct { uint64_t value, status; } Pair;
extern Pair hexadecimal(const uint8_t *, size_t, uint8_t *, size_t, uint64_t);
extern Pair literal_byte(uint64_t, uint64_t);

int main(void) {
    uint8_t data[256], output[517], expected[517];
    for (size_t i = 0; i < sizeof(data); i++) data[i] = (uint8_t)i;
    size_t checks = 0;
    for (unsigned flags = 0; flags < 4; flags++) {
        for (size_t n = 0; n <= sizeof(data); n++) {
            memset(output, 0xa5, sizeof(output));
            memset(expected, 0xa5, sizeof(expected));
            size_t used = 2 * n + (flags & 2);
            if (used) {
                Pair short_out = hexadecimal(data, n, output, used - 1, flags);
                assert(short_out.value == 0 && short_out.status == 28);
                assert(!memcmp(output, expected, sizeof(output)));
                checks++;
            }
            size_t pos = 0;
            if (flags & 2) {
                expected[pos++] = '0';
                expected[pos++] = 'x';
            }
            for (size_t i = 0; i < n; i++) {
                char s[3];
                assert(snprintf(s, sizeof(s), flags & 1 ? "%02X" : "%02x", (unsigned)data[i]) == 2);
                expected[pos++] = (uint8_t)s[0];
                expected[pos++] = (uint8_t)s[1];
            }
            Pair ok = hexadecimal(data, n, output, used, flags);
            assert(ok.value == pos && ok.status == 0);
            assert(!memcmp(output, expected, sizeof(output)));
            checks++;
        }
    }
    static const uint8_t text[] = {255, 0, '\\', '"', '\t', '\r', '\n', '/', '/', '{', '}', ';', ' ', 127, 128};
    for (size_t i = 0; i <= sizeof(text) + 1; i++) {
        for (size_t j = 0; j <= sizeof(text); j++) {
            Pair r = literal_byte(i, j);
            if (i + j < sizeof(text)) assert(!r.status && r.value == text[i + j]);
            else assert(!r.value && r.status == 34);
            checks++;
        }
    }
    assert(literal_byte(UINT64_MAX, 0).status == 34);
    assert(literal_byte(0, UINT64_MAX).status == 34);
    printf("literal cases %zu\n", checks + 2);
    return 0;
}
