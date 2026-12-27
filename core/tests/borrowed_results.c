#include <stdint.h>
#include <string.h>

typedef struct { uint64_t size, error; } Outcome;

uint64_t mark(uint8_t *, uint64_t, uint64_t);
Outcome measure(const uint8_t *, uint64_t, uint64_t);

int main(void) {
    uint8_t buf[260], ref[260];
    for (uint64_t n = 0; n <= 257; ++n) {
        for (uint64_t at = 0; at <= n + 1; ++at) {
            for (uint64_t j = 0; j < sizeof buf; ++j)
                buf[j] = (uint8_t)(at * 47 + j * 37 + n);
            memcpy(ref, buf, sizeof buf);
            Outcome got = measure(buf + 1, n, at);
            if (got.error != (at > n ? 3 : 0)) return 1;
            if (got.size != (at > n ? 0 : 7 + 10 * n + 3 * at)) return 2;
            if (memcmp(ref, buf, sizeof buf)) return 3;
            if (at > 0 && at < n) {
                ref[1] = 35;
                ref[at + 1] = 41;
                if (mark(buf + 1, n, at) != 76) return 4;
                if (memcmp(ref, buf, sizeof buf)) return 5;
            }
        }
    }
    return 0;
}
