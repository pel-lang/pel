#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MOST = 80 };

int64_t total(const int32_t *, uint64_t);
int64_t sum_where(const int32_t *, uint64_t, const uint8_t *, uint64_t);
int64_t sum_below(const int32_t *, uint64_t, const uint32_t *, uint64_t, uint32_t);

static const int32_t ends[] = {INT32_MIN, INT32_MIN + 1, -1, 0, 1, INT32_MAX - 1, INT32_MAX};

static int32_t some(void) {
    return rand() % 3 ? ends[rand() % 7] : (int32_t)((uint32_t)rand() * 2654435761u);
}

int main(void) {
    for (int turn = 0; turn < 40000; turn++) {
        int n = rand() % (MOST + 1);
        uint32_t limit = (uint32_t)some();
        int32_t *v = malloc(4 * n + 1);
        uint8_t *keep = malloc(n + 1);
        uint32_t *key = malloc(4 * n + 1);
        int64_t want[3] = {0, 0, 0};
        for (int i = 0; i < n; i++) {
            v[i] = turn % 4 == 0 ? INT32_MIN : turn % 4 == 1 ? INT32_MAX : some();
            keep[i] = turn % 5 ? rand() % 3 * 127 : 1;
            key[i] = rand() % 3 ? (uint32_t)some() : limit;
            want[0] += v[i];
            want[1] += keep[i] ? v[i] : 0;
            want[2] += key[i] < limit ? v[i] : 0;
        }
        int64_t got[3] = {total(v, n), sum_where(v, n, keep, n), sum_below(v, n, key, n, limit)};
        for (int i = 0; i < 3; i++) {
            if (got[i] != want[i]) {
                printf("sum %d of %d elements: %lld, not %lld\n", i, n, (long long)got[i], (long long)want[i]);
                return 1;
            }
        }
        free(v), free(keep), free(key);
    }
    return 0;
}
