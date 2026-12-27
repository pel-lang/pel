#include "host.h"

typedef struct { size_t value, code; } Pair;
extern Pair pairs(size_t *, size_t, uint8_t *, size_t, size_t);
extern Pair batches(size_t);

int main(void) {
    size_t cells[384], cases = 0, faults = 0;
    uint8_t tags[384];
    for (size_t n = 0; n <= 64; n++) {
        size_t budget = 6 * n;
        for (size_t fault = 0, total = 0; fault <= total; fault++) {
            reset(fault);
            memset(tags, 2, sizeof tags);
            Pair p = pairs(cells, budget, tags, budget, n);
            clean();
            require(p.code == (fault ? 12 : 0));
            require(p.value == (fault ? 0 : 2 * n * (n + 1) + n));
            if (fault == 0) total = attempts;
            else { require(attempts == fault); faults++; }
            for (size_t j = 0; j < budget; j++) require(tags[j] == 0);
            cases++;
        }
        if (n) {
            reset(0);
            Pair p = pairs(cells, budget - 1, tags, budget, n);
            clean();
            require(!p.value && p.code == 28 && !attempts);
            for (size_t j = 0; j < budget - 1; j++) require(tags[j] == 0);
            cases++;
        }
    }
    for (size_t limit = 0; limit <= 16; limit++) {
        for (size_t fault = 0, total = 0; fault <= total; fault++) {
            reset(fault);
            Pair p = batches(limit);
            clean();
            require(p.code == (fault ? 12 : limit == 16 ? 0 : 28));
            require(p.value == (p.code ? 0 : 45));
            if (!fault) {
                total = attempts;
                if (limit == 16) {
                    require(releases == 10 && attempts == 14);
                    for (size_t j = 0; j < 9; j++) require(release_order[j] == 9 - j);
                    require(release_order[9] == 16 * 24);
                }
            } else {
                require(attempts == fault);
                faults++;
            }
            cases++;
        }
    }
    printf("paired loans and nested ownership cases %zu, injections %zu\n", cases, faults);
}
