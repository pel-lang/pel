#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

uint64_t turned_round(uint8_t *, uint64_t, const uint8_t *, uint64_t);
uint64_t picked(const uint32_t *, uint64_t, uint64_t);
uint64_t nested(const uint32_t *, uint64_t, uint64_t);
uint64_t beside(const uint8_t *, uint64_t);

static uint8_t from[6000], got[6016];
static uint32_t words[5000];

static void *work(void *unused) {
    for (int i = 0; i < 6000; i++) from[i] = (uint8_t)(i * 7 + i / 251);
    for (int i = 0; i < 5000; i++) words[i] = (uint32_t)i * 2654435761u;
    for (int n = 0; n <= 6000; n += n < 40 ? 1 : 331) {
        memset(got, 0xa5, sizeof got);
        turned_round(got, (uint64_t)n, from, (uint64_t)n);
        for (int i = 0; i < n; i++) if (got[i] != from[n - 1 - i]) exit(1);
        for (int i = n; i < n + 16 && i < 6016; i++) if (got[i] != 0xa5) exit(2);
    }
    for (uint64_t k = 0; k < 5000; k += 13) if (picked(words, 5000, k) != words[k]) exit(3);
    for (uint64_t k = 0; k < 1250; k += 7) if (nested(words, 1250, k) != words[k]) exit(4);
    for (uint64_t k = 0; k < 5000; k += 11) if (beside(from, k) != from[k]) exit(7);
    return unused;
}

int main(void) {
    pthread_attr_t how;
    pthread_t one;
    if (pthread_attr_init(&how) || pthread_attr_setstacksize(&how, 1 << 20)) return 5;
    if (pthread_create(&one, &how, work, NULL) || pthread_join(one, NULL)) return 6;
    puts("ok");
    return 0;
}
