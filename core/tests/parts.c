#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
word split(uint8_t *, word, word), turned(uint8_t *, word, word);
word doubled(uint8_t *, word, word), table(uint32_t *, word, word);

int main(void) {
  uint8_t a[128], b[128];
  uint32_t t[96], u[96];
  for (int round = 0; round < 20000; round++) {
    word n = (word)(rand() % 40);
    for (int i = 0; i < 128; i++) a[i] = b[i] = (uint8_t)rand();
    split(a, 2 * n + 2 + 8, n);
    memset(b, 1, n);
    memset(b + n + 1, 2, n);
    if (memcmp(a, b, 128)) return 1;
    turned(a, 2 * n, n);
    memset(b, 2, n);
    memset(b + n, 1, n);
    if (memcmp(a, b, 128)) return 2;
    for (int i = 0; i < 128; i++) a[i] = b[i] = (uint8_t)rand();
    doubled(a, 2 * n, n);
    memcpy(b + n, b, n);
    if (memcmp(a, b, 128)) return 3;
    n = 1 + (word)(rand() % 30);
    for (int i = 0; i < 96; i++) t[i] = u[i] = (uint32_t)rand();
    if (table(t, 3 * n + 2, n) != u[2 * n]) return 4;
    u[0] = u[n];
    u[2 * n] = 7;
    if (memcmp(t, u, sizeof t)) return 5;
  }
  return 0;
}
