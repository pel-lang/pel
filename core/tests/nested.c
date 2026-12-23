#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
word guarded(const uint8_t *, word, word), either(const uint8_t *, word, word);
word order(uint8_t *, word), chain(uint8_t *, word, word);
word count(const uint8_t *, word), store(uint8_t *, word);

static word bump(uint8_t *s, word i) { return s[i]++; }

static word order_model(uint8_t *s) {
  word a = s[0], b = bump(s, 0), c = s[0];
  return a * 65536 + b * 256 + c;
}

static word chain_model(uint8_t *s, word n) {
  int yes = n > 3;
  if (yes) yes = bump(s, 0) > 5;
  if (yes) yes = bump(s, 1) > 5;
  if (!yes) yes = bump(s, 2) == 7;
  if (!yes) return (word)s[0] * 1000 + s[1];
  s[3] = (uint8_t)n;
  word a = bump(s, 3);
  return a + (word)s[3] * 1000;
}

static word store_model(uint8_t *s) {
  word i = bump(s, 0), v = bump(s, 0);
  s[i] = (uint8_t)v;
  word x = s[1] + (word)s[2] * 256;
  if ((x / 256) % 256 == x % 256) return 1;
  return s[s[s[0]]];
}

int main(void) {
  uint8_t a[260], b[260];
  for (int round = 0; round < 200000; round++) {
    int wide = rand() % 2 ? 256 : 12;
    for (int i = 0; i < 260; i++) a[i] = b[i] = (uint8_t)(rand() % wide);
    word n = (word)(rand() % 9), len = 5;
    int in = n < len;
    if (guarded(a, len, n) != (word)(in && a[n] < 10)) return 1;
    if (either(a, len, n) != (word)(!in || a[n] < 10)) return 2;
    word k = 0;
    while (k < 260 && a[k] < 10) k++;
    if (count(a, 260) != k) return 3;
    if (chain(a, 260, n) != chain_model(b, n) || memcmp(a, b, 260)) return 4;
    if (order(a, 260) != order_model(b) || memcmp(a, b, 260)) return 5;
    if (store(a, 260) != store_model(b) || memcmp(a, b, 260)) return 6;
  }
  return 0;
}
