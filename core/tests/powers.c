#include <stdint.h>
#include <stdlib.h>

typedef uint64_t word;
word bit_set(word, word), bit_has(word, word), bit_mask(word);
word bit_seen(const uint8_t *, word, word *, word);

int main(void) {
  uint8_t s[200];
  for (int round = 0; round < 20000; round++) {
    word x = (word)rand() * (word)rand() * 4 + (word)rand(), one = 1;
    word i = (word)(rand() % 64), n = (word)(rand() % 200), seen = 0, out = 0;
    if (bit_set(x, i) != (x | one << i)) return 1;
    if (bit_has(x, i) != (x >> i & 1)) return 2;
    if (bit_mask(i) != (one << i) - 1) return 3;
    for (word k = 0; k < n; k++) {
      s[k] = (uint8_t)rand();
      seen |= one << (s[k] % 64);
    }
    if (bit_seen(s, n, &out, 1) != one << (n % 64) || out != seen) return 4;
  }
  return 0;
}
