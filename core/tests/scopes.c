#include <stdint.h>
#include <stdlib.h>

typedef uint64_t word;
word scopes(const uint8_t *, word, word, word), greatest(const uint8_t *, word, word);
word after(const uint8_t *, word, word), settle(word, word), inner(const uint8_t *, word, word);

int main(void) {
  uint8_t s[12];
  for (int round = 0; round < 100000; round++) {
    word n = (word)(rand() % 13), x = (word)(rand() % 3), most = x, i = 0;
    for (int k = 0; k < 12; k++) s[k] = (uint8_t)(rand() % 3);
    for (word k = 0; k < n; k++)
      if (s[k] > most) most = s[k];
    while (i < n && s[i++] != x) continue;
    if (greatest(s, n, x) != most) return 1;
    if (after(s, n, x) != i) return 2;
    word a = (word)(rand() % 1000), b = (word)(rand() % 1000);
    if (scopes(s, n, a, b) != (a < b ? b - a + 1 : a + b + 6)) return 3;
  }
  for (int k = 0; k < 12; k++) s[k] = 1;
  if (inner(s, 12, 7) != 13) return 5;
  return settle(8, 8) == 8 ? 0 : 4;
}
