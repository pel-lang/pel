#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
word least(word, word), agree(word, word, word), between(word, word, word);
word held(const uint8_t *, word, word, word), weighed(uint8_t *, word);
word last(const uint8_t *, word, word), run(const uint8_t *, word, word);

int main(void) {
  for (word a = 0; a < 9; a++)
    for (word b = 0; b < 9; b++)
      for (word c = 0; c < 9; c++) {
        if (least(a, b) != (a < b ? a : b)) return 1;
        if (agree(a, b, c) != ((a < b) == (b < c))) return 2;
        word want = a > b ? 3 : a < b ? (c ? 2 : 1) : 0;
        if (between(a, b, c) != want) return 3;
      }
  if (least(UINT64_MAX, 1) != 1 || least(1, UINT64_MAX) != 1) return 4;
  for (int round = 0; round < 200000; round++) {
    uint8_t s[12], t[12];
    word n = (word)(rand() % 12) + 1, x = (word)(rand() % 9), i = (word)(rand() % 14);
    for (int k = 0; k < 12; k++) s[k] = (uint8_t)(rand() % 8);
    if (round % 100 == 0) s[0] = 255;
    memcpy(t, s, 12);
    if (held(s, n, i, x) != (i < n && s[i] == x)) return 5;
    if (last(s, n, x) != (s[n - 1] < x) || last(s, 0, x)) return 6;
    word k = 0;
    while (k < n && (s[k] < x) == (k < 4)) k++;
    if (run(s, n, x) != k) return 7;
    word y = t[0];
    if (t[0] < 255) t[0]++;
    word want = y + (y < 5) * 256 + (t[0] < 5) * 512;
    if (weighed(s, n) != want || memcmp(s, t, 12)) return 8;
  }
  return 0;
}
