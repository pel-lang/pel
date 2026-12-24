#include <stdint.h>
#include <string.h>

typedef uint64_t word;
word greet(uint8_t *, word, word), kinds(word), limits(word);

int main(void) {
  uint8_t d[16] = {0};
  word digit = 0, no = 0;
  memcpy(&digit, "digit", 5);
  memcpy(&no, "no", 2);
  if (greet(d, 16, 0) != 3 || memcmp(d, "ok \0", 4)) return 1;
  if (greet(d, 16, 1) != 6 || memcmp(d, "ok ok \0", 7)) return 2;
  if (kinds(digit) != 1 || kinds(no) != 2 || kinds(1ull << 63) != 3 || kinds(5) != 4) return 3;
  if (limits(255) || limits(256) != 1 || limits(4294901760) != 1 || limits(4294901761) != 2) return 4;
  return 0;
}
