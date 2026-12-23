#include <stdint.h>
#include <string.h>

struct cell {
  uint8_t tag;
  uint16_t size;
  uint64_t at;
  uint32_t mark;
};

extern uint64_t bump(struct cell *, uint64_t, uint64_t, uint64_t);
extern uint64_t clip(uint64_t, uint64_t);

int main(void) {
  struct cell a[4], b[4];
  for (uint64_t i = 0; i < 5; i++)
    for (uint64_t by = 0; by < 3; by++) {
      memset(a, 0x81, sizeof a);
      a[2].size = 65534;
      memcpy(b, a, sizeof a);
      uint64_t got = bump(a, 4, i, by);
      int fits = i < 4 && b[i].size + by <= 65535;
      if (got != (uint64_t)fits) return 1;
      if (fits) {
        b[i].size += by;
        b[i].at = b[i].mark;
        b[i].tag = 7;
      }
      if (memcmp(a, b, sizeof a)) return 2;
    }
  for (uint64_t x = 0; x < 1 << 20; x += 13)
    if (clip(x, 9) != (uint16_t)((uint8_t)x + 9)) return 3;
  return 0;
}
