#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t sum20(const uint8_t *, uint64_t, uint64_t, uint64_t);
extern uint64_t mirror(const uint8_t *, uint64_t, uint8_t *, uint64_t);
extern uint64_t mixes(const uint8_t *, uint64_t, uint64_t, uint64_t, uint64_t,
                      uint64_t);

int main(void) {
  srand(7);
  double kept = 1.0;
  for (int round = 0; round < 4000; round++) {
    uint8_t s[64], out[64], old[64];
    uint64_t n = 18 + rand() % 40, a = rand() % 1000, b = rand() % 1000;
    uint64_t c = rand() % 1000, d = rand() % 1000, sum = 0, front = 0;
    for (int i = 0; i < 64; i++) {
      s[i] = rand();
      out[i] = old[i] = rand();
    }
    for (uint64_t i = 0; i < n; i++) sum += s[i];
    for (int i = 0; i < 18; i++) front += s[i];
    kept = kept * 1.5 - 0.25;
    if (kept > 1e6) kept = 1.0;
    double before = kept;
    if (sum20(s, n, a, b) != front + a + b) return 1;
    front -= s[14] + s[15] + s[16] + s[17];
    if (mirror(s, n, out, 14 + rand() % 40) != sum + front) return 2;
    for (int i = 0; i < 64; i++)
      if (out[i] != (i < 14 ? s[13 - i] : old[i])) return 3;
    uint64_t want = a * 3 + b + c * 3 + d + s[0] * 3 + s[1] + s[2] * 3 + s[3];
    if (mixes(s, n, a, b, c, d) != want + a + b + c + d + s[4] + s[5]) return 4;
    if (kept != before) return 5;
  }
  return 0;
}
