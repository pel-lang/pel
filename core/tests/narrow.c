#include <stdint.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t get(const uint8_t *, uint64_t, uint64_t);
extern uint64_t pick(uint64_t, uint64_t);
extern uint64_t both(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t kind(uint64_t, uint64_t);
extern uint64_t fill(uint8_t *, uint64_t, uint64_t);

static void need(int ok) {
  if (!ok) abort();
}

int main(void) {
  const uint64_t dirty[] = {0, 1, 0xff, UINT64_C(1) << 24, UINT64_C(0xffffffff00000000) >> 32, ~UINT64_C(0) >> 1, ~UINT64_C(0)};
  uint8_t text[8] = "abcdefg", room[8];
  for (unsigned k = 0; k < sizeof dirty / sizeof *dirty; k++) {
    uint64_t byte = dirty[k] << 8, half = dirty[k] << 16, word = dirty[k] << 32;
    for (uint64_t i = 0; i < 8; i++) need(get(text, 8, word | i) == text[i]);
    need(pick(byte, 5) == 0);
    need(pick(byte | 1, 5) == 5);
    need(both(byte, byte | 7, 3, half | 1000, word | 9, byte | 2) == 1007);
    need(both(byte | 1, byte | 7, 3, half | 1000, word | 0xfffffff0, byte | 2) == 0xfffffff0);
    for (uint64_t i = 0; i < 3; i++) need(kind(byte | i, 1) == i + 1);
    memset(room, 1, 8);
    fill(room, 7, byte | 0xa5);
    for (int i = 0; i < 8; i++) need(room[i] == (i < 7 ? 0xa5 : 1));
  }
}
