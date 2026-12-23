#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t sha256(const uint8_t *, uint64_t, uint32_t *, uint64_t,
                       uint8_t *, uint64_t);

int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  uint64_t size = strtoull(argv[1], 0, 10);
  uint8_t *text = malloc(size + 1), tail[128];
  uint32_t words[136];
  if (!text || fread(text, 1, size, stdin) != size)
    return 2;
  sha256(text, size, words, 136, tail, 128);
  for (int i = 0; i < 8; i++)
    printf("%08x", words[i]);
  return 0;
}
