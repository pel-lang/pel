#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
  uint64_t words, line;
} found;
extern found trace_read(const uint8_t *, uint64_t, uint32_t *, uint64_t,
                        uint32_t *, uint64_t);

enum { PLACES = 1048592, NAMES = 1 << 22, TABLE = 1 << 22 };

int main(int argc, char **argv) {
  uint32_t *names = calloc(NAMES, 4), *table = calloc(TABLE + 1, 4);
  uint8_t *text = malloc(1 << 24);
  if (!names || !table || !text)
    return 2;
  for (int i = 2; i < argc; i++) {
    FILE *f = fopen(argv[i], "rb");
    if (!f)
      return 2;
    uint64_t n = fread(text, 1, 1 << 24, f);
    fclose(f);
    uint64_t room = strtoull(argv[1], 0, 10);
    table[room] = 77;
    found r = trace_read(text, n, names, NAMES, table, room);
    if (table[room] != 77 || r.words > room)
      return 3;
    printf("file %llu %llu\n", (unsigned long long)r.words,
           (unsigned long long)r.line);
    for (uint64_t o = 1; o < r.words; o += 1 + table[o] / 64) {
      printf("%u", table[o] % 64);
      for (uint32_t j = 1; j <= table[o] / 64; j++)
        printf(" %u", table[o + j]);
      puts("");
    }
  }
  for (uint32_t i = 0; i < names[0]; i++) {
    printf("name ");
    for (uint32_t j = 0; j < names[PLACES + 2 * i + 1]; j++)
      putchar((int)names[names[PLACES + 2 * i] + j]);
    puts("");
  }
  return 0;
}
