#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t probe(const unsigned char *, uint64_t, uint64_t, uint64_t);
extern uint64_t insert(unsigned char *, uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
  uint64_t mask, op[3];
  if (fread(&mask, sizeof mask, 1, stdin) != 1) return 1;
  uint64_t bytes = (mask + 1) * 16;
  unsigned char *table = malloc(bytes + 32);
  if (!table) return 1;
  memset(table, 0xa5, bytes + 32);
  memset(table + 16, 0, bytes);
  while (fread(op, sizeof op, 1, stdin) == 1) {
    uint64_t out[2] = {0, 0};
    if (op[0]) {
      out[0] = insert(table + 16, bytes, mask, op[1], op[2]) <= mask;
    } else {
      uint64_t at = probe(table + 16, bytes, mask, op[1]);
      out[0] = at <= mask;
      if (out[0]) memcpy(out + 1, table + 16 + at * 16 + 8, 8);
    }
    fwrite(out, sizeof out, 1, stdout);
  }
  for (int i = 0; i < 16; i++)
    if (table[i] != 0xa5 || table[bytes + 16 + i] != 0xa5) return 1;
  free(table);
  return ferror(stdin) || fflush(stdout);
}
