#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t probe(const uint64_t *, uint64_t, uint64_t, uint64_t);
extern uint64_t insert(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);

int main(void) {
  uint64_t mask, op[3];
  if (fread(&mask, sizeof mask, 1, stdin) != 1) return 1;
  uint64_t words = (mask + 1) * 2;
  uint64_t *table = malloc((words + 4) * 8);
  if (!table) return 1;
  memset(table, 0xa5, (words + 4) * 8);
  memset(table + 2, 0, words * 8);
  while (fread(op, sizeof op, 1, stdin) == 1) {
    uint64_t out[2] = {0, 0};
    if (op[0]) {
      out[0] = insert(table + 2, words, mask, op[1], op[2]) <= mask;
    } else {
      uint64_t at = probe(table + 2, words, mask, op[1]);
      out[0] = at <= mask;
      if (out[0]) out[1] = table[2 + at * 2 + 1];
    }
    fwrite(out, sizeof out, 1, stdout);
  }
  uint64_t guard = 0xa5a5a5a5a5a5a5a5;
  for (int i = 0; i < 2; i++)
    if (table[i] != guard || table[words + 2 + i] != guard) return 1;
  free(table);
  return ferror(stdin) || fflush(stdout);
}
