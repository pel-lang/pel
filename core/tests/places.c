#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define EACH(f) f(given) f(answer) f(call) f(inlined) f(result) f(asserted) f(entered) f(turned) \
  f(counted) f(shown) f(proved) f(shorter) f(deep) f(viewed) f(narrow) f(filled) f(flag) f(kind) f(all) f(named) f(ruled) f(signs) f(roomy) \
  f(sums) f(equal) f(apart) f(either) f(hidden) f(left) \
  f(emptied) f(fixed_length) f(counted_length)
#define DECLARE(name) uint64_t name(uint8_t *, uint64_t, uint64_t, uint64_t);
#define RUN(name) \
  if (!strcmp(given_name, #name)) printf("%llu\n", (unsigned long long)name(s, 8, a, b));

EACH(DECLARE)

int main(int count, char **words) {
  uint8_t s[8] = {0};
  if (count != 4) return 2;
  const char *given_name = words[1];
  uint64_t a = strtoull(words[2], 0, 10), b = strtoull(words[3], 0, 10);
  EACH(RUN)
  return 0;
}
