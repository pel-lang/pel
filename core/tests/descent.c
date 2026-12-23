#include <stdint.h>
#include <string.h>

extern uint64_t validate(const unsigned char *, uint64_t);
extern uint64_t json_valid(const unsigned char *, uint64_t);

static uint64_t seed = 88172645463325252u;
static unsigned char text[1 << 16];
static size_t len;

static uint32_t next(uint32_t n) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return (uint32_t)(seed >> 11) % n;
}

static void put(const char *s) {
  size_t n = strlen(s);
  if (len + n > sizeof text) return;
  memcpy(text + len, s, n);
  len += n;
}

static void value(uint32_t depth) {
  static const char *atoms[] = {
      "0",  "-1.5e+3", "true", "false", "null", "\"a\\u00fFb\\n\"",
      "\"\"", "12",    "0.1",  "1E9",   " \t7 "};
  uint32_t kind = next(depth ? 4 : 2), count = next(4);
  if (kind < 2) {
    put(atoms[next(11)]);
    return;
  }
  put(kind == 2 ? "[" : "{");
  for (uint32_t i = 0; i < count; i++) {
    if (i) put(next(9) ? "," : " , ");
    if (kind == 3) put(next(2) ? "\"k\":" : " \"\\\"\" : ");
    value(depth - 1);
  }
  put(kind == 2 ? "]" : "}");
}

int main(void) {
  static const char *marks = " ,:[]{}\"\\0123e.-+tfnul";
  uint64_t seen[3] = {0};
  for (int round = 0; round < 300000; round++) {
    len = 0;
    value(next(7));
    for (uint32_t k = next(4); k-- > 1 && len;) {
      uint32_t i = next((uint32_t)len);
      if (next(2)) {
        text[i] = (unsigned char)marks[next(22)];
      } else {
        memmove(text + i, text + i + 1, len - i - 1);
        len--;
      }
    }
    uint64_t verdict = validate(text, len);
    if (json_valid(text, len) != verdict) return 1;
    seen[verdict]++;
  }
  for (size_t depth = 1; depth < 80; depth++) {
    memset(text, '[', depth);
    memset(text + depth, ']', depth);
    uint64_t verdict = json_valid(text, 2 * depth);
    if (verdict != validate(text, 2 * depth)) return 2;
    if (verdict != (depth > 61 ? 2 : 0)) return 3;
  }
  return seen[0] < 1000 || seen[1] < 1000 ? 4 : 0;
}
