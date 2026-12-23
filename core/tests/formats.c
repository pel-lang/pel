#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "specs.h"

struct answer {
  uint64_t code, at;
};

extern uint64_t validate(const uint8_t *, uint64_t);
extern struct answer json_read(uint64_t *, uint64_t, uint8_t *, uint64_t,
                               const uint8_t *, uint64_t);
extern struct answer redis_serve(uint64_t *, uint64_t, uint8_t *, uint64_t,
                                 const uint8_t *, uint64_t, uint8_t *,
                                 uint64_t);
extern uint64_t parsed(const uint8_t *, uint64_t, uint64_t *, uint64_t);
extern uint64_t written(uint8_t *, uint64_t, const uint8_t *, uint64_t,
                        uint64_t);

enum { MOST = 512 };

static uint8_t text[MOST];
static uint64_t seen, good, crowded;
static int more;

static void check(int fine, const char *what, const uint8_t *s, size_t n) {
  if (fine) return;
  printf("%s: ", what);
  for (size_t i = 0; i < n; i++) {
    if (s[i] >= 32 && s[i] < 127 && s[i] != '\\') putchar(s[i]);
    else printf("\\x%02x", s[i]);
  }
  putchar('\n');
  exit(1);
}

typedef void visit(const uint8_t *, size_t);

static void every(const char *const *pieces, int depth, size_t n, visit *f) {
  f(text, n);
  if (!depth) return;
  for (int i = 0; pieces[i]; i++) {
    size_t size = strlen(pieces[i]);
    memcpy(text + n, pieces[i], size);
    every(pieces, depth - 1, n + size, f);
  }
}

static const uint8_t *here, *end;

static int one(int c) {
  if (here == end || *here != c) return 0;
  here++;
  return 1;
}

static int range(int a, int b) {
  if (here == end || *here < a || *here > b) return 0;
  here++;
  return 1;
}

static int word(const char *s) {
  for (; *s; s++)
    if (!one(*s)) return 0;
  return 1;
}

static void ws(void) {
  while (one(' ') || one('\t') || one('\n') || one('\r')) {
  }
}

static int digits(void) {
  if (!range('0', '9')) return 0;
  while (range('0', '9')) {
  }
  return 1;
}

static int hexdig(void) {
  return range('0', '9') || range('A', 'F') || range('a', 'f');
}

static int string(void) {
  if (!one('"')) return 0;
  while (!one('"')) {
    if (one('\\')) {
      if (one('u')) {
        for (int i = 0; i < 4; i++)
          if (!hexdig()) return 0;
      } else if (!one('"') && !one('\\') && !one('/') && !one('b') &&
                 !one('f') && !one('n') && !one('r') && !one('t')) {
        return 0;
      }
    } else if (!range(0x20, 0x21) && !range(0x23, 0x5b) &&
               !range(0x5d, 0xff)) {
      return 0;
    }
  }
  return 1;
}

static int value(void);

static int member(void) {
  ws();
  if (!string()) return 0;
  ws();
  return one(':') && value();
}

static int several(int (*part)(void), int close) {
  ws();
  if (one(close)) return 1;
  do {
    if (!part()) return 0;
  } while (one(','));
  return one(close);
}

static int number(void) {
  one('-');
  if (!one('0') && !(range('1', '9') && (digits(), 1))) return 0;
  if (one('.') && !digits()) return 0;
  if (one('e') || one('E')) {
    if (!one('+')) one('-');
    return digits();
  }
  return 1;
}

static int value(void) {
  int fine;
  ws();
  if (here == end) return 0;
  if (*here == '"') fine = string();
  else if (one('{')) fine = several(member, '}');
  else if (one('[')) fine = several(value, ']');
  else if (*here == 't') fine = word("true");
  else if (*here == 'f') fine = word("false");
  else if (*here == 'n') fine = word("null");
  else fine = number();
  ws();
  return fine;
}

static int rfc8259(const uint8_t *s, size_t n) {
  here = s;
  end = s + n;
  return value() && here == end;
}

static int unit(const uint8_t *s) {
  int x = 0;
  for (int i = 0; i < 4; i++)
    x = x * 16 + (s[i] <= '9' ? s[i] - '0' : (s[i] | 32) - 'a' + 10);
  return x;
}

static int utf8(void) {
  static const uint8_t forms[][5] = {
      {0x00, 0x7f, 0, 0, 0},       {0xc2, 0xdf, 0x80, 0xbf, 0},
      {0xe0, 0xe0, 0xa0, 0xbf, 1}, {0xe1, 0xec, 0x80, 0xbf, 1},
      {0xed, 0xed, 0x80, 0x9f, 1}, {0xee, 0xef, 0x80, 0xbf, 1},
      {0xf0, 0xf0, 0x90, 0xbf, 2}, {0xf1, 0xf3, 0x80, 0xbf, 2},
      {0xf4, 0xf4, 0x80, 0x8f, 2}};
  for (int i = 0; i < 9; i++) {
    if (!range(forms[i][0], forms[i][1])) continue;
    if (forms[i][2] && !range(forms[i][2], forms[i][3])) return 0;
    for (int left = forms[i][4]; left; left--)
      if (!range(0x80, 0xbf)) return 0;
    return 1;
  }
  return 0;
}

static int unicode(const uint8_t *s, size_t n) {
  here = s;
  end = s + n;
  while (here != end) {
    if (one('\\')) {
      if (!one('u')) {
        here++;
        continue;
      }
      int x = unit(here);
      here += 4;
      if (x >= 0xdc00 && x < 0xe000) return 0;
      if (x < 0xd800 || x >= 0xe000) continue;
      if (!word("\\u")) return 0;
      x = unit(here);
      here += 4;
      if (x < 0xdc00 || x >= 0xe000) return 0;
    } else if (!utf8()) {
      return 0;
    }
  }
  return 1;
}

static int huge(const uint8_t *s, size_t n) {
  char copy[MOST + 1];
  memcpy(copy, s, n);
  copy[n] = 0;
  here = s;
  end = s + n;
  while (here != end) {
    if (*here == '"') {
      if (!string()) return 0;
    } else if (*here == '-' || (*here >= '0' && *here <= '9')) {
      const uint8_t *from = here;
      if (!number()) return 0;
      if (isinf(strtod(copy + (from - s), NULL))) return 1;
    } else {
      here++;
    }
  }
  return 0;
}

static void json(const uint8_t *s, size_t n) {
  static uint64_t tape[2 * MOST + 200];
  static uint8_t out[MOST];
  int want = rfc8259(s, n);
  view v = {s, n};
  unspecified = 0;
  int said = (int)json_finished(json_state(v, n));
  check(!unspecified, "the specification reads outside", s, n);
  check(said == want, "the specification differs from RFC 8259", s, n);
  uint64_t verdict = validate(s, n);
  if (n > 61 && json_deep(v, n)) check(verdict == 2, "validate is not deep", s, n);
  else check(verdict == !want, "validate differs from RFC 8259", s, n);
  uint64_t code = json_read(tape, n + 200, out, n, s, n).code;
  if (code == 3) {
    check(!want, "json_read has no room for JSON", s, n);
    code = json_read(tape, 2 * n + 200, out, n, s, n).code;
    crowded++;
  }
  int full = want && unicode(s, n);
  if (huge(s, n)) check(code == 2 || (code == 1 && !full), "its range", s, n);
  else check(code == !full, "json_read differs", s, n);
  seen++;
  good += want;
}

static void nested(int depth) {
  for (int kind = 0; kind < 4; kind++) {
    size_t n = 0;
    for (int i = 0; i < depth; i++) {
      if (kind >> (i % 2) & 1) {
        memcpy(text + n, "{\"\":", 4);
        n += 4;
      } else {
        text[n++] = '[';
      }
    }
    text[n++] = '0';
    for (int i = depth; i-- > 0;) text[n++] = kind >> (i % 2) & 1 ? '}' : ']';
    json(text, n);
    json(text, n - 1);
    text[n - 1] ^= ']' ^ '}';
    json(text, n);
  }
}

static void all_json(void) {
  static const char *const bytes[] = {
      "{", "}", "[", "]", ":", ",", "\"", "\\", "/", " ", "\t", "\n", "\r",
      "0", "1", "9", "-", "+", ".",  "e",  "E", "u", "n", "\x1f", "\x7f",
      "\xc3", "\xa9", NULL};
  static const char *const words[] = {
      "{", "}", "[", "]", ":", ",", "\"\"", "\"a\\n\"", "\"\\u12aF\"", " ",
      "true", "false", "null", "0", "-1.5e+3", "tru", NULL};
  static const char *const frames[][2] = {
      {"", ""},       {"\"", "\""},          {"\"\\", "\""}, {"\"\\u00", "\""},
      {"\"\\ud8", "\\udc00\""}, {"\"\\", "00\""}, {"[", "]"},     {"1", ""},
      {"-", ""},      {"1.", ""},           {"1e", ""},     {"{\"\":0", "}"},
      {"{", "\":0}"}, {"\"\xe2", "\xac\""}, {"\"\xf0", "\x80\x80\""},
      {"\"\xf4", "\x80\x80\""}, {"", "true"}, {"null", ""}};
  every(bytes, 4 + more, 0, json);
  every(words, 5 + more, 0, json);
  for (size_t f = 0; f < sizeof frames / sizeof *frames; f++) {
    size_t a = strlen(frames[f][0]), b = strlen(frames[f][1]);
    memcpy(text, frames[f][0], a);
    for (int x = 0; x < 65536; x++) {
      text[a] = (uint8_t)x;
      text[a + 1] = (uint8_t)(x >> 8);
      memcpy(text + a + 2, frames[f][1], b);
      json(text, a + 2 + b);
    }
  }
  for (int depth = 0; depth < 80; depth++) nested(depth);
}

enum found { WAIT, RUN, BAD, SKIP };

struct request {
  enum found found;
  size_t used, count, last;
  int zeros, late;
  num most;
};

static int line(num *n, struct request *r) {
  if (here == end) return WAIT;
  const uint8_t *from = here;
  if (!digits()) return BAD;
  *n = 0;
  for (const uint8_t *p = from; p < here; p++) *n = *n * 10 + (*p - '0');
  if (*from == '0' && here - from > 1) r->zeros = 1;
  if (here - from > 9 && r->most < 10) r->most = 10;
  if (here == end) return WAIT;
  if (!one('\r')) return BAD;
  if (here == end) return WAIT;
  return one('\n') ? RUN : BAD;
}

static struct request resp2(const uint8_t *s, size_t n) {
  struct request r = {0};
  num count = 0, size = 0;
  here = s;
  end = s + n;
  if (here == end) return r;
  r.found = BAD;
  if (!one('*')) return r;
  int state = line(&count, &r);
  r.count = count > SIZE_MAX ? SIZE_MAX : (size_t)count;
  for (size_t k = 0; state == RUN && k < r.count; k++) {
    if (here == end) {
      state = WAIT;
      break;
    }
    state = one('$') ? line(&size, &r) : BAD;
    if (state != RUN) break;
    r.last = size > SIZE_MAX ? SIZE_MAX : (size_t)size;
    size_t left = (size_t)(end - here);
    if (left < size + 2) {
      if (left > size && here[size] != '\r') state = BAD;
      else state = WAIT;
      r.late = state == BAD;
      break;
    }
    here += size;
    if (!one('\r') || !one('\n')) state = BAD;
  }
  r.found = state;
  if (state == RUN) r.used = (size_t)(here - s);
  return r;
}

static int string2ll(const uint8_t *s, size_t n, long long *x) {
  int minus = n && *s == '-';
  num v = 0;
  if (n == 1 && *s == '0') return *x = 0, 1;
  if (n == (size_t)minus || n > 20 || s[minus] == '0') return 0;
  for (size_t i = (size_t)minus; i < n; i++) {
    if (s[i] < '0' || s[i] > '9') return 0;
    v = v * 10 + (s[i] - '0');
  }
  if (v > (num)LLONG_MAX + (num)minus) return 0;
  *x = minus ? (long long)(0 - (uint64_t)v) : (long long)v;
  return 1;
}

static struct request redis86(const uint8_t *s, size_t n) {
  struct request r = {0};
  long long x;
  if (!n) return r;
  const uint8_t *cr = memchr(s, '\r', n);
  if (!cr || memchr(s, 0, (size_t)(cr - s)) || cr + 2 > s + n) return r;
  r.found = BAD;
  if (*s != '*' || !string2ll(s + 1, (size_t)(cr - s) - 1, &x) || x > INT_MAX)
    return r;
  size_t at = (size_t)(cr - s) + 2;
  r.used = at;
  r.found = x <= 0 ? SKIP : RUN;
  if (x <= 0) return r;
  r.count = (size_t)x;
  for (; x > 0; x--) {
    long long size;
    cr = memchr(s + at, '\r', n - at);
    r.found = WAIT;
    if (!cr || cr + 2 > s + n) return r;
    r.found = BAD;
    if (s[at] != '$') return r;
    if (!string2ll(s + at + 1, (size_t)(cr - s) - at - 1, &size)) return r;
    if (size < 0 || size > 512 << 20) return r;
    at = (size_t)(cr - s) + 2;
    r.found = WAIT;
    if (n - at < (size_t)size + 2) return r;
    at += (size_t)size + 2;
  }
  r.found = RUN;
  r.used = at;
  return r;
}

static uint64_t table[32], loose;
static uint8_t memory[4096];

static void request(const uint8_t *s, size_t n) {
  struct request want = resp2(s, n), real = redis86(s, n);
  view v = {s, n};
  unspecified = 0;
  num count = n && server_header(v, 0, 42) ? server_numeral(v, 1) : 0;
  int whole = n && count <= n && server_whole(v, count);
  check(!unspecified, "the server specification reads outside", s, n);
  check(whole == (want.found == RUN), "the server specification", s, n);
  if (whole) check(server_begin(v, count) == want.used, "its end", s, n);

  count = n && redis_line(v, 0, 42) ? redis_number(v, 1) : 0;
  int well = n && count <= n && redis_well(v, count);
  check(!unspecified, "the redis specification reads outside", s, n);
  check(well == (want.found == RUN && !want.most), "the redis specification",
        s, n);
  if (well) check(redis_place(v, count) == want.used, "its place", s, n);

  uint8_t reply[128];
  struct answer a = redis_serve(table, 32, memory, sizeof memory, s, n, reply,
                                sizeof reply);
  int skip = !a.code && a.at;
  if (skip) check(!well && real.found == SKIP && a.at == real.used && s[1] == '-', "a skip", s, n);
  else check(a.at == (well ? want.used : 0), "redis_serve", s, n);
  check(!well || (a.code == 24 && *reply == '-'), "its reply", s, n);

  if (n && *s == '*') {
    uint64_t out[2];
    parsed(s, n, out, 2);
    enum found own = out[0] == 0 ? WAIT : out[0] == 1 ? RUN : BAD;
    size_t used = own == RUN ? out[1] : 0;
    if (own == RUN && (n < 2 || s[1] != '-')) {
      check(want.found == RUN && !want.zeros && used == want.used,
            "the server accepts more than RESP2", s, n);
      check(want.count ? real.found == RUN && used == real.used
                       : real.found == SKIP && used == real.used,
            "the server accepts more than Redis", s, n);
    } else if (own == RUN) {
      check(real.found == SKIP && real.used == used, "a negative count", s, n);
    } else if (want.found == RUN && !want.zeros) {
      check(want.count > 1 << 20, "the server refuses a request", s, n);
    }
    if (own != RUN && (real.found == RUN || real.found == SKIP)) {
      check(want.found != RUN, "Redis accepts a request", s, n);
      loose++;
    }
    if (own == WAIT && want.found != WAIT)
      check(s[1] == '-' || want.late, "the server waits", s, n);
  }
  seen++;
  good += want.found == RUN;
}

static void all_requests(void) {
  static const char *const pieces[] = {"*",  "$",  "0",    "1", "2", "-",
                                       "+",  "\r", "\n", "\r\n", "x", NULL};
  static const char *const starts[] = {"", "*1\r\n", "*1\r\n$1",
                                       "*2\r\n$1\r\nx\r\n"};
  static const char *const numbers[] = {
      "00", "01", "007", "999999999", "000000001", "0000000001", "1048576",
      "1048577", "2147483647", "2147483648", "536870912", "536870913",
      "4294967297", "9223372036854775807", "9223372036854775808",
      "18446744073709551617", "-1", "-7", "-0", "-01", "-9223372036854775808",
      "-9223372036854775809", "+1", " 1", "1 "};
  for (size_t i = 0; i < sizeof starts / sizeof *starts; i++) {
    size_t n = strlen(starts[i]);
    memcpy(text, starts[i], n);
    every(pieces, 5 + more, n, request);
  }
  for (size_t i = 0; i < sizeof numbers / sizeof *numbers; i++) {
    static const char *const forms[] = {"*%s\r\n", "*%s\r\n$1\r\nx\r\n",
                                        "*1\r\n$%s\r\n", "*1\r\n$%s\r\nx\r\n"};
    for (int f = 0; f < 4; f++) {
      char made[80];
      int n = snprintf(made, sizeof made, forms[f], numbers[i]);
      for (int cut = 0; cut <= n; cut++) request((uint8_t *)made, (size_t)cut);
    }
  }
}

struct reply {
  char kind;
  int nil, mixed, minus, plus, zeros, wide;
};

static int answer(struct reply *r, int depth) {
  if (here == end) return 0;
  int kind = *here++, minus = 0;
  if (!depth) r->kind = (char)kind;
  else if (kind != '$') r->mixed = 1;
  if (kind == '+' || kind == '-') {
    while (here != end && *here != '\r' && *here != '\n') here++;
    return word("\r\n");
  }
  if (kind != ':' && kind != '$' && kind != '*') return 0;
  if (kind != ':' && end - here >= 4 && !memcmp(here, "-1\r\n", 4)) {
    here += 4;
    if (depth) r->mixed = 1;
    else if (kind == '*') r->nil = 1;
    return 1;
  }
  if (kind == ':') {
    minus = one('-');
    if (minus) r->minus = 1;
    else if (one('+')) r->plus = 1;
  }
  const uint8_t *from = here;
  if (!digits()) return 0;
  num n = 0;
  for (const uint8_t *p = from; p < here; p++) n = n * 10 + (*p - '0');
  if (*from == '0' && here - from > 1) r->zeros = 1;
  if (!word("\r\n")) return 0;
  if (kind == ':') {
    if (n > (num)LLONG_MAX + (num)minus) r->wide = 1;
    return 1;
  }
  if (n > (num)(end - here)) return 0;
  if (kind == '$') {
    here += n;
    return word("\r\n");
  }
  for (; n; n--)
    if (!answer(r, depth + 1)) return 0;
  return 1;
}

static uint64_t arrays, signs, wides;

static void reply(const uint8_t *s, size_t n) {
  struct reply r = {0};
  here = s;
  end = s + n;
  int want = answer(&r, 0) && here == end;
  view v = {s, n};
  unspecified = 0;
  int said = (int)server_reply(v, n);
  check(!unspecified, "the reply specification reads outside", s, n);
  int beyond = r.nil || r.mixed || r.plus || r.wide;
  check(said == (want && !beyond), "the reply specification", s, n);
  arrays += said && r.kind == '*';
  signs += said && r.minus;
  wides += want && r.wide;
  seen++;
  good += said;
}

static void all_replies(void) {
  static const char *const pieces[] = {"+", "-",  ":",    "$", "*", "0", "1",
                                       "2", "\r", "\n", "\r\n", "x", NULL};
  every(pieces, 6 + more, 0, reply);
  static const char *const edges[] = {
      ":9223372036854775807\r\n",  ":9223372036854775808\r\n",
      ":-9223372036854775808\r\n", ":-9223372036854775809\r\n",
      ":18446744073709551616\r\n", ":-18446744073709551616\r\n",
      ":-1\r\n", ":-0\r\n", ":--1\r\n", "*2\r\n$1\r\nx\r\n$0\r\n\r\n",
      "*2\r\n$1\r\nx\r\n", "*1\r\n$-1\r\n", "*1\r\n:1\r\n"};
  for (size_t i = 0; i < sizeof edges / sizeof *edges; i++)
    reply((const uint8_t *)edges[i], strlen(edges[i]));
  static uint8_t out[4096], body[2048];
  for (int i = 0; i < 64; i++) {
    uint64_t base = (uint64_t)1 << i;
    for (uint64_t x = base - 1; x <= base + 1; x++) {
      char want[64];
      size_t n = written(out, sizeof out, NULL, 0, x);
      int m = snprintf(want, sizeof want, ":%llu\r\n", (unsigned long long)x);
      check(n == (size_t)m && !memcmp(out, want, n), "number", out, n);
      reply(out, n);
    }
  }
  for (size_t size = 1; size < sizeof body; size++) {
    char want[64];
    body[size - 1] = (uint8_t)(size * 37);
    size_t n = written(out, sizeof out, body, size, 0);
    int m = snprintf(want, sizeof want, "$%zu\r\n", size);
    check(n == size + (size_t)m + 2 && !memcmp(out, want, (size_t)m) &&
              !memcmp(out + m, body, size),
          "bulk", out, n);
    reply(out, n);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (argc > 2) more = atoi(argv[2]);
  if (!strcmp(argv[1], "json")) all_json();
  else if (!strcmp(argv[1], "requests")) all_requests();
  else all_replies();
  printf("%llu %llu", (unsigned long long)seen, (unsigned long long)good);
  if (crowded) printf(" %llu", (unsigned long long)crowded);
  if (loose) printf(" %llu", (unsigned long long)loose);
  if (arrays)
    printf(" %llu %llu %llu", (unsigned long long)arrays,
           (unsigned long long)signs, (unsigned long long)wides);
  putchar('\n');
  return 0;
}
