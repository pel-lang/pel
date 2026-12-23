#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 big;
extern u64 term_admit(u32 *hash, u64, u32 *store, u64, u32 *memo, u64,
                      u32 *stack, u64);
extern u64 term_derive(u32 *hash, u64, u32 *store, u64, u32 *memo, u64,
                       u32 *stack, u64);

enum {
  TVAR,
  TAPP,
  FUN,
  VAR,
  CONST,
  BOUND,
  APP,
  LAM,
  NIL,
  LIST,
  THM,
  DONE,
  CLEAR = 15,
  ENV,
  TARG,
  TYDEF,
  RECAST,
  MAPPED,
  COVER = 22,
  OCCURS
};

enum {
  REFL,
  ASSUME,
  TRANS,
  COMB,
  ABS,
  BETA,
  EQMP,
  DEDUCT,
  INST,
  CAST,
  DEFN,
  ABSREP,
  REPABS,
  ETA,
  SELECT,
  INJECT,
  ABSURD
};

enum {
  MEMO = 1 << 18,
  STACK = 1 << 22,
  NAMES = 1 << 20,
  SEALS = 1 << 26,
  SEEN = 1 << 20,
  WORDS = 4096
};

static const u32 NONE = UINT32_MAX;
static const u64 HASH = 1u << 28, NODES = 1u << 27;
static u32 *h, *a, *q, *s;
static const char *path = "";
static u64 line;

static void die(const char *why) {
  fflush(stdout);
  fprintf(stderr, "%s: line %llu: %s\n", path, (unsigned long long)line, why);
  exit(1);
}

static u32 at(u32 i, u32 k) { return a[(u64)i * 8 + k]; }

static u32 admit(u32 k, u32 x, u32 y, u32 z, u32 u, u32 v, u32 w, u32 d, u32 e,
                 u32 f) {
  s[2] = k;
  s[3] = x;
  s[4] = y;
  s[5] = z;
  s[6] = u;
  s[7] = v;
  s[8] = w;
  s[9] = d;
  s[10] = e;
  s[11] = f;
  u64 r = term_admit(h, HASH, a, NODES * 8, q, MEMO, s, STACK);
  if (r >= NONE)
    die(s[0] + 1 >= NODES ? "the store is full"
                          : "the kernel refuses this step");
  return (u32)r;
}

static u32 mk(u32 k, u32 x, u32 y, u32 z, u32 d, u32 e) {
  return admit(k, x, y, z, 0, 0, 0, d, e, 0);
}

static struct {
  u32 p, t, d;
} *derived;

static u32 derive(u32 m, u32 p, u32 t) {
  u32 i = (t * 2654435761u ^ p * 40503u ^ m << 29) >> 12;
  if (derived[i].d && derived[i].p == p && derived[i].t == t &&
      at(derived[i].d, 0) == DONE + m)
    return derived[i].d;
  s[2] = m;
  s[3] = p;
  s[4] = t;
  u64 r = term_derive(h, HASH, a, NODES * 8, q, MEMO, s, STACK);
  if (r >= NONE)
    die("the kernel cannot derive this term");
  derived[i].p = p;
  derived[i].t = t;
  derived[i].d = (u32)r;
  return (u32)r;
}

typedef struct {
  const char *p;
  u32 n;
} str;

static str *names;
static u32 name_count, *name_index;

static u32 intern(str t) {
  u32 x = 2166136261u;
  for (u32 i = 0; i < t.n; i++)
    x = (x ^ (unsigned char)t.p[i]) * 16777619u;
  for (x &= NAMES - 1; name_index[x]; x = (x + 1) & (NAMES - 1)) {
    str *o = names + name_index[x] - 1;
    if (o->n == t.n && !memcmp(o->p, t.p, t.n))
      return name_index[x] - 1;
  }
  if (name_count == NAMES / 2)
    die("too many names");
  names[name_count] = t;
  name_index[x] = ++name_count;
  return name_count - 1;
}

static u32 lit(const char *p) { return intern((str){p, (u32)strlen(p)}); }

struct entry {
  u32 known, x, y, type;
};
static struct entry consts[NAMES];

struct family {
  u32 known, z, x, arity;
};
static struct family kinds[NAMES];
static u32 named[NAMES];
static u32 *sealed;

typedef struct {
  u32 *p;
  u64 n, cap;
} vec;

static void push(vec *v, u32 x) {
  if (v->n == v->cap)
    v->p = realloc(v->p, 4 * (v->cap = v->cap ? 2 * v->cap : 1024));
  v->p[v->n++] = x;
}

static vec types, terms, thms;

static u32 nil, boolean, ind;

static u32 fun(u32 x, u32 y) { return mk(FUN, x, y, 0, 0, 0); }

static u32 app(u32 f, u32 x) {
  u32 t = at(f, 3);
  if (at(t, 0) != FUN)
    die("not a function");
  return mk(APP, f, x, at(t, 2), 0, 0);
}

static u32 lam(u32 ty, u32 body) {
  u32 d = at(body, 5) ? derive(2, at(ty, 1), body) : 0;
  return mk(LAM, at(ty, 1), body, ty, d, 0);
}

static struct {
  u32 var, type;
} bound_types[64];

static int instance(u32 p, u32 t, u32 *n) {
  u32 k = at(p, 0);
  if (k == TVAR) {
    for (u32 i = 0; i < *n; i++)
      if (bound_types[i].var == p)
        return bound_types[i].type == t;
    if (*n == 64)
      die("too many type variables");
    bound_types[*n].var = p;
    bound_types[(*n)++].type = t;
    return 1;
  }
  if (k == NIL)
    return p == t;
  if (at(t, 0) != k)
    return 0;
  if (k == TAPP)
    return at(p, 1) == at(t, 1) && at(p, 3) == at(t, 3) &&
           instance(at(p, 2), at(t, 2), n);
  return (k == TARG || k == FUN) && instance(at(p, 1), at(t, 1), n) &&
         instance(at(p, 2), at(t, 2), n);
}

static u32 constant(u32 name, u32 ty) {
  struct entry *e = consts + name;
  u32 n = 0;
  if (!e->known)
    die("unknown constant");
  if (!instance(e->type, ty, &n))
    die("the type of the constant is not an instance");
  return mk(CONST, e->x, e->y, ty, 0, 0);
}

static u32 *heads;

static u32 eqhead(u32 ty) {
  if (!heads[ty])
    heads[ty] = mk(CONST, 0, 0, fun(ty, fun(ty, boolean)), 0, 0);
  return heads[ty];
}

static u32 mkeq(u32 x, u32 y) { return app(app(eqhead(at(x, 3)), x), y); }

static u32 follow(u32 c, u32 y) { return app(at(c, 1), y); }

static void sides(u32 c, u32 *l, u32 *r) {
  if (at(c, 0) != APP || at(at(c, 1), 0) != APP)
    die("not an equation");
  *l = at(at(c, 1), 2);
  *r = at(c, 2);
}

static u32 cons(u32 x, u32 l) { return mk(LIST, x, l, 0, 0, 0); }

static u32 extend(u32 x, u32 l, u32 a, u32 b) {
  if (at(a, 0) != NIL && at(a, 1) == x && at(a, 2) == l)
    return a;
  if (at(b, 0) != NIL && at(b, 1) == x && at(b, 2) == l)
    return b;
  return cons(x, l);
}

static struct {
  u32 x, y, no, not, l;
} *joined;

static u32 merge(u32 x, u32 y, u32 no, u32 not) {
  while (at(x, 0) != NIL && at(x, 1) == no)
    x = at(x, 2);
  while (at(y, 0) != NIL && at(y, 1) == not)
    y = at(y, 2);
  if (x == y && no == NONE && not == NONE)
    return x;
  if (at(x, 0) == NIL && not == NONE)
    return y;
  if (at(y, 0) == NIL && no == NONE)
    return x;
  if (at(x, 0) == NIL && at(y, 0) == NIL)
    return nil;
  if (at(y, 0) == NIL || (at(x, 0) != NIL && at(x, 1) < at(y, 1)))
    return extend(at(x, 1), merge(at(x, 2), y, no, not), x, y);
  if (at(x, 0) == NIL || at(y, 1) < at(x, 1))
    return extend(at(y, 1), merge(x, at(y, 2), no, not), x, y);
  return extend(at(x, 1), merge(at(x, 2), at(y, 2), no, not), x, y);
}

static u32 join(u32 x, u32 y, u32 no, u32 not) {
  if (x == nil && y == nil)
    return nil;
  if (x == y && no == NONE && not == NONE)
    return x;
  u32 i = ((x * 2654435761u + y) * 2654435761u ^ no * 40503u ^ not * 97u) >> 12;
  if (joined[i].l && joined[i].x == x && joined[i].y == y &&
      joined[i].no == no && joined[i].not == not)
    return joined[i].l;
  u32 l = merge(x, y, no, not);
  joined[i].x = x;
  joined[i].y = y;
  joined[i].no = no;
  joined[i].not = not;
  joined[i].l = l;
  return l;
}

static u32 thm(u32 hyps, u32 c, u32 u, u32 v, u32 w, u32 d, u32 e, u32 f) {
  return admit(THM, hyps, c, 0, u, v, w, d, e, f);
}

static u32 clear(u32 x, u32 l) {
  if (at(l, 0) == NIL)
    return mk(CLEAR, x, l, 0, 0, 0);
  u32 t = clear(x, at(l, 2)), d = derive(0, x, at(l, 1));
  return mk(CLEAR, x, l, 0, d, t);
}

static struct {
  u32 e, t, r, d;
} *seen;

static u32 recast(u32 e, u32 t, u32 *r) {
  u32 i = (t * 2654435761u ^ e * 40503u) >> 12;
  if (seen[i].e == e && seen[i].t == t) {
    *r = seen[i].r;
    return seen[i].d;
  }
  u32 k = at(t, 0), d = 0, f = 0, x, y, z;
  if (k == TVAR) {
    *r = t;
    for (u32 l = e; at(l, 0) != NIL; l = at(l, 2 + 1))
      if (at(l, 1) == t) {
        *r = at(l, 2);
        break;
      }
  } else if (k == NIL)
    *r = t;
  else if (k == TAPP) {
    d = recast(e, at(t, 2), &y);
    *r = mk(TAPP, at(t, 1), y, at(t, 3), 0, 0);
  } else if (k == LAM) {
    d = recast(e, at(t, 3), &z);
    f = recast(e, at(t, 2), &y);
    *r = lam(z, y);
  } else if (k == TARG || k == FUN) {
    d = recast(e, at(t, 1), &x);
    f = recast(e, at(t, 2), &y);
    *r = mk(k, x, y, 0, 0, 0);
  } else if (k == APP) {
    d = recast(e, at(t, 1), &x);
    f = recast(e, at(t, 2), &y);
    *r = app(x, y);
  } else {
    d = recast(e, at(t, 3), &z);
    *r = mk(k, at(t, 1), at(t, 2), z, 0, 0);
  }
  d = mk(RECAST, e, t, *r, d, f);
  seen[i].e = e;
  seen[i].t = t;
  seen[i].r = *r;
  seen[i].d = d;
  return d;
}

static u32 move(u32 m, u32 e, u32 t, u32 *r) {
  if (m == 4)
    return recast(e, t, r);
  u32 d = derive(3, e, t);
  *r = at(d, 3);
  return d;
}

static int by_id(const void *x, const void *y) {
  u32 a_ = *(const u32 *)x, b_ = *(const u32 *)y;
  return (a_ > b_) - (a_ < b_);
}

static vec images;

static u32 image_list(u32 m, u32 e, u32 l) {
  u32 out = nil, r;
  images.n = 0;
  for (; at(l, 0) != NIL; l = at(l, 2)) {
    move(m, e, at(l, 1), &r);
    push(&images, r);
  }
  if (images.n > 1)
    qsort(images.p, images.n, 4, by_id);
  for (u64 i = images.n; i--;)
    if (i + 1 == images.n || images.p[i] != images.p[i + 1])
      out = cons(images.p[i], out);
  return out;
}

static u32 mapping(u32 m, u32 e, u32 l, u32 to) {
  if (at(l, 0) == NIL)
    return 0;
  u32 f = mapping(m, e, at(l, 2), to), r, d = move(m, e, at(l, 1), &r);
  return mk(MAPPED + m - 3, e, l, to, d, f);
}

static u32 moved(u32 m, u32 e, u32 t) {
  u32 c, d = move(m, e, at(t, 2), &c), l = at(t, 1), to = image_list(m, e, l);
  return thm(to, c, m == 3 ? INST : CAST, t, e, d, mapping(m, e, l, to), 0);
}

static u32 occurs(u32 t, u32 g) {
  if (t == g)
    return mk(OCCURS, t, g, 0, 0, 0);
  u32 k = at(g, 0), d;
  if (k == TAPP) {
    if (!(d = occurs(t, at(g, 2))))
      return 0;
  } else if (k == TARG || k == FUN) {
    if (!(d = occurs(t, at(g, 1))) && !(d = occurs(t, at(g, 2))))
      return 0;
  } else
    return 0;
  return mk(OCCURS, t, g, 0, d, 0);
}

static vec covered;
static u32 covered_by = NONE;

static u32 cover(u32 t, u32 g) {
  u32 k = at(t, 0), d = 0, f = 0;
  if (covered_by != g) {
    covered.n = 0;
    covered_by = g;
  }
  for (u64 i = 0; i < covered.n; i += 2)
    if (covered.p[i] == t)
      return covered.p[i + 1];
  if (k == TVAR) {
    d = occurs(t, g);
    if (!d)
      die("hidden type variable");
  } else if (k == NIL) {
  } else if (k == TAPP)
    d = cover(at(t, 2), g);
  else if (k == LAM) {
    d = cover(at(t, 3), g);
    f = cover(at(t, 2), g);
  } else if (k == TARG || k == FUN || k == APP) {
    d = cover(at(t, 1), g);
    f = cover(at(t, 2), g);
  } else
    d = cover(at(t, 3), g);
  d = mk(COVER, t, g, 0, d, f);
  push(&covered, t);
  push(&covered, d);
  return d;
}

static vec tvs;

static void tvars(u32 t) {
  u32 k = at(t, 0);
  for (u64 i = 0; i < covered.n; i++)
    if (covered.p[i] == t)
      return;
  push(&covered, t);
  if (k == TVAR)
    push(&tvs, t);
  else if (k == NIL) {
  } else if (k == TAPP)
    tvars(at(t, 2));
  else if (k == LAM) {
    tvars(at(t, 3));
    tvars(at(t, 2));
  } else if (k == TARG || k == FUN || k == APP) {
    tvars(at(t, 1));
    tvars(at(t, 2));
  } else
    tvars(at(t, 3));
}

static int by_name(const void *x, const void *y) {
  str *p = names + at(*(const u32 *)x, 1), *o = names + at(*(const u32 *)y, 1);
  int c = memcmp(p->p, o->p, p->n < o->n ? p->n : o->n);
  return c ? c : (int)p->n - (int)o->n;
}

static void define(u32 name, u32 t) {
  if (consts[name].known && consts[name].y == 1 && consts[name].x == t)
    return;
  if (consts[name].known)
    die("the constant already exists");
  if (at(t, 5) || at(t, 6))
    die("the definition is not closed");
  cover(t, at(t, 3));
  consts[name] = (struct entry){1, t, 1, at(t, 3)};
}

static u32 defined(u32 name) {
  struct entry *e = consts + name;
  if (!e->known || e->y != 1)
    die("unknown definition");
  u32 c = mkeq(constant(name, e->type), e->x);
  return thm(nil, c, DEFN, 0, 0, cover(e->x, at(e->x, 3)), 0, 0);
}

static void newtype(u32 name, u32 ab, u32 rep, u32 th) {
  u32 c = at(th, 2), p = at(c, 1), old = at(at(c, 2), 3), chain = nil;
  if (kinds[name].known)
    die("the type already exists");
  if (ab == rep || consts[ab].known || consts[rep].known)
    die("a constant already exists");
  if (at(c, 0) != APP)
    die("expected a predicate and a witness");
  covered.n = 0;
  covered_by = NONE;
  tvs.n = 0;
  tvars(p);
  qsort(tvs.p, tvs.n, 4, by_name);
  covered.n = 0;
  for (u64 i = tvs.n; i--;)
    chain = mk(TARG, tvs.p[i], chain, 0, 0, 0);
  u32 y = mk(TYDEF, th, chain, name, cover(p, chain), 0);
  kinds[name] = (struct family){1, 1, y, (u32)tvs.n};
  u32 new = mk(TAPP, y, chain, 1, 0, 0);
  consts[ab] = (struct entry){1, y, 2, fun(old, new)};
  consts[rep] = (struct entry){1, y, 3, fun(new, old)};
}

static u32 typedefs(u32 name, int second) {
  if (!kinds[name].known || kinds[name].z != 1)
    die("unknown type definition");
  u32 y = kinds[name].x, chain = at(y, 2), c = at(at(y, 1), 2), p = at(c, 1),
      old = at(at(c, 2), 3);
  u32 new = mk(TAPP, y, chain, 1, 0, 0);
  u32 ab = mk(CONST, y, 2, fun(old, new), 0, 0),
      rep = mk(CONST, y, 3, fun(new, old), 0, 0);
  if (second) {
    u32 r = mk(VAR, lit("r"), 0, old, 0, 0);
    return thm(nil, mkeq(app(p, r), mkeq(app(rep, app(ab, r)), r)), REPABS, 0,
               0, 0, 0, 0);
  }
  u32 v = mk(VAR, lit("a"), 0, new, 0, 0);
  return thm(nil, mkeq(app(ab, app(rep, v)), v), ABSREP, 0, 0, 0, 0, 0);
}

static str args[WORDS];
static u32 words;

static u32 number(u32 i) {
  if (i >= words)
    die("missing argument");
  u64 x = 0;
  for (u32 j = 0; j < args[i].n; j++) {
    unsigned c = args[i].p[j] - '0';
    if (c > 9)
      die("not a number");
    x = x * 10 + c;
    if (x >= NONE)
      die("too large");
  }
  return (u32)x;
}

static u32 pick(vec *v, u32 i) {
  u32 x = number(i);
  if (x >= v->n)
    die("unknown reference");
  return v->p[x];
}

static int is(u32 i, const char *t) {
  return args[i].n == strlen(t) && !memcmp(args[i].p, t, args[i].n);
}

static u64 steps, theorems;

static u32 name(u32 i) {
  if (i >= words)
    die("missing argument");
  return intern(args[i]);
}

static u32 lemma(const char *t) {
  u32 i = named[lit(t)];
  if (!i)
    die("load logic.trace first");
  return i - 1;
}

enum {
  R_suc_0,
  R_suc_b0,
  R_suc_b1,
  R_b0_0,
  R_add_0l,
  R_add_0r,
  R_add_00,
  R_add_01,
  R_add_10,
  R_add_11,
  R_mult_0l,
  R_mult_00,
  R_mult_11,
  R_lt_true,
  R_lt_false,
  R_le_true,
  R_le_false,
  R_eq_lt,
  R_eq_gt,
  R_eq_refl,
  R_diff,
  R_div,
  R_mod,
  R_cond_t,
  R_cond_f,
  R_and_t,
  R_and_f,
  R_or_t,
  R_or_f,
  R_not_t,
  R_not_f,
  RULES
};

static const char *rule_text[RULES] = {
    "(= (SUC 0) (BIT1 0))",
    "(= (SUC (BIT0 n)) (BIT1 n))",
    "(= (SUC (BIT1 n)) (BIT0 (SUC n)))",
    "(= (BIT0 0) 0)",
    "(= (+ 0 n) n)",
    "(= (+ n 0) n)",
    "(= (+ (BIT0 m) (BIT0 n)) (BIT0 (+ m n)))",
    "(= (+ (BIT0 m) (BIT1 n)) (BIT1 (+ m n)))",
    "(= (+ (BIT1 m) (BIT0 n)) (BIT1 (+ m n)))",
    "(= (+ (BIT1 m) (BIT1 n)) (BIT0 (SUC (+ m n))))",
    "(= (* 0 n) 0)",
    "(= (* (BIT0 m) n) (BIT0 (* m n)))",
    "(= (* (BIT1 m) n) (+ n (BIT0 (* m n))))",
    "(==> (= (+ a (SUC d)) b) (= (< a b) T))",
    "(==> (= (+ b d) a) (= (< a b) F))",
    "(==> (= (+ a d) b) (= (<= a b) T))",
    "(==> (= (+ b (SUC d)) a) (= (<= a b) F))",
    "(==> (= (+ a (SUC d)) b) (= (= a b) F))",
    "(==> (= (+ b (SUC d)) a) (= (= a b) F))",
    "(= (= n n) T)",
    "(==> (= (+ b d) a) (= (DIFF a b) d))",
    "(==> (= (+ (* q b) r) a) (==> (< r b) (= (DIV a b) q)))",
    "(==> (= (+ (* q b) r) a) (==> (< r b) (= (MOD a b) r)))",
    "(= (COND T a:a b:a) a:a)",
    "(= (COND F a:a b:a) b:a)",
    "(= (/\\ T p:b) p:b)",
    "(= (/\\ F p:b) F)",
    "(= (\\/ T p:b) T)",
    "(= (\\/ F p:b) p:b)",
    "(= (~ T) F)",
    "(= (~ F) T)"};
static u32 rule_term[RULES], rule_thm[RULES], ready, number_type, tyvar;
static u32 zero, bit0, bit1, suc, plus, times, less, atmost, equals, diff,
    divide, modulo, yes, no, conj, disj, negate, implies, truth, detach;

static u32 ruled(u32 r) {
  if (!rule_thm[r])
    die("COMPUTE: missing characteristic theorem");
  return rule_thm[r] - 1;
}

static u32 sym_var(const char *n, u32 ty) {
  return mk(VAR, lit(n), 0, ty, 0, 0);
}

static u32 make(const char *n, u32 ty) {
  u32 i = lit(n);
  return consts[i].known ? constant(i, ty) : 0;
}

static const char *cursor;

static u32 read_atom(u32 first) {
  const char *b = cursor;
  while (*cursor && *cursor != ' ' && *cursor != ')')
    cursor++;
  u32 n = (u32)(cursor - b);
  char w[16];
  memcpy(w, b, n);
  w[n] = 0;
  char *c = strchr(w, ':');
  if (c) {
    *c = 0;
    return sym_var(w, c[1] == 'b' ? boolean : tyvar);
  }
#define W(t, v)                                                                \
  if (!strcmp(w, t))                                                           \
    return v;
  if (!strcmp(w, "="))
    return eqhead(first);
  W("0", zero)
  W("T", yes)
  W("F", no)
  W("SUC", suc) W("BIT0", bit0) W("BIT1", bit1) W("<", less) W("<=", atmost)
      W("~", negate) W("+", plus) W("*", times) W("DIFF", diff) W("DIV", divide)
          W("MOD", modulo) W("/\\", conj) W("\\/", disj)
              W("==>", implies) if (!strcmp(w, "COND")) return make(
                  "COND", fun(boolean, fun(tyvar, fun(tyvar, tyvar))));
  return sym_var(w, number_type);
}

static u32 read_term(void) {
  if (*cursor != '(')
    return read_atom(0);
  cursor++;
  const char *head = cursor;
  while (*cursor != ' ')
    cursor++;
  u32 xs[4], n = 0;
  while (*cursor == ' ') {
    cursor++;
    if (!(xs[n++] = read_term()))
      return 0;
  }
  const char *back = ++cursor;
  cursor = head;
  u32 f = read_atom(at(xs[0], 3));
  cursor = back;
  if (!f)
    return 0;
  for (u32 i = 0; i < n; i++)
    f = app(f, xs[i]);
  return f;
}

static void prepare(void) {
  if (ready)
    return;
  struct family *k = kinds + lit("num");
  if (!k->known)
    die("no numbers");
  number_type = mk(TAPP, k->x, nil, k->z, 0, 0);
  tyvar = mk(TVAR, lit("'a"), 0, 0, 0, 0);
  u32 one = fun(number_type, number_type), two = fun(number_type, one),
      test = fun(number_type, fun(number_type, boolean));
  u32 b1 = fun(boolean, boolean), b2 = fun(boolean, b1);
  zero = make("0", number_type);
  bit0 = make("BIT0", one);
  bit1 = make("BIT1", one);
  suc = make("SUC", one);
  plus = make("+", two);
  times = make("*", two);
  diff = make("DIFF", two);
  divide = make("DIV", two);
  modulo = make("MOD", two);
  less = make("<", test);
  atmost = make("<=", test);
  equals = eqhead(number_type);
  yes = make("T", boolean);
  no = make("F", boolean);
  conj = make("/\\", b2);
  disj = make("\\/", b2);
  negate = make("~", b1);
  implies = make("==>", b2);
  for (u32 i = 0; i < RULES; i++) {
    cursor = rule_text[i];
    rule_term[i] = read_term();
  }
  truth = lemma("%truth");
  detach = lemma("%detach");
  ready = modulo && diff;
}

static void grant(u32 t) {
  if (at(t, 1) != nil)
    die("COMPUTE: hypotheses");
  for (u32 i = 0; i < RULES; i++)
    if (rule_term[i] == at(t, 2)) {
      rule_thm[i] = t + 1;
      return;
    }
  die("COMPUTE: not a characteristic theorem");
}

static u32 *result, *result_at, *code, *code_at, epoch = 1;

static u32 right(u32 t) { return at(at(t, 2), 2); }

static u32 left(u32 t) { return at(at(at(t, 2), 1), 2); }

static u32 refl(u32 t) { return thm(nil, mkeq(t, t), REFL, 0, 0, 0, 0, 0); }

static u32 chain(u32 x, u32 y) {
  return !x   ? y
         : !y ? x
              : thm(nil, follow(at(x, 2), right(y)), TRANS, x, y, 0, 0, 0);
}

static u32 both(u32 f, u32 ft, u32 x, u32 xt) {
  if (!ft && !xt)
    return 0;
  if (!ft)
    ft = refl(f);
  if (!xt)
    xt = refl(x);
  return thm(nil, mkeq(app(left(ft), left(xt)), app(right(ft), right(xt))),
             COMB, ft, xt, 0, 0, 0);
}

static u32 turn(u32 e, u32 t) {
  return thm(nil, right(e), EQMP, e, t, 0, 0, 0);
}

static u32 put(const char *n, u32 v, u32 e) {
  return mk(ENV, sym_var(n, at(v, 3)), v, e, 0, 0);
}

static u32 with(u32 t, u32 e) { return moved(3, e, t); }

static u32 num1(u32 r, const char *n, u32 v) {
  return with(ruled(r), put(n, v, nil));
}

static u32 num2(u32 r, const char *n, u32 v, const char *m, u32 w) {
  return with(ruled(r), put(n, v, put(m, w, nil)));
}

static u32 num3(u32 r, u32 x, u32 y, u32 z) {
  return with(ruled(r), put("a", x, put("b", y, put("d", z, nil))));
}

static u32 mp(u32 t, u32 e) {
  u32 c = at(at(t, 2), 2),
      l = both(at(at(at(t, 2), 1), 1), 0, at(at(at(t, 2), 1), 2), e);
  return turn(with(detach, put("q", c, nil)),
              turn(both(at(at(t, 2), 1), l, c, 0), t));
}

static u32 eqt(u32 t) {
  return thm(nil, mkeq(at(t, 2), yes), DEDUCT, t, truth, 0, 0, 0);
}

static u32 save(u32 t, u32 r, u32 e) {
  result[t] = r;
  result_at[t] = e;
  return r;
}

static int is_number(u32 t, big *v) {
  big x = 0;
  int i = 0;
  while (at(t, 0) == APP) {
    u32 f = at(t, 1);
    if (f == bit1) {
      if (i < 128)
        x |= (big)1 << i;
    } else if (f != bit0)
      return 0;
    i++;
    t = at(t, 2);
  }
  if (t != zero)
    return 0;
  *v = x;
  return 1;
}

static u32 numeral(big v) {
  u32 t = zero;
  int i = 127;
  while (i >= 0 && !(v >> i & 1))
    i--;
  for (; i >= 0; i--)
    t = app(v >> i & 1 ? bit1 : bit0, t);
  return t;
}

static u32 do_suc(u32 n) {
  u32 t = app(suc, n);
  if (result_at[t] == NONE)
    return result[t];
  u32 r;
  if (n == zero)
    r = ruled(R_suc_0);
  else if (at(n, 1) == bit0)
    r = num1(R_suc_b0, "n", at(n, 2));
  else
    r = chain(num1(R_suc_b1, "n", at(n, 2)),
              both(bit0, 0, 0, do_suc(at(n, 2))));
  return save(t, r, NONE);
}

static u32 do_add(u32 x, u32 y) {
  u32 t = app(app(plus, x), y), r;
  if (result_at[t] == NONE)
    return result[t];
  if (x == zero)
    r = num1(R_add_0l, "n", y);
  else if (y == zero)
    r = num1(R_add_0r, "n", x);
  else {
    u32 i = at(x, 1) == bit1, j = at(y, 1) == bit1, m = at(x, 2), n = at(y, 2),
        s = do_add(m, n);
    if (i && j)
      s = chain(both(suc, 0, 0, s), do_suc(right(s)));
    r = chain(num2(R_add_00 + 2 * i + j, "m", m, "n", n),
              both(i ^ j ? bit1 : bit0, 0, 0, s));
  }
  return save(t, r, NONE);
}

static u32 do_mul(u32 x, u32 y) {
  u32 t = app(app(times, x), y), r;
  if (result_at[t] == NONE)
    return result[t];
  if (x == zero)
    r = num1(R_mult_0l, "n", y);
  else {
    u32 p = do_mul(at(x, 2), y), d = both(bit0, 0, 0, p);
    if (right(p) == zero)
      d = chain(d, ruled(R_b0_0));
    if (at(x, 1) == bit0)
      r = chain(num2(R_mult_00, "m", at(x, 2), "n", y), d);
    else {
      r = chain(num2(R_mult_11, "m", at(x, 2), "n", y),
                both(app(plus, y), 0, 0, d));
      r = chain(r, do_add(y, right(d)));
    }
  }
  return save(t, r, NONE);
}

static u32 gap(u32 x, big d) {
  u32 n = numeral(d), s = do_suc(n);
  return chain(both(app(plus, x), 0, 0, s), do_add(x, right(s)));
}

static u32 do_test(u32 op, u32 x, u32 y) {
  u32 t = app(app(op, x), y), r, p;
  if (result_at[t] == NONE)
    return result[t];
  big a_, b_;
  if (!is_number(x, &a_) || !is_number(y, &b_))
    die("COMPUTE: expected numbers");
  if (op == less) {
    if (a_ < b_) {
      p = gap(x, b_ - a_ - 1);
      r = num3(R_lt_true, x, y, numeral(b_ - a_ - 1));
    } else {
      p = do_add(y, numeral(a_ - b_));
      r = num3(R_lt_false, x, y, numeral(a_ - b_));
    }
  } else if (op == atmost) {
    if (a_ <= b_) {
      p = do_add(x, numeral(b_ - a_));
      r = num3(R_le_true, x, y, numeral(b_ - a_));
    } else {
      p = gap(y, a_ - b_ - 1);
      r = num3(R_le_false, x, y, numeral(a_ - b_ - 1));
    }
  } else if (a_ == b_)
    return save(t, num1(R_eq_refl, "n", x), NONE);
  else if (a_ < b_) {
    p = gap(x, b_ - a_ - 1);
    r = num3(R_eq_lt, x, y, numeral(b_ - a_ - 1));
  } else {
    p = gap(y, a_ - b_ - 1);
    r = num3(R_eq_gt, x, y, numeral(a_ - b_ - 1));
  }
  return save(t, mp(r, eqt(p)), NONE);
}

static u32 do_less(u32 op, u32 x, u32 y) {
  u32 t = app(app(op, x), y), r;
  if (result_at[t] == NONE)
    return result[t];
  big a_, b_;
  if (!is_number(x, &a_) || !is_number(y, &b_))
    die("COMPUTE: expected numbers");
  if (op == diff) {
    if (a_ < b_)
      die("COMPUTE: DIFF below zero");
    r = mp(num3(R_diff, x, y, numeral(a_ - b_)),
           eqt(do_add(y, numeral(a_ - b_))));
  } else {
    if (!b_)
      die("COMPUTE: division by zero");
    u32 u = numeral(a_ / b_), v = numeral(a_ % b_), p = do_mul(u, y);
    p = chain(both(app(plus, right(p)), both(plus, 0, 0, p), v, 0),
              do_add(right(p), v));
    u32 e = put("a", x, put("b", y, put("q", u, put("r", v, nil))));
    r = mp(mp(with(ruled(op == divide ? R_div : R_mod), e), eqt(p)),
           do_test(less, v, y));
  }
  return save(t, r, NONE);
}

static u32 value(u32 t, u32 r) { return r ? right(r) : t; }

static u32 at_type(u32 r, u32 ty) {
  return moved(4, mk(ENV, tyvar, ty, nil, 0, 0), ruled(r));
}

static u32 eval(u32 t) {
  if (result_at[t] == epoch || result_at[t] == NONE)
    return result[t];
  big v;
  u32 xs[64], n = 0, f = t, r;
  if (t == yes || t == no || is_number(t, &v))
    return save(t, 0, NONE);
  for (; at(f, 0) == APP; f = at(f, 1)) {
    if (n == 64)
      die("COMPUTE: too many arguments");
    xs[n++] = at(f, 2);
  }
  for (u32 i = 0; i < n / 2; i++) {
    u32 x = xs[i];
    xs[i] = xs[n - 1 - i];
    xs[n - 1 - i] = x;
  }
  if (at(f, 0) != CONST)
    die("COMPUTE: not a constant");
  struct entry *cond = consts + lit("COND");
  if (n == 3 && at(f, 1) == cond->x && at(f, 2) == cond->y) {
    r = both(app(app(f, xs[0]), xs[1]),
             both(app(f, xs[0]), both(f, 0, xs[0], eval(xs[0])), xs[1], 0),
             xs[2], 0);
    u32 c = at(at(at(value(t, r), 1), 1), 2),
        i = c == yes  ? R_cond_t
            : c == no ? R_cond_f
                      : (die("COMPUTE: truth"), 0);
    r = chain(r, with(at_type(i, at(xs[1], 3)),
                      put("a", xs[1], put("b", xs[2], nil))));
    return save(t, chain(r, eval(right(r))), epoch);
  }
  if (n == 2 && (f == conj || f == disj)) {
    r = both(app(f, xs[0]), both(f, 0, xs[0], eval(xs[0])), xs[1], 0);
    u32 c = at(at(value(t, r), 1), 2),
        i = (f == conj ? R_and_t : R_or_t) + (c != yes);
    if (c != yes && c != no)
      die("COMPUTE: truth");
    r = chain(r, num1(i, "p", xs[1]));
    return save(t, chain(r, eval(right(r))), epoch);
  }
  if (code_at[f] == epoch && !n) {
    r = code[f] - 1;
    return save(t, chain(r, eval(right(r))), epoch);
  }
  u32 g = f;
  r = 0;
  for (u32 i = 0; i < n; i++) {
    u32 e = eval(xs[i]);
    r = both(g, r, xs[i], e);
    g = app(g, xs[i]);
    xs[i] = value(xs[i], e);
  }
  if (n == 1 && f == suc)
    return save(t, chain(r, do_suc(xs[0])), epoch);
  if (n == 1 && f == negate)
    return save(t, chain(r, ruled(xs[0] == yes ? R_not_t : R_not_f)), epoch);
  if (n == 2) {
    u32 e = f == plus                                 ? do_add(xs[0], xs[1])
            : f == times                              ? do_mul(xs[0], xs[1])
            : f == less || f == atmost || f == equals ? do_test(f, xs[0], xs[1])
            : f == diff || f == divide || f == modulo ? do_less(f, xs[0], xs[1])
                                                      : 0;
    if (e)
      return save(t, chain(r, e), epoch);
  }
  if (code_at[f] != epoch)
    return save(t, r, epoch);
  u32 k = code[f] - 1, e = nil, l = left(k);
  for (u32 i = n; i-- > 0; l = at(l, 1))
    e = mk(ENV, at(l, 2), xs[i], e, 0, 0);
  r = chain(r, with(k, e));
  return save(t, chain(r, eval(right(r))), epoch);
}

static vec last;

static u32 compute(void) {
  u32 i = 2, same = 1;
  prepare();
  vec now_ = {0};
  for (u32 n = number(i++); n--;) {
    u32 t = pick(&thms, i++);
    grant(t);
  }
  for (u32 n = number(i++); n--;)
    push(&now_, pick(&thms, i++));
  if (last.n != now_.n || memcmp(last.p, now_.p, 4 * now_.n))
    same = 0;
  if (!same) {
    epoch++;
    free(last.p);
    last = now_;
    for (u64 j = 0; j < now_.n; j++) {
      u32 f = left(now_.p[j]);
      while (at(f, 0) == APP)
        f = at(f, 1);
      code[f] = now_.p[j] + 1;
      code_at[f] = epoch;
    }
  } else
    free(now_.p);
  u32 t = pick(&terms, 1), r = eval(t);
  return r ? r : refl(t);
}

static int basic;

static u32 basics(void) {
  u32 l, r, x, v;
  if (is(0, "SELECT")) {
    v = pick(&thms, 1);
    x = at(at(v, 2), 1);
    u32 ty = at(x, 3);
    return thm(at(v, 1),
               app(x, app(mk(CONST, 1, 0, fun(ty, at(ty, 1)), 0, 0), x)),
               SELECT, v, 0, 0, 0, 0);
  }
  if (is(0, "INJECT")) {
    v = pick(&thms, 1);
    sides(at(v, 2), &l, &r);
    return thm(at(v, 1), mkeq(at(l, 2), at(r, 2)), INJECT, v, 0, 0, 0, 0);
  }
  if (is(0, "ABSURD")) {
    v = pick(&thms, 1);
    return thm(at(v, 1), pick(&terms, 2), ABSURD, v, 0, 0, 0, 0);
  }
  if (is(0, "ETA")) {
    x = pick(&terms, 1);
    return thm(nil, mkeq(x, at(at(x, 2), 1)), ETA, 0, 0, 0, 0, 0);
  }
  die("unknown rule");
  return 0;
}

static u32 step(void) {
  u32 l, r, x, y, d, e, f, v, w;
  if (is(0, "TRANS")) {
    v = pick(&thms, 1);
    w = pick(&thms, 2);
    sides(at(v, 2), &l, &x);
    sides(at(w, 2), &y, &r);
    return thm(join(at(v, 1), at(w, 1), NONE, NONE), follow(at(v, 2), r), TRANS,
               v, w, 0, 0, 0);
  }
  if (is(0, "COMB")) {
    v = pick(&thms, 1);
    w = pick(&thms, 2);
    sides(at(v, 2), &l, &r);
    sides(at(w, 2), &x, &y);
    u32 lx = app(l, x), ry = app(r, y);
    return thm(join(at(v, 1), at(w, 1), NONE, NONE), mkeq(lx, ry), COMB, v, w,
               0, 0, 0);
  }
  if (is(0, "EQMP")) {
    v = pick(&thms, 1);
    w = pick(&thms, 2);
    sides(at(v, 2), &l, &r);
    return thm(join(at(v, 1), at(w, 1), NONE, NONE), r, EQMP, v, w, 0, 0, 0);
  }
  if (is(0, "DEDUCT")) {
    v = pick(&thms, 1);
    w = pick(&thms, 2);
    return thm(join(at(v, 1), at(w, 1), at(w, 2), at(v, 2)),
               mkeq(at(v, 2), at(w, 2)), DEDUCT, v, w, 0, 0, 0);
  }
  if (is(0, "REFL")) {
    x = pick(&terms, 1);
    return thm(nil, mkeq(x, x), REFL, 0, 0, 0, 0, 0);
  }
  if (is(0, "ASSUME")) {
    x = pick(&terms, 1);
    return thm(cons(x, nil), x, ASSUME, 0, 0, 0, 0, 0);
  }
  if (is(0, "BETA")) {
    x = pick(&terms, 1);
    if (at(x, 0) != APP || at(at(x, 1), 0) != LAM)
      die("expected a redex");
    d = derive(1, at(x, 2), at(at(x, 1), 2));
    return thm(nil, mkeq(x, at(d, 3)), BETA, 0, 0, d, 0, 0);
  }
  if (is(0, "ABS")) {
    x = pick(&terms, 1);
    w = pick(&thms, 2);
    sides(at(w, 2), &l, &r);
    d = derive(0, x, l);
    e = derive(0, x, r);
    f = clear(x, at(w, 1));
    u32 ty = fun(at(x, 3), at(l, 3));
    return thm(at(w, 1), mkeq(lam(ty, at(d, 3)), lam(ty, at(e, 3))), ABS, x, w,
               d, e, f);
  }
  if (is(0, "INST")) {
    v = pick(&thms, 1);
    e = nil;
    for (u32 i = words - 2; i >= 2; i -= 2)
      e = mk(ENV, pick(&terms, i), pick(&terms, i + 1), e, 0, 0);
    return moved(3, e, v);
  }
  if (is(0, "INSTTYPE")) {
    v = pick(&thms, 1);
    e = nil;
    for (u32 i = words - 2; i >= 2; i -= 2)
      e = mk(ENV, mk(TVAR, name(i), 0, 0, 0, 0), pick(&types, i + 1), e, 0, 0);
    return moved(4, e, v);
  }
  if (is(0, "SEALED")) {
    x = number(1);
    if (x >= SEALS || !sealed[x])
      die("unknown seal");
    return sealed[x] - 1;
  }
  if (is(0, "NAMED")) {
    x = name(1);
    if (!named[x])
      die("unknown name");
    return named[x] - 1;
  }
  if (is(0, "DEF"))
    return defined(name(1));
  if (is(0, "ABSREP"))
    return typedefs(name(1), 0);
  if (is(0, "REPABS"))
    return typedefs(name(1), 1);
  if (is(0, "AXIOM")) {
    const char *known[] = {"select", "infinity", "eta"},
               *own[] = {"%select", "%infinity", "%eta"};
    for (int i = 0; i < 3; i++)
      if (words == 2 && is(1, known[i]))
        return lemma(own[i]);
    die("unknown axiom");
  }
  if (is(0, "COMPUTE"))
    return compute();
  if (basic)
    return basics();
  die("unknown rule");
  return 0;
}

static void run(const char *p, const char *end) {
  while (p < end) {
    line++;
    words = 0;
    while (p < end && *p != '\n') {
      if (*p == ' ') {
        p++;
        continue;
      }
      const char *b = p;
      while (p < end && *p != ' ' && *p != '\n')
        p++;
      if (words == WORDS)
        die("too many words");
      args[words++] = (str){b, (u32)(p - b)};
    }
    if (p == end)
      die("the last line has no newline");
    p++;
    if (!words)
      die("empty line");
    if (args[0].n == 1) {
      char c = *args[0].p;
      if (c == 'a')
        push(&terms, app(pick(&terms, 1), pick(&terms, 2)));
      else if (c == 'l')
        push(&terms, lam(pick(&types, 1), pick(&terms, 2)));
      else if (c == 'v')
        push(&terms, mk(VAR, name(1), 0, pick(&types, 2), 0, 0));
      else if (c == 'c')
        push(&terms, constant(name(1), pick(&types, 2)));
      else if (c == 'b')
        push(&terms, mk(BOUND, number(1), 0, pick(&types, 2), 0, 0));
      else
        die("unknown line");
    } else if (is(0, "tv"))
      push(&types, mk(TVAR, name(1), 0, 0, 0, 0));
    else if (is(0, "ta")) {
      u32 n = name(1);
      if (is(1, "fun"))
        push(&types, fun(pick(&types, 2), pick(&types, 3)));
      else {
        if (!kinds[n].known || kinds[n].arity != words - 2)
          die("bad type");
        u32 l = nil;
        for (u32 i = words; i-- > 2;)
          l = mk(TARG, pick(&types, i), l, 0, 0, 0);
        push(&types, mk(TAPP, kinds[n].x, l, kinds[n].z, 0, 0));
      }
    } else if (is(0, "begin"))
      types.n = terms.n = thms.n = 0;
    else if (is(0, "seal")) {
      u32 x = number(1);
      if (x >= SEALS || sealed[x])
        die("bad seal");
      sealed[x] = pick(&thms, 2) + 1;
    } else if (is(0, "define"))
      define(name(1), pick(&terms, 2));
    else if (is(0, "deftype"))
      newtype(name(1), name(2), name(3), pick(&thms, 4));
    else if (is(0, "theorem") || is(0, "lemma")) {
      u32 t = pick(&thms, 2);
      u32 c = pick(&terms, 3), n = name(1);
      if (at(t, 0) != THM || at(t, 2) != c)
        die("the statement differs");
      if (at(t, 1) != nil)
        die("the theorem has hypotheses");
      if (at(c, 6) && !basic)
        die("the theorem has free variables");
      if (is(0, "lemma") && named[n])
        die("the name is already proved");
      if (is(0, "lemma"))
        named[n] = t + 1;
      theorems++;
    } else {
      push(&thms, step());
      steps++;
    }
  }
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static void *zeros(u64 n) {
  void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    exit(1);
  }
  return p;
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s logic.trace FILE.holproof...\n", argv[0]);
    return 2;
  }
  h = zeros(HASH * 4);
  a = zeros(NODES * 32);
  q = zeros(MEMO * 4ull);
  s = zeros(STACK * 4ull);
  names = zeros(NAMES * sizeof(str));
  name_index = zeros(NAMES * 4ull);
  seen = zeros(SEEN * sizeof *seen);
  joined = zeros(SEEN * sizeof *joined);
  derived = zeros(SEEN * sizeof *derived);
  heads = zeros(NODES * 4);
  result = zeros(NODES * 4);
  result_at = zeros(NODES * 4);
  code = zeros(NODES * 4);
  code_at = zeros(NODES * 4);
  mk(NIL, 1, 0, 0, 0, 0);
  nil = mk(NIL, 0, 0, 0, 0, 0);
  boolean = mk(TAPP, 0, nil, 0, 0, 0);
  ind = mk(TAPP, 1, nil, 0, 0, 0);
  kinds[lit("bool")] = (struct family){1, 0, 0, 0};
  kinds[lit("ind")] = (struct family){1, 0, 1, 0};
  u32 any = mk(TVAR, lit("'a"), 0, 0, 0, 0);
  consts[lit("=")] = (struct entry){1, 0, 0, fun(any, fun(any, boolean))};
  consts[lit("@")] = (struct entry){1, 1, 0, fun(fun(any, boolean), any)};
  for (int i = 1; i < argc; i++) {
    struct stat st;
    int fd = open(path = argv[i], O_RDONLY);
    if (fd < 0 || fstat(fd, &st)) {
      perror(path);
      return 1;
    }
    const char *p = st.st_size
                        ? mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0)
                        : MAP_FAILED;
    line = 1;
    if (p == MAP_FAILED || st.st_size < 10 || memcmp(p, "pel-hol-3\n", 10))
      die("unknown format");
    double t = now();
    steps = theorems = 0;
    types.n = terms.n = thms.n = 0;
    basic = i == 1;
    consts[lit("%S")] = (struct entry){basic, 2, 0, fun(ind, ind)};
    consts[lit("%Z")] = (struct entry){basic, 3, 0, ind};
    sealed = zeros(SEALS * 4ull);
    run(p + 10, p + st.st_size);
    munmap(sealed, SEALS * 4ull);
    printf("%s: %llu steps, %llu theorems, %u nodes, %.3f s\n", path,
           (unsigned long long)steps, (unsigned long long)theorems, s[0],
           now() - t);
  }
  return 0;
}
