#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint32_t u32;
typedef uint64_t u64;
extern u64 term_admit(u32 *, u64, u32 *, u64, u32 *, u64, u32 *, u64);
extern u64 term_derive(u32 *, u64, u32 *, u64, u32 *, u64, u32 *, u64);

enum { CAP = 8192, NODES = 4000, MEMO = 1024, STACK = 4096 };
enum { TVAR, TAPP, FUN, VAR, CONST, BOUND, APP, LAM, NIL, LIST, THM, DONE };
enum { CLEAR = 15, ENV, TARG, TYDEF, RECAST, MAPPED, COVER = 22, OCCURS };
enum { REFL, ASSUME, TRANS, COMB, ABS, BETA, EQMP, DEDUCT, INST };
enum { CAST = 9, DEFN, ABSREP, REPABS, ETA, SELECT, INJECT, ABSURD };
static const u32 NONE = UINT32_MAX;

static u32 h[CAP + 1], a[NODES * 8 + 1], b[NODES * 8], q[MEMO + 1];
static u32 s[STACK + 1];

static void check(int ok, int code) {
  if (!ok)
    exit(code);
}

static void intact(u32 n) {
  check(s[0] >= n && s[0] <= NODES, 1);
  check(!memcmp(a, b, n * 32ull), 2);
  check(h[CAP] == 77 && a[NODES * 8] == 77 && q[MEMO] == 77, 3);
  check(s[STACK] == 77, 4);
}

static u32 raw(const u32 *c) {
  u32 n = s[0];
  memcpy(b, a, n * 32ull);
  memcpy(s + 2, c, 40);
  u64 r = term_admit(h, CAP, a, NODES * 8, q, MEMO, s, STACK);
  intact(n);
  check(r == NONE || (r < s[0] && !memcmp(a + 8 * r, c, 16)), 5);
  return (u32)r;
}

static u32 any(u32 k, u32 x, u32 y, u32 z, u32 d, u32 e) {
  u32 c[10] = {k, x, y, z, 0, 0, 0, d, e, 0};
  return raw(c);
}

static u32 mk(u32 k, u32 x, u32 y, u32 z, u32 d, u32 e) {
  u32 r = any(k, x, y, z, d, e);
  check(r != NONE, 6);
  return r;
}

static u32 rule(u32 l, u32 c, u32 u, u32 v, u32 w, u32 d, u32 e, u32 f) {
  u32 x[10] = {THM, l, c, 0, u, v, w, d, e, f};
  return raw(x);
}

static u32 thm(u32 l, u32 c, u32 u, u32 v, u32 w, u32 d, u32 e, u32 f) {
  u32 r = rule(l, c, u, v, w, d, e, f);
  check(r != NONE, 7);
  return r;
}

static void bad(u32 l, u32 c, u32 u, u32 v, u32 w, u32 d, u32 e, u32 f) {
  check(rule(l, c, u, v, w, d, e, f) == NONE, 8);
}

static u32 at(u32 i, u32 k) { return a[8 * i + k]; }

static u32 derive(u32 m, u32 p, u32 t) {
  u32 n = s[0];
  memcpy(b, a, n * 32ull);
  s[2] = m;
  s[3] = p;
  s[4] = t;
  u64 r = term_derive(h, CAP, a, NODES * 8, q, MEMO, s, STACK);
  intact(n);
  if (r == NONE)
    return NONE;
  check(r < s[0] && at(r, 0) == DONE + m && at(r, 1) == p && at(r, 2) == t, 9);
  return (u32)r;
}

static u32 nil, boolean, ind;

static u32 fun(u32 x, u32 y) { return mk(FUN, x, y, 0, 0, 0); }
static u32 app(u32 f, u32 x) { return mk(APP, f, x, at(at(f, 3), 2), 0, 0); }
static u32 lam(u32 ty, u32 t) {
  return mk(LAM, ty, t, fun(ty, at(t, 3)), derive(2, ty, t), 0);
}
static u32 eq(u32 x, u32 y) {
  u32 ty = at(x, 3);
  return app(app(mk(CONST, 0, 0, fun(ty, fun(ty, boolean)), 0, 0), x), y);
}
static u32 list(u32 x, u32 l) { return mk(LIST, x, l, 0, 0, 0); }

static int built(u32 m, u32 p, u32 t, u32 d, u32 r) {
  const u32 *x = a + 8 * t, *y = a + 8 * r;
  if (*x == APP)
    return *y == APP && x[3] == y[3] && built(m, p, x[1], d, y[1]) &&
           built(m, p, x[2], d, y[2]);
  if (*x == LAM)
    return *y == LAM && x[1] == y[1] && x[3] == y[3] &&
           built(m, p, x[2], d + 1, y[2]);
  if (m == 0 && t == p)
    return *y == BOUND && y[1] == d && y[2] == 0 && y[3] == a[8 * p + 3];
  if (m == 1 && *x == BOUND && x[1] == d)
    return r == p;
  if (m == 2 && *x == BOUND && x[1] == d)
    return r == t && x[3] == p;
  if (m == 3 && *x == VAR)
    for (; at(p, 0) == ENV; p = at(p, 3))
      if (at(p, 1) == t)
        return r == at(p, 2);
  return r == t;
}

static void start(void) {
  memset(h, 0, sizeof h);
  memset(a, 0, sizeof a);
  memset(q, 0, sizeof q);
  memset(s, 0, sizeof s);
  h[CAP] = a[NODES * 8] = q[MEMO] = s[STACK] = 77;
  nil = mk(NIL, 0, 0, 0, 0, 0);
  boolean = mk(TAPP, 0, nil, 0, 0, 0);
  ind = mk(TAPP, 1, nil, 0, 0, 0);
}

static void rules(void) {
  start();
  u32 p = mk(VAR, 0, 0, boolean, 0, 0), r = mk(VAR, 1, 0, boolean, 0, 0);
  u32 x = mk(VAR, 2, 0, ind, 0, 0), y = mk(VAR, 3, 0, ind, 0, 0);
  u32 one = list(p, nil), two = list(r, nil), both = list(p, two);
  bad(nil, p, ASSUME, 0, 0, 0, 0, 0);
  bad(two, p, ASSUME, 0, 0, 0, 0, 0);
  bad(list(x, nil), x, ASSUME, 0, 0, 0, 0, 0);
  u32 tp = thm(one, p, ASSUME, 0, 0, 0, 0, 0);
  u32 tr = thm(two, r, ASSUME, 0, 0, 0, 0, 0);
  bad(nil, eq(x, y), REFL, 0, 0, 0, 0, 0);
  u32 tx = thm(nil, eq(x, x), REFL, 0, 0, 0, 0, 0);
  bad(nil, eq(p, r), DEDUCT, tp, tr, 0, 0, 0);
  bad(both, eq(r, p), DEDUCT, tp, tr, 0, 0, 0);
  u32 pr = thm(both, eq(p, r), DEDUCT, tp, tr, 0, 0, 0);
  bad(two, r, EQMP, pr, tp, 0, 0, 0);
  bad(both, p, EQMP, pr, tp, 0, 0, 0);
  bad(both, p, EQMP, pr, tr, 0, 0, 0);
  thm(both, r, EQMP, pr, tp, 0, 0, 0);
  bad(both, eq(r, p), TRANS, pr, pr, 0, 0, 0);
  bad(both, eq(p, r), TRANS, tx, pr, 0, 0, 0);

  u32 h1 = list(eq(x, y), nil);
  u32 xy = thm(h1, eq(x, y), ASSUME, 0, 0, 0, 0, 0);
  bad(h1, eq(y, x), TRANS, xy, xy, 0, 0, 0);
  thm(h1, eq(x, y), TRANS, tx, xy, 0, 0, 0);
  u32 f = mk(VAR, 4, 0, fun(ind, ind), 0, 0);
  u32 tf = thm(nil, eq(f, f), REFL, 0, 0, 0, 0, 0);
  bad(nil, eq(app(f, x), app(f, y)), COMB, tf, xy, 0, 0, 0);
  bad(h1, eq(app(f, y), app(f, x)), COMB, tf, xy, 0, 0, 0);
  thm(h1, eq(app(f, x), app(f, y)), COMB, tf, xy, 0, 0, 0);
  check(any(APP, x, f, ind, 0, 0) == NONE, 20);
  check(any(APP, f, p, ind, 0, 0) == NONE, 21);
  check(any(APP, f, x, boolean, 0, 0) == NONE, 22);

  u32 b0 = mk(BOUND, 0, 0, ind, 0, 0), id = lam(ind, b0);
  check(any(LAM, boolean, b0, fun(boolean, ind), 0, 0) == NONE, 23);
  check(derive(2, boolean, b0) == NONE, 24);
  bad(nil, eq(b0, b0), REFL, 0, 0, 0, 0, 0);
  u32 dx = derive(0, x, x), dy = derive(0, x, y);
  check(at(dx, 3) == b0 && at(dy, 3) == y, 25);
  check(any(CLEAR, x, h1, 0, dx, 0) == NONE, 26);
  u32 ky = lam(ind, y), cx = mk(CLEAR, x, nil, 0, 0, 0);
  bad(h1, eq(id, ky), ABS, x, xy, dx, dy, cx);
  bad(nil, eq(id, id), ABS, y, tx, dx, dx, cx);
  thm(nil, eq(id, id), ABS, x, tx, dx, dx, cx);
  u32 red = app(id, y), db = derive(1, y, b0);
  bad(nil, eq(red, x), BETA, 0, 0, db, 0, 0);
  thm(nil, eq(red, y), BETA, 0, 0, db, 0, 0);
  check(derive(1, b0, b0) == NONE, 27);

  check(any(ENV, x, p, nil, 0, 0) == NONE, 28);
  check(any(ENV, x, b0, nil, 0, 0) == NONE, 29);
  u32 e = mk(ENV, x, y, nil, 0, 0), dt = derive(3, e, at(xy, 2));
  check(at(dt, 3) == eq(y, y), 30);
  u32 h2 = list(eq(y, y), nil), mt = mk(MAPPED, e, h1, h2, dt, 0);
  check(any(MAPPED, e, h1, nil, dt, 0) == NONE, 31);
  bad(nil, eq(y, y), INST, xy, e, dt, 0, 0);
  bad(h1, eq(y, y), INST, xy, e, dt, mt, 0);
  thm(h2, eq(y, y), INST, xy, e, dt, mt, 0);

  bad(nil, eq(mk(CONST, x, 1, ind, 0, 0), x), DEFN, 0, 0, 0, 0, 0);
  check(any(COVER, x, ind, 0, 0, 0) == NONE, 32);
  u32 cn = mk(COVER, nil, ind, 0, 0, 0), ci = mk(COVER, ind, ind, 0, cn, 0);
  u32 z = mk(CONST, 3, 0, ind, 0, 0), cz = mk(COVER, z, ind, 0, ci, 0);
  thm(nil, eq(mk(CONST, z, 1, ind, 0, 0), z), DEFN, 0, 0, cz, 0, 0);
  bad(nil, eq(mk(CONST, id, 1, ind, 0, 0), z), DEFN, 0, 0, cz, 0, 0);
  u32 kind = fun(ind, fun(ind, boolean)), more = list(r, one);
  check(any(CONST, 0, 1, kind, 0, 0) == NONE, 47);
  check(any(CONST, ind, 1, ind, 0, 0) == NONE, 48);
  check(any(CONST, tx, 1, ind, 0, 0) == NONE, 49);
  u32 zz = eq(z, z), rp = eq(r, p), head = at(at(zz, 1), 1);
  u32 other = at(at(rp, 1), 1);
  a[8 * head + 2] = a[8 * other + 2] = 1;
  bad(nil, zz, REFL, 0, 0, 0, 0, 0);
  bad(both, rp, DEDUCT, tr, tp, 0, 0, 0);
  bad(more, r, EQMP, pr, tp, 0, 0, 0);
  a[8 * head + 2] = a[8 * other + 2] = 0;
  thm(nil, zz, REFL, 0, 0, 0, 0, 0);
  thm(both, rp, DEDUCT, tr, tp, 0, 0, 0);
  thm(more, r, EQMP, pr, tp, 0, 0, 0);
  u32 tv = mk(TVAR, 0, 0, 0, 0, 0);
  check(any(OCCURS, tv, ind, 0, 0, 0) == NONE, 33);
  check(any(COVER, tv, ind, 0, 0, 0) == NONE, 34);

  u32 g = mk(VAR, 5, 0, fun(ind, boolean), 0, 0), gx = app(g, x);
  u32 hg = list(gx, nil), tg = thm(hg, gx, ASSUME, 0, 0, 0, 0, 0);
  u32 pick = mk(CONST, 1, 0, fun(fun(ind, boolean), ind), 0, 0);
  bad(hg, app(g, y), SELECT, tg, 0, 0, 0, 0);
  bad(nil, app(g, app(pick, g)), SELECT, tg, 0, 0, 0, 0);
  thm(hg, app(g, app(pick, g)), SELECT, tg, 0, 0, 0, 0);
  u32 suc = mk(CONST, 2, 0, fun(ind, ind), 0, 0);
  u32 l1 = eq(app(suc, x), app(suc, y)), l2 = eq(app(f, x), app(f, y));
  u32 t1 = thm(list(l1, nil), l1, ASSUME, 0, 0, 0, 0, 0);
  u32 t2 = thm(list(l2, nil), l2, ASSUME, 0, 0, 0, 0, 0);
  bad(at(t2, 1), eq(x, y), INJECT, t2, 0, 0, 0, 0);
  bad(at(t1, 1), eq(y, x), INJECT, t1, 0, 0, 0, 0);
  thm(at(t1, 1), eq(x, y), INJECT, t1, 0, 0, 0, 0);
  u32 l3 = eq(app(suc, x), z), l4 = eq(app(suc, x), y);
  u32 t3 = thm(list(l3, nil), l3, ASSUME, 0, 0, 0, 0, 0);
  u32 t4 = thm(list(l4, nil), l4, ASSUME, 0, 0, 0, 0, 0);
  bad(at(t4, 1), p, ABSURD, t4, 0, 0, 0, 0);
  bad(nil, p, ABSURD, t3, 0, 0, 0, 0);
  thm(at(t3, 1), p, ABSURD, t3, 0, 0, 0, 0);
  u32 eta = lam(ind, app(f, b0));
  bad(nil, eq(eta, suc), ETA, 0, 0, 0, 0, 0);
  bad(nil, eq(id, f), ETA, 0, 0, 0, 0, 0);
  thm(nil, eq(eta, f), ETA, 0, 0, 0, 0, 0);
  check(any(TYDEF, tg, nil, 0, 0, 0) == NONE, 35);
  check(any(CONST, x, 2, ind, 0, 0) == NONE, 36);
  check(any(TAPP, x, nil, 1, 0, 0) == NONE, 37);
  check(any(DONE, x, x, y, 0, 0) == NONE, 38);
  check(any(DONE + 3, e, x, x, 0, 0) == NONE, 39);
  u32 tz = thm(nil, eq(z, z), REFL, 0, 0, 0, 0, 0);
  u32 pz = lam(ind, eq(b0, b0)), dz = derive(1, z, at(pz, 2));
  u32 red2 = eq(app(pz, z), eq(z, z));
  thm(nil, red2, BETA, 0, 0, dz, 0, 0);
  bad(nil, app(pz, z), EQMP, tz, tz, 0, 0, 0);
}

static u32 some(int (*fits)(u32, u32), u32 with) {
  u32 n = s[0], from = rand() % n;
  for (u32 i = 0; i < n; i++) {
    u32 x = (from + i) % n;
    if (fits(x, with))
      return x;
  }
  return nil;
}

static int sort(u32 x, u32 with) { return at(x, 0) <= FUN && at(x, 0) + with; }
static int typed(u32 x, u32 ty) {
  return at(x, 0) >= VAR && at(x, 0) <= LAM && at(x, 3) == ty;
}
static int shut(u32 x, u32 ty) { return typed(x, ty) && at(x, 5) == 0; }
static int mapper(u32 x, u32 with) {
  return at(x, 0) >= VAR && at(x, 0) <= LAM && at(at(x, 3), 0) == FUN && with;
}
static int variable(u32 x, u32 with) { return at(x, 0) == VAR && with; }
static int redex(u32 x, u32 with) {
  return at(x, 0) == APP && at(at(x, 1), 0) == LAM && at(x, 5) == 0 && with;
}
static int proved(u32 x, u32 with) { return at(x, 0) == THM && with; }

static int same(u32 c, u32 *l, u32 *r) {
  if (at(c, 0) != APP || at(at(c, 1), 0) != APP)
    return 0;
  u32 f = at(at(c, 1), 1);
  *l = at(at(c, 1), 2);
  *r = at(c, 2);
  return at(f, 0) == CONST && at(f, 1) == 0 && at(f, 2) == 0;
}
static int equation(u32 x, u32 with) {
  u32 l, r;
  return at(x, 0) == THM && same(at(x, 2), &l, &r) && with;
}
static int starts(u32 x, u32 with) {
  u32 l, r;
  return equation(x, 1) && same(at(x, 2), &l, &r) && l == with;
}
static int feeds(u32 x, u32 with) {
  u32 l, r;
  return equation(x, 1) && same(at(x, 2), &l, &r) && at(l, 3) == with;
}

static int has(u32 l, u32 x) {
  for (; at(l, 0) == LIST; l = at(l, 2))
    if (at(l, 1) == x)
      return 1;
  return 0;
}
static int within(u32 l, u32 no, u32 to) {
  for (; at(l, 0) == LIST; l = at(l, 2))
    if (at(l, 1) != no && !has(to, at(l, 1)))
      return 0;
  return 1;
}
static u32 merge(u32 l, u32 no, u32 to) {
  for (; at(l, 0) == LIST; l = at(l, 2))
    if (at(l, 1) != no && !has(to, at(l, 1)))
      to = list(at(l, 1), to);
  return to;
}
static int free_in(u32 x, u32 t) {
  if (at(t, 0) == APP)
    return free_in(x, at(t, 1)) || free_in(x, at(t, 2));
  return at(t, 0) == LAM ? free_in(x, at(t, 2)) : x == t;
}

static int sound(const u32 *c) {
  u32 to = c[1], t = c[2], v = c[5], w = c[6], l, r, x, y, z, u;
  int e = same(t, &l, &r);
  if (c[4] == REFL)
    return e && l == r;
  if (c[4] == ASSUME)
    return has(to, t);
  if (c[4] == BETA)
    return e && at(l, 0) == APP && at(at(l, 1), 0) == LAM &&
           built(1, at(l, 2), at(at(l, 1), 2), 0, r);
  if (c[4] == ETA)
    return e && at(l, 0) == LAM && at(at(l, 2), 0) == APP &&
           at(at(l, 2), 1) == r && at(at(at(l, 2), 2), 0) == BOUND &&
           at(at(at(l, 2), 2), 1) == 0;
  if (c[4] == ABS) {
    if (!e || at(v, 0) != VAR || at(w, 0) != THM)
      return 0;
    if (!same(at(w, 2), &x, &y) || !within(at(w, 1), NONE, to))
      return 0;
    for (z = at(w, 1); at(z, 0) == LIST; z = at(z, 2))
      if (free_in(v, at(z, 1)))
        return 0;
    return at(l, 0) == LAM && at(r, 0) == LAM && at(l, 1) == at(v, 3) &&
           built(0, v, x, 0, at(l, 2)) && built(0, v, y, 0, at(r, 2));
  }
  if (c[4] > DEDUCT || at(v, 0) != THM || at(w, 0) != THM)
    return 0;
  if (c[4] == DEDUCT)
    return e && l == at(v, 2) && r == at(w, 2) && within(at(v, 1), r, to) &&
           within(at(w, 1), l, to);
  if (!within(at(v, 1), NONE, to) || !within(at(w, 1), NONE, to))
    return 0;
  if (!same(at(v, 2), &x, &y))
    return 0;
  if (c[4] == EQMP)
    return x == at(w, 2) && y == t;
  if (!e || !same(at(w, 2), &z, &u))
    return 0;
  if (c[4] == TRANS)
    return l == x && y == z && r == u;
  return at(l, 0) == APP && at(l, 1) == x && at(l, 2) == z && at(r, 0) == APP &&
         at(r, 1) == y && at(r, 2) == u;
}

static int guess(u32 *c) {
  u32 k = rand() % 16, x, y, l, r, u, v;
  memset(c, 0, 40);
  if (k == 0) {
    c[0] = s[0] < 60 ? FUN : VAR;
    c[1] = c[0] == FUN ? some(sort, 1) : (u32)rand() % 3;
    c[2] = c[0] == FUN ? some(sort, 1) : 0;
    c[3] = c[0] == FUN ? 0 : some(sort, 1);
  } else if (k == 1) {
    c[0] = BOUND;
    c[1] = rand() % 2;
    c[3] = some(sort, 1);
  } else if (k < 5) {
    c[0] = APP;
    c[1] = some(mapper, 1);
    if (c[1] == nil)
      return 0;
    c[2] = some(typed, at(at(c[1], 3), 1));
    c[3] = at(at(c[1], 3), 2);
  } else if (k < 7) {
    c[0] = LAM;
    c[1] = some(sort, 1);
    c[2] = some(typed, rand() % 2 ? ind : boolean);
    if (c[2] == nil)
      return 0;
    c[3] = fun(c[1], at(c[2], 3));
    c[7] = derive(2, c[1], c[2]);
  } else {
    c[0] = THM;
    c[1] = nil;
    c[4] = k == 7    ? ASSUME
           : k == 8  ? REFL
           : k == 9  ? BETA
           : k == 10 ? ABS
           : k == 11 ? TRANS
           : k == 12 ? COMB
           : k == 13 ? EQMP
                     : DEDUCT;
    if (k == 7) {
      c[2] = some(shut, boolean);
      if (c[2] == nil)
        return 0;
      c[1] = list(c[2], nil);
    } else if (k == 8) {
      x = some(shut, rand() % 2 ? ind : boolean);
      if (x == nil)
        return 0;
      c[2] = eq(x, x);
    } else if (k == 9) {
      x = some(redex, 1);
      if (x == nil)
        return 0;
      c[7] = derive(1, at(x, 2), at(at(x, 1), 2));
      if (c[7] == NONE)
        return 0;
      c[2] = eq(x, at(c[7], 3));
    } else if (k == 10) {
      c[5] = x = some(variable, 1);
      c[6] = v = some(equation, 1);
      if (x == nil || v == nil || !same(at(v, 2), &l, &r))
        return 0;
      c[1] = at(v, 1);
      c[7] = derive(0, x, l);
      c[8] = derive(0, x, r);
      if (at(c[1], 0) == NIL)
        c[9] = mk(CLEAR, x, c[1], 0, 0, 0);
      else if (at(at(c[1], 2), 0) == NIL)
        c[9] = any(CLEAR, x, c[1], 0, derive(0, x, at(c[1], 1)),
                   mk(CLEAR, x, nil, 0, 0, 0));
      c[2] = eq(lam(at(x, 3), at(c[7], 3)), lam(at(x, 3), at(c[8], 3)));
    } else {
      c[5] = u = some(k < 14 ? equation : proved, 1);
      if (u == nil)
        return 0;
      if (k < 14)
        same(at(u, 2), &l, &r);
      if (k == 12 && at(at(l, 3), 0) != FUN)
        return 0;
      c[6] = v = k == 11   ? some(starts, r)
                 : k == 12 ? some(feeds, at(at(l, 3), 1))
                           : some(proved, 1);
      if (v == nil)
        return 0;
      if (k == 13)
        for (u32 i = 0; i < s[0]; i++)
          if (at(i, 0) == THM && at(i, 2) == l)
            c[6] = v = i;
      y = at(v, 2);
      if (k == 11)
        c[2] = eq(l, at(y, 2));
      if (k == 12)
        c[2] = eq(app(l, at(at(y, 1), 2)), app(r, at(y, 2)));
      if (k == 13)
        c[2] = r;
      if (k > 13)
        c[2] = eq(at(u, 2), y);
      c[1] = merge(at(u, 1), k > 13 ? y : NONE,
                   merge(at(v, 1), k > 13 ? at(u, 2) : NONE, nil));
    }
  }
  if (rand() % 3 == 0) {
    int j = rand() % 10;
    c[j] = rand() % 4 ? rand() % s[0] : j == 0 ? (u32)rand() % 40 : c[j] + 1;
  }
  return 1;
}

static void noise(void) {
  int kept[THM + 1] = {0}, used[DEDUCT + 1] = {0}, lost = 0;
  for (int round = 0; round < 200; round++) {
    start();
    for (int i = 0; i < 6000 && s[0] < 1500; i++) {
      u32 c[10], n = s[0];
      if (!guess(c))
        continue;
      n = s[0];
      u32 r = raw(c);
      if (r == NONE)
        lost++;
      else if (r == n && c[0] <= THM)
        kept[c[0]]++;
      if (r == n && c[0] == THM) {
        check(at(c[2], 5) == 0 && at(c[2], 3) == boolean, 44);
        check(sound(c), 45);
        if (c[4] <= DEDUCT)
          used[c[4]]++;
      }
      u32 m = rand() % 4, p = rand() % s[0], t = rand() % s[0];
      u32 e = i % 5 ? NONE : derive(m, p, t);
      if (e != NONE)
        check(built(m, p, t, 0, at(e, 3)), 40);
    }
    for (u32 i = 0; i < s[0]; i++) {
      const u32 *x = a + 8 * i;
      for (u32 j = 0; j < i; j++)
        check(memcmp(x, a + 8 * j, 16), 41);
      if (*x != APP)
        continue;
      const u32 *f = a + 8 * at(x[1], 3);
      check(x[1] < i && x[2] < i && x[3] < i, 42);
      check(f[0] == FUN && f[1] == at(x[2], 3) && f[2] == x[3], 43);
    }
  }
  check(lost > 1000 && kept[APP] > 1000 && kept[LAM] > 1000, 46);
  for (int i = 0; i <= DEDUCT; i++)
    check(used[i] > 200, 50 + i);
}

int main(void) {
  srand(29);
  rules();
  noise();
  return 0;
}
