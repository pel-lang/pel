import sys
sys.setrecursionlimit(100000)
NONE = 4294967295
FUEL = 4000
TYB, MAXTY = 16, 2040
TMB, MAXTM = 8192, 40000
HSB, HSN = 168192, 65536
MMB, MMN = 233728, 4096
ARGB, MAXARG = 32, 64
NPB, NPN = 512, 32768
NMB, MAXNM = 8320, 2048
TIB, MAXTI = 24704, 4096
MIB, MAXMI = 28800, 16384
THB, MAXTH = 45184, 16384
SLB, MAXSL = 77952, 4096
ENB, MAXEN = 86144, 256
HPB, HPE = 86656, 262144
O_NNAME, O_NPOOL, O_NTY, O_NTM, O_NTH, O_HP, O_PROVED, O_CLOSED, O_STEPS, O_ARGC, O_KIND, O_ENVN = range(12)
N_BOOL, N_FUN, N_EQ, N_SEL, N_IND, N_A, N_B, N_T, N_AND, N_IMP, N_ALL, N_EX, N_OR, N_F, N_NOT, N_OO, N_ONTO, N_p, N_q, N_r, N_f, N_P, N_x, N_y, N_a, N_ETA, N_SELECT, N_INF = range(28)
maxdepth = [0]


def get(h, i):
    p = 4 * i
    if p + 3 < len(h):
        return h[p] + 256 * h[p + 1] + 65536 * h[p + 2] + 16777216 * h[p + 3]
    return 0


def put(h, i, v):
    p = 4 * i
    if p + 3 < len(h):
        h[p] = v % 256
        h[p + 1] = v // 256 % 256
        h[p + 2] = v // 65536 % 256
        h[p + 3] = v // 16777216 % 256
    return 0


def nm_eq(inp, o, s, e, k):
    off = get(o, NMB + 8 * k)
    n = get(o, NMB + 8 * k + 1)
    if e - s != n:
        return 0
    i = 0
    while i < n:
        if inp[s + i] != o[NPB + off + i]:
            return 0
        i += 1
    return 1


def nm_find(inp, o, s, e):
    n = get(o, O_NNAME)
    k = 0
    while k < n:
        if nm_eq(inp, o, s, e, k) == 1:
            return k
        k += 1
    return NONE


def nm_reg(o, n):
    k = get(o, O_NNAME)
    top = get(o, O_NPOOL)
    if k >= MAXNM:
        return NONE
    put(o, NMB + 8 * k, top)
    put(o, NMB + 8 * k + 1, n)
    for j in range(2, 8):
        put(o, NMB + 8 * k + j, 0)
    put(o, O_NPOOL, top + n)
    put(o, O_NNAME, k + 1)
    return k


def nm_add(inp, o, s, e):
    top = get(o, O_NPOOL)
    n = e - s
    if top + n > NPN:
        return NONE
    i = 0
    while i < n:
        o[NPB + top + i] = inp[s + i]
        i += 1
    return nm_reg(o, n)


def nm_intern(inp, o, s, e):
    k = nm_find(inp, o, s, e)
    if k != NONE:
        return k
    return nm_add(inp, o, s, e)


def nm_lt(o, a, b):
    oa, na = get(o, NMB + 8 * a), get(o, NMB + 8 * a + 1)
    ob, nb = get(o, NMB + 8 * b), get(o, NMB + 8 * b + 1)
    i = 0
    while i < na and i < nb:
        x, y = o[NPB + oa + i], o[NPB + ob + i]
        if x < y:
            return 1
        if x > y:
            return 0
        i += 1
    return 1 if na < nb else 0


def nf_get(o, k, f):
    return get(o, NMB + 8 * k + f)


def nf_put(o, k, f, v):
    return put(o, NMB + 8 * k + f, v)


def ty_kind(h, t):
    return get(h, TYB + 4 * t)


def ty_name(h, t):
    return get(h, TYB + 4 * t + 1)


def ty_a(h, t):
    return get(h, TYB + 4 * t + 2)


def ty_b(h, t):
    return get(h, TYB + 4 * t + 3)


def ty_mk(h, kind, name, a, b):
    n = get(h, 1)
    k = 0
    while k < n:
        if ty_kind(h, k) == kind and ty_name(h, k) == name and ty_a(h, k) == a and ty_b(h, k) == b:
            return k
        k += 1
    if n >= MAXTY:
        return NONE
    put(h, TYB + 4 * n, kind)
    put(h, TYB + 4 * n + 1, name)
    put(h, TYB + 4 * n + 2, a)
    put(h, TYB + 4 * n + 3, b)
    put(h, 1, n + 1)
    return n


def ty_fun(h, a, b):
    if a == NONE or b == NONE:
        return NONE
    return ty_mk(h, 4, N_FUN, a, b)


def ty_bool(h):
    return ty_mk(h, 2, N_BOOL, 0, 0)


def ty_isfun(h, t):
    return 1 if ty_kind(h, t) == 4 and ty_name(h, t) == N_FUN else 0


def env_find(o, key):
    n = get(o, O_ENVN)
    k = 0
    while k < n:
        if get(o, ENB + 2 * k) == key:
            return get(o, ENB + 2 * k + 1)
        k += 1
    return NONE


def env_add(o, key, val):
    n = get(o, O_ENVN)
    if n >= MAXEN:
        return 0
    put(o, ENB + 2 * n, key)
    put(o, ENB + 2 * n + 1, val)
    put(o, O_ENVN, n + 1)
    return 1


def ty_subst(h, o, t, fuel):
    if fuel == 0:
        return NONE
    kind = ty_kind(h, t)
    if kind == 1:
        r = env_find(o, ty_name(h, t))
        return t if r == NONE else r
    if kind == 2:
        return t
    a = ty_subst(h, o, ty_a(h, t), fuel - 1)
    if a == NONE:
        return NONE
    if kind == 3:
        return ty_mk(h, 3, ty_name(h, t), a, 0)
    b = ty_subst(h, o, ty_b(h, t), fuel - 1)
    if b == NONE:
        return NONE
    return ty_mk(h, 4, ty_name(h, t), a, b)


def ty_match(h, o, p, t, fuel):
    if fuel == 0:
        return 0
    kind = ty_kind(h, p)
    if kind == 1:
        r = env_find(o, ty_name(h, p))
        if r == NONE:
            return env_add(o, ty_name(h, p), t)
        return 1 if r == t else 0
    if ty_kind(h, t) != kind or ty_name(h, t) != ty_name(h, p):
        return 0
    if kind == 2:
        return 1
    if ty_match(h, o, ty_a(h, p), ty_a(h, t), fuel - 1) == 0:
        return 0
    if kind == 3:
        return 1
    return ty_match(h, o, ty_b(h, p), ty_b(h, t), fuel - 1)


def ty_has(h, t, name, fuel):
    if fuel == 0:
        return 0
    kind = ty_kind(h, t)
    if kind == 1:
        return 1 if ty_name(h, t) == name else 0
    if kind == 2:
        return 0
    if ty_has(h, ty_a(h, t), name, fuel - 1) == 1:
        return 1
    if kind == 3:
        return 0
    return ty_has(h, ty_b(h, t), name, fuel - 1)


def ty_sub(h, t, big, fuel):
    if fuel == 0:
        return 0
    kind = ty_kind(h, t)
    if kind == 1:
        return ty_has(h, big, ty_name(h, t), FUEL)
    if kind == 2:
        return 1
    if ty_sub(h, ty_a(h, t), big, fuel - 1) == 0:
        return 0
    if kind == 3:
        return 1
    return ty_sub(h, ty_b(h, t), big, fuel - 1)


def tm_kind(h, t):
    return get(h, TMB + 4 * t) % 8


def tm_free(h, t):
    return get(h, TMB + 4 * t) // 8 % 2


def tm_loose(h, t):
    return get(h, TMB + 4 * t) // 16


def tm_a(h, t):
    return get(h, TMB + 4 * t + 1)


def tm_b(h, t):
    return get(h, TMB + 4 * t + 2)


def tm_ty(h, t):
    return get(h, TMB + 4 * t + 3)


def tm_hash(kind, a, b, ty):
    x = (a * 1000003 + b) % 4294967296
    x = (x * 1000003 + ty * 8 + kind) % 4294967296
    return x % 65521


def tm_same(h, t, kind, a, b, ty):
    if tm_kind(h, t) == kind and tm_a(h, t) == a and tm_b(h, t) == b and tm_ty(h, t) == ty:
        return 1
    return 0


def tm_put(h, kind, a, b, ty, c0):
    slot = tm_hash(kind, a, b, ty)
    k = 0
    while k < HSN:
        at = HSB + (slot + k) % HSN
        s = get(h, at)
        if s == 0:
            n = get(h, 0)
            if n >= MAXTM:
                return NONE
            put(h, TMB + 4 * n, c0)
            put(h, TMB + 4 * n + 1, a)
            put(h, TMB + 4 * n + 2, b)
            put(h, TMB + 4 * n + 3, ty)
            put(h, 0, n + 1)
            put(h, at, n + 1)
            return n
        if tm_same(h, s - 1, kind, a, b, ty) == 1:
            return s - 1
        k += 1
    return NONE


def mk_var(h, name, ty):
    if ty == NONE:
        return NONE
    return tm_put(h, 1, name, 0, ty, 1 + 8)


def mk_const(h, name, ty):
    if ty == NONE:
        return NONE
    return tm_put(h, 2, name, 0, ty, 2)


def mk_bound(h, i, ty):
    if ty == NONE or i >= 1000000:
        return NONE
    return tm_put(h, 3, i, 0, ty, 3 + 16 * (i + 1))


def mk_app(h, f, x):
    if f == NONE or x == NONE:
        return NONE
    ft = tm_ty(h, f)
    if ty_isfun(h, ft) == 0:
        return NONE
    if ty_a(h, ft) != tm_ty(h, x):
        return NONE
    lf, lx = tm_loose(h, f), tm_loose(h, x)
    fr = 1 if tm_free(h, f) + tm_free(h, x) > 0 else 0
    lo = lf if lf > lx else lx
    return tm_put(h, 4, f, x, ty_b(h, ft), 4 + 8 * fr + 16 * lo)


def mk_lam(h, ty, body):
    if ty == NONE or body == NONE:
        return NONE
    lo = tm_loose(h, body)
    if lo > 0:
        lo -= 1
    return tm_put(h, 5, 0, body, ty, 5 + 8 * tm_free(h, body) + 16 * lo)


def mk_eq(h, a, b):
    if a == NONE or b == NONE:
        return NONE
    ty = tm_ty(h, a)
    bo = ty_bool(h)
    t1 = ty_fun(h, ty, bo)
    t2 = ty_fun(h, ty, t1)
    c = mk_const(h, N_EQ, t2)
    return mk_app(h, mk_app(h, c, a), b)


def eq_l(h, t):
    if tm_kind(h, t) != 4:
        return NONE
    f = tm_a(h, t)
    if tm_kind(h, f) != 4:
        return NONE
    hd = tm_a(h, f)
    if tm_kind(h, hd) != 2 or tm_a(h, hd) != N_EQ:
        return NONE
    return tm_b(h, f)


def mm_new(h):
    g = get(h, 2)
    if g >= 4000000000:
        return 0
    put(h, 2, g + 1)
    return 1


def mm_slot(t, d):
    return MMB + 4 * ((t * 7 + d * 1031) % MMN)


def mm_get(h, t, d):
    s = mm_slot(t, d)
    if get(h, s) == get(h, 2) and get(h, s + 1) == t and get(h, s + 2) == d:
        return get(h, s + 3)
    return NONE


def mm_put(h, t, d, r):
    s = mm_slot(t, d)
    put(h, s, get(h, 2))
    put(h, s + 1, t)
    put(h, s + 2, d)
    put(h, s + 3, r)
    return r


def depth(fuel):
    if FUEL - fuel > maxdepth[0]:
        maxdepth[0] = FUEL - fuel


def chk_bound(h, t, d, a, fuel):
    depth(fuel)
    if fuel == 0:
        return 0
    if tm_loose(h, t) <= d:
        return 1
    if mm_get(h, t, d) == 1:
        return 1
    kind = tm_kind(h, t)
    if kind == 3:
        if tm_a(h, t) == d and tm_ty(h, t) != a:
            return 0
        return 1
    if kind == 4:
        if chk_bound(h, tm_a(h, t), d, a, fuel - 1) == 0:
            return 0
        if chk_bound(h, tm_b(h, t), d, a, fuel - 1) == 0:
            return 0
    else:
        if chk_bound(h, tm_b(h, t), d + 1, a, fuel - 1) == 0:
            return 0
    mm_put(h, t, d, 1)
    return 1


def lam_chk(h, ty, body):
    if ty_isfun(h, ty) == 0:
        return NONE
    if ty_b(h, ty) != tm_ty(h, body):
        return NONE
    if mm_new(h) == 0:
        return NONE
    if chk_bound(h, body, 0, ty_a(h, ty), FUEL) == 0:
        return NONE
    return mk_lam(h, ty, body)


def rb_abs(h, t, x, d, fuel):
    depth(fuel)
    if fuel == 0:
        return NONE
    if tm_free(h, t) == 0:
        return t
    m = mm_get(h, t, d)
    if m != NONE:
        return m
    kind = tm_kind(h, t)
    if kind == 1:
        if t == x:
            return mk_bound(h, d, tm_ty(h, x))
        return t
    if kind == 4:
        f = rb_abs(h, tm_a(h, t), x, d, fuel - 1)
        if f == NONE:
            return NONE
        y = rb_abs(h, tm_b(h, t), x, d, fuel - 1)
        r = mk_app(h, f, y)
    else:
        y = rb_abs(h, tm_b(h, t), x, d + 1, fuel - 1)
        r = mk_lam(h, tm_ty(h, t), y)
    if r == NONE:
        return NONE
    return mm_put(h, t, d, r)


def t_abs(h, x, body):
    if x == NONE or body == NONE:
        return NONE
    if mm_new(h) == 0:
        return NONE
    r = rb_abs(h, body, x, 0, FUEL)
    if r == NONE:
        return NONE
    return mk_lam(h, ty_fun(h, tm_ty(h, x), tm_ty(h, body)), r)


def rb_beta(h, t, arg, d, fuel):
    depth(fuel)
    if fuel == 0:
        return NONE
    if tm_loose(h, t) <= d:
        return t
    m = mm_get(h, t, d)
    if m != NONE:
        return m
    kind = tm_kind(h, t)
    if kind == 3:
        if tm_a(h, t) == d:
            return arg
        return t
    if kind == 4:
        f = rb_beta(h, tm_a(h, t), arg, d, fuel - 1)
        if f == NONE:
            return NONE
        y = rb_beta(h, tm_b(h, t), arg, d, fuel - 1)
        r = mk_app(h, f, y)
    else:
        y = rb_beta(h, tm_b(h, t), arg, d + 1, fuel - 1)
        r = mk_lam(h, tm_ty(h, t), y)
    if r == NONE:
        return NONE
    return mm_put(h, t, d, r)


def t_beta(h, t):
    if tm_loose(h, t) != 0 or tm_kind(h, t) != 4:
        return NONE
    f = tm_a(h, t)
    if tm_kind(h, f) != 5:
        return NONE
    if mm_new(h) == 0:
        return NONE
    return rb_beta(h, tm_b(h, f), tm_b(h, t), 0, FUEL)


def rb_sub(h, o, t, fuel):
    depth(fuel)
    if fuel == 0:
        return NONE
    if tm_free(h, t) == 0:
        return t
    m = mm_get(h, t, 0)
    if m != NONE:
        return m
    kind = tm_kind(h, t)
    if kind == 1:
        r = env_find(o, t)
        if r == NONE:
            return t
        return r
    if kind == 4:
        f = rb_sub(h, o, tm_a(h, t), fuel - 1)
        if f == NONE:
            return NONE
        y = rb_sub(h, o, tm_b(h, t), fuel - 1)
        r = mk_app(h, f, y)
    else:
        y = rb_sub(h, o, tm_b(h, t), fuel - 1)
        r = mk_lam(h, tm_ty(h, t), y)
    if r == NONE:
        return NONE
    return mm_put(h, t, 0, r)


def rb_ty(h, o, t, fuel):
    depth(fuel)
    if fuel == 0:
        return NONE
    m = mm_get(h, t, 0)
    if m != NONE:
        return m
    kind = tm_kind(h, t)
    if kind == 4:
        f = rb_ty(h, o, tm_a(h, t), fuel - 1)
        if f == NONE:
            return NONE
        y = rb_ty(h, o, tm_b(h, t), fuel - 1)
        r = mk_app(h, f, y)
    else:
        ty = ty_subst(h, o, tm_ty(h, t), FUEL)
        if ty == NONE:
            return NONE
        if kind == 1:
            r = mk_var(h, tm_a(h, t), ty)
        elif kind == 2:
            r = mk_const(h, tm_a(h, t), ty)
        elif kind == 3:
            r = mk_bound(h, tm_a(h, t), ty)
        else:
            y = rb_ty(h, o, tm_b(h, t), fuel - 1)
            r = mk_lam(h, ty, y)
    if r == NONE:
        return NONE
    return mm_put(h, t, 0, r)


def tm_occ(h, t, x, fuel):
    if fuel == 0:
        return 1
    if tm_free(h, t) == 0:
        return 0
    if t == x:
        return 1
    if mm_get(h, t, 0) == 0:
        return 0
    kind = tm_kind(h, t)
    if kind == 1:
        return 0
    if kind == 4:
        if tm_occ(h, tm_a(h, t), x, fuel - 1) == 1:
            return 1
    if tm_occ(h, tm_b(h, t), x, fuel - 1) == 1:
        return 1
    mm_put(h, t, 0, 0)
    return 0


def tm_tvs(h, t, big, fuel):
    if fuel == 0:
        return 0
    if mm_get(h, t, 0) == 1:
        return 1
    if ty_sub(h, tm_ty(h, t), big, FUEL) == 0:
        return 0
    kind = tm_kind(h, t)
    if kind == 4:
        if tm_tvs(h, tm_a(h, t), big, fuel - 1) == 0:
            return 0
    if kind >= 4:
        if tm_tvs(h, tm_b(h, t), big, fuel - 1) == 0:
            return 0
    mm_put(h, t, 0, 1)
    return 1


def ty_col(h, o, t, fuel):
    if fuel == 0:
        return 0
    kind = ty_kind(h, t)
    if kind == 1:
        if env_find(o, ty_name(h, t)) == NONE:
            return env_add(o, ty_name(h, t), 0)
        return 1
    if kind == 2:
        return 1
    if ty_col(h, o, ty_a(h, t), fuel - 1) == 0:
        return 0
    if kind == 3:
        return 1
    return ty_col(h, o, ty_b(h, t), fuel - 1)


def tm_col(h, o, t, fuel):
    if fuel == 0:
        return 0
    if mm_get(h, t, 0) == 1:
        return 1
    if ty_col(h, o, tm_ty(h, t), FUEL) == 0:
        return 0
    kind = tm_kind(h, t)
    if kind == 4:
        if tm_col(h, o, tm_a(h, t), fuel - 1) == 0:
            return 0
    if kind >= 4:
        if tm_col(h, o, tm_b(h, t), fuel - 1) == 0:
            return 0
    mm_put(h, t, 0, 1)
    return 1


def hy_len(o, p):
    return get(o, p)


def hy_at(o, p, i):
    return get(o, p + 1 + i)


def hy_has(o, p, t):
    n = hy_len(o, p)
    i = 0
    while i < n:
        if hy_at(o, p, i) == t:
            return 1
        i += 1
    return 0


def hy_push(o, top, k, v):
    if top + 1 + k < HPE:
        put(o, top + 1 + k, v)
        return k + 1
    return NONE


def hy_close(o, top, k):
    if k == NONE or top + 1 + k >= HPE:
        return NONE
    put(o, top, k)
    put(o, O_HP, top + 1 + k)
    return top


def hy_union(o, p, q):
    if p == NONE or q == NONE:
        return NONE
    n, m = hy_len(o, p), hy_len(o, q)
    if n == 0 or p == q:
        return q
    if m == 0:
        return p
    top = get(o, O_HP)
    i = j = k = 0
    while i < n or j < m:
        if k == NONE:
            return NONE
        if j >= m:
            k = hy_push(o, top, k, hy_at(o, p, i))
            i += 1
        elif i >= n:
            k = hy_push(o, top, k, hy_at(o, q, j))
            j += 1
        else:
            x, y = hy_at(o, p, i), hy_at(o, q, j)
            if x < y:
                k = hy_push(o, top, k, x)
                i += 1
            elif y < x:
                k = hy_push(o, top, k, y)
                j += 1
            else:
                k = hy_push(o, top, k, x)
                i += 1
                j += 1
    return hy_close(o, top, k)


def hy_del(o, p, t):
    if p == NONE:
        return NONE
    if hy_has(o, p, t) == 0:
        return p
    n = hy_len(o, p)
    if n == 1:
        return HPB
    top = get(o, O_HP)
    i = k = 0
    while i < n:
        if k == NONE:
            return NONE
        x = hy_at(o, p, i)
        if x != t:
            k = hy_push(o, top, k, x)
        i += 1
    return hy_close(o, top, k)


def hy_ins(o, p, t):
    if p == NONE or t == NONE:
        return NONE
    if hy_has(o, p, t) == 1:
        return p
    n = hy_len(o, p)
    top = get(o, O_HP)
    i = k = 0
    done = 0
    while i < n:
        if k == NONE:
            return NONE
        x = hy_at(o, p, i)
        if done == 0 and t < x:
            k = hy_push(o, top, k, t)
            done = 1
        else:
            k = hy_push(o, top, k, x)
            i += 1
    if k == NONE:
        return NONE
    if done == 0:
        k = hy_push(o, top, k, t)
    return hy_close(o, top, k)


def th_add(o, hy, c):
    if hy == NONE or c == NONE:
        return 0
    n = get(o, O_NTH)
    if n >= MAXTH:
        return 0
    put(o, THB + 2 * n, hy)
    put(o, THB + 2 * n + 1, c)
    put(o, O_NTH, n + 1)
    return 1


def th_ok(o, i):
    return 1 if i < get(o, O_NTH) else 0


def th_h(o, i):
    return get(o, THB + 2 * i)


def th_c(o, i):
    return get(o, THB + 2 * i + 1)


def arg(o, i):
    return get(o, ARGB + i)


def tid(o, i):
    if i < get(o, O_NTY):
        return get(o, TIB + i)
    return NONE


def mid(o, i):
    if i < get(o, O_NTM):
        return get(o, MIB + i)
    return NONE


def ti_add(o, t):
    if t == NONE:
        return 0
    n = get(o, O_NTY)
    if n >= MAXTI:
        return 0
    put(o, TIB + n, t)
    put(o, O_NTY, n + 1)
    return 1


def mi_add(o, t):
    if t == NONE:
        return 0
    n = get(o, O_NTM)
    if n >= MAXMI:
        return 0
    put(o, MIB + n, t)
    put(o, O_NTM, n + 1)
    return 1


def d_tv(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    return ti_add(o, ty_mk(h, 1, arg(o, 0), 0, 0))


def d_ta(o, h):
    n = get(o, O_ARGC)
    if n < 1 or n > 3:
        return 0
    name = arg(o, 0)
    if nf_get(o, name, 4) != n:
        return 0
    a = b = 0
    if n >= 2:
        a = tid(o, arg(o, 1))
        if a == NONE:
            return 0
    if n == 3:
        b = tid(o, arg(o, 2))
        if b == NONE:
            return 0
    return ti_add(o, ty_mk(h, n + 1, name, a, b))


def d_v(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    return mi_add(o, mk_var(h, arg(o, 0), tid(o, arg(o, 1))))


def c_chk(o, h, name, ty):
    g = nf_get(o, name, 2)
    if g == 0 or ty == NONE:
        return NONE
    put(o, O_ENVN, 0)
    if ty_match(h, o, g - 1, ty, FUEL) == 0:
        return NONE
    return mk_const(h, name, ty)


def d_c(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    return mi_add(o, c_chk(o, h, arg(o, 0), tid(o, arg(o, 1))))


def d_b(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    return mi_add(o, mk_bound(h, arg(o, 0), tid(o, arg(o, 1))))


def d_a(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    return mi_add(o, mk_app(h, mid(o, arg(o, 0)), mid(o, arg(o, 1))))


def d_l(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    ty, body = tid(o, arg(o, 0)), mid(o, arg(o, 1))
    if ty == NONE or body == NONE:
        return 0
    return mi_add(o, lam_chk(h, ty, body))


def d_begin(o, h):
    if get(o, O_ARGC) != 0:
        return 0
    put(o, O_NTY, 0)
    put(o, O_NTM, 0)
    put(o, O_NTH, 0)
    return 1


def d_seal(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    n, i = arg(o, 0), arg(o, 1)
    if n >= MAXSL or th_ok(o, i) == 0:
        return 0
    if get(o, SLB + 2 * n) != 0:
        return 0
    put(o, SLB + 2 * n, th_h(o, i) + 1)
    put(o, SLB + 2 * n + 1, th_c(o, i))
    return 1


def d_define(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    name, t = arg(o, 0), mid(o, arg(o, 1))
    if t == NONE or nf_get(o, name, 2) != 0:
        return 0
    if tm_free(h, t) != 0 or tm_loose(h, t) != 0:
        return 0
    if mm_new(h) == 0:
        return 0
    if tm_tvs(h, t, tm_ty(h, t), FUEL) == 0:
        return 0
    nf_put(o, name, 2, tm_ty(h, t) + 1)
    nf_put(o, name, 3, t + 1)
    return 1


def d_thm(o, h):
    if get(o, O_ARGC) != 3:
        return 0
    name, i, t = arg(o, 0), arg(o, 1), mid(o, arg(o, 2))
    if th_ok(o, i) == 0 or t == NONE:
        return 0
    if hy_len(o, th_h(o, i)) != 0 or th_c(o, i) != t or tm_free(h, t) != 0:
        return 0
    if get(o, O_KIND) == 12:
        put(o, O_PROVED, 1)
        return 1
    if nf_get(o, name, 7) != 0:
        return 0
    nf_put(o, name, 7, 1)
    return 1


def d_deftype(o, h):
    if get(o, O_ARGC) != 4:
        return 0
    name, ab, rp, i = arg(o, 0), arg(o, 1), arg(o, 2), arg(o, 3)
    if th_ok(o, i) == 0 or hy_len(o, th_h(o, i)) != 0:
        return 0
    if nf_get(o, name, 4) != 0 or ab == rp or nf_get(o, ab, 2) != 0 or nf_get(o, rp, 2) != 0:
        return 0
    c = th_c(o, i)
    if tm_kind(h, c) != 4:
        return 0
    p, w = tm_a(h, c), tm_b(h, c)
    if tm_free(h, p) != 0:
        return 0
    put(o, O_ENVN, 0)
    if mm_new(h) == 0:
        return 0
    if tm_col(h, o, p, FUEL) == 0:
        return 0
    n = get(o, O_ENVN)
    if n > 2:
        return 0
    old = tm_ty(h, w)
    if n == 0:
        new = ty_mk(h, 2, name, 0, 0)
    elif n == 1:
        new = ty_mk(h, 3, name, ty_mk(h, 1, get(o, ENB), 0, 0), 0)
    else:
        x, y = get(o, ENB), get(o, ENB + 2)
        if nm_lt(o, y, x) == 1:
            x, y = y, x
        new = ty_mk(h, 4, name, ty_mk(h, 1, x, 0, 0), ty_mk(h, 1, y, 0, 0))
    tab, trp = ty_fun(h, old, new), ty_fun(h, new, old)
    cab, crp = mk_const(h, ab, tab), mk_const(h, rp, trp)
    a, r = mk_var(h, N_a, new), mk_var(h, N_r, old)
    first = mk_eq(h, mk_app(h, cab, mk_app(h, crp, a)), a)
    second = mk_eq(h, mk_app(h, p, r), mk_eq(h, mk_app(h, crp, mk_app(h, cab, r)), r))
    if first == NONE or second == NONE:
        return 0
    nf_put(o, name, 4, n + 1)
    nf_put(o, ab, 2, tab + 1)
    nf_put(o, rp, 2, trp + 1)
    nf_put(o, name, 5, first + 1)
    nf_put(o, name, 6, second + 1)
    return 1


def r_refl(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    t = mid(o, arg(o, 0))
    if t == NONE or tm_loose(h, t) != 0:
        return 0
    return th_add(o, HPB, mk_eq(h, t, t))


def r_trans(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    i, j = arg(o, 0), arg(o, 1)
    if th_ok(o, i) == 0 or th_ok(o, j) == 0:
        return 0
    c1, c2 = th_c(o, i), th_c(o, j)
    a, c = eq_l(h, c1), eq_l(h, c2)
    if a == NONE or c == NONE or tm_b(h, c1) != c:
        return 0
    return th_add(o, hy_union(o, th_h(o, i), th_h(o, j)), mk_eq(h, a, tm_b(h, c2)))


def r_comb(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    i, j = arg(o, 0), arg(o, 1)
    if th_ok(o, i) == 0 or th_ok(o, j) == 0:
        return 0
    c1, c2 = th_c(o, i), th_c(o, j)
    f, x = eq_l(h, c1), eq_l(h, c2)
    if f == NONE or x == NONE:
        return 0
    l = mk_app(h, f, x)
    r = mk_app(h, tm_b(h, c1), tm_b(h, c2))
    return th_add(o, hy_union(o, th_h(o, i), th_h(o, j)), mk_eq(h, l, r))


def r_abs(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    x, i = mid(o, arg(o, 0)), arg(o, 1)
    if x == NONE or th_ok(o, i) == 0 or tm_kind(h, x) != 1:
        return 0
    hy, c = th_h(o, i), th_c(o, i)
    n = hy_len(o, hy)
    if mm_new(h) == 0:
        return 0
    k = 0
    while k < n:
        if tm_occ(h, hy_at(o, hy, k), x, FUEL) == 1:
            return 0
        k += 1
    a = eq_l(h, c)
    if a == NONE:
        return 0
    l = t_abs(h, x, a)
    r = t_abs(h, x, tm_b(h, c))
    return th_add(o, hy, mk_eq(h, l, r))


def r_beta(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    t = mid(o, arg(o, 0))
    if t == NONE:
        return 0
    return th_add(o, HPB, mk_eq(h, t, t_beta(h, t)))


def r_assume(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    t = mid(o, arg(o, 0))
    if t == NONE or tm_loose(h, t) != 0 or tm_ty(h, t) != ty_bool(h):
        return 0
    top = get(o, O_HP)
    return th_add(o, hy_close(o, top, hy_push(o, top, 0, t)), t)


def r_eqmp(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    i, j = arg(o, 0), arg(o, 1)
    if th_ok(o, i) == 0 or th_ok(o, j) == 0:
        return 0
    c1 = th_c(o, i)
    a = eq_l(h, c1)
    if a == NONE or a != th_c(o, j):
        return 0
    return th_add(o, hy_union(o, th_h(o, i), th_h(o, j)), tm_b(h, c1))


def r_deduct(o, h):
    if get(o, O_ARGC) != 2:
        return 0
    i, j = arg(o, 0), arg(o, 1)
    if th_ok(o, i) == 0 or th_ok(o, j) == 0:
        return 0
    c1, c2 = th_c(o, i), th_c(o, j)
    h1 = hy_del(o, th_h(o, i), c2)
    h2 = hy_del(o, th_h(o, j), c1)
    return th_add(o, hy_union(o, h1, h2), mk_eq(h, c1, c2))


def map_hyps(o, h, hy, mode):
    n = hy_len(o, hy)
    out = HPB
    k = 0
    while k < n:
        if mode == 0:
            t = rb_ty(h, o, hy_at(o, hy, k), FUEL)
        else:
            t = rb_sub(h, o, hy_at(o, hy, k), FUEL)
        out = hy_ins(o, out, t)
        if out == NONE:
            return NONE
        k += 1
    return out


def r_insttype(o, h):
    n = get(o, O_ARGC)
    if n < 1 or n % 2 != 1 or n == NONE:
        return 0
    i = arg(o, 0)
    if th_ok(o, i) == 0:
        return 0
    put(o, O_ENVN, 0)
    k = 1
    while k < n:
        ty = tid(o, arg(o, k + 1))
        if ty == NONE:
            return 0
        if env_find(o, arg(o, k)) == NONE:
            if env_add(o, arg(o, k), ty) == 0:
                return 0
        k += 2
    if mm_new(h) == 0:
        return 0
    hy = map_hyps(o, h, th_h(o, i), 0)
    return th_add(o, hy, rb_ty(h, o, th_c(o, i), FUEL))


def r_inst(o, h):
    n = get(o, O_ARGC)
    if n < 1 or n % 2 != 1 or n == NONE:
        return 0
    i = arg(o, 0)
    if th_ok(o, i) == 0:
        return 0
    put(o, O_ENVN, 0)
    k = 1
    while k < n:
        x, t = mid(o, arg(o, k)), mid(o, arg(o, k + 1))
        if x == NONE or t == NONE:
            return 0
        if tm_kind(h, x) != 1 or tm_loose(h, t) != 0 or tm_ty(h, x) != tm_ty(h, t):
            return 0
        if env_find(o, x) == NONE:
            if env_add(o, x, t) == 0:
                return 0
        k += 2
    if mm_new(h) == 0:
        return 0
    hy = map_hyps(o, h, th_h(o, i), 1)
    return th_add(o, hy, rb_sub(h, o, th_c(o, i), FUEL))


def r_def(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    name = arg(o, 0)
    d = nf_get(o, name, 3)
    if d == 0:
        return 0
    return th_add(o, HPB, mk_eq(h, mk_const(h, name, nf_get(o, name, 2) - 1), d - 1))


def r_absrep(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    f = 5 if get(o, O_KIND) == 25 else 6
    d = nf_get(o, arg(o, 0), f)
    if d == 0:
        return 0
    return th_add(o, HPB, d - 1)


def r_sealed(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    n = arg(o, 0)
    if n >= MAXSL or get(o, SLB + 2 * n) == 0:
        return 0
    return th_add(o, get(o, SLB + 2 * n) - 1, get(o, SLB + 2 * n + 1))


def lg_op2(h, name, a, b):
    bo = ty_bool(h)
    ty = ty_fun(h, tm_ty(h, a), ty_fun(h, tm_ty(h, b), bo))
    return mk_app(h, mk_app(h, mk_const(h, name, ty), a), b)


def lg_op1(h, name, a):
    bo = ty_bool(h)
    return mk_app(h, mk_const(h, name, ty_fun(h, tm_ty(h, a), bo)), a)


def lg_all(h, x, body):
    return lg_op1(h, N_ALL, t_abs(h, x, body))


def lg_true(h):
    return mk_const(h, N_T, ty_bool(h))


def lg_same(o, name, t):
    if t == NONE:
        return 0
    if nf_get(o, name, 3) == t + 1:
        return 1
    return 0


def lg_t(o, h):
    p = mk_var(h, N_p, ty_bool(h))
    i = t_abs(h, p, p)
    return lg_same(o, N_T, mk_eq(h, i, i))


def lg_and(o, h):
    bo = ty_bool(h)
    p, q = mk_var(h, N_p, bo), mk_var(h, N_q, bo)
    f = mk_var(h, N_f, ty_fun(h, bo, ty_fun(h, bo, bo)))
    l = t_abs(h, f, mk_app(h, mk_app(h, f, p), q))
    r = t_abs(h, f, mk_app(h, mk_app(h, f, lg_true(h)), lg_true(h)))
    return lg_same(o, N_AND, t_abs(h, p, t_abs(h, q, mk_eq(h, l, r))))


def lg_imp(o, h):
    bo = ty_bool(h)
    p, q = mk_var(h, N_p, bo), mk_var(h, N_q, bo)
    return lg_same(o, N_IMP, t_abs(h, p, t_abs(h, q, mk_eq(h, lg_op2(h, N_AND, p, q), p))))


def lg_tya(h):
    return ty_mk(h, 1, N_A, 0, 0)


def lg_forall(o, h):
    a = lg_tya(h)
    pr = mk_var(h, N_P, ty_fun(h, a, ty_bool(h)))
    x = mk_var(h, N_x, a)
    return lg_same(o, N_ALL, t_abs(h, pr, mk_eq(h, pr, t_abs(h, x, lg_true(h)))))


def lg_ex(o, h):
    a = lg_tya(h)
    bo = ty_bool(h)
    pr = mk_var(h, N_P, ty_fun(h, a, bo))
    x = mk_var(h, N_x, a)
    q = mk_var(h, N_q, bo)
    inner = lg_all(h, x, lg_op2(h, N_IMP, mk_app(h, pr, x), q))
    return lg_same(o, N_EX, t_abs(h, pr, lg_all(h, q, lg_op2(h, N_IMP, inner, q))))


def lg_or(o, h):
    bo = ty_bool(h)
    p, q, r = mk_var(h, N_p, bo), mk_var(h, N_q, bo), mk_var(h, N_r, bo)
    b = lg_op2(h, N_IMP, lg_op2(h, N_IMP, p, r), lg_op2(h, N_IMP, lg_op2(h, N_IMP, q, r), r))
    return lg_same(o, N_OR, t_abs(h, p, t_abs(h, q, lg_all(h, r, b))))


def lg_f(o, h):
    p = mk_var(h, N_p, ty_bool(h))
    return lg_same(o, N_F, lg_all(h, p, p))


def lg_not(o, h):
    bo = ty_bool(h)
    p = mk_var(h, N_p, bo)
    return lg_same(o, N_NOT, t_abs(h, p, lg_op2(h, N_IMP, p, mk_const(h, N_F, bo))))


def lg_oo(o, h):
    a, b = lg_tya(h), ty_mk(h, 1, N_B, 0, 0)
    g = mk_var(h, N_f, ty_fun(h, a, b))
    x, y = mk_var(h, N_x, a), mk_var(h, N_y, a)
    body = lg_op2(h, N_IMP, mk_eq(h, mk_app(h, g, x), mk_app(h, g, y)), mk_eq(h, x, y))
    return lg_same(o, N_OO, t_abs(h, g, lg_all(h, x, lg_all(h, y, body))))


def lg_onto(o, h):
    a, b = lg_tya(h), ty_mk(h, 1, N_B, 0, 0)
    g = mk_var(h, N_f, ty_fun(h, a, b))
    x, z = mk_var(h, N_x, a), mk_var(h, N_y, b)
    ex = lg_op1(h, N_EX, t_abs(h, x, mk_eq(h, z, mk_app(h, g, x))))
    return lg_same(o, N_ONTO, t_abs(h, g, lg_all(h, z, ex)))


def lg_check(o, h):
    if lg_t(o, h) == 0 or lg_and(o, h) == 0 or lg_imp(o, h) == 0 or lg_forall(o, h) == 0:
        return 0
    if lg_ex(o, h) == 0 or lg_or(o, h) == 0 or lg_f(o, h) == 0 or lg_not(o, h) == 0:
        return 0
    if lg_oo(o, h) == 0 or lg_onto(o, h) == 0:
        return 0
    return 1


def ax_eta(h):
    a, b = lg_tya(h), ty_mk(h, 1, N_B, 0, 0)
    f, x = mk_var(h, N_f, ty_fun(h, a, b)), mk_var(h, N_x, a)
    return mk_eq(h, t_abs(h, x, mk_app(h, f, x)), f)


def ax_select(h):
    a = lg_tya(h)
    pt = ty_fun(h, a, ty_bool(h))
    p, x = mk_var(h, N_P, pt), mk_var(h, N_x, a)
    s = mk_const(h, N_SEL, ty_fun(h, pt, a))
    return lg_op2(h, N_IMP, mk_app(h, p, x), mk_app(h, p, mk_app(h, s, p)))


def ax_inf(h):
    ind = ty_mk(h, 2, N_IND, 0, 0)
    f = mk_var(h, N_f, ty_fun(h, ind, ind))
    body = lg_op2(h, N_AND, lg_op1(h, N_OO, f), lg_op1(h, N_NOT, lg_op1(h, N_ONTO, f)))
    return lg_op1(h, N_EX, t_abs(h, f, body))


def r_axiom(o, h):
    if get(o, O_ARGC) != 1:
        return 0
    if lg_check(o, h) == 0:
        return 0
    name = arg(o, 0)
    if name == N_ETA:
        return th_add(o, HPB, ax_eta(h))
    if name == N_SELECT:
        return th_add(o, HPB, ax_select(h))
    if name == N_INF:
        return th_add(o, HPB, ax_inf(h))
    return 0


KW = ["begin", "seal", "tv", "ta", "v", "c", "b", "a", "l", "define", "deftype", "theorem", "lemma", "REFL", "TRANS", "COMB", "ABS", "BETA", "ASSUME", "EQMP", "DEDUCT", "INSTTYPE", "INST", "DEF", "ABSREP", "REPABS", "AXIOM", "SEALED"]


def kw(inp, s, e):
    w = bytes(inp[s:e]).decode("latin1")
    return KW.index(w) + 1 if w in KW else 0


def line_end(inp, p):
    i = p
    while i < len(inp):
        if inp[i] == 10:
            return i
        i += 1
    return i


def tok_end(inp, p, e):
    i = p
    while i < e:
        if inp[i] == 32:
            return i
        i += 1
    return i


def skip_sp(inp, p, e):
    i = p
    while i < e:
        if inp[i] != 32:
            return i
        i += 1
    return i


def clean(inp, p, e):
    i = p
    while i < e:
        if inp[i] < 32 or inp[i] > 126:
            return 0
        i += 1
    return 1


def num(inp, s, e):
    if e - s > 9 or e == s:
        return NONE
    v = 0
    i = s
    while i < e:
        c = inp[i]
        if c < 48 or c > 57:
            return NONE
        v = v * 10 + (c - 48)
        i += 1
    return v


def is_name(kind, i):
    if kind == 11:
        return 1 if i < 3 else 0
    if kind == 22:
        return i % 2
    if i != 0:
        return 0
    if kind in (3, 4, 5, 6, 10, 12, 13, 24, 25, 26, 27):
        return 1
    return 0


def scan(inp, o, p, e):
    s = skip_sp(inp, p, e)
    t = tok_end(inp, s, e)
    kind = kw(inp, s, t)
    put(o, O_KIND, kind)
    n = 0
    s = skip_sp(inp, t, e)
    while s < e:
        t = tok_end(inp, s, e)
        if n >= MAXARG:
            put(o, O_ARGC, NONE)
            return 0
        if is_name(kind, n) == 1:
            v = nm_intern(inp, o, s, t)
        else:
            v = num(inp, s, t)
        if v == NONE:
            put(o, O_ARGC, NONE)
            return 0
        put(o, ARGB + n, v)
        n += 1
        s = skip_sp(inp, t, e)
    put(o, O_ARGC, n)
    return kind


def rule(o, h, kind):
    if kind == 14:
        return r_refl(o, h)
    if kind == 15:
        return r_trans(o, h)
    if kind == 16:
        return r_comb(o, h)
    if kind == 17:
        return r_abs(o, h)
    if kind == 18:
        return r_beta(o, h)
    if kind == 19:
        return r_assume(o, h)
    if kind == 20:
        return r_eqmp(o, h)
    if kind == 21:
        return r_deduct(o, h)
    if kind == 22:
        return r_insttype(o, h)
    if kind == 23:
        return r_inst(o, h)
    if kind == 24:
        return r_def(o, h)
    if kind == 25 or kind == 26:
        return r_absrep(o, h)
    if kind == 27:
        return r_axiom(o, h)
    return r_sealed(o, h)


def decl(o, h, kind):
    if kind == 1:
        return d_begin(o, h)
    if kind == 2:
        return d_seal(o, h)
    if kind == 3:
        return d_tv(o, h)
    if kind == 4:
        return d_ta(o, h)
    if kind == 5:
        return d_v(o, h)
    if kind == 6:
        return d_c(o, h)
    if kind == 7:
        return d_b(o, h)
    if kind == 8:
        return d_a(o, h)
    if kind == 9:
        return d_l(o, h)
    if kind == 10:
        return d_define(o, h)
    if kind == 11:
        return d_deftype(o, h)
    return d_thm(o, h)


def step(o, h, kind):
    if kind == 0:
        return 0
    c = 1 if kind == 2 or (kind >= 10 and kind <= 13) else 0
    put(o, O_CLOSED, c)
    if kind >= 14:
        put(o, O_STEPS, get(o, O_STEPS) + 1)
        return rule(o, h, kind)
    return decl(o, h, kind)


NAMES = ["bool", "fun", "=", "@", "ind", "'a", "'b", "T", "/\\", "==>", "!", "?", "\\/", "F", "~", "ONE_ONE", "ONTO", "p", "q", "r", "f", "P", "x", "y", "a", "eta", "select", "infinity"]


def init(o, h):
    for i in range(32):
        put(o, i, 0)
    put(o, O_HP, HPB + 1)
    put(o, HPB, 0)
    put(o, O_CLOSED, 1)
    for k in range(MAXSL):
        put(o, SLB + 2 * k, 0)
    for w in NAMES:
        top = get(o, O_NPOOL)
        for j, ch in enumerate(w.encode()):
            o[NPB + top + j] = ch
        nm_reg(o, len(w))
    nf_put(o, N_BOOL, 4, 1)
    nf_put(o, N_IND, 4, 1)
    nf_put(o, N_FUN, 4, 3)
    bo = ty_bool(h)
    a = ty_mk(h, 1, N_A, 0, 0)
    nf_put(o, N_EQ, 2, ty_fun(h, a, ty_fun(h, a, bo)) + 1)
    nf_put(o, N_SEL, 2, ty_fun(h, ty_fun(h, a, bo), a) + 1)
    return 1


def header(inp):
    w = b"pel-hol-3\n"
    if len(inp) < 10:
        return 0
    for i in range(10):
        if inp[i] != w[i]:
            return 0
    return 1


def run(inp, o, h):
    init(o, h)
    if header(inp) == 0:
        return 0, 1
    p = 10
    ln = 2
    while p < len(inp):
        e = line_end(inp, p)
        if e >= len(inp):
            return 0, ln
        if clean(inp, p, e) == 0:
            return 0, ln
        kind = scan(inp, o, p, e)
        if step(o, h, kind) == 0:
            return 0, ln
        p = e + 1
        ln += 1
    if get(o, O_CLOSED) == 0 or get(o, O_PROVED) == 0:
        return 0, ln
    if lg_check(o, h) == 0:
        return 0, ln
    return 1, get(o, O_STEPS)


if __name__ == "__main__":
    inp = open(sys.argv[1], "rb").read()
    o, h = bytearray(1048576), bytearray(1048576)
    ok, n = run(inp, o, h)
    print(("accepted " if ok else "rejected ") + str(n))
    print("terms", get(h, 0), "types", get(h, 1), "names", get(o, O_NNAME), "hp", get(o, O_HP) - HPB, "depth", maxdepth[0], file=sys.stderr)
