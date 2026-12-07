import sys
import threading


def tyapp(op, *args):
    return ("a", op, tuple(args))


def tyvar(n):
    return ("v", n)


BOOL, IND, NUM = tyapp("bool"), tyapp("ind"), tyapp("num")
A = tyvar("A")
ARITY = {"bool": 0, "ind": 0, "->": 2, "num": 0}


def fun(*ts):
    r = ts[-1]
    for t in reversed(ts[:-1]):
        r = tyapp("->", t, r)
    return r


def dest_fun(ty):
    assert ty[0] == "a" and ty[1] == "->", ty
    return ty[2]


def tysubst(env, ty):
    if not env:
        return ty
    if ty[0] == "v":
        return env.get(ty[1], ty)
    return ("a", ty[1], tuple(tysubst(env, a) for a in ty[2]))


def tyvars(ty, out):
    if ty[0] == "v":
        out.add(ty[1])
    else:
        for a in ty[2]:
            tyvars(a, out)
    return out


def tymatch(p, t, env, fixed):
    if p[0] == "v" and p[1] not in fixed:
        if p[1] in env:
            return env[p[1]] == t
        env[p[1]] = t
        return True
    if p[0] == "v":
        return p == t
    return t[0] == "a" and p[1] == t[1] and all(tymatch(x, y, env, fixed) for x, y in zip(p[2], t[2]))


class Tm:
    __slots__ = ("tag", "a", "b", "ty", "fv")


TABLE = {}
SIG = {"=": fun(A, A, BOOL), "select": fun(fun(A, BOOL), A)}


def _make(key, tag, a, b, ty, fv):
    t = TABLE.get(key)
    if t is None:
        t = Tm()
        t.tag, t.a, t.b, t.ty = tag, a, b, ty
        t.fv = fv if fv is not None else frozenset([t])
        TABLE[key] = t
    return t


def var(n, ty):
    return _make(("V", n, ty), "V", n, None, ty, None)


def const(n, ty):
    assert n in SIG, n
    assert tymatch(SIG[n], ty, {}, ()), (n, ty)
    return _make(("C", n, ty), "C", n, None, ty, frozenset())


def comb(f, x):
    a, r = dest_fun(f.ty)
    assert a == x.ty, ("comb", show(f), show(x))
    return _make(("A", id(f), id(x)), "A", f, x, r, f.fv | x.fv)


def lam(v, b):
    assert v.tag == "V"
    return _make(("L", id(v), id(b)), "L", v, b, fun(v.ty, b.ty), b.fv - {v})


DB, DBMEMO = {}, {}


def db(t, env=()):
    if not env or not any(v in t.fv for v in env):
        r = DBMEMO.get(id(t))
        if r is not None:
            return r
        env = ()
    if t.tag == "V":
        key = ("B", env.index(t)) if t in env else ("V", id(t))
    elif t.tag == "C":
        key = ("C", id(t))
    elif t.tag == "A":
        key = ("A", db(t.a, env), db(t.b, env))
    else:
        key = ("L", t.a.ty, db(t.b, (t.a,) + env))
    r = DB.setdefault(key, len(DB))
    if not env:
        DBMEMO[id(t)] = r
    return r


def aconv(a, b):
    return a is b or db(a) == db(b)


def variant(avoid, v):
    names = {x.a for x in avoid}
    n = v.a
    while n in names:
        n += "'"
    return var(n, v.ty)


def vsubst(theta, t):
    theta = {v: s for v, s in theta.items() if v in t.fv and v is not s}
    return _vs(theta, t) if theta else t


def _vs(theta, t):
    if not any(v in t.fv for v in theta):
        return t
    if t.tag == "V":
        return theta.get(t, t)
    if t.tag == "A":
        return comb(_vs(theta, t.a), _vs(theta, t.b))
    v, b = t.a, t.b
    inner = {x: s for x, s in theta.items() if x is not v and x in b.fv}
    if not inner:
        return t
    if any(v in s.fv for s in inner.values()):
        avoid = set(b.fv)
        for s in inner.values():
            avoid |= s.fv
        v2 = variant(avoid, v)
        b = _vs({v: v2}, b)
        v = v2
    return lam(v, _vs(inner, b))


def inst_type(env, t, memo=None):
    if not env:
        return t
    memo = {} if memo is None else memo
    r = memo.get(id(t))
    if r is not None:
        return r
    if t.tag == "V":
        r = var(t.a, tysubst(env, t.ty))
    elif t.tag == "C":
        ty = tysubst(env, t.ty)
        r = _make(("C", t.a, ty), "C", t.a, None, ty, frozenset())
    elif t.tag == "A":
        r = comb(inst_type(env, t.a, memo), inst_type(env, t.b, memo))
    else:
        v, b = t.a, t.b
        v2 = inst_type(env, v, memo)
        if any(inst_type(env, x, memo) is v2 for x in b.fv if x is not v):
            fresh = variant(b.fv | {var(x.a, tysubst(env, x.ty)) for x in b.fv}, v)
            b = vsubst({v: fresh}, b)
            v, v2 = fresh, inst_type(env, fresh, memo)
        r = lam(v2, inst_type(env, b, memo))
    memo[id(t)] = r
    return r


def term_tyvars(t, out):
    tyvars(t.ty, out)
    if t.tag == "A":
        term_tyvars(t.a, out)
        term_tyvars(t.b, out)
    elif t.tag == "L":
        term_tyvars(t.a, out)
        term_tyvars(t.b, out)
    return out


def mk_eq(a, b):
    return comb(comb(const("=", fun(a.ty, a.ty, BOOL)), a), b)


def dest_eq(t):
    assert t.tag == "A" and t.a.tag == "A" and t.a.a.tag == "C" and t.a.a.a == "=", show(t)
    return t.a.b, t.b


def is_eq(t):
    return t.tag == "A" and t.a.tag == "A" and t.a.a.tag == "C" and t.a.a.a == "="


def dest_bin(op, t):
    if t.tag == "A" and t.a.tag == "A" and t.a.a.tag == "C" and t.a.a.a == op:
        return t.a.b, t.b
    return None


def dest_un(op, t):
    if t.tag == "A" and t.a.tag == "C" and t.a.a == op:
        return t.b
    return None


def show(t):
    if t.tag in "VC":
        return t.a
    if t.tag == "L":
        return f"(\\{t.a.a}. {show(t.b)})"
    return f"({show(t.a)} {show(t.b)})"


class Th:
    __slots__ = ("hyps", "concl", "rule", "args")

    def __init__(self, hyps, concl, rule, args):
        assert concl.ty == BOOL
        self.hyps, self.concl, self.rule, self.args = hyps, concl, rule, args


def hunion(a, b):
    out = list(a)
    for t in b:
        if not any(aconv(t, h) for h in out):
            out.append(t)
    return tuple(out)


def hremove(a, t):
    return tuple(h for h in a if not aconv(h, t))


def REFL(t):
    return Th((), mk_eq(t, t), "refl", (t,))


def TRANS(a, b):
    l, m = dest_eq(a.concl)
    m2, r = dest_eq(b.concl)
    assert aconv(m, m2), ("TRANS", show(m), show(m2))
    return Th(hunion(a.hyps, b.hyps), mk_eq(l, r), "trans", (a, b))


def MK_COMB(a, b):
    f, g = dest_eq(a.concl)
    x, y = dest_eq(b.concl)
    return Th(hunion(a.hyps, b.hyps), mk_eq(comb(f, x), comb(g, y)), "appThm", (a, b))


def ABS(v, a):
    assert not any(v in h.fv for h in a.hyps), "ABS"
    l, r = dest_eq(a.concl)
    return Th(a.hyps, mk_eq(lam(v, l), lam(v, r)), "absThm", (v, a))


def BETA_CONV(t):
    assert t.tag == "A" and t.a.tag == "L", "BETA_CONV"
    return Th((), mk_eq(t, vsubst({t.a.a: t.b}, t.a.b)), "betaConv", (t,))


def ASSUME(t):
    return Th((t,), t, "assume", (t,))


def EQ_MP(a, b):
    p, q = dest_eq(a.concl)
    assert aconv(p, b.concl), ("EQ_MP", show(p), show(b.concl))
    return Th(hunion(a.hyps, b.hyps), q, "eqMp", (a, b))


def DEDUCT(a, b):
    hyps = hunion(hremove(a.hyps, b.concl), hremove(b.hyps, a.concl))
    return Th(hyps, mk_eq(a.concl, b.concl), "deductAntisym", (a, b))


def SUBST(tyin, theta, th):
    tyin = {k: v for k, v in tyin.items() if tyvar(k) != v}
    theta = [(v, s) for v, s in theta if v is not s]
    if not tyin and not theta:
        return th
    memo = {}
    f = lambda t: vsubst(dict(theta), inst_type(tyin, t, memo))
    hyps = ()
    for h in th.hyps:
        hyps = hunion(hyps, (f(h),))
    return Th(hyps, f(th.concl), "subst", (tuple(sorted(tyin.items())), tuple(theta), th))


def INST(theta, th):
    return SUBST({}, list(theta.items()), th)


def SYM(th):
    l, r = dest_eq(th.concl)
    return Th(th.hyps, mk_eq(r, l), "sym", (th,))


def PROVE_HYP(a, b):
    if any(aconv(h, a.concl) for h in b.hyps):
        return Th(hunion(a.hyps, hremove(b.hyps, a.concl)), b.concl, "proveHyp", (a, b))
    return b


def AXIOM(t):
    return Th((), t, "axiom", (t,))


FILES = []


def begin(name):
    FILES.append({"name": name, "events": [], "defined": set(), "exports": {}})


def DEFINE(name, t):
    assert name not in SIG
    SIG[name] = t.ty
    th = Th((), mk_eq(const(name, t.ty), t), "define", (name, t))
    FILES[-1]["events"].append(("def", name, th))
    FILES[-1]["defined"].add(name)
    return th


def TYPEDEF(name, absn, repn, th):
    pred, w = th.concl.a, th.concl.b
    params = sorted(term_tyvars(pred, set()))
    ARITY[name] = len(params)
    new, old = tyapp(name, *[tyvar(p) for p in params]), w.ty
    SIG[absn], SIG[repn] = fun(old, new), fun(new, old)
    ab, rp = const(absn, fun(old, new)), const(repn, fun(new, old))
    a, r = var("a", new), var("r", old)
    ev = ["typedef", name, absn, repn, params, th]
    t1 = Th((), mk_eq(lam(r, mk_eq(comb(rp, comb(ab, r)), r)), lam(r, comb(pred, r))), "typedef", (ev, 0))
    t2 = Th((), mk_eq(lam(a, comb(ab, comb(rp, a))), lam(a, a)), "typedef", (ev, 1))
    ev += [t1, t2]
    FILES[-1]["events"].append(tuple(ev))
    FILES[-1]["defined"] |= {name, absn, repn}
    return t1, t2


def EXPORT(name, th):
    assert not th.hyps, name
    assert not th.concl.fv, name
    FILES[-1]["events"].append(("thm", name, th))
    FILES[-1]["exports"][id(th)] = name
    return th


TOKS = ["<=>", "==>", "/\\", "\\/", ">=", "<=", "(", ")", ".", ":", "=", "<", ">", "+", "*", "~", "!", "?", "@", "\\"]
INFIX = {"<=>": (2, "="), "==>": (4, "==>"), "\\/": (6, "\\/"), "/\\": (8, "/\\"), "=": (12, "="), "<": (12, "<"), "<=": (12, "<="), ">": (12, ">"), ">=": (12, ">="), "+": (16, "+"), "*": (20, "*")}
RIGHT = {"==>", "\\/", "/\\", "<=>"}


def lex(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c.isspace():
            i += 1
        elif c.isalnum() or c == "_":
            j = i
            while j < len(s) and (s[j].isalnum() or s[j] in "_'"):
                j += 1
            out.append(s[i:j])
            i = j
        else:
            tok = next(t for t in TOKS if s.startswith(t, i))
            out.append(tok)
            i += len(tok)
    return out


ENV = {}
for n in "m n p q k x1 x2".split():
    ENV[n] = NUM
for n in "t t1 t2 t3 b".split():
    ENV[n] = BOOL


def numeral(n):
    if n == 0:
        return const("_0", NUM)
    return comb(const("BIT1" if n % 2 else "BIT0", fun(NUM, NUM)), numeral(n // 2))


def mk_op(name, *args):
    if name in ("=",):
        ty = fun(args[0].ty, args[0].ty, BOOL)
    elif name in ("!", "?", "select"):
        ty = fun(args[0].ty, BOOL if name != "select" else dest_fun(args[0].ty)[0])
    elif name == "COND":
        ty = fun(BOOL, args[1].ty, args[1].ty, args[1].ty)
    elif name in ("/\\", "\\/", "==>"):
        ty = fun(BOOL, BOOL, BOOL)
    elif name in ("<", "<=", ">", ">="):
        ty = fun(NUM, NUM, BOOL)
    elif name in ("+", "*"):
        ty = fun(NUM, NUM, NUM)
    else:
        ty = SIG[name]
    t = const(name, ty)
    for a in args:
        t = comb(t, a)
    return t


class P:
    def __init__(self, text, env):
        self.toks, self.i, self.env = lex(text), 0, dict(ENV, **env)

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, want=None):
        t = self.toks[self.i]
        assert want is None or t == want, (want, t, self.toks)
        self.i += 1
        return t

    def term(self, prec=0):
        if self.peek() in ("!", "?", "\\", "@"):
            q = self.take()
            vs = []
            while self.peek() != ".":
                vs.append(self.binder())
            self.take(".")
            saved = dict(self.env)
            for v in vs:
                self.env[v.a] = v
            body = self.term()
            self.env = saved
            for v in reversed(vs):
                body = lam(v, body) if q == "\\" else mk_op({"@": "select"}.get(q, q), lam(v, body))
            return body
        left = self.app()
        while self.peek() in INFIX and INFIX[self.peek()][0] >= prec:
            op = self.take()
            p, name = INFIX[op]
            right = self.term(p if op in RIGHT else p + 1)
            left = mk_op(name, left, right)
        return left

    def binder(self):
        if self.peek() == "(":
            self.take("(")
            n = self.take()
            self.take(":")
            ty = self.ty()
            self.take(")")
            return var(n, ty)
        n = self.take()
        ty = self.env[n]
        return ty if isinstance(ty, Tm) else var(n, ty)

    def ty(self):
        n = self.take()
        return {"num": NUM, "bool": BOOL, "A": A}[n]

    def app(self):
        t = self.atom()
        while self.peek() not in (None, ")", ".", ":") and self.peek() not in INFIX:
            t = comb(t, self.atom())
        return t

    def atom(self):
        tok = self.take()
        if tok == "(":
            t = self.term()
            self.take(")")
            return t
        if tok == "~":
            return mk_op("~", self.atom())
        if tok.isdigit():
            return comb(const("NUMERAL", fun(NUM, NUM)), numeral(int(tok)))
        if tok in self.env:
            v = self.env[tok]
            return v if isinstance(v, Tm) else var(tok, v)
        if tok in ("T", "F"):
            return const(tok, BOOL)
        if tok == "if":
            c = self.term()
            self.take("then")
            a = self.term()
            self.take("else")
            b = self.term()
            return mk_op("COND", c, a, b)
        assert tok in SIG and not dest_fun_poly(SIG[tok]), tok
        return const(tok, SIG[tok])


def dest_fun_poly(ty):
    return bool(tyvars(ty, set()))


def tm(text, **env):
    p = P(text, env)
    t = p.term()
    assert p.peek() is None, (text, p.toks[p.i:])
    return t


def rhs(th):
    return dest_eq(th.concl)[1]


def lhs(th):
    return dest_eq(th.concl)[0]


def AP_TERM(f, th):
    return MK_COMB(REFL(f), th)


def AP_THM(th, x):
    return MK_COMB(th, REFL(x))


def unfold(defth, args):
    th = defth
    for x in args:
        th = AP_THM(th, x)
        r = rhs(th)
        if r.a.tag == "L":
            th = TRANS(th, BETA_CONV(r))
    return th


def poly_def(defth, ty):
    c = lhs(defth)
    env = {}
    assert tymatch(c.ty, ty, env, ())
    return SUBST(env, [], defth)


def unfold_app(defth, t):
    args = []
    while t.tag == "A":
        args.insert(0, t.b)
        t = t.a
    return unfold(poly_def(defth, t.ty), args)


def beta_norm(t):
    if t.tag in "VC":
        return None
    if t.tag == "L":
        cb = beta_norm(t.b)
        return ABS(t.a, cb) if cb else None
    cf, cx = beta_norm(t.a), beta_norm(t.b)
    th = MK_COMB(cf or REFL(t.a), cx or REFL(t.b)) if (cf or cx) else None
    cur = rhs(th) if th else t
    if cur.a.tag == "L":
        b = BETA_CONV(cur)
        th = TRANS(th, b) if th else b
        more = beta_norm(rhs(th))
        if more:
            th = TRANS(th, more)
    return th


def CONV_RULE(conv, th):
    c = conv(th.concl)
    return EQ_MP(c, th) if c else th


def CONJ(a, b):
    return PROVE_HYP(b, PROVE_HYP(a, INST({P_: a.concl, Q_: b.concl}, S["conj"])))


def CONJUNCT1(th):
    l, r = dest_bin("/\\", th.concl)
    return PROVE_HYP(th, INST({P_: l, Q_: r}, S["conj1"]))


def CONJUNCT2(th):
    l, r = dest_bin("/\\", th.concl)
    return PROVE_HYP(th, INST({P_: l, Q_: r}, S["conj2"]))


def MP(ith, th):
    a, b = dest_bin("==>", ith.concl)
    assert aconv(a, th.concl), ("MP", show(a), show(th.concl))
    return PROVE_HYP(th, PROVE_HYP(ith, INST({P_: a, Q_: b}, S["mp"])))


def DISCH(a, th):
    both = CONJ(ASSUME(a), th)
    back = CONJUNCT1(ASSUME(both.concl))
    eq = DEDUCT(both, back)
    return EQ_MP(SYM(unfold(DEFS["==>"], [a, th.concl])), eq)


def UNDISCH(th):
    a, _ = dest_bin("==>", th.concl)
    return MP(th, ASSUME(a))


def EQT_INTRO(th):
    return DEDUCT(th, S["truth"])


def EQT_ELIM(th):
    return EQ_MP(SYM(th), S["truth"])


def mk_forall(v, b):
    return mk_op("!", lam(v, b))


def GEN(x, th):
    eq = ABS(x, EQT_INTRO(th))
    return EQ_MP(SYM(unfold_app(DEFS["!"], mk_forall(x, th.concl))), eq)


def GENL(xs, th):
    for x in reversed(xs):
        th = GEN(x, th)
    return th


def SPEC(t, th):
    f = dest_un("!", th.concl)
    eq = EQ_MP(unfold_app(DEFS["!"], th.concl), th)
    at = AP_THM(eq, t)
    l, r = dest_eq(at.concl)
    at = TRANS(at, BETA_CONV(r))
    if f.tag == "L":
        at = TRANS(SYM(BETA_CONV(l)), at)
    return EQT_ELIM(at)


def ISPEC(t, th):
    f = dest_un("!", th.concl)
    env = {}
    assert tymatch(dest_fun(f.ty)[0], t.ty, env, ())
    return SPEC(t, SUBST(env, [], th))


def SPECL(ts, th):
    for t in ts:
        th = ISPEC(t, th)
    return th


def strip_forall(t):
    vs = []
    while True:
        f = dest_un("!", t)
        if f is None or f.tag != "L":
            return vs, t
        vs.append(f.a)
        t = f.b


def SPEC_ALL(th, avoid=()):
    vs, out = [], th
    used = set()
    for h in th.hyps:
        used |= h.fv
    used |= set(avoid)
    while True:
        f = dest_un("!", out.concl)
        if f is None or f.tag != "L":
            return vs, out
        v = f.a
        if v in used:
            v = variant(used | out.concl.fv, v)
        out = SPEC(v, out)
        vs.append(v)


def DISJ1(th, b):
    a = th.concl
    r = variant(a.fv | b.fv, var("r", BOOL))
    ar, br = mk_op("==>", a, r), mk_op("==>", b, r)
    body = DISCH(ar, DISCH(br, MP(ASSUME(ar), th)))
    return EQ_MP(SYM(unfold(DEFS["\\/"], [a, b])), GEN(r, body))


def DISJ2(a, th):
    b = th.concl
    r = variant(a.fv | b.fv, var("r", BOOL))
    ar, br = mk_op("==>", a, r), mk_op("==>", b, r)
    body = DISCH(ar, DISCH(br, MP(ASSUME(br), th)))
    return EQ_MP(SYM(unfold(DEFS["\\/"], [a, b])), GEN(r, body))


def DISJ_CASES(dth, th1, th2):
    a, b = dest_bin("\\/", dth.concl)
    c = th1.concl
    ex = EQ_MP(unfold(DEFS["\\/"], [a, b]), dth)
    sp = SPEC(c, ex)
    return MP(MP(sp, DISCH(a, th1)), DISCH(b, th2))


def CONTR(t, th):
    return SPEC(t, EQ_MP(DEFS["F"], th))


def NOT_ELIM(th):
    a = dest_un("~", th.concl)
    return EQ_MP(unfold(DEFS["~"], [a]), th)


def NOT_INTRO(th):
    a, _ = dest_bin("==>", th.concl)
    return EQ_MP(SYM(unfold(DEFS["~"], [a])), th)


def EQF_INTRO(th):
    a = dest_un("~", th.concl)
    return DEDUCT(CONTR(a, ASSUME(FF)), MP(NOT_ELIM(th), ASSUME(a)))


def EQF_ELIM(th):
    a, _ = dest_eq(th.concl)
    return NOT_INTRO(DISCH(a, EQ_MP(th, ASSUME(a))))


def IMP_ANTISYM(ab, ba):
    return DEDUCT(UNDISCH(ba), UNDISCH(ab))


class Rule:
    __slots__ = ("lhs", "th", "ivars", "fixed")


def rules(*ths):
    out = []
    for th in ths:
        todo = [th]
        while todo:
            th = todo.pop(0)
            if dest_bin("/\\", th.concl):
                todo[:0] = [CONJUNCT1(th), CONJUNCT2(th)]
                continue
            vs, body = SPEC_ALL(th)
            c = body.concl
            if dest_bin("/\\", c):
                todo[:0] = [GENL(vs, CONJUNCT1(body)), GENL(vs, CONJUNCT2(body))]
                continue
            if not is_eq(c):
                inner = dest_un("~", c)
                body = EQF_INTRO(body) if inner is not None else EQT_INTRO(body)
            r = Rule()
            r.lhs, r.th = lhs(body), body
            r.ivars = frozenset(v for v in vs if not any(v in h.fv for h in body.hyps))
            fixed = set()
            for h in body.hyps:
                term_tyvars(h, fixed)
            r.fixed = fixed
            out.append(r)
    return out


def match(p, t, r, tyenv, venv, bound):
    if p.tag == "V":
        for pv, tv in bound:
            if pv is p:
                return t is tv
        if p in r.ivars:
            if any(tv in t.fv for _, tv in bound):
                return False
            if not tymatch(p.ty, t.ty, tyenv, r.fixed):
                return False
            if p in venv:
                return aconv(venv[p], t)
            venv[p] = t
            return True
        return p is t
    if p.tag == "C":
        return t.tag == "C" and p.a == t.a and tymatch(p.ty, t.ty, tyenv, r.fixed)
    if p.tag == "A":
        return t.tag == "A" and match(p.a, t.a, r, tyenv, venv, bound) and match(p.b, t.b, r, tyenv, venv, bound)
    return t.tag == "L" and tymatch(p.a.ty, t.a.ty, tyenv, r.fixed) and match(p.b, t.b, r, tyenv, venv, bound + ((p.a, t.a),))


def rewr(r, t):
    tyenv, venv = {}, {}
    if not match(r.lhs, t, r, tyenv, venv, ()):
        return None
    memo = {}
    theta = [(inst_type(tyenv, v, memo), s) for v, s in venv.items()]
    th = SUBST(tyenv, theta, r.th)
    assert aconv(lhs(th), t), "rewr"
    return th


def chain(a, b):
    return b if a is None else TRANS(a, b)


def rewrite(rs, t, once=False):
    done = None
    while True:
        for r in rs:
            th = rewr(r, t)
            if th is not None:
                done = chain(done, th)
                t = rhs(th)
                break
        else:
            sub = None
            if t.tag == "A":
                cf, cx = rewrite(rs, t.a, once), rewrite(rs, t.b, once)
                if cf or cx:
                    sub = MK_COMB(cf or REFL(t.a), cx or REFL(t.b))
            elif t.tag == "L":
                cb = rewrite(rs, t.b, once)
                if cb:
                    sub = ABS(t.a, cb)
            if sub is None:
                return done
            done = chain(done, sub)
            t = rhs(sub)
            if once:
                return done
            continue
        if once:
            return done


def prove(goal, rs):
    vs, body = strip_forall(goal)
    th = rewrite(rs, body)
    assert th is not None and rhs(th) is TT, ("prove", show(goal), show(rhs(th)) if th else None)
    return GENL(vs, EQT_ELIM(th))


def induct(goal, base, step):
    n, body = goal.b.a, goal.b.b
    pred = goal.b
    ind = CONV_RULE(beta_norm, SPEC(pred, S["induction"]))
    b = base(vsubst({n: Z}, body))
    ih = ASSUME(body)
    s = step(vsubst({n: mk_op("SUC", n)}, body), ih)
    s = GEN(n, DISCH(body, s))
    return MP(ind, CONJ(b, s))


def by_induct(goal, rs, extra=()):
    vs, body = strip_forall(goal)
    n = vs[0]
    inner = mk_forall(n, GENL_term(vs[1:], body))

    def base(g):
        return prove(g, rs)

    def step(g, ih):
        return prove(g, rules(ih) + rs)

    th = induct(inner, base, step)
    return EQ_MP(REFL(goal), th)


def GENL_term(vs, body):
    for v in reversed(vs):
        body = mk_forall(v, body)
    return body


def write_name(n):
    return '"' + "".join("\\" + c if c in '."\\' else c for c in n) + '"'


class Writer:
    def __init__(self, out, file, earlier_defined, earlier_exports):
        self.out, self.file = out, file
        self.slots = 0
        self.cache = {}
        self.uses = {}
        self.thm_slot = {}
        self.ext_defined = earlier_defined
        self.ext_exports = earlier_exports
        self.inferences = 0

    def line(self, s):
        self.out.append(s)

    def new_slot(self):
        k = self.slots
        self.slots += 1
        self.line(str(k))
        self.line("def")
        return k

    def ref(self, k):
        self.line(str(k))
        self.line("ref")

    def cached(self, key, build):
        k = self.cache.get(key)
        if k is not None:
            self.ref(k)
            return
        build()
        self.cache[key] = self.new_slot()

    def lst(self, items, push):
        for x in items:
            push(x)
        self.line("nil")
        for _ in items:
            self.line("cons")

    def typeop(self, op):
        def build():
            self.line(write_name(op))
            self.line("typeOp")
        self.cached(("op", op), build)

    def ty(self, t):
        def build():
            if t[0] == "v":
                self.line(write_name(t[1]))
                self.line("varType")
            else:
                self.typeop(t[1])
                self.lst(t[2], self.ty)
                self.line("opType")
        self.cached(("ty", t), build)

    def const(self, n):
        def build():
            self.line(write_name(n))
            self.line("const")
        self.cached(("const", n), build)

    def var(self, v):
        def build():
            self.line(write_name(v.a))
            self.ty(v.ty)
            self.line("var")
        self.cached(("var", id(v)), build)

    def term(self, t):
        def build():
            if t.tag == "V":
                self.var(t)
                self.line("varTerm")
            elif t.tag == "C":
                self.const(t.a)
                self.ty(t.ty)
                self.line("constTerm")
            elif t.tag == "A":
                self.term(t.a)
                self.term(t.b)
                self.line("appTerm")
            else:
                self.var(t.a)
                self.term(t.b)
                self.line("absTerm")
        self.cached(("tm", id(t)), build)

    def leaf(self, th):
        if th.rule == "axiom" or id(th) in self.ext_exports:
            return True
        if th.rule == "define" and th.args[0] in self.ext_defined:
            return True
        if th.rule == "typedef" and th.args[0][1] in self.ext_defined:
            return True
        return False

    def count(self, roots):
        stack = list(roots)
        while stack:
            th = stack.pop()
            n = self.uses.get(id(th), 0)
            self.uses[id(th)] = n + 1
            if n or self.leaf(th) or th.rule in ("define", "typedef"):
                continue
            for a in th.args:
                if isinstance(a, Th):
                    stack.append(a)

    def thm(self, th):
        k = self.thm_slot.get(id(th))
        if k is not None:
            left = self.uses[id(th)] - 1
            self.uses[id(th)] = left
            self.line(str(k))
            self.line("ref" if left > 0 or th.rule in ("define", "typedef") else "remove")
            return
        self.uses[id(th)] -= 1
        if self.leaf(th):
            self.lst(th.hyps, self.term)
            self.term(th.concl)
            self.line("axiom")
            self.inferences += 1
        else:
            r, a = th.rule, th.args
            if r in ("refl", "betaConv", "assume"):
                self.term(a[0])
            elif r in ("trans", "appThm", "eqMp", "deductAntisym", "proveHyp"):
                self.thm(a[0])
                self.thm(a[1])
            elif r == "absThm":
                self.var(a[0])
                self.thm(a[1])
            elif r == "sym":
                self.thm(a[0])
            elif r == "subst":
                tyin, theta, base = a

                def pair_ty(p):
                    self.line(write_name(p[0]))
                    self.ty(p[1])
                    self.line("nil")
                    self.line("cons")
                    self.line("cons")

                def pair_tm(p):
                    self.var(p[0])
                    self.term(p[1])
                    self.line("nil")
                    self.line("cons")
                    self.line("cons")
                self.lst(tyin, pair_ty)
                self.lst(theta, pair_tm)
                self.line("nil")
                self.line("cons")
                self.line("cons")
                self.thm(base)
            else:
                raise AssertionError(r)
            self.line(r)
            self.inferences += 1
        if self.uses[id(th)] > 0:
            self.thm_slot[id(th)] = self.new_slot()

    def run(self):
        roots = []
        for ev in self.file["events"]:
            if ev[0] == "thm":
                roots.append(ev[2])
            elif ev[0] == "typedef":
                roots.append(ev[5])
        self.count(roots)
        self.line("6")
        self.line("version")
        for ev in self.file["events"]:
            if ev[0] == "def":
                _, name, th = ev
                self.line(write_name(name))
                self.term(th.args[1])
                self.line("defineConst")
                self.thm_slot[id(th)] = self.new_slot()
                self.line("pop")
                self.cache[("const", name)] = self.new_slot()
                self.line("pop")
                self.uses.setdefault(id(th), 0)
                self.inferences += 1
            elif ev[0] == "typedef":
                _, name, absn, repn, params, wit, t1, t2 = ev
                self.line(write_name(name))
                self.line(write_name(absn))
                self.line(write_name(repn))
                self.lst(params, lambda p: self.line(write_name(p)))
                self.uses[id(wit)] = self.uses.get(id(wit), 1)
                self.thm(wit)
                self.line("defineTypeOp")
                self.thm_slot[id(t1)] = self.new_slot()
                self.line("pop")
                self.thm_slot[id(t2)] = self.new_slot()
                self.line("pop")
                self.cache[("const", repn)] = self.new_slot()
                self.line("pop")
                self.cache[("const", absn)] = self.new_slot()
                self.line("pop")
                self.cache[("op", name)] = self.new_slot()
                self.line("pop")
                self.inferences += 1
            else:
                _, name, th = ev
                self.line('"pel.name.' + write_name(name)[1:])
                self.line("pragma")
                self.thm(th)
                self.lst(th.hyps, self.term)
                self.term(th.concl)
                self.line("thm")


def bool_theory():
    global TT, FF
    begin("bool")
    p = var("p", BOOL)
    I = lam(p, p)
    DEFS["T"] = DEFINE("T", mk_eq(I, I))
    TT = const("T", BOOL)
    S["truth"] = EQ_MP(SYM(DEFS["T"]), REFL(I))
    q, f = var("q", BOOL), var("f", fun(BOOL, BOOL, BOOL))
    DEFS["/\\"] = DEFINE("/\\", lam(p, lam(q, mk_eq(lam(f, comb(comb(f, p), q)), lam(f, comb(comb(f, TT), TT))))))
    th1 = MK_COMB(AP_TERM(f, EQT_INTRO(ASSUME(P_))), EQT_INTRO(ASSUME(Q_)))
    S["conj"] = EQ_MP(SYM(unfold(DEFS["/\\"], [P_, Q_])), ABS(f, th1))
    pq = mk_op("/\\", P_, Q_)
    th3 = EQ_MP(unfold(DEFS["/\\"], [P_, Q_]), ASSUME(pq))
    for name, pick in (("conj1", lam(p, lam(q, p))), ("conj2", lam(p, lam(q, q)))):
        th4 = AP_THM(th3, pick)
        l, r = dest_eq(th4.concl)
        S[name] = EQT_ELIM(TRANS(SYM(beta_norm(l)), TRANS(th4, beta_norm(r))))
    DEFS["==>"] = DEFINE("==>", lam(p, lam(q, mk_eq(mk_op("/\\", p, q), p))))
    eq = EQ_MP(unfold(DEFS["==>"], [P_, Q_]), ASSUME(mk_op("==>", P_, Q_)))
    S["mp"] = CONJUNCT2(EQ_MP(SYM(eq), ASSUME(P_)))
    Pa, x = var("P", fun(A, BOOL)), var("x", A)
    DEFS["!"] = DEFINE("!", lam(Pa, mk_eq(Pa, lam(x, TT))))
    DEFS["?"] = DEFINE("?", lam(Pa, mk_forall(q, mk_op("==>", mk_forall(x, mk_op("==>", comb(Pa, x), q)), q))))
    r = var("r", BOOL)
    either = mk_forall(r, mk_op("==>", mk_op("==>", p, r), mk_op("==>", mk_op("==>", q, r), r)))
    DEFS["\\/"] = DEFINE("\\/", lam(p, lam(q, either)))
    DEFS["F"] = DEFINE("F", mk_forall(p, p))
    FF = const("F", BOOL)
    DEFS["~"] = DEFINE("~", lam(p, mk_op("==>", p, FF)))
    y = var("y", A)
    DEFS["?!"] = DEFINE("?!", lam(Pa, mk_op("/\\", mk_op("?", Pa), mk_forall(x, mk_forall(y, mk_op("==>", mk_op("/\\", comb(Pa, x), comb(Pa, y)), mk_eq(x, y)))))))
    tyB = tyvar("B")
    g = var("f", fun(A, tyB))
    x1, x2 = var("x1", A), var("x2", A)
    DEFS["ONE_ONE"] = DEFINE("ONE_ONE", lam(g, mk_forall(x1, mk_forall(x2, mk_op("==>", mk_eq(comb(g, x1), comb(g, x2)), mk_eq(x1, x2))))))
    yb = var("y", tyB)
    DEFS["ONTO"] = DEFINE("ONTO", lam(g, mk_forall(yb, mk_op("?", lam(x, mk_eq(yb, comb(g, x)))))))

    t = var("t", BOOL)
    TRUTH = EXPORT("TRUTH", S["truth"])
    xa, ya, za = var("x", A), var("y", A), var("z", A)
    EXPORT("EQ_REFL", GEN(xa, REFL(xa)))
    REFL_CLAUSE = EXPORT("REFL_CLAUSE", GEN(xa, EQT_INTRO(REFL(xa))))
    xy, yx = mk_eq(xa, ya), mk_eq(ya, xa)
    EXPORT("EQ_SYM", GENL([xa, ya], DISCH(xy, SYM(ASSUME(xy)))))
    EXPORT("EQ_SYM_EQ", GENL([xa, ya], DEDUCT(SYM(ASSUME(yx)), SYM(ASSUME(xy)))))
    c = mk_op("/\\", xy, mk_eq(ya, za))
    EXPORT("EQ_TRANS", GENL([xa, ya, za], DISCH(c, TRANS(CONJUNCT1(ASSUME(c)), CONJUNCT2(ASSUME(c))))))

    At = ASSUME(t)
    and_parts = [
        DEDUCT(CONJ(TRUTH, At), CONJUNCT2(ASSUME(mk_op("/\\", TT, t)))),
        DEDUCT(CONJ(At, TRUTH), CONJUNCT1(ASSUME(mk_op("/\\", t, TT)))),
        DEDUCT(CONTR(mk_op("/\\", FF, t), ASSUME(FF)), CONJUNCT1(ASSUME(mk_op("/\\", FF, t)))),
        DEDUCT(CONTR(mk_op("/\\", t, FF), ASSUME(FF)), CONJUNCT2(ASSUME(mk_op("/\\", t, FF)))),
        DEDUCT(CONJ(At, At), CONJUNCT1(ASSUME(mk_op("/\\", t, t)))),
    ]
    AND_CLAUSES = EXPORT("AND_CLAUSES", GEN(t, conjs(and_parts)))
    Ft = mk_op("\\/", FF, t)
    tF = mk_op("\\/", t, FF)
    tt = mk_op("\\/", t, t)
    or_parts = [
        DEDUCT(DISJ1(TRUTH, t), TRUTH),
        DEDUCT(DISJ2(t, TRUTH), TRUTH),
        DEDUCT(DISJ2(FF, At), DISJ_CASES(ASSUME(Ft), CONTR(t, ASSUME(FF)), At)),
        DEDUCT(DISJ1(At, FF), DISJ_CASES(ASSUME(tF), At, CONTR(t, ASSUME(FF)))),
        DEDUCT(DISJ1(At, t), DISJ_CASES(ASSUME(tt), At, At)),
    ]
    OR_CLAUSES = EXPORT("OR_CLAUSES", GEN(t, conjs(or_parts)))
    imp_parts = [
        DEDUCT(DISCH(TT, At), MP(ASSUME(mk_op("==>", TT, t)), TRUTH)),
        DEDUCT(DISCH(t, TRUTH), TRUTH),
        DEDUCT(DISCH(FF, CONTR(t, ASSUME(FF))), TRUTH),
        DEDUCT(DISCH(t, At), TRUTH),
        SYM(unfold(DEFS["~"], [t])),
    ]
    IMP_CLAUSES = EXPORT("IMP_CLAUSES", GEN(t, conjs(imp_parts)))
    nT = mk_op("~", TT)
    not_parts = [
        DEDUCT(CONTR(nT, ASSUME(FF)), MP(NOT_ELIM(ASSUME(nT)), TRUTH)),
        EQT_INTRO(NOT_INTRO(DISCH(FF, ASSUME(FF)))),
    ]
    NOT_CLAUSES = EXPORT("NOT_CLAUSES_WEAK", conjs(not_parts))
    Tt, tT = mk_eq(TT, t), mk_eq(t, TT)
    nt = mk_op("~", t)
    eqF1 = IMP_ANTISYM(
        DISCH(mk_eq(FF, t), NOT_INTRO(DISCH(t, EQ_MP(SYM(ASSUME(mk_eq(FF, t))), At)))),
        DISCH(nt, SYM(EQF_INTRO(ASSUME(nt)))))
    eqF2 = IMP_ANTISYM(
        DISCH(mk_eq(t, FF), EQF_ELIM(ASSUME(mk_eq(t, FF)))),
        DISCH(nt, EQF_INTRO(ASSUME(nt))))
    eq_parts = [
        DEDUCT(SYM(EQT_INTRO(At)), EQ_MP(ASSUME(Tt), TRUTH)),
        DEDUCT(EQT_INTRO(At), EQT_ELIM(ASSUME(tT))),
        eqF1,
        eqF2,
    ]
    EQ_CLAUSES = EXPORT("EQ_CLAUSES", GEN(t, conjs(eq_parts)))
    t1, t2, t3 = var("t1", BOOL), var("t2", BOOL), var("t3", BOOL)
    a12, a21 = mk_op("/\\", t1, t2), mk_op("/\\", t2, t1)
    EXPORT("CONJ_SYM", GENL([t1, t2], DEDUCT(
        CONJ(CONJUNCT2(ASSUME(a21)), CONJUNCT1(ASSUME(a21))),
        CONJ(CONJUNCT2(ASSUME(a12)), CONJUNCT1(ASSUME(a12))))))
    r3 = mk_op("/\\", t1, mk_op("/\\", t2, t3))
    l3 = mk_op("/\\", mk_op("/\\", t1, t2), t3)
    R, L = ASSUME(r3), ASSUME(l3)
    to_l = CONJ(CONJ(CONJUNCT1(R), CONJUNCT1(CONJUNCT2(R))), CONJUNCT2(CONJUNCT2(R)))
    to_r = CONJ(CONJUNCT1(CONJUNCT1(L)), CONJ(CONJUNCT2(CONJUNCT1(L)), CONJUNCT2(L)))
    EXPORT("CONJ_ASSOC", GENL([t1, t2, t3], DEDUCT(to_r, to_l)))
    o12, o21 = mk_op("\\/", t1, t2), mk_op("\\/", t2, t1)
    EXPORT("DISJ_SYM", GENL([t1, t2], DEDUCT(
        DISJ_CASES(ASSUME(o21), DISJ2(t1, ASSUME(t2)), DISJ1(ASSUME(t1), t2)),
        DISJ_CASES(ASSUME(o12), DISJ2(t2, ASSUME(t1)), DISJ1(ASSUME(t2), t1)))))
    allx = mk_forall(xa, t)
    FORALL_SIMP = EXPORT("FORALL_SIMP", GEN(t, DEDUCT(GEN(xa, At), SPEC(xa, ASSUME(allx)))))
    Pv = var("P", fun(A, BOOL))
    sel = AXIOM(mk_forall(Pv, mk_forall(xa, mk_op("==>", comb(Pv, xa), comb(Pv, mk_op("select", Pv))))))
    S["select"] = sel
    yq = lam(ya, mk_eq(ya, xa))
    th = CONV_RULE(beta_norm, SPEC(xa, ISPEC(yq, sel)))
    SELECT_REFL = EXPORT("SELECT_REFL", GEN(xa, MP(th, REFL(xa))))
    ETA = AXIOM(mk_forall(var("t", fun(A, tyB)), mk_eq(lam(xa, comb(var("t", fun(A, tyB)), xa)), var("t", fun(A, tyB)))))
    ff = var("f", fun(A, tyB))
    EXPORT("ETA_AX", ETA)
    xq = lam(xa, comb(ff, xa))
    gx = var("g", fun(A, tyB))
    fg = mk_forall(xa, mk_eq(comb(ff, xa), comb(gx, xa)))
    e1 = SYM(SPEC(ff, ETA))
    e2 = SPEC(gx, ETA)
    mid = ABS(xa, SPEC(xa, ASSUME(fg)))
    EXPORT("EQ_EXT", GENL([ff, gx], DISCH(fg, TRANS(TRANS(e1, mid), e2))))
    t1a, t2a = var("t1", A), var("t2", A)
    tb = var("t", BOOL)
    body = mk_op("/\\", mk_op("==>", mk_eq(tb, TT), mk_eq(xa, t1a)), mk_op("==>", mk_eq(tb, FF), mk_eq(xa, t2a)))
    DEFS["COND"] = DEFINE("COND", lam(tb, lam(t1a, lam(t2a, mk_op("select", lam(xa, body))))))
    rs = rules(REFL_CLAUSE, AND_CLAUSES, IMP_CLAUSES, EQ_CLAUSES)
    parts = []
    for c, pick in ((TT, t1a), (FF, t2a)):
        u = unfold_app(DEFS["COND"], mk_op("COND", c, t1a, t2a))
        u = TRANS(u, rewrite(rs, rhs(u)))
        u = TRANS(u, SPEC(pick, SELECT_REFL))
        parts.append(u)
    EXPORT("COND_CLAUSES", GENL([t1a, t2a], conjs(parts)))
    bv = var("b", BOOL)
    wit = EQ_MP(SYM(BETA_CONV(comb(lam(bv, bv), TT))), TRUTH)
    t1d, t2d = TYPEDEF("1", "one_ABS", "one_REP", wit)
    one_ty = tyapp("1")
    oa, orp = const("one_ABS", fun(BOOL, one_ty)), const("one_REP", fun(one_ty, BOOL))
    DEFS["one"] = DEFINE("one", mk_op("select", lam(var("x", one_ty), TT)))
    one = const("one", one_ty)
    v = var("v", one_ty)

    def abs_rep(a):
        e = AP_THM(t2d, a)
        l, r = dest_eq(e.concl)
        return TRANS(TRANS(SYM(BETA_CONV(l)), e), BETA_CONV(r))

    def rep_true(a):
        rr = comb(orp, a)
        e = AP_THM(t1d, rr)
        l, r = dest_eq(e.concl)
        e = TRANS(TRANS(SYM(BETA_CONV(l)), e), beta_norm(r))
        return EQT_INTRO(EQ_MP(e, AP_TERM(orp, abs_rep(a))))
    same = TRANS(rep_true(v), SYM(rep_true(one)))
    EXPORT("one", GEN(v, TRANS(TRANS(SYM(abs_rep(v)), AP_TERM(oa, same)), abs_rep(one))))
    return locals()


def conjs(ths):
    out = ths[-1]
    for th in reversed(ths[:-1]):
        out = CONJ(th, out)
    return out


def arith_theory(b):
    begin("arith")
    n = var("n", NUM)
    DEFS["NUMERAL"] = DEFINE("NUMERAL", lam(n, n))
    for name, ty in (("_0", NUM), ("SUC", fun(NUM, NUM)), ("BIT0", fun(NUM, NUM)), ("BIT1", fun(NUM, NUM)),
                     ("+", fun(NUM, NUM, NUM)), ("*", fun(NUM, NUM, NUM)), ("<", fun(NUM, NUM, BOOL)), ("<=", fun(NUM, NUM, BOOL))):
        SIG[name] = ty
    global Z
    Z0 = const("_0", NUM)
    Z = comb(const("NUMERAL", fun(NUM, NUM)), Z0)
    PN = var("P", fun(NUM, BOOL))
    ind0 = AXIOM(mk_forall(PN, mk_op("==>", mk_op("/\\", comb(PN, Z0), mk_forall(n, mk_op("==>", comb(PN, n), comb(PN, mk_op("SUC", n))))), mk_forall(n, comb(PN, n)))))
    NOT_SUC = AXIOM(mk_forall(n, mk_op("~", mk_eq(mk_op("SUC", n), Z0))))
    SUC_INJ = AXIOM(tm("!m n. (SUC m = SUC n) <=> (m = n)"))
    BIT0_DEF = AXIOM(mk_op("/\\", mk_eq(mk_op("BIT0", Z0), Z0), tm("!n. BIT0 (SUC n) = SUC (SUC (BIT0 n))")))
    BIT1_DEF = AXIOM(tm("!n. BIT1 n = SUC (BIT0 n)"))
    ADD = AXIOM(tm("(!n. 0 + n = n) /\\ (!m n. SUC m + n = SUC (m + n))"))
    MULT = AXIOM(tm("(!n. 0 * n = 0) /\\ (!m n. SUC m * n = m * n + n)"))
    LE = AXIOM(tm("(!m. m <= 0 <=> m = 0) /\\ (!m n. m <= SUC n <=> m = SUC n \\/ m <= n)"))
    LT = AXIOM(tm("(!m. m < 0 <=> F) /\\ (!m n. m < SUC n <=> m = n \\/ m < n)"))
    N0 = TRANS(AP_THM(DEFS["NUMERAL"], Z0), BETA_CONV(comb(lam(n, n), Z0)))
    PNz = comb(PN, Z0)
    e = AP_TERM(PN, SYM(N0))
    spec = SPEC(PN, ind0)
    a, c = dest_bin("==>", spec.concl)
    l, rest = dest_bin("/\\", a)
    e = AP_THM(AP_TERM(const("==>", fun(BOOL, BOOL, BOOL)), AP_THM(AP_TERM(const("/\\", fun(BOOL, BOOL, BOOL)), e), rest)), c)
    S["induction"] = GEN(PN, EQ_MP(e, spec))
    sn = mk_op("SUC", n)
    NOT_SUC0 = GEN(n, EQ_MP(AP_TERM(const("~", fun(BOOL, BOOL)), AP_TERM(comb(const("=", fun(NUM, NUM, BOOL)), sn), SYM(N0))), SPEC(n, NOT_SUC)))
    basic = rules(b["REFL_CLAUSE"], b["AND_CLAUSES"], b["OR_CLAUSES"], b["IMP_CLAUSES"], b["NOT_CLAUSES"], b["EQ_CLAUSES"], b["FORALL_SIMP"])
    NUMERAL_RULE = GEN(n, TRANS(AP_THM(DEFS["NUMERAL"], n), BETA_CONV(comb(lam(n, n), n))))
    nums = rules(NUMERAL_RULE, BIT0_DEF, BIT1_DEF) + basic
    ONE = EXPORT("ONE", prove(tm("1 = SUC 0"), nums))
    EXPORT("TWO", prove(tm("2 = SUC 1"), nums))
    add = rules(ADD) + basic
    ADD_0 = EXPORT("ADD_0", by_induct(tm("!m. m + 0 = m"), add))
    ADD_SUC = EXPORT("ADD_SUC", by_induct(tm("!m n. m + SUC n = SUC (m + n)"), add))
    adds = rules(ADD, ADD_0, ADD_SUC) + basic
    ADD_CLAUSES = EXPORT("ADD_CLAUSES", prove(tm("(!n. 0 + n = n) /\\ (!m. m + 0 = m) /\\ (!m n. SUC m + n = SUC (m + n)) /\\ (!m n. m + SUC n = SUC (m + n))"), adds))
    ADD_SYM = EXPORT("ADD_SYM", by_induct(tm("!m n. m + n = n + m"), adds))
    ADD_ASSOC = EXPORT("ADD_ASSOC", by_induct(tm("!m n p. m + (n + p) = (m + n) + p"), adds))
    EXPORT("ADD1", prove(tm("!m. SUC m = m + 1"), rules(ONE) + adds))
    ns = rules(NOT_SUC0, SUC_INJ)
    EXPORT("ADD_EQ_0", by_induct(tm("!m n. (m + n = 0) <=> (m = 0) /\\ (n = 0)"), ns + adds))
    EXPORT("EQ_ADD_LCANCEL", by_induct(tm("!m n p. (m + n = m + p) <=> (n = p)"), ns + adds))
    EXPORT("EQ_ADD_RCANCEL", swap_induct(tm("!m n p. (m + p = n + p) <=> (m = n)"), 2, ns + adds))
    EXPORT("EQ_ADD_LCANCEL_0", by_induct(tm("!m n. (m + n = m) <=> (n = 0)"), ns + adds))
    EXPORT("EQ_ADD_RCANCEL_0", swap_induct(tm("!m n. (m + n = n) <=> (m = 0)"), 1, ns + adds))
    mult = rules(MULT) + adds
    MULT_0 = EXPORT("MULT_0", by_induct(tm("!m. m * 0 = 0"), mult))
    MULT_SUC = EXPORT("MULT_SUC", by_induct(tm("!m n. m * SUC n = m + m * n"), rules(ADD_ASSOC) + mult))
    mults = rules(MULT, MULT_0, MULT_SUC, ONE) + adds
    EXPORT("MULT_CLAUSES", prove(tm("(!n. 0 * n = 0) /\\ (!m. m * 0 = 0) /\\ (!n. 1 * n = n) /\\ (!m. m * 1 = m) /\\ (!m n. SUC m * n = m * n + n) /\\ (!m n. m * SUC n = m + m * n)"), mults))
    MULT_SYM = EXPORT("MULT_SYM", by_induct(tm("!m n. m * n = n * m"), rules(MULT, MULT_0, MULT_SUC) + rules(EQT_RULE(ADD_SYM)) + adds))
    LEFT = EXPORT("LEFT_ADD_DISTRIB", swap_induct(tm("!m n p. m * (n + p) = m * n + m * p"), 1, rules(MULT, MULT_0, MULT_SUC, ADD_ASSOC) + adds))
    m, p = var("m", NUM), var("p", NUM)
    mn = mk_op("+", m, n)
    th = TRANS(SPECL([mn, p], MULT_SYM), SPECL([p, m, n], LEFT))
    th = TRANS(th, MK_COMB(AP_TERM(const("+", fun(NUM, NUM, NUM)), SPECL([p, m], MULT_SYM)), SPECL([p, n], MULT_SYM)))
    RIGHT = EXPORT("RIGHT_ADD_DISTRIB", GENL([m, n, p], th))
    EXPORT("MULT_ASSOC", by_induct(tm("!m n p. m * (n * p) = (m * n) * p"), rules(MULT, RIGHT) + adds))
    le = rules(LE, LT, NOT_SUC0, SUC_INJ) + adds
    LE_0 = EXPORT("LE_0", by_induct(tm("!n. 0 <= n"), le))
    LE_REFL = EXPORT("LE_REFL", by_induct(tm("!n. n <= n"), le))
    LT_SUC_LE = EXPORT("LT_SUC_LE", swap_induct(tm("!m n. (m < SUC n) <=> (m <= n)"), 1, le))
    LE_SUC_LT = EXPORT("LE_SUC_LT", swap_induct(tm("!m n. (SUC m <= n) <=> (m < n)"), 1, le))
    EXPORT("LE_SUC", prove(tm("!m n. (SUC m <= SUC n) <=> (m <= n)"), rules(LE_SUC_LT, LT_SUC_LE) + basic))
    LT_SUC = EXPORT("LT_SUC", prove(tm("!m n. (SUC m < SUC n) <=> (m < n)"), rules(LT_SUC_LE, LE_SUC_LT) + basic))
    EXPORT("LT_0", prove(tm("!n. 0 < SUC n"), rules(LT_SUC_LE, LE_0) + basic))
    EXPORT("LT_REFL", by_induct(tm("!n. ~(n < n)"), rules(LT_SUC, LT) + basic))
    EXPORT("LE_ADD", swap_induct(tm("!m n. m <= m + n"), 1, rules(LE_REFL) + le))
    EXPORT("LE_ADDR", by_induct(tm("!m n. n <= m + n"), rules(LE_REFL) + le))
    m_, n_ = var("m", NUM), var("n", NUM)
    for name, op, body in (("GE", ">=", "<="), ("GT", ">", "<")):
        DEFS[op] = DEFINE(op, lam(m_, lam(n_, mk_op(body, n_, m_))))
        EXPORT(name, GENL([m_, n_], unfold(DEFS[op], [m_, n_])))


def EQT_RULE(th):
    vs, body = SPEC_ALL(th)
    return GENL(vs, EQT_INTRO(body))


def swap_induct(goal, k, rs):
    vs, body = strip_forall(goal)
    order = [vs[k]] + vs[:k] + vs[k + 1:]
    th = by_induct(GENL_term(order, body), rs)
    return GENL(vs, SPECL(order, th))


def stress(count):
    begin("stress")
    x, y = var("x", A), var("y", A)
    f = var("f", fun(A, A))
    z = var("z", A)
    for k in range(0, count, 2000):
        th = REFL(comb(f, x))
        for i in range(min(2000, count - k)):
            e = ASSUME(mk_eq(x, y))
            c = TRANS(th, MK_COMB(REFL(f), e))
            c = SYM(TRANS(c, REFL(comb(f, y))))
            th = TRANS(MK_COMB(REFL(f), e), c)
            th = PROVE_HYP(REFL(x), INST({y: x}, th))
            b = BETA_CONV(comb(lam(z, comb(f, z)), x))
            th = EQ_MP(REFL(th.concl), TRANS(TRANS(SYM(b), b), th))
        EXPORT(f"STRESS{k // 2000}", GEN(x, GEN(f, th)))


S, DEFS = {}, {}
P_, Q_ = var("P", BOOL), var("Q", BOOL)
TT = FF = Z = None


def main():
    out = sys.argv[1]
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    b = bool_theory()
    arith_theory(b)
    begin("unmapped")
    SIG["DIV"] = fun(NUM, NUM, NUM)
    d = mk_op("DIV", const("_0", NUM), const("_0", NUM))
    EXPORT("DIV_REFL", REFL(d))
    if count:
        stress(count)
    defined, exports = set(), {}
    report = []
    for f in FILES:
        lines = []
        w = Writer(lines, f, defined, exports)
        w.run()
        with open(f"{out}/{f['name']}.art", "w") as h:
            h.write("\n".join(lines) + "\n")
        report.append(f"{f['name']}: {w.inferences} inferences, {len(lines)} lines")
        defined |= f["defined"]
        exports.update(f["exports"])
    print("\n".join(report))


if __name__ == "__main__":
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    worker = threading.Thread(target=main)
    worker.start()
    worker.join()
