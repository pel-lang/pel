import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "hol"))
import check as K
from check import (
    A,
    B,
    BOOL,
    IND,
    EMPTY,
    abstract,
    app,
    const,
    dest_eq,
    fun,
    mk_eq,
    op,
    proposition,
    terms,
    types,
    var,
)

K.consts["%S"] = fun(IND, IND)
K.consts["%Z"] = IND


class Log:
    def __init__(self):
        self.lines, self.ty, self.tm, self.thms, self.types, self.terms = (
            [],
            {},
            {},
            [],
            [],
            [],
        )

    def type(self, t):
        if t not in self.ty:
            i = types.items[t]
            line = (
                f"tv {i[1]}"
                if i[0] == "tv"
                else " ".join(["ta", i[1], *[str(self.type(x)) for x in i[2]]])
            )
            self.lines.append(line)
            self.ty[t] = len(self.types)
            self.types.append(t)
        return self.ty[t]

    def term(self, t):
        if t not in self.tm:
            k, x, y = terms.items[t]
            if k == "a":
                line = f"a {self.term(x)} {self.term(y)}"
            elif k == "l":
                line = f"l {self.type(x)} {self.term(y)}"
            else:
                line = f"{k} {x} {self.type(y)}"
            self.lines.append(line)
            self.tm[t] = len(self.terms)
            self.terms.append(t)
        return self.tm[t]

    def do(self, rule, *args, out=None):
        args = [str(x) for x in args]
        self.lines.append(" ".join([rule, *args]))
        if out is None:
            out = K.step(rule, args, self.thms, self.types, self.terms)
        self.thms.append((out[0], proposition(out[1])))
        return len(self.thms) - 1


G = None


def con(t):
    return G.thms[t][1]


def hyp(t):
    return G.thms[t][0]


def refl(t):
    return G.do("REFL", G.term(t))


def trans(x, y):
    return G.do("TRANS", x, y)


def comb(x, y):
    return G.do("COMB", x, y)


def eqmp(x, y):
    return G.do("EQMP", x, y)


def deduct(x, y):
    return G.do("DEDUCT", x, y)


def assume(t):
    return G.do("ASSUME", G.term(t))


def beta(t):
    return G.do("BETA", G.term(t))


def abs_(x, t):
    return G.do("ABS", G.term(x), t)


def sym(t):
    left = refl(dest_eq(con(t))[0])
    eq = terms.items[terms.items[con(t)][1]][1]
    return eqmp(comb(comb(refl(eq), t), left), left)


def apply_def(name, *args, ty=None):
    t = G.do("DEF", name)
    if ty is not None:
        t = G.do("INSTTYPE", t, "'a", G.type(ty))
    for x in args:
        t = comb(t, refl(x))
        t = trans(t, beta(dest_eq(con(t))[1]))
    return t


def once(t):
    k = terms.items[t]
    if terms.items[k[1]][0] == "l":
        return beta(t)
    return comb(once(k[1]), refl(k[2]))


def head(t):
    out = once(t)
    for _ in range(2):
        out = trans(out, once(dest_eq(con(out))[1]))
    return out


def truth():
    t = apply_def("T")
    return eqmp(sym(t), refl(dest_eq(dest(t))[0]))


def dest(t):
    return dest_eq(con(t))[1]


def eqt(t):
    return deduct(t, truth())


def eqt_elim(t):
    return eqmp(sym(t), truth())


def conj(x, y):
    f = var("f", fun(BOOL, BOOL, BOOL))
    b = abs_(f, comb(comb(refl(f), eqt(x)), eqt(y)))
    return eqmp(sym(apply_def("/\\", con(x), con(y))), b)


def conjunct(t, first):
    c = con(t)
    p, q = terms.items[terms.items[c][1]][2], terms.items[c][2]
    e = eqmp(apply_def("/\\", p, q), t)
    x, y = var("x", BOOL), var("y", BOOL)
    e = comb(e, refl(abstract(x, abstract(y, x if first else y))))
    left, right = dest_eq(con(e))
    return eqt_elim(trans(trans(sym(head(left)), e), head(right)))


def parts(t):
    return terms.items[terms.items[t][1]][2], terms.items[t][2]


def disch(p, t):
    j = conj(assume(p), t)
    return eqmp(
        sym(apply_def("==>", p, con(t))), deduct(j, conjunct(assume(con(j)), True))
    )


def mp(i, t):
    p, q = parts(con(i))
    return conjunct(eqmp(sym(eqmp(apply_def("==>", p, q), i)), t), False)


def gen(x, t):
    b = abs_(x, eqt(t))
    return eqmp(sym(apply_def("!", dest_eq(con(b))[0], ty=K.term_type[x])), b)


def spec(x, t):
    p = terms.items[con(t)][2]
    e = comb(eqmp(apply_def("!", p, ty=K.term_type[x]), t), refl(x))
    e = eqt_elim(trans(e, beta(dest(e))))
    return eqmp(beta(con(e)), e)


def exists(p, x, t):
    ty = K.term_type[x]
    q, z = var("q", BOOL), var("x", ty)
    h = K.forall(z, op("==>", app(p, z), q))
    r = eqmp(sym(beta(app(p, x))), t)
    return eqmp(
        sym(apply_def("?", p, ty=ty)), gen(q, disch(h, mp(spec(x, assume(h)), r)))
    )


def setup():
    for name, make in K.standard_logic():
        t = make()
        G.lines.append(f"define {name} {G.term(t)}")
        K.define(name, t)


def eta():
    f, x = var("f", fun(A, B)), var("x", A)
    t = abstract(x, app(f, x))
    return G.do("ETA", G.term(t), out=(EMPTY, mk_eq(t, f)))


def select():
    p, x = var("P", fun(A, BOOL)), var("x", A)
    px = app(p, x)
    a = assume(px)
    out = app(p, app(const("@", fun(fun(A, BOOL), A)), p))
    return disch(px, G.do("SELECT", a, out=(hyp(a), out)))


def infinity():
    S, Z = const("%S", fun(IND, IND)), const("%Z", IND)
    x, y = var("x", IND), var("y", IND)
    e = mk_eq(app(S, x), app(S, y))
    a = assume(e)
    one = G.do("INJECT", a, out=(hyp(a), mk_eq(x, y)))
    one = gen(x, gen(y, disch(e, one)))
    d = G.do("INSTTYPE", G.do("DEF", "ONE_ONE"), "'a", G.type(IND), "'b", G.type(IND))
    d = comb(d, refl(S))
    d = trans(d, beta(dest(d)))
    one = eqmp(sym(d), one)
    d = G.do("INSTTYPE", G.do("DEF", "ONTO"), "'a", G.type(IND), "'b", G.type(IND))
    d = comb(d, refl(S))
    d = trans(d, beta(dest(d)))
    onto = dest_eq(con(d))[0]
    some = spec(Z, eqmp(d, assume(onto)))
    p = terms.items[con(some)][2]
    false = const("F", BOOL)
    u = spec(false, eqmp(apply_def("?", p, ty=IND), some))
    px = app(p, x)
    b = eqmp(beta(px), assume(px))
    b = sym(b)
    no = G.do("ABSURD", b, G.term(false), out=(hyp(b), false))
    no = mp(u, gen(x, disch(px, no)))
    no = eqmp(sym(apply_def("~", onto)), disch(onto, no))
    both = conj(one, no)
    f = var("f", fun(IND, IND))
    goal = abstract(f, op("/\\", op("ONE_ONE", f), op("~", op("ONTO", f))))
    return exists(goal, S, both)


def detach():
    q, t = var("q", BOOL), const("T", BOOL)
    i = op("==>", t, q)
    return deduct(disch(t, assume(q)), mp(assume(i), truth()))


print("pel-hol-4")
G = Log()
setup()
print(*G.lines, sep="\n")
for name, make in (
    ("select", select),
    ("infinity", infinity),
    ("eta", eta),
    ("truth", truth),
    ("detach", detach),
):
    K.clear_terms()
    G = Log()
    t = make()
    hyps, out = G.thms[t]
    if name in ("select", "infinity", "eta"):
        assert out == proposition(K.axiom(name))
    assert not hyps
    i = G.term(out)
    print("begin", *G.lines, f"lemma %{name} {t} {i}", sep="\n")
print("end")
