from functools import cache
from typing import NamedTuple

BOOL = ("bool",)
NUM = ("num",)
BYTES = ("bytes",)
INSTR = ("instr",)


def fun(a, b, *tail):
    return ("fun", a, fun(b, *tail) if tail else b)


def const(name, ty):
    return ("c", name, ty)


def var(name, ty):
    return ("v", name, ty)


def bound(i, ty):
    return ("b", i, ty)


def lam(ty, body):
    return ("l", ty, body)


def app(t, *args):
    for x in args:
        t = ("a", t, x)
    return t


def atom(name, result, *args):
    return app(const(name, fun(*map(typeof, args), result)), *args)


def equation(x, y):
    return atom("=", BOOL, x, y)


@cache
def typeof(t):
    if t[0] == "a":
        kind, arg, out = typeof(t[1])
        if kind != "fun" or arg != typeof(t[2]):
            raise ValueError(("application", arg, typeof(t[2]), t))
        return out
    if t[0] == "l":
        return fun(t[1], typeof(t[2]))
    return t[2]


def number(n):
    if n == 0:
        return const("0", NUM)
    return atom("BIT" + str(n % 2), NUM, number(n // 2))


def split(t):
    args = []
    while t[0] == "a":
        args.append(t[2])
        t = t[1]
    return t, tuple(reversed(args))


def dest(t, name, n):
    head, args = split(t)
    if head[:2] != ("c", name) or len(args) != n:
        raise ValueError(("expected", name, n, head, len(args)))
    return args


def subst(t, x, k=0):
    if t[0] == "l":
        return lam(t[1], subst(t[2], x, k + 1))
    if t[0] == "a":
        return app(subst(t[1], x, k), subst(t[2], x, k))
    if t[0] == "b" and t[1] == k:
        return x
    if t[0] == "b" and t[1] > k:
        return bound(t[1] - 1, t[2])
    return t


def abstract(t, x, k=0):
    if t == x:
        return bound(k, typeof(x))
    if t[0] == "l":
        return lam(t[1], abstract(t[2], x, k + 1))
    if t[0] == "a":
        return app(abstract(t[1], x, k), abstract(t[2], x, k))
    return t


def specialize(t, ty):
    if t == ("'a",):
        return ty
    if isinstance(t, tuple):
        return tuple(specialize(x, ty) for x in t)
    return t


def declarations(path, names):
    for block in path.read_bytes().removesuffix(b"\nend\n").split(b"\nbegin\n"):
        end = block.rstrip().rsplit(b"\n", 1)[-1].split()
        selected = end and end[0] in (b"define", b"lemma") and end[1].decode() in names
        if not selected and b"\ndefine " not in block:
            continue
        types = []
        terms = []
        for line in block.decode("ascii").splitlines():
            op, *fields = line.split()
            if op in ("ta", "tv"):
                types.append((fields[0], *(types[int(i)] for i in fields[1:])))
            elif op in ("c", "v"):
                terms.append((op, fields[0], types[int(fields[1])]))
            elif op == "b":
                terms.append(bound(int(fields[0]), types[int(fields[1])]))
            elif op == "a":
                terms.append(app(*(terms[int(i)] for i in fields)))
            elif op == "l":
                terms.append(lam(types[int(fields[0])][1], terms[int(fields[1])]))
            elif op in ("define", "lemma") and fields[0] in names:
                yield fields[0], terms[int(fields[-1])]


class Fact(NamedTuple):
    index: int
    term: tuple

    @property
    def sides(self):
        return dest(self.term, "=", 2)

    @property
    def left(self):
        return self.sides[0]

    @property
    def right(self):
        return self.sides[1]


TRUE = const("T", BOOL)
FALSE = const("F", BOOL)


class Trace:
    def __init__(self, library):
        self.library = library
        self.lines = ["pel-hol-4", "begin"]
        self.types = {}
        self.terms = {}
        self.steps = {}
        self.serial = 0

    def ty(self, t):
        if t not in self.types:
            name, *args = t
            tail = [self.ty(x) for x in args]
            self.types[t] = len(self.types)
            self.line("tv" if name.startswith("'") else "ta", name, *tail)
        return self.types[t]

    def term(self, t):
        if t not in self.terms:
            op, x, y = t
            if op == "a":
                row = (op, self.term(x), self.term(y))
            elif op == "l":
                row = (op, self.ty(typeof(t)), self.term(y))
            else:
                row = (op, x, self.ty(y))
            self.terms[t] = len(self.terms)
            self.line(*row)
        return self.terms[t]

    def text(self):
        return "\n".join([*self.lines, "end", ""])

    def line(self, *args):
        self.lines.append(" ".join(map(str, args)))

    def fact(self, t, *args):
        if args not in self.steps:
            self.line(*args)
            self.steps[args] = Fact(len(self.steps), t)
        f = self.steps[args]
        if f.term != t:
            raise ValueError("inconsistent inference")
        return f

    def named(self, name):
        return self.fact(self.library[name], "NAMED", name)

    def define(self, name, t):
        self.line("define", name, self.term(t))
        self.library[name] = t
        return self.definition(name)

    def definition(self, name, ty=None):
        rhs = self.library[name]
        eq = equation(const(name, typeof(rhs)), rhs)
        fact = self.fact(eq, "DEF", name)
        if ty is None:
            return fact
        return self.fact(specialize(eq, ty), "INSTTYPE", fact.index, "'a", self.ty(ty))

    def refl(self, x):
        return self.fact(equation(x, x), "REFL", self.term(x))

    def trans(self, f, g):
        a, b = f.sides
        c, d = g.sides
        if b != c:
            raise ValueError(("TRANS", b, c))
        if a == b:
            return g
        if c == d:
            return f
        return self.fact(equation(a, d), "TRANS", f.index, g.index)

    def comb(self, f, g):
        a, b = f.sides
        c, d = g.sides
        return self.fact(equation(app(a, c), app(b, d)), "COMB", f.index, g.index)

    def eqmp(self, f, g):
        a, b = f.sides
        if a != g.term:
            raise ValueError(("EQMP", a, g.term))
        return self.fact(b, "EQMP", f.index, g.index)

    def sym(self, f):
        x, _ = f.sides
        eq = split(f.term)[0]
        return self.eqmp(
            self.comb(self.comb(self.refl(eq), f), self.refl(x)), self.refl(x)
        )

    def beta(self, t):
        assert t[0] == "a" and t[1][0] == "l"
        return self.fact(equation(t, subst(t[1][2], t[2])), "BETA", self.term(t))

    def reduce(self, f, *args):
        for arg in args:
            f = self.comb(f, self.refl(arg))
            if f.right[1][0] == "l":
                f = self.trans(f, self.beta(f.right))
        return f

    def unfold(self, f, name, n, ty=None):
        args = dest(f.term, name, n)
        return self.eqmp(self.reduce(self.definition(name, ty), *args), f)

    def truth(self):
        t = self.definition("T")
        return self.eqmp(self.sym(t), self.refl(dest(t.right, "=", 2)[0]))

    def eliminate(self, equality):
        return self.eqmp(self.sym(equality), self.truth())

    def spec(self, f, *args):
        for arg in args:
            rule = self.unfold(f, "!", 1, typeof(arg))
            at = self.reduce(rule, arg)
            f = self.eqmp(self.beta(at.left), self.eliminate(at))
        return f

    def conjunction(self, left, right):
        truth = self.truth()

        def to_true(f):
            eq = equation(f.term, truth.term)
            return self.fact(eq, "DEDUCT", f.index, truth.index)

        both = self.reduce(self.definition("/\\"), left.term, right.term)
        op = var("join_truth", fun(BOOL, BOOL, BOOL))
        pointwise = self.comb(self.comb(self.refl(op), to_true(left)), to_true(right))
        abstracted = self.fact(both.right, "ABS", self.term(op), pointwise.index)
        return self.eqmp(self.sym(both), abstracted)

    def mp(self, f, *premises):
        for g in premises:
            joined = self.eqmp(self.sym(self.unfold(f, "==>", 2)), g)
            pair = self.unfold(joined, "/\\", 2)
            snd = lam(BOOL, lam(BOOL, bound(0, BOOL)))
            at = self.reduce(pair, snd)
            at = self.trans(self.sym(self.beta(at.left)), at)
            f = self.eliminate(
                self.trans(
                    self.sym(self.head(at.left)), self.trans(at, self.head(at.right))
                )
            )
        return f

    def head(self, t):
        op, args = split(t)
        return self.reduce(self.refl(op), *args)

    def write(self, out, f):
        self.line("theorem", "entry", f.index, self.term(f.term))
        out.write_text(self.text(), encoding="ascii")


def normalize(t, root, rule=None):
    @cache
    def visit(x):
        if x[0] == "a":
            f = t.comb(visit(x[1]), visit(x[2]))
            if f.right[1][0] == "l":
                beta = t.beta(f.right)
                return t.trans(f, t.trans(beta, visit(beta.right)))
        elif x[0] == "l":
            t.serial += 1
            free = var("q" + str(t.serial), x[1])
            inner = visit(subst(x[2], free))
            y = lam(x[1], abstract(inner.right, free))
            f = t.fact(equation(x, y), "ABS", t.term(free), inner.index)
        else:
            f = t.refl(x)
        if rule:
            g = rule(f.right)
            if g is not None:
                return t.trans(f, t.trans(g, visit(g.right)))
        return f

    return visit(root)
