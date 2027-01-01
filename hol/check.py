import hashlib
import json
import os
import re
import sys
import threading
import time
from array import array
from functools import lru_cache
from types import MappingProxyType


class Bad(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Bad(why)


SMALL_NUMBERS = {str(n): n for n in range(4096)}


def num(text):
    if text in SMALL_NUMBERS:
        return SMALL_NUMBERS[text]
    if text.isdigit() and text.isascii() and len(text) < 10 and (text[0] != "0" or text == "0"):
        return int(text)
    need(text.isascii() and text.isdigit(), f"{text} is not a number (a negative or malformed reference)")
    raise Bad(f"{text} is not a number of one to nine digits without leading zeros")


class Table:
    def __init__(self):
        self.items, self.index = [], {}

    def clear(self):
        self.items.clear()
        self.index.clear()

    def add(self, item):
        n = self.index.get(item)
        if n is None:
            n = self.index[item] = len(self.items)
            self.items.append(item)
        return n


types, terms = Table(), Table()
term_type, term_loose, term_free = [], [], []
arity = {"bool": 0, "ind": 0, "fun": 2}
consts, defs, typedefs, sealed, named = {}, {}, {}, {}, {}


def tv(name):
    return types.add(("tv", name))


def ta(name, *args):
    need(arity.get(name) == len(args), f"bad type {name}")
    return types.add(("ta", name, args))


BOOL, IND, A, B = ta("bool"), ta("ind"), tv("'a"), tv("'b")


@lru_cache(maxsize=16384)
def fun(*parts):
    out = parts[-1]
    for p in reversed(parts[:-1]):
        out = ta("fun", p, out)
    return out


def dest_fun(t):
    item = types.items[t]
    need(item[0] == "ta" and item[1] == "fun", "expected a function type")
    return item[2]


consts["="] = fun(A, A, BOOL)
consts["@"] = fun(fun(A, BOOL), A)
START_CONSTS, START_ARITY = dict(consts), dict(arity)


class Delta:
    def __init__(self):
        self.consts, self.arity, self.defs, self.typedefs, self.named = {}, {}, {}, {}, {}


class Ids:
    def __init__(self):
        self.dense, self.sparse = array("i"), {}

    def get(self, i):
        return self.dense[i] if i < len(self.dense) else self.sparse.get(i, 0)

    def set(self, i, v):
        if i < 1 << 24:
            if i >= len(self.dense):
                self.dense.frombytes(bytes(4 * (min(max(i + 1, 2 * len(self.dense)), 1 << 24) - len(self.dense))))
            self.dense[i] = v
        else:
            self.sparse[i] = v


class Stream:
    cur = None
    characteristic = None
    last, ever, block, drop = Ids(), Ids(), 0, []


def enter(parts):
    Stream.characteristic = None
    consts.clear()
    consts.update(START_CONSTS)
    arity.clear()
    arity.update(START_ARITY)
    for table in (defs, typedefs, named):
        table.clear()
    for d in parts:
        for k, v in d.arity.items():
            need(k not in arity, f"type {k} is defined in two files")
            arity[k] = v
        for k, v in d.consts.items():
            need(k not in consts, f"{k} is defined in two files")
            consts[k] = v
        defs.update(d.defs)
        typedefs.update(d.typedefs)
        for k, v in d.named.items():
            need(k not in named, f"{k} is proved in two files")
            named[k] = v


@lru_cache(maxsize=16384)
def type_vars(t):
    item = types.items[t]
    if item[0] == "tv":
        return frozenset([item[1]])
    return frozenset().union(*[type_vars(a) for a in item[2]])


def type_subst(t, env, memo):
    if t not in memo:
        item = types.items[t]
        if item[0] == "tv":
            memo[t] = env.get(item[1], t)
        else:
            memo[t] = ta(item[1], *[type_subst(a, env, memo) for a in item[2]])
    return memo[t]


def type_match(pattern, t, env):
    p = types.items[pattern]
    if p[0] == "tv":
        return env.setdefault(p[1], t) == t
    q = types.items[t]
    same = q[0] == "ta" and p[1] == q[1] and len(p[2]) == len(q[2])
    return same and all(type_match(x, y, env) for x, y in zip(p[2], q[2]))


@lru_cache(maxsize=16384)
def instance(pattern, ty):
    return type_match(pattern, ty, {})


EMPTY = frozenset()
NO_INDICES = MappingProxyType({})
eq_heads = {}


def insert(item, ty, loose, free):
    n = len(term_type)
    terms.index[item] = n
    terms.items.append(item)
    term_type.append(ty)
    term_loose.append(loose)
    term_free.append(free)
    return n


def var(name, ty):
    item = ("v", name, ty)
    old = terms.index.get(item)
    return old if old is not None else insert(item, ty, NO_INDICES, frozenset([len(terms.items)]))


def const(name, ty):
    if name not in consts or not instance(consts[name], ty):
        raise Bad(f"bad constant {name}")
    item = ("c", name, ty)
    old = terms.index.get(item)
    return old if old is not None else insert(item, ty, NO_INDICES, EMPTY)


def bound(i, ty):
    need(i >= 0, "bad index")
    item = ("b", i, ty)
    old = terms.index.get(item)
    return old if old is not None else insert(item, ty, {i: ty}, EMPTY)


def app(f, x):
    item = ("a", f, x)
    known = terms.index.get(item)
    if known is not None:
        return known
    a, r = dest_fun(term_type[f])
    need(a == term_type[x], "ill-typed application")
    left, right = term_loose[f], term_loose[x]
    if left and right:
        loose = left.copy()
        for i, ty in right.items():
            need(loose.setdefault(i, ty) == ty, "one index has two types")
    else:
        loose = left or right
    a, b = term_free[f], term_free[x]
    free = a | b if a and b and a is not b else a or b
    return insert(item, r, loose, free)


def lam(ty, body):
    item = ("l", ty, body)
    known = terms.index.get(item)
    if known is not None:
        return known
    a, r = dest_fun(ty)
    need(r == term_type[body], "ill-typed abstraction")
    indices = term_loose[body]
    need(indices.get(0, a) == a, "a bound variable has the wrong type")
    loose = {i - 1: t for i, t in indices.items() if i > 0} if indices else NO_INDICES
    return insert(item, ty, loose or NO_INDICES, term_free[body])


def closed(t):
    need(not term_loose[t], "loose bound variable")
    return t


def clear_terms():
    eq_heads.clear()
    Stream.characteristic = None
    terms.clear()
    term_type.clear()
    term_loose.clear()
    term_free.clear()


def freeze(*roots):
    nodes, place = [], {}

    def visit(t):
        if t not in place:
            kind, a, b = terms.items[t]
            if kind == "a":
                a, b = visit(a), visit(b)
            elif kind == "l":
                b = visit(b)
            place[t] = len(nodes)
            nodes.append((kind, a, b))
        return place[t]

    ends = tuple([visit(t) for t in roots])
    return tuple(nodes), ends


LEAF = {"v": var, "c": const, "b": bound}


def thaw(frozen):
    nodes, ends = frozen
    made = []
    for kind, a, b in nodes:
        if kind == "a":
            made.append(app(made[a], made[b]))
        elif kind == "l":
            made.append(lam(a, made[b]))
        else:
            made.append(LEAF[kind](a, b))
    return [made[i] for i in ends]


def apply(f, *args):
    for a in args:
        f = app(f, a)
    return f


def mk_eq(a, b):
    ty = term_type[a]
    head = eq_heads.get(ty)
    if head is None:
        head = eq_heads[ty] = const("=", fun(ty, ty, BOOL))
    return app(app(head, a), b)


def equation(a, b):
    need(term_type[a] == term_type[b], "ill-typed application")
    need(not term_loose[a] and not term_loose[b], "loose bound variable")
    return a, b


def proposition(t):
    return t if type(t) is int else mk_eq(*t)


def dest_eq(t):
    if type(t) is tuple:
        return t
    item = terms.items[t]
    need(item[0] == "a", "expected an equation")
    left = terms.items[item[1]]
    need(left[0] == "a", "expected an equation")
    head = terms.items[left[1]]
    need(head[0] == "c" and head[1] == "=", "expected an equation")
    return left[2], item[2]


def rebuild(t, leaf, skip, depth=0, memo=None):
    memo = {} if memo is None else memo
    if skip(t, depth):
        return t
    if (t, depth) not in memo:
        item = terms.items[t]
        if item[0] == "a":
            f = rebuild(item[1], leaf, skip, depth, memo)
            memo[t, depth] = app(f, rebuild(item[2], leaf, skip, depth, memo))
        elif item[0] == "l":
            body = rebuild(item[2], leaf, skip, depth + 1, memo)
            memo[t, depth] = lam(item[1], body)
        else:
            memo[t, depth] = leaf(t, depth)
    return memo[t, depth]


def abstract(x, body):
    ty = term_type[x]
    return lam(
        fun(ty, term_type[body]),
        rebuild(body, lambda t, d: bound(d, ty) if t == x else t, lambda t, d: x not in term_free[t]),
    )


def beta(t):
    item = terms.items[closed(t)]
    need(item[0] == "a", "expected a redex")
    f = terms.items[item[1]]
    need(f[0] == "l", "expected a redex")
    leaf = lambda t, d: item[2] if terms.items[t][:2] == ("b", d) else t
    return rebuild(f[2], leaf, lambda t, d: d not in term_loose[t])


def substitute(t, env):
    keys = frozenset(env)
    return rebuild(t, lambda u, d: env.get(u, u), lambda u, d: keys.isdisjoint(term_free[u]))


def retype(t, env, memo, types_seen):
    if t not in memo:
        item = terms.items[t]
        if item[0] == "a":
            memo[t] = app(retype(item[1], env, memo, types_seen), retype(item[2], env, memo, types_seen))
        elif item[0] == "l":
            memo[t] = lam(type_subst(item[1], env, types_seen), retype(item[2], env, memo, types_seen))
        else:
            make = LEAF[item[0]]
            memo[t] = make(item[1], type_subst(item[2], env, types_seen))
    return memo[t]


def all_type_vars(t, seen):
    if t in seen:
        return set()
    seen.add(t)
    item = terms.items[t]
    out = type_vars(term_type[t])
    if item[0] == "a":
        out |= all_type_vars(item[1], seen) | all_type_vars(item[2], seen)
    elif item[0] == "l":
        out |= all_type_vars(item[2], seen)
    return out


def define(name, t):
    Stream.characteristic = None
    need(name not in consts, f"{name} already exists")
    need(not term_free[closed(t)], f"{name} has free variables")
    need(all_type_vars(t, set()) == type_vars(term_type[t]), f"{name} hides a type variable")
    consts[name] = term_type[t]
    defs[name] = freeze(t)
    if Stream.cur:
        Stream.cur.consts[name], Stream.cur.defs[name] = consts[name], defs[name]
    return mk_eq(const(name, term_type[t]), t)


def define_type(name, abs_name, rep_name, th):
    Stream.characteristic = None
    hyps, concl = th
    concl = proposition(concl)
    need(not hyps, "the witness has hypotheses")
    need(name not in arity, f"type {name} already exists")
    need(abs_name != rep_name, "the two constants need different names")
    need(abs_name not in consts and rep_name not in consts, "a constant already exists")
    item = terms.items[concl]
    need(item[0] == "a" and not term_free[item[1]], "bad predicate")
    params = sorted(all_type_vars(item[1], set()))
    old = term_type[item[2]]
    arity[name] = len(params)
    new = ta(name, *[tv(p) for p in params])
    consts[abs_name], consts[rep_name] = fun(old, new), fun(new, old)
    ab, rep = const(abs_name, fun(old, new)), const(rep_name, fun(new, old))
    a, r = var("a", new), var("r", old)
    first = mk_eq(app(ab, app(rep, a)), a)
    second = mk_eq(app(item[1], r), mk_eq(app(rep, app(ab, r)), r))
    typedefs[name] = freeze(first, second)
    if Stream.cur:
        Stream.cur.arity[name], Stream.cur.typedefs[name] = arity[name], typedefs[name]
        Stream.cur.consts[abs_name], Stream.cur.consts[rep_name] = consts[abs_name], consts[rep_name]


def op(name, *args):
    return apply(const(name, fun(*[term_type[a] for a in args], BOOL)), *args)


def lams(variables, body):
    for x in reversed(variables):
        body = abstract(x, body)
    return body


def forall(x, body):
    return op("!", abstract(x, body))


def standard_logic():
    p, q, r = var("p", BOOL), var("q", BOOL), var("r", BOOL)
    f = var("f", fun(BOOL, BOOL, BOOL))
    pred, x, y = var("P", fun(A, BOOL)), var("x", A), var("y", A)
    g, z = var("f", fun(A, B)), var("y", B)
    identity = abstract(p, p)
    yield "T", lambda: mk_eq(identity, identity)
    true = lambda: const("T", BOOL)
    yield "/\\", lambda: lams(
        [p, q], mk_eq(abstract(f, apply(f, p, q)), abstract(f, apply(f, true(), true())))
    )
    yield "==>", lambda: lams([p, q], mk_eq(op("/\\", p, q), p))
    yield "!", lambda: abstract(pred, mk_eq(pred, abstract(x, true())))
    yield "?", lambda: abstract(
        pred, forall(q, op("==>", forall(x, op("==>", app(pred, x), q)), q))
    )
    yield "\\/", lambda: lams(
        [p, q], forall(r, op("==>", op("==>", p, r), op("==>", op("==>", q, r), r)))
    )
    yield "F", lambda: forall(p, p)
    yield "~", lambda: abstract(p, op("==>", p, const("F", BOOL)))
    yield "ONE_ONE", lambda: abstract(
        g, forall(x, forall(y, op("==>", mk_eq(app(g, x), app(g, y)), mk_eq(x, y))))
    )
    yield "ONTO", lambda: abstract(
        g, forall(z, op("?", abstract(x, mk_eq(z, app(g, x)))))
    )


def check_logic():
    for name, make in standard_logic():
        need(name in defs and thaw(defs[name]) == [make()], f"{name} is not the standard definition")


def axiom(name):
    check_logic()
    if name == "eta":
        f, x = var("f", fun(A, B)), var("x", A)
        return mk_eq(abstract(x, app(f, x)), f)
    if name == "select":
        p, x = var("P", fun(A, BOOL)), var("x", A)
        return op("==>", app(p, x), app(p, app(const("@", fun(fun(A, BOOL), A)), p)))
    if name == "infinity":
        f = var("f", fun(IND, IND))
        return op("?", abstract(f, op("/\\", op("ONE_ONE", f), op("~", op("ONTO", f)))))
    raise Bad(f"unknown axiom {name}")


def step(rule, args, thms, type_ids, term_ids):
    none = EMPTY
    if rule == "REFL":
        term = closed(term_ids[num(args[0])])
        return none, equation(term, term)
    if rule == "TRANS":
        (h1, c1), (h2, c2) = thms[num(args[0])], thms[num(args[1])]
        (a, b), (c, d) = dest_eq(c1), dest_eq(c2)
        need(b == c, "TRANS: the middle terms differ")
        return (h1 | h2 if h1 and h2 else h1 or h2), equation(a, d)
    if rule == "COMB":
        (h1, c1), (h2, c2) = thms[num(args[0])], thms[num(args[1])]
        (f, g), (x, y) = dest_eq(c1), dest_eq(c2)
        return (h1 | h2 if h1 and h2 else h1 or h2), equation(app(f, x), app(g, y))
    if rule == "ABS":
        x, (hyps, c) = term_ids[num(args[0])], thms[num(args[1])]
        need(terms.items[x][0] == "v", "ABS: expected a variable")
        need(all(x not in term_free[h] for h in hyps), "ABS: free in a hypothesis")
        a, b = dest_eq(c)
        return hyps, equation(abstract(x, a), abstract(x, b))
    if rule == "BETA":
        term = term_ids[num(args[0])]
        return none, equation(term, beta(term))
    if rule == "ASSUME":
        term = closed(term_ids[num(args[0])])
        need(term_type[term] == BOOL, "ASSUME: expected a proposition")
        return frozenset([term]), term
    if rule == "EQMP":
        (h1, c1), (h2, c2) = thms[num(args[0])], thms[num(args[1])]
        a, b = dest_eq(c1)
        need(a == proposition(c2), "EQMP: the propositions differ")
        return (h1 | h2 if h1 and h2 else h1 or h2), b
    if rule == "DEDUCT":
        (h1, c1), (h2, c2) = thms[num(args[0])], thms[num(args[1])]
        c1, c2 = proposition(c1), proposition(c2)
        return (h1 - {c2}) | (h2 - {c1}), equation(c1, c2)
    if rule == "INSTTYPE":
        hyps, c = thms[num(args[0])]
        c = proposition(c)
        env = {}
        for name, ty in zip(args[1::2], args[2::2]):
            env.setdefault(name, type_ids[num(ty)])
        memo, types_seen = {}, {}
        return frozenset(retype(h, env, memo, types_seen) for h in hyps), retype(c, env, memo, types_seen)
    if rule == "INST":
        hyps, c = thms[num(args[0])]
        c = proposition(c)
        env = {}
        for x, t in zip(args[1::2], args[2::2]):
            x, t = term_ids[num(x)], closed(term_ids[num(t)])
            need(terms.items[x][0] == "v", "INST: expected a variable")
            need(term_type[x] == term_type[t], "INST: the types differ")
            env.setdefault(x, t)
        return frozenset(substitute(h, env) for h in hyps), substitute(c, env)
    if rule == "DEF":
        need(args[0] in defs, "unknown definition")
        return none, mk_eq(const(args[0], consts[args[0]]), thaw(defs[args[0]])[0])
    if rule in ("ABSREP", "REPABS"):
        need(args[0] in typedefs, "unknown type definition")
        return none, thaw(typedefs[args[0]])[rule == "REPABS"]
    if rule == "AXIOM":
        return none, axiom(args[0])
    if rule == "NAMED":
        need(args[0] in named, f"{args[0]} is not proved in an earlier file")
        return none, thaw(named[args[0]])[0]
    if rule == "COMPUTE":
        return compute(args, thms, term_ids)
    if rule == "SEALED":
        n = num(args[0])
        need(n in sealed or not Stream.ever.get(n), f"sealed theorem {n} is used after the last use the first pass saw (the file changed while it was read)")
        need(n in sealed, "unknown sealed theorem")
        if Stream.last.get(n) == Stream.block + 1:
            Stream.drop.append(n)
        concl, *hyps = thaw(sealed[n])
        return frozenset(hyps), concl
    raise Bad(f"unknown rule {rule}")



COMPUTE_RULES = [
    ("suc_0", "(= (SUC 0) (BIT1 0))"),
    ("suc_b0", "(= (SUC (BIT0 n)) (BIT1 n))"),
    ("suc_b1", "(= (SUC (BIT1 n)) (BIT0 (SUC n)))"),
    ("b0_0", "(= (BIT0 0) 0)"),
    ("add_0l", "(= (+ 0 n) n)"),
    ("add_0r", "(= (+ n 0) n)"),
    ("add_00", "(= (+ (BIT0 m) (BIT0 n)) (BIT0 (+ m n)))"),
    ("add_01", "(= (+ (BIT0 m) (BIT1 n)) (BIT1 (+ m n)))"),
    ("add_10", "(= (+ (BIT1 m) (BIT0 n)) (BIT1 (+ m n)))"),
    ("add_11", "(= (+ (BIT1 m) (BIT1 n)) (BIT0 (SUC (+ m n))))"),
    ("mult_0l", "(= (* 0 n) 0)"),
    ("mult_00", "(= (* (BIT0 m) n) (BIT0 (* m n)))"),
    ("mult_11", "(= (* (BIT1 m) n) (+ n (BIT0 (* m n))))"),
    ("lt_true", "(==> (= (+ a (SUC d)) b) (<=> (< a b) T))"),
    ("lt_false", "(==> (= (+ b d) a) (<=> (< a b) F))"),
    ("le_true", "(==> (= (+ a d) b) (<=> (<= a b) T))"),
    ("le_false", "(==> (= (+ b (SUC d)) a) (<=> (<= a b) F))"),
    ("eq_lt", "(==> (= (+ a (SUC d)) b) (<=> (= a b) F))"),
    ("eq_gt", "(==> (= (+ b (SUC d)) a) (<=> (= a b) F))"),
    ("eq_refl", "(<=> (= n n) T)"),
    ("diff", "(==> (= (+ b d) a) (= (DIFF a b) d))"),
    ("div", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (DIV a b) q)))"),
    ("mod", "(==> (= (+ (* q b) r) a) (==> (< r b) (= (MOD a b) r)))"),
    ("cond_t", "(= (COND T a:a b:a) a:a)"),
    ("cond_f", "(= (COND F a:a b:a) b:a)"),
    ("and_t", "(<=> (/\\ T p:b) p:b)"),
    ("and_f", "(<=> (/\\ F p:b) F)"),
    ("or_t", "(<=> (\\/ T p:b) T)"),
    ("or_f", "(<=> (\\/ F p:b) p:b)"),
    ("not_t", "(<=> (~ T) F)"),
    ("not_f", "(<=> (~ F) T)"),
]

COMPUTE_ARITY = {"SUC": 1, "+": 2, "*": 2, "DIFF": 2, "DIV": 2, "MOD": 2, "<": 2, "<=": 2, "=": 2, "COND": 3, "/\\": 2, "\\/": 2, "~": 1}
SUC_RULES = ["suc_0", "suc_b0", "suc_b1"]
ADD_RULES = SUC_RULES + ["add_0l", "add_0r", "add_00", "add_01", "add_10", "add_11"]
MUL_RULES = ADD_RULES + ["b0_0", "mult_0l", "mult_00", "mult_11"]
CMP_RULES = ["lt_true", "lt_false", "le_true", "le_false", "eq_lt", "eq_gt", "eq_refl"]
COMPUTE_NEEDS = {
    "SUC": SUC_RULES, "+": ADD_RULES, "*": MUL_RULES,
    "<": ADD_RULES + CMP_RULES, "<=": ADD_RULES + CMP_RULES, "=": ADD_RULES + CMP_RULES,
    "DIFF": ADD_RULES + ["diff"], "DIV": MUL_RULES + CMP_RULES + ["div"], "MOD": MUL_RULES + CMP_RULES + ["mod"],
    "COND": ["cond_t", "cond_f"], "/\\": ["and_t", "and_f"], "\\/": ["or_t", "or_f"], "~": ["not_t", "not_f"],
}
LIMIT = 1 << 128


@lru_cache(maxsize=1)
def rule_types(n):
    table = {"0": n, "T": BOOL, "F": BOOL, "SUC": fun(n, n), "BIT0": fun(n, n), "BIT1": fun(n, n),
             "<": fun(n, n, BOOL), "<=": fun(n, n, BOOL), "~": fun(BOOL, BOOL), "COND": fun(BOOL, A, A, A)}
    for op in ("+", "*", "DIFF", "DIV", "MOD"):
        table[op] = fun(n, n, n)
    for op in ("<=>", "/\\", "\\/", "==>"):
        table[op] = fun(BOOL, BOOL, BOOL)
    return table


def check_builtin_types():
    known = "num" in arity
    number = ta("num") if known else IND
    for name, ty in rule_types(number).items():
        if name in consts and reserved(name):
            numeric = name not in ("T", "F", "COND", "/\\", "\\/", "~")
            same = instance(consts[name], ty) and instance(ty, consts[name])
            need(same and (known or not numeric), f"COMPUTE: {name} has another type than its laws")


def rule_term(text):
    if "num" not in arity:
        return None
    n = ta("num")
    types_of = rule_types(n)
    toks = text.replace("(", " ( ").replace(")", " ) ").split()
    at = [0]

    def atom(tok, first):
        if tok == "=":
            ty = fun(first, first, BOOL)
        elif tok in types_of:
            ty = types_of[tok]
        else:
            name, _, kind = tok.partition(":")
            return var(name, {"b": BOOL, "a": A}.get(kind, n))
        name = "=" if tok == "<=>" else tok
        if name not in consts or not instance(consts[name], ty):
            raise KeyError(name)
        return const(name, ty)

    def read():
        tok = toks[at[0]]
        at[0] += 1
        if tok != "(":
            return atom(tok, None)
        head = toks[at[0]]
        at[0] += 1
        args = []
        while toks[at[0]] != ")":
            args.append(read())
        at[0] += 1
        return apply(atom(head, term_type[args[0]]), *args)

    try:
        return read()
    except KeyError:
        return None


def strip_app(t):
    args = []
    while terms.items[t][0] == "a":
        args.insert(0, terms.items[t][2])
        t = terms.items[t][1]
    return t, args


def is_fun(ty):
    item = types.items[ty]
    return item[0] == "ta" and item[1] == "fun"


def result_type(ty):
    while is_fun(ty):
        ty = types.items[ty][2][1]
    return ty


def type_arity(ty):
    k = 0
    while is_fun(ty):
        ty = types.items[ty][2][1]
        k += 1
    return k


def reserved(name):
    return name in COMPUTE_ARITY or name in ("0", "BIT0", "BIT1", "T", "F")


def cnum(t):
    item = terms.items[t]
    if item[:2] == ("c", "0"):
        return 0
    if item[0] == "a":
        head = terms.items[item[1]]
        if head[0] == "c" and head[1] in ("BIT0", "BIT1"):
            v = numeral(t)
            need(v is not None, "COMPUTE: the numeral is not normal")
            need(v < LIMIT, "COMPUTE: the numeral is too large")
            return v
    return None


class Code:
    def __init__(self):
        self.have, self.funs, self.ctors = set(), {}, {}
        self.fuel, self.cells, self.num = 40000000, 4000000, ta("num") if "num" in arity else -1

    def check(self, t, params):
        if cnum(t) is not None:
            return
        head, args = strip_app(t)
        item = terms.items[head]
        if item[0] == "v":
            need(head in params, f"COMPUTE: free variable {item[1]}")
            need(not args, "COMPUTE: a variable is applied")
            return
        need(item[0] == "c", "COMPUTE: abstractions are not computed")
        name = item[1]
        if name in ("T", "F"):
            need(not args, "COMPUTE: T or F applied")
        elif name in COMPUTE_ARITY:
            need(len(args) == COMPUTE_ARITY[name], f"COMPUTE: wrong number of arguments for {name}")
            if name == "=":
                need(term_type[args[0]] == self.num, "COMPUTE: equality is built in only on numbers")
            need(all(r in self.have for r in COMPUTE_NEEDS[name]), f"COMPUTE: {name} needs more theorems")
        elif name in self.funs:
            ty, params2, _ = self.funs[name]
            need(ty == item[2], f"COMPUTE: {name} is used at another type")
            need(len(params2) == len(args), f"COMPUTE: {name} is not fully applied")
        elif name in self.ctors:
            need(self.ctors[name] == item[2], f"COMPUTE: {name} is used at another type")
            need(type_arity(item[2]) == len(args), f"COMPUTE: {name} is not fully applied")
        else:
            raise Bad(f"COMPUTE: {name} is neither built in nor given")
        for a in args:
            self.check(a, params)

    def eval(self, t, env, depth):
        need(self.fuel > 0, "COMPUTE: out of fuel")
        self.fuel -= 1
        need(depth < 4000, "COMPUTE: too deep")
        d = depth + 1
        v = cnum(t)
        if v is not None:
            return ("n", v)
        head, args = strip_app(t)
        item = terms.items[head]
        if item[0] == "v":
            need(head in env, "COMPUTE: free variable")
            return env[head]

        def truth(x):
            v = self.eval(x, env, d)
            need(v[0] == "b", "COMPUTE: expected a truth value")
            return v[1]

        def number(x):
            v = self.eval(x, env, d)
            need(v[0] == "n", "COMPUTE: expected a number")
            return v[1]

        def small(x):
            need(x < LIMIT, "COMPUTE: overflow")
            return ("n", x)

        name = item[1]
        if name in ("T", "F"):
            return ("b", name == "T")
        if name == "COND":
            return self.eval(args[1] if truth(args[0]) else args[2], env, d)
        if name == "/\\":
            return ("b", truth(args[0]) and truth(args[1]))
        if name == "\\/":
            return ("b", truth(args[0]) or truth(args[1]))
        if name == "~":
            return ("b", not truth(args[0]))
        if name == "SUC":
            return small(number(args[0]) + 1)
        if name in ("+", "*", "DIFF", "DIV", "MOD", "<", "<=", "="):
            a = number(args[0])
            b = number(args[1])
            if name == "+":
                return small(a + b)
            if name == "*":
                return small(a * b)
            if name == "DIFF":
                need(a >= b, "COMPUTE: DIFF below zero is not known")
                return small(a - b)
            if name in ("DIV", "MOD"):
                need(b > 0, "COMPUTE: division by zero is not known")
                return small(a // b if name == "DIV" else a % b)
            return ("b", {"<": a < b, "<=": a <= b, "=": a == b}[name])
        vals = [self.eval(a, env, d) for a in args]
        if name in self.funs:
            _, params, body = self.funs[name]
            return self.eval(body, dict(zip(params, vals)), d)
        self.cells -= 1 + len(vals)
        need(self.cells >= 0, "COMPUTE: out of memory")
        return ("d", head, tuple(vals))

    def term(self, v):
        if v[0] == "n":
            out = const("0", self.num)
            for i in reversed(range(v[1].bit_length())):
                out = app(const("BIT1" if v[1] >> i & 1 else "BIT0", fun(self.num, self.num)), out)
            return out
        if v[0] == "b":
            return const("T" if v[1] else "F", BOOL)
        return apply(v[1], *[self.term(a) for a in v[2]])


def compute(args, thms, term_ids):
    rest = [num(a) for a in args]
    need(len(rest) >= 1, "COMPUTE: too few arguments")
    check_builtin_types()
    t = closed(term_ids[rest.pop(0)])
    code = Code()
    if Stream.characteristic is None:
        expected = {}
        for name, text in COMPUTE_RULES:
            e = rule_term(text)
            if e is not None:
                expected[e] = name
        Stream.characteristic = expected
    expected = Stream.characteristic

    def take():
        need(rest, "COMPUTE: too few arguments")
        return rest.pop(0)

    for _ in range(take()):
        hyps, concl = thms[take()]
        concl = proposition(concl)
        need(not hyps, "COMPUTE: a characteristic theorem has hypotheses")
        need(concl in expected, "COMPUTE: not a characteristic theorem")
        code.have.add(expected[concl])
    bodies = []
    for _ in range(take()):
        hyps, concl = thms[take()]
        need(not hyps, "COMPUTE: a code equation has hypotheses")
        l, r = dest_eq(concl)
        need(not all_type_vars(l, set()) and not all_type_vars(r, set()), "COMPUTE: a code equation has type variables")
        head, params = strip_app(l)
        need(terms.items[head][0] == "c", "COMPUTE: a code equation must define a constant")
        name = terms.items[head][1]
        need(not reserved(name), f"COMPUTE: {name} is built in")
        for j, x in enumerate(params):
            need(terms.items[x][0] == "v", "COMPUTE: an argument is not a variable")
            need(x not in params[:j], "COMPUTE: a variable is repeated")
            need(not is_fun(term_type[x]), "COMPUTE: a function argument")
        need(not is_fun(term_type[r]), f"COMPUTE: {name} gives a function")
        need(name not in code.funs, f"COMPUTE: {name} is given twice")
        code.funs[name] = (terms.items[head][2], params, r)
        bodies.append((r, params))
    for _ in range(take()):
        c = term_ids[take()]
        item = terms.items[c]
        need(item[0] == "c" and not reserved(item[1]) and not all_type_vars(c, set()), "COMPUTE: bad constructor")
        res = result_type(item[2])
        need(res != code.num and res != BOOL, "COMPUTE: a constructor makes a number or a truth value")
        need(item[1] not in code.funs and item[1] not in code.ctors, f"COMPUTE: {item[1]} is given twice")
        code.ctors[item[1]] = item[2]
    need(not rest, "COMPUTE: too many arguments")
    for r, params in bodies:
        code.check(r, params)
    code.check(t, [])
    return frozenset(), mk_eq(t, code.term(code.eval(t, {}, 0)))

INFIX = {"=", "==>", "/\\", "\\/", "<", "<=", "+", "*", ","}
SYMBOLS = INFIX | {"!", "?", "@", "~", "0"}


def plain(name):
    word = re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) and not re.fullmatch(r"x[0-9]+", name)
    need(word or name in SYMBOLS, f"the name {name} could mislead a reader")
    return name


def numeral(t):
    bits = []
    while terms.items[t][0] == "a":
        head = terms.items[terms.items[t][1]]
        if head[0] != "c" or head[1] not in ("BIT0", "BIT1"):
            return None
        bits.append(head[1] == "BIT1")
        t = terms.items[t][2]
    if not bits or not bits[-1] or terms.items[t][:2] != ("c", "0"):
        return None
    return sum(1 << i for i, bit in enumerate(bits) if bit)


def show(t, names=()):
    item = terms.items[t]
    value = numeral(t)
    if value is not None:
        return str(value)
    if item[0] in "vc":
        return plain(item[1])
    if item[0] == "b":
        return names[item[1]]
    if item[0] == "l":
        x = f"x{len(names)}"
        return f"(\\{x}. {show(item[2], (x,) + names)})"
    args = []
    while terms.items[t][0] == "a":
        args.insert(0, terms.items[t][2])
        t = terms.items[t][1]
    head = terms.items[t]
    if head[0] == "c" and head[1] in "!?@" and len(args) == 1 and terms.items[args[0]][0] == "l":
        return "(" + head[1] + show(args[0], names)[2:]
    if head[0] == "c" and head[1] in INFIX and len(args) == 2:
        return f"({show(args[0], names)} {head[1]} {show(args[1], names)})"
    return "(" + " ".join([show(t, names)] + [show(a, names) for a in args]) + ")"


def check_byte_join():
    check_logic()
    seq, number = ta("bytes"), ta("num")
    need(consts.get("join") == fun(seq, seq, seq) and consts.get("End") == seq and
         consts.get("Byte") == fun(number, seq, seq), "unexpected byte constructors")
    end = const("End", seq)
    b, x, y = var("b", number), var("x", seq), var("y", seq)
    join, byte = const("join", fun(seq, seq, seq)), const("Byte", fun(number, seq, seq))
    base = forall(y, mk_eq(apply(join, end, y), y))
    left = apply(join, apply(byte, b, x), y)
    right = apply(byte, b, apply(join, x, y))
    step = forall(b, forall(x, forall(y, mk_eq(left, right))))
    need("join_def" in named and thaw(named["join_def"]) == [op("/\\", base, step)],
         "missing checked byte concatenation equations")


def byte_list(name):
    need(name in defs, f"{name} is not defined")
    t, out = thaw(defs[name])[0], bytearray()
    pending = []
    joined = leaf = False
    while True:
        item = terms.items[t]
        if item[0] == "c":
            n = item[1]
            if n == "End":
                if not pending:
                    return bytes(out)
                t, leaf = pending.pop(), False
            else:
                need(joined and not leaf and n in defs and consts[n] == ta("bytes"),
                     "expected a literal byte fragment")
                t, leaf = thaw(defs[n])[0], True
            continue
        need(item[0] == "a", "expected a byte list")
        _, head, rest = item
        need(terms.items[head][0] == "a", "expected a byte list")
        _, cons, byte = terms.items[head]
        if terms.items[cons][:2] == ("c", "join"):
            need(not leaf and len(pending) < 3, "expected a list of blocks of byte fragments")
            if not joined:
                check_byte_join()
                joined = True
            pending.append(rest)
            t = byte
            continue
        need(terms.items[cons][:2] == ("c", "Byte"), "expected a byte list")
        value = 0 if terms.items[byte][:2] == ("c", "0") else numeral(byte)
        need(value is not None and value < 256, "expected a byte")
        out.append(value)
        t = rest


CLOSING = {"seal", "define", "deftype", "theorem", "lemma"}
HEADER = b"pel-hol-4\n"
WORDS = {
    **dict.fromkeys(("begin", "end"), (0, 0)),
    **dict.fromkeys(("tv", "REFL", "BETA", "ASSUME", "DEF", "ABSREP", "REPABS", "AXIOM", "NAMED", "SEALED"), (1, 0)),
    **dict.fromkeys(("v", "c", "b", "a", "l", "seal", "define", "TRANS", "COMB", "ABS", "EQMP", "DEDUCT"), (2, 0)),
    **dict.fromkeys(("theorem", "lemma"), (3, 0)),
    **dict.fromkeys(("ta", "COMPUTE"), (1, 1)),
    **dict.fromkeys(("INST", "INSTTYPE"), (1, 2)),
    "deftype": (5, 0),
}


def header(path, first):
    old = re.fullmatch(rb"pel-hol-[0-9]{1,3}\n?", first)
    why = f"the old format {first.decode().strip()}, make the proof again" if old and first.strip() != HEADER.strip() else "unknown format"
    need(first == HEADER, f"{path}: line 1: {why} (expected pel-hol-4)")


def words(raw, earlier):
    text = raw[:-1].decode("latin-1")
    parts = text.split(" ")
    least, more = WORDS.get(parts[0], (-1, 0))
    rest = len(parts) - 1 - least
    fits = not rest or more and rest > 0 and not rest % more
    if fits and raw[-1] == 10 and earlier != "end" and "" not in parts and text.isascii() and text.isprintable():
        return parts
    need(raw.endswith(b"\n"), "the last line has no newline (the file was cut short)")
    need(text, "an empty line")
    plain = text.isascii() and text.isprintable() and "" not in parts
    need(plain, "expected words of plain ASCII with one blank between them")
    need(earlier != "end", "a line after the last line `end`")
    need(parts[0] in WORDS, f"{parts[0]}: unknown kind of line")
    raise Bad(f"{parts[0]}: the number of words does not fit this kind of line")


BLOCK_OR_USE = re.compile(rb"\n(?:begin|SEALED ([0-9]{1,9}))(?=\n)")


def scan(path):
    digest, last, block = hashlib.sha256(), Ids(), 0
    pending = b"\n"
    with open(path, "rb") as f:
        while chunk := f.read(1 << 16):
            digest.update(chunk)
            data = pending + chunk
            for match in BLOCK_OR_USE.finditer(data):
                if match[1] is None:
                    block += 1
                else:
                    last.set(int(match[1]), block + 1)
            tail = data[-len(b"\nSEALED 999999999"):]
            start = tail.rfind(b"\n")
            pending = tail[start:] if start >= 0 else b""
    return digest.hexdigest(), last


def read(path, proved, axioms, info):
    type_ids, term_ids, thms, fresh, stated = [], [], [], {}, {}
    steps = live = 0
    sealed.clear()
    clear_terms()
    before, Stream.last = scan(path)
    Stream.ever, Stream.block, Stream.drop = Ids(), 0, []
    digest, number, kind = hashlib.sha256(), 1, ""
    with open(path, "rb") as f:
        first = f.readline()
        digest.update(first)
        header(path, first)
        for number, raw in enumerate(f, 2):
            digest.update(raw)
            earlier, kind = kind, "?"
            try:
                args = words(raw, earlier)
                kind = args.pop(0)
                if kind == "begin":
                    for ids in (type_ids, term_ids, thms):
                        ids.clear()
                    clear_terms()
                    for n in Stream.drop:
                        sealed.pop(n, None)
                    Stream.drop.clear()
                    Stream.block += 1
                elif kind == "seal":
                    n = num(args[0])
                    need(not Stream.ever.get(n), "the theorem is already sealed")
                    hyps, concl = thms[num(args[1])]
                    concl = proposition(concl)
                    Stream.ever.set(n, 1)
                    if Stream.last.get(n) >= Stream.block + 1:
                        sealed[n] = freeze(concl, *hyps)
                        live = max(live, len(sealed))
                elif kind == "tv":
                    type_ids.append(tv(args[0]))
                elif kind == "ta":
                    type_ids.append(ta(args[0], *[type_ids[num(a)] for a in args[1:]]))
                elif kind == "v":
                    term_ids.append(var(args[0], type_ids[num(args[1])]))
                elif kind == "c":
                    term_ids.append(const(args[0], type_ids[num(args[1])]))
                elif kind == "b":
                    term_ids.append(bound(num(args[0]), type_ids[num(args[1])]))
                elif kind == "a":
                    term_ids.append(app(term_ids[num(args[0])], term_ids[num(args[1])]))
                elif kind == "l":
                    term_ids.append(lam(type_ids[num(args[0])], term_ids[num(args[1])]))
                elif kind == "define":
                    define(args[0], term_ids[num(args[1])])
                elif kind == "deftype":
                    witness = thms[num(args[3])]
                    need(proposition(witness[1]) == term_ids[num(args[4])], "the statement differs")
                    define_type(*args[:3], witness)
                elif kind in ("theorem", "lemma"):
                    hyps, concl = thms[num(args[1])]
                    concl = proposition(concl)
                    need(not hyps, "the theorem has hypotheses")
                    need(concl == term_ids[num(args[2])], "the statement differs")
                    need(not term_free[concl], "the theorem has free variables")
                    saved = freeze(concl)
                    need(stated.setdefault(args[0], saved) == saved, f"{args[0]} names another statement in this file")
                    if kind == "theorem":
                        proved.append((args[0], saved))
                    else:
                        need(args[0] not in named and args[0] not in fresh, f"{args[0]} is already proved")
                        fresh[args[0]] = saved
                elif kind == "end":
                    need(not earlier or earlier in CLOSING, "the file ends inside a block")
                else:
                    thms.append(step(kind, args, thms, type_ids, term_ids))
                    steps += 1
                    if kind == "AXIOM":
                        axioms.add(args[0])
            except (Bad, IndexError, ValueError, KeyError) as e:
                raise Bad(f"{path}: line {number}: {kind}: {e}")
    need(kind == "end", f"{path}: line {number}: the file has no last line `end` (it was cut short)")
    need(digest.hexdigest() == before, f"{path}: the file changed while it was read")
    sealed.clear()
    Stream.last, Stream.ever, Stream.drop = Ids(), Ids(), []
    named.update(fresh)
    info.update(digest=before, live=live, fresh=fresh)
    return steps, len(fresh)


def image_bindings(options, deps):
    need(len(options) % 4 == 0, "expected --image PROOF CONSTANT FILE")
    images = {}
    for i in range(0, len(options), 4):
        flag, proof, name, path = options[i:i+4]
        need(flag == "--image", "expected --image PROOF CONSTANT FILE")
        need(proof in deps, "the image proof is not listed")
        group = images.setdefault(proof, {})
        need(name not in group, "duplicate image binding")
        group[name] = path, i // 4
    return images


def graph(listing, *options):
    deps, listed = {}, []
    with open(listing) as f:
        for line in f:
            if line.startswith('["'):
                try:
                    parts = json.loads(line)
                except ValueError:
                    need(False, f"bad proof list in {listing}")
                need(isinstance(parts, list) and all(isinstance(p, str) for p in parts), f"bad proof list in {listing}")
            else:
                parts = line.split()
            if not parts:
                continue
            for p in parts:
                need(p.endswith(".holproof"), f"{p} is not a proof file")
            need(parts[0] not in deps, f"{parts[0]} is listed twice")
            deps[parts[0]] = parts[1:]
            listed.append(parts[0])
    need(listed, "the list is empty")
    images = image_bindings(options, deps)
    mark, topo = {}, []

    def visit(p):
        need(p in deps, f"{p} is used but not listed")
        need(mark.get(p) != 1, f"the files use each other: {p}")
        if mark.get(p) == 2:
            return
        mark[p] = 1
        for d in deps[p]:
            visit(d)
        mark[p] = 2
        topo.append(p)

    for p in listed:
        visit(p)

    def closure(p, seen, order):
        for d in deps[p]:
            if d not in seen:
                seen.add(d)
                closure(d, seen, order)
                order.append(d)
        return order

    done, axioms, steps, size, failed = {}, set(), 0, 0, 0
    for p in topo:
        skip = [d for d in closure(p, set(), []) if d not in done]
        if skip:
            print(f"skipped {p}: it uses {skip[0]}, which was rejected")
            failed += 1
            continue
        try:
            enter([done[d] for d in closure(p, set(), [])])
            Stream.cur = Delta()
            start, proved, info = time.monotonic(), [], {}
            count, lemmas = read(p, proved, axioms, info)
            steps += count
            size += os.path.getsize(p)
            Stream.cur.named.update(info["fresh"])
            clear_terms()
            shown = [(label, show(thaw(concl)[0])) for label, concl in proved]
            if any(name in defs for name, _ in standard_logic()):
                check_logic()
            for name, (path, index) in images.get(p, {}).items():
                need(name in Stream.cur.defs, f"{name} is not defined in {p}")
                with open(path, "rb") as stream:
                    expected = stream.read()
                actual = byte_list(name)
                need(expected == actual, f"{name} differs from {path}")
                suffix = f" binding {index}" if len(options) > 4 else ""
                print(f"image {name} {len(actual)} {hashlib.sha256(actual).hexdigest()}{suffix}")
                clear_terms()
            names = sorted(list(info["fresh"]) + [label for label, _ in proved])
        except (Bad, RecursionError) as e:
            print(f"rejected: {e}" if str(e).startswith(p + ": ") else f"rejected: {p}: {e}")
            sys.stdout.flush()
            Stream.cur = None
            failed += 1
            continue
        print(f"file {p}: {count} steps, {lemmas} lemmas, {len(proved)} theorems, {os.path.getsize(p)} bytes, {info['live']} sealed kept at most, {time.monotonic() - start:.1f} s, sha256 {info['digest']}")
        print(f"names {p}: {' '.join(names)}")
        for label, text in shown:
            print(f"theorem {p} {label}: {text}")
        sys.stdout.flush()
        done[p], Stream.cur = Stream.cur, None
    need(not failed, f"{failed} of {len(topo)} files were not accepted")
    print(f"ok: {len(topo)} files, {steps} inference steps, {size} bytes")
    print(f"axioms: {', '.join(sorted(axioms))}")


def run(*args):
    if len(args) >= 2 and args[0] == "--graph":
        return graph(*args[1:])
    paths = [a for a in args if a.endswith(".holproof")]
    outputs = args[len(paths) :]
    need(paths and list(args[: len(paths)]) == paths, "proof files must come first")
    need(len(outputs) % 2 == 0, "each output needs a constant and a file")
    proved, axioms, steps = [], set(), 0
    for path in paths:
        start, info = time.monotonic(), {}
        count, lemmas = read(path, proved, axioms, info)
        steps += count
        if len(paths) > 1:
            print(f"file {path}: {count} steps, {lemmas} lemmas, {time.monotonic() - start:.1f} s, sha256 {info['digest']}, {info['live']} sealed kept at most")
            sys.stdout.flush()
    need(proved, "the file proves nothing")
    clear_terms()
    shown = [(label, show(thaw(concl)[0])) for label, concl in proved]
    check_logic()
    print(f"ok: {steps} inference steps, {len(defs)} constants, {len(typedefs)} types")
    print(f"axioms: {', '.join(sorted(axioms))}")
    for label, text in shown:
        print(f"{label}: {text}")
    for name, out in zip(outputs[::2], outputs[1::2]):
        code = byte_list(name)
        with open(out, "wb") as f:
            f.write(code)
        print(f"wrote {len(code)} bytes of {name} to {out}")


def main():
    try:
        run(*sys.argv[1:])
        main.code = 0
    except Bad as e:
        print(f"rejected: {e}")


if __name__ == "__main__":
    main.code = 1
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)
    worker = threading.Thread(target=main)
    worker.start()
    worker.join()
    sys.exit(main.code)
