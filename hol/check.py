import hashlib
import re
import sys
import threading
import time


class Bad(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Bad(why)


def num(text):
    need(text.isascii() and text.isdigit(), f"{text} is not a number (a negative or malformed reference)")
    return int(text)


class Table:
    def __init__(self):
        self.items, self.index = [], {}

    def clear(self):
        self.items.clear()
        self.index.clear()

    def add(self, item):
        if item not in self.index:
            self.index[item] = len(self.items)
            self.items.append(item)
        return self.index[item]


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


def type_vars(t):
    item = types.items[t]
    if item[0] == "tv":
        return {item[1]}
    return set().union(*[type_vars(a) for a in item[2]])


def type_subst(t, env):
    item = types.items[t]
    if item[0] == "tv":
        return env.get(item[1], t)
    return ta(item[1], *[type_subst(a, env) for a in item[2]])


def type_match(pattern, t, env):
    p = types.items[pattern]
    if p[0] == "tv":
        return env.setdefault(p[1], t) == t
    q = types.items[t]
    same = q[0] == "ta" and p[1] == q[1]
    return same and all(type_match(x, y, env) for x, y in zip(p[2], q[2]))


def put(item, ty, loose, free):
    n = terms.add(item)
    if n == len(term_type):
        term_type.append(ty)
        term_loose.append(loose)
        term_free.append(free)
    return n


def var(name, ty):
    n = terms.add(("v", name, ty))
    return put(("v", name, ty), ty, {}, frozenset([n]))


def const(name, ty):
    need(name in consts and type_match(consts[name], ty, {}), f"bad constant {name}")
    return put(("c", name, ty), ty, {}, frozenset())


def bound(i, ty):
    need(i >= 0, "bad index")
    return put(("b", i, ty), ty, {i: ty}, frozenset())


def app(f, x):
    a, r = dest_fun(term_type[f])
    need(a == term_type[x], "ill-typed application")
    loose = dict(term_loose[f])
    for i, ty in term_loose[x].items():
        need(loose.setdefault(i, ty) == ty, "one index has two types")
    return put(("a", f, x), r, loose, term_free[f] | term_free[x])


def lam(ty, body):
    a, r = dest_fun(ty)
    need(r == term_type[body], "ill-typed abstraction")
    need(term_loose[body].get(0, a) == a, "a bound variable has the wrong type")
    loose = {i - 1: t for i, t in term_loose[body].items() if i > 0}
    return put(("l", ty, body), ty, loose, term_free[body])


def closed(t):
    need(not term_loose[t], "loose bound variable")
    return t


def clear_terms():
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


def thaw(frozen):
    nodes, ends = frozen
    made = []
    for kind, a, b in nodes:
        if kind == "a":
            made.append(app(made[a], made[b]))
        elif kind == "l":
            made.append(lam(a, made[b]))
        else:
            made.append({"v": var, "c": const, "b": bound}[kind](a, b))
    return [made[i] for i in ends]


def apply(f, *args):
    for a in args:
        f = app(f, a)
    return f


def mk_eq(a, b):
    ty = term_type[a]
    return apply(const("=", fun(ty, ty, BOOL)), a, b)


def dest_eq(t):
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
    return rebuild(t, lambda u, d: env.get(u, u), lambda u, d: not (keys & term_free[u]))


def retype(t, env, memo):
    if t not in memo:
        item = terms.items[t]
        if item[0] == "a":
            memo[t] = app(retype(item[1], env, memo), retype(item[2], env, memo))
        elif item[0] == "l":
            memo[t] = lam(type_subst(item[1], env), retype(item[2], env, memo))
        else:
            make = {"v": var, "c": const, "b": bound}[item[0]]
            memo[t] = make(item[1], type_subst(item[2], env))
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
    need(name not in consts, f"{name} already exists")
    need(not term_free[closed(t)], f"{name} has free variables")
    need(all_type_vars(t, set()) == type_vars(term_type[t]), f"{name} hides a type variable")
    consts[name] = term_type[t]
    defs[name] = freeze(t)
    return mk_eq(const(name, term_type[t]), t)


def define_type(name, abs_name, rep_name, th):
    hyps, concl = th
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
    th = lambda i: thms[num(args[i])]
    tm = lambda i: term_ids[num(args[i])]
    none = frozenset()
    if rule == "REFL":
        return none, mk_eq(closed(tm(0)), tm(0))
    if rule == "TRANS":
        (h1, c1), (h2, c2) = th(0), th(1)
        (a, b), (c, d) = dest_eq(c1), dest_eq(c2)
        need(b == c, "TRANS: the middle terms differ")
        return h1 | h2, mk_eq(a, d)
    if rule == "COMB":
        (h1, c1), (h2, c2) = th(0), th(1)
        (f, g), (x, y) = dest_eq(c1), dest_eq(c2)
        return h1 | h2, mk_eq(app(f, x), app(g, y))
    if rule == "ABS":
        x, (hyps, c) = tm(0), th(1)
        need(terms.items[x][0] == "v", "ABS: expected a variable")
        need(all(x not in term_free[h] for h in hyps), "ABS: free in a hypothesis")
        a, b = dest_eq(c)
        return hyps, mk_eq(abstract(x, a), abstract(x, b))
    if rule == "BETA":
        return none, mk_eq(tm(0), beta(tm(0)))
    if rule == "ASSUME":
        need(term_type[closed(tm(0))] == BOOL, "ASSUME: expected a proposition")
        return frozenset([tm(0)]), tm(0)
    if rule == "EQMP":
        (h1, c1), (h2, c2) = th(0), th(1)
        a, b = dest_eq(c1)
        need(a == c2, "EQMP: the propositions differ")
        return h1 | h2, b
    if rule == "DEDUCT":
        (h1, c1), (h2, c2) = th(0), th(1)
        return (h1 - {c2}) | (h2 - {c1}), mk_eq(c1, c2)
    if rule == "INSTTYPE":
        hyps, c = th(0)
        env = {}
        for name, ty in zip(args[1::2], args[2::2]):
            env.setdefault(name, type_ids[num(ty)])
        memo = {}
        return frozenset(retype(h, env, memo) for h in hyps), retype(c, env, memo)
    if rule == "INST":
        hyps, c = th(0)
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
    if rule == "SEALED":
        need(num(args[0]) in sealed, "unknown sealed theorem")
        concl, *hyps = thaw(sealed[num(args[0])])
        return frozenset(hyps), concl
    raise Bad(f"unknown rule {rule}")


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


def byte_list(name):
    need(name in defs, f"{name} is not defined")
    t, out = thaw(defs[name])[0], bytearray()
    while terms.items[t][0] == "a":
        _, head, rest = terms.items[t]
        need(terms.items[head][0] == "a", "expected a byte list")
        _, cons, byte = terms.items[head]
        need(terms.items[cons][:2] == ("c", "Byte"), "expected a byte list")
        value = 0 if terms.items[byte][:2] == ("c", "0") else numeral(byte)
        need(value is not None and value < 256, "expected a byte")
        out.append(value)
        t = rest
    need(terms.items[t][:2] == ("c", "End"), "expected a byte list")
    return bytes(out)


def read(path, proved, axioms):
    type_ids, term_ids, thms, fresh = [], [], [], {}
    steps = 0
    sealed.clear()
    clear_terms()
    with open(path) as f:
        need(f.readline() == "pel-hol-3\n", "unknown format")
        for number, line in enumerate(f, 2):
            kind, *args = line.split()
            try:
                if kind == "begin":
                    need(not args, "unexpected argument")
                    for ids in (type_ids, term_ids, thms):
                        ids.clear()
                    clear_terms()
                elif kind == "seal":
                    need(num(args[0]) not in sealed, "the theorem is already sealed")
                    hyps, concl = thms[num(args[1])]
                    sealed[num(args[0])] = freeze(concl, *hyps)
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
                    define_type(*args[:3], thms[num(args[3])])
                elif kind in ("theorem", "lemma"):
                    hyps, concl = thms[num(args[1])]
                    need(not hyps, "the theorem has hypotheses")
                    need(concl == term_ids[num(args[2])], "the statement differs")
                    need(not term_free[concl], "the theorem has free variables")
                    if kind == "theorem":
                        proved.append((args[0], freeze(concl)))
                    else:
                        need(args[0] not in named and args[0] not in fresh, f"{args[0]} is already proved")
                        fresh[args[0]] = freeze(concl)
                else:
                    thms.append(step(kind, args, thms, type_ids, term_ids))
                    steps += 1
                    if kind == "AXIOM":
                        axioms.add(args[0])
            except (Bad, IndexError, ValueError, KeyError) as e:
                raise Bad(f"{path}: line {number}: {kind}: {e}")
    named.update(fresh)
    return steps, len(fresh)


def run(*args):
    paths = [a for a in args if a.endswith(".holproof")]
    outputs = args[len(paths) :]
    need(paths and list(args[: len(paths)]) == paths, "proof files must come first")
    need(len(outputs) % 2 == 0, "each output needs a constant and a file")
    proved, axioms, steps = [], set(), 0
    for path in paths:
        start = time.time()
        count, lemmas = read(path, proved, axioms)
        steps += count
        if len(paths) > 1:
            with open(path, "rb") as f:
                digest = hashlib.sha256(f.read()).hexdigest()
            print(f"file {path}: {count} steps, {lemmas} lemmas, {time.time() - start:.1f} s, sha256 {digest}")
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
