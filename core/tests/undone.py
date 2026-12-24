import collections
import concurrent.futures
import pathlib
import random
import re
import subprocess
import sys

BOOL = "bool"
B1 = ("fun", BOOL, BOOL)
B2 = ("fun", BOOL, B1)
T = ("c", "tt", BOOL)
NUM = ("ty", "num")
N1 = ("fun", NUM, NUM)
N2 = ("fun", NUM, N1)
A = ("tv", "'a")


def fun(a, b):
    return ("fun", a, b)


def app(f, *xs):
    for x in xs:
        f = ("a", f, x)
    return f


def eq(ty, x, y):
    return app(("c", "=", fun(ty, fun(ty, BOOL))), x, y)


def conj(x, y):
    return app(("c", "two", B2), x, y)


def const(name):
    return ("c", name, BOOL)


def number(n):
    if n == 0:
        return ("c", "0", NUM)
    return app(("c", f"BIT{n % 2}", N1), number(n // 2))


def same(ty):
    x = ("b", 0, ty)
    return ("l", fun(ty, ty), x)


SHOW = """    let x1 = write_all(2, b"undo ");
    let mut e = HEADER + 10;
    while e < text.len() && text[e] != 10 { e = e + 1; }
    if HEADER + 10 < text.len() && e <= text.len() && HEADER + 10 <= e { let x2 = write_all(2, text[HEADER + 10..e]); }
    let x3 = write_all(2, b" ");
    let mut f = HEADER;
    if less > f { f = less; }
    f = f + 10;
    e = f;
    while e < text.len() && text[e] != 10 { e = e + 1; }
    if f < text.len() && e <= text.len() && f <= e { let x4 = write_all(2, text[f..e]); }
    let x5 = write_all(2, b"\\n");
"""


def small(folder, nodes, part, spare, few):
    s = (folder / "parts.pel").read_text()
    head = "held: &mut [u32], hashed: usize) -> (usize, usize, usize)\n"
    undo = "    let undone = take_back("
    v = (folder / "verdict.pel").read_text()
    memo = int(re.search(r"const STORE: usize = (\d+)", v)[1]) + nodes * 8
    for text, changes in (
        (s, [(head, head[:-1] + " with io\n"), (undo, SHOW + undo), ("PART", part), ("SPARE", spare), ("FEW", few)]),
        (v, [("MEMO", memo), ("STATE", memo + 4194304)]),
    ):
        for old, new in changes:
            if isinstance(new, int):
                old = re.search(rf"const {old}: usize = \d+;", text)[0]
                new = re.sub(r"\d+;", f"{new};", old)
            if text.count(old) != 1:
                raise ValueError(old)
            text = text.replace(old, new)
        (folder / ("parts.pel" if "fn check_part(" in text else "verdict.pel")).write_text(text)


class Block:
    def __init__(self, number, laws=()):
        self.laws = laws
        self.lines = ["begin", f"tv 'b{number}"]
        self.seen = {}
        self.types = 1
        self.terms = self.theorems = 0

    def type(self, t):
        if ("t", t) not in self.seen:
            if t == BOOL:
                line = "ta bool"
            elif t[0] == "tv":
                line = f"tv {t[1]}"
            elif t[0] == "fun":
                line = f"ta fun {self.type(t[1])} {self.type(t[2])}"
            else:
                line = f"ta {t[1]}"
            self.lines.append(line)
            self.seen["t", t] = self.types
            self.types += 1
        return self.seen["t", t]

    def term(self, t):
        if t not in self.seen:
            if t[0] == "a":
                line = f"a {self.term(t[1])} {self.term(t[2])}"
            elif t[0] == "l":
                line = f"l {self.type(t[1])} {self.term(t[2])}"
            else:
                line = f"{t[0]} {t[1]} {self.type(t[2])}"
            self.lines.append(line)
            self.seen[t] = self.terms
            self.terms += 1
        return self.seen[t]

    def rule(self, line):
        self.lines.append(line)
        self.theorems += 1
        return self.theorems - 1

    def fact(self, f):
        if f[0] == "refl":
            return self.rule(f"REFL {self.term(f[1])}")
        if f[0] == "def":
            return self.rule(f"DEF {f[1]}")
        if f[0] == "named":
            return self.rule(f"NAMED {f[1]}")
        if f[0] == "sealed":
            return self.rule(f"SEALED {f[1]}")
        if f[0] == "inst":
            x, y = ("v", "x", BOOL), ("v", "y", BOOL)
            t = self.rule(f"REFL {self.term(conj(x, y))}")
            return self.rule(f"INST {t} {self.term(x)} {self.term(f[1])} {self.term(y)} {self.term(f[2])}")
        if f[0] == "retype":
            t = self.rule(f"REFL {self.term(same(A))}")
            return self.rule(f"INSTTYPE {t} 'a {self.type(f[1])}")
        if f[0] == "compute":
            rules = [self.rule(f"SEALED {i}") for i in self.laws]
            codes = [self.rule(f"DEF {x}") for x in f[2]]
            args = [self.term(f[1]), len(rules), *rules, len(codes), *codes, 0]
            return self.rule("COMPUTE " + " ".join(map(str, args)))
        if f[0] == "abs":
            new = ("ty", f[1])
            t = self.rule(f"ABSREP {f[1]}")
            return self.rule(f"ABS {self.term(('v', 'a', new))} {t}")

    def fill(self, seed, count):
        rng = random.Random(seed)
        low = self.type(BOOL)
        top = low
        end = len(self.lines) + count
        while len(self.lines) < end:
            c = rng.random()
            if c < 0.5:
                self.lines.append(f"ta fun {rng.randint(low, top)} {rng.randint(low, top)}")
                top = self.types
                self.types += 1
            else:
                self.lines.append(f"v x{rng.randrange(8)} {rng.randint(low, top)}")
                self.terms += 1
                self.rule(f"REFL {self.terms - 1}")

    def op(self, o):
        k = o[0]
        if k == "fill":
            self.fill(o[1], o[2])
        elif k == "define":
            self.lines.append(f"define {o[1]} {self.term(o[2])}")
        elif k == "theorem":
            self.lines.append(f"theorem {o[1]}{{}} {self.fact(o[2])} {self.term(o[3])}")
        elif k == "lemma":
            self.lines.append(f"lemma {o[1]} {self.fact(o[2])} {self.term(o[3])}")
        elif k == "seal":
            self.lines.append(f"seal {o[1]} {self.fact(o[2])}")
        elif k == "type":
            e = ("c", "=", B2)
            i = ("l", B1, ("b", 0, BOOL))
            j = eq(B1, i, i)
            r = self.rule(f"REFL {self.term(i)}")
            b = self.rule(f"BETA {self.term(app(i, j))}")
            q = self.rule(f"REFL {self.term(e)}")
            s = self.rule(f"REFL {self.term(app(i, j))}")
            m = self.rule(f"COMB {q} {b}")
            m = self.rule(f"COMB {m} {s}")
            m = self.rule(f"EQMP {m} {s}")
            m = self.rule(f"EQMP {m} {r}")
            p = self.term(app(i, j))
            self.lines.append(f"deftype {o[1]} abs{o[1]} rep{o[1]} {m} {p}")
        elif k == "swap":
            a = self.fact(o[2])
            self.lines.append(f"theorem {o[1]}{{}} {self.rule(f'EQMP {a} {a}')} {self.term(T)}")


def absrep(name):
    new = ("ty", name)
    ab = ("c", "abs" + name, fun(BOOL, new))
    rep = ("c", "rep" + name, fun(new, BOOL))
    x = ("b", 0, new)
    one = fun(new, new)
    return eq(one, ("l", one, app(ab, app(rep, x))), ("l", one, x))


DEFINED = "the name is already defined"
DIFFERS = "the statement differs from the theorem"
MISSING = "no such definition"
UNKNOWN = "unknown constant"
REASONS = {
    "wrong statement": [DIFFERS],
    "missing equation": ["the rule does not apply"],
    "wrong step": ["the rule does not apply"],
    "type again": [DEFINED],
    "map as a name": [DEFINED],
    "number again": [DEFINED],
    "definition again": [DEFINED],
    "other definition": [DEFINED],
    "other definition with a use": [DEFINED],
    "wrong type axiom": [DIFFERS],
    "wrong seal": [DIFFERS],
    "wrong sum": [DIFFERS],
    "wrong body": [DIFFERS],
    "false of a name": [DIFFERS],
    "seal again": ["the number is already sealed"],
    "never sealed": ["no theorem is sealed under this number"],
    "one name, two statements": ["this file states something else under the same name"],
    "lemma of the same file": ["no earlier file proves this name"],
    "lemma again": ["the name is already proved"],
    "never defined": [MISSING],
    "used before its definition": [MISSING],
    "definition removed": [MISSING, UNKNOWN],
    "definition replaced": [DIFFERS, MISSING, UNKNOWN],
}


class World:
    def __init__(self, rng, tag):
        self.rng, self.tag = rng, tag
        self.count = 1000000
        self.defs, self.kinds, self.seals, self.labels, self.lemmas = {}, {}, {}, {}, {}
        self.numbers, self.counts = {}, False

    def name(self, x):
        self.count += 1
        return f"{x}{self.tag}{self.count}"

    def body(self):
        old = [T, *map(const, self.defs)]
        t = self.rng.choice(old[-6:])
        for _ in range(self.rng.randint(1, 3)):
            t = conj(t, self.rng.choice(old))
        return t

    def sum(self, limit=1 << 40):
        rng = self.rng
        t, v, used = None, 0, []
        for _ in range(rng.randint(2, 5)):
            if self.numbers and rng.random() < 0.7:
                x = rng.choice(list(self.numbers)[-8:])
                y, n = ("c", x, NUM), self.numbers[x][0]
                if x not in used:
                    used.append(x)
            else:
                n = rng.randrange(1 << rng.randint(1, 20))
                y = number(n)
            if t is None:
                t, v = y, n
            elif rng.random() < 0.3 and v * n < limit:
                t, v = app(("c", "*", N2), t, y), v * n
            else:
                t, v = app(("c", "+", N2), t, y), v + n
        rng.shuffle(used)
        return t, v, tuple(used)

    def fact(self, earlier):
        rng = self.rng
        kind = rng.choice((BOOL, B1, *(("ty", x) for x in self.kinds)))
        ways = [("refl", self.body()), ("inst", self.body(), self.body()), ("retype", kind)]
        if self.counts:
            t, v, used = self.sum()
            ways += [("compute", t, self.closure(used), v)] * 6
        if self.defs:
            ways += [("def", rng.choice(list(self.defs)))] * 3
        if self.kinds:
            ways += [("abs", rng.choice(list(self.kinds)))] * 2
        if self.seals:
            ways += [("sealed", rng.choice(list(self.seals)))] * 4
        if earlier:
            ways += [("named", rng.choice(list(earlier)))] * 2
        return rng.choice(ways)

    def closure(self, used):
        out = list(used)
        for x in out:
            out += [y for y in self.numbers[x][3] if y not in out]
        return tuple(out)

    def says(self, f, earlier):
        if f[0] == "inst":
            t = conj(f[1], f[2])
            return eq(BOOL, t, t)
        if f[0] == "retype":
            return eq(fun(f[1], f[1]), same(f[1]), same(f[1]))
        if f[0] == "compute":
            return eq(NUM, f[1], number(f[3]))
        if f[0] == "refl":
            return eq(BOOL, f[1], f[1])
        if f[0] == "def":
            return eq(BOOL, const(f[1]), self.defs[f[1]][0])
        if f[0] == "abs":
            return absrep(f[1])
        return (self.seals if f[0] == "sealed" else earlier)[f[1]][0]


def make(rng, tag, earlier, before, blocks, fill, counts=False):
    w = World(rng, tag)
    if before:
        w.defs, w.kinds = dict(before.defs), dict(before.kinds)
    w.counts = counts
    out = []
    if not before:
        i = ("l", B1, ("b", 0, BOOL))
        out.append([("define", "tt", eq(B1, i, i)), ("define", "two", ("c", "=", B2))])
    for i in range(blocks):
        ops = []
        for _ in range(rng.randint(1, 3)):
            f = w.fact(earlier)
            s = w.says(f, earlier)
            k = rng.randrange(6)
            if counts and rng.random() < 0.3:
                x = w.name("n")
                t, v, used = w.sum()
                ops.append(("define", x, t))
                w.numbers[x] = (v, i, tag, used)
                continue
            if k == 0:
                x, b = w.name("d"), w.body()
                ops.append(("define", x, b))
                w.defs[x] = (b, i, tag)
            elif k == 1:
                x = w.name("K")
                ops.append(("type", x))
                w.kinds[x] = (None, i, tag)
            elif k == 2:
                x = w.count = w.count + 1
                ops.append(("seal", x, f))
                w.seals[x] = (s, i, tag)
            elif k == 3:
                x = w.name("l")
                ops.append(("lemma", x, f, s))
                w.lemmas[x] = (s, i, tag)
            else:
                x = w.name("t")
                ops.append(("theorem", x, f, s))
                w.labels[x] = (s, i, tag)
            if rng.random() < 0.5:
                ops.append(("fill", rng.getrandbits(32), rng.randrange(fill)))
        if ops[-1][0] == "fill":
            ops.append(("theorem", x := w.name("t"), ("refl", T), eq(BOOL, T, T)))
            w.labels[x] = (eq(BOOL, T, T), i, tag)
        out.append(ops)
    return w, out


def text(blocks, front=None):
    front, laws = front or ("pel-hol-4\n", ())
    out = [front.rstrip("\n")]
    for i, ops in enumerate(blocks):
        b = Block(i, laws)
        for o in ops:
            b.op(o)
        out += b.lines
    return "\n".join([*out, "end", ""])


def faults(rng, w, first, last):
    def from_part(table):
        return [x for x in table if table[x][2] == w.tag and first <= table[x][1] <= last]

    other = eq(BOOL, T, conj(T, T))
    out = [("wrong statement", ("theorem", "bad", ("refl", T), other)), ("wrong step", ("swap", "bad", ("refl", T)))]
    for x in from_part(w.defs):
        c = const(x)
        out.append(("definition again", ("define", x, w.defs[x][0]), x))
        out.append(("other definition", ("define", x, conj(T, conj(T, T))), x))
        out.append(("wrong body", ("theorem", "bad", ("def", x), eq(BOOL, c, conj(T, conj(T, T)))), x))
        out.append(("false of a name", ("theorem", "bad", ("def", x), eq(BOOL, c, c)), x))
    for x in from_part(w.numbers):
        v, _, _, used = w.numbers[x]
        t = app(("c", "+", N2), ("c", x, NUM), number(1))
        out.append(("wrong sum", ("theorem", "bad", ("compute", t, w.closure((x,))), eq(NUM, t, number(v))), x))
        rest = tuple(y for y in w.closure((x,)) if y != x)
        out.append(("missing equation", ("theorem", "bad", ("compute", t, rest), eq(NUM, t, number(v + 1))), x))
        out.append(("number again", ("define", x, number(v)), x))
    for x in from_part(w.kinds):
        out.append(("type again", ("type", x), x))
        out.append(("map as a name", ("define", "abs" + x, T), x))
        out.append(("wrong type axiom", ("theorem", "bad", ("abs", x), eq(BOOL, T, T)), x))
    for x in from_part(w.seals):
        out.append(("seal again", ("seal", x, ("refl", T)), x))
        out.append(("wrong seal", ("theorem", "bad", ("sealed", x), other), x))
    for x in from_part(w.labels):
        out.append(("one name, two statements", ("theorem", x, ("refl", conj(T, conj(conj(T, T), T))), eq(BOOL, *[conj(T, conj(conj(T, T), T))] * 2)), x))
    for x in from_part(w.lemmas):
        out.append(("lemma of the same file", ("theorem", "bad", ("named", x), w.lemmas[x][0]), x))
        out.append(("lemma again", ("lemma", x, ("refl", T), eq(BOOL, T, T)), x))
    out.append(("never sealed", ("theorem", "bad", ("sealed", 9999999), other)))
    out.append(("never defined", ("theorem", "bad", ("def", "dnever"), other)))
    born = {x: t[x][1] for t in (w.defs, w.numbers, w.kinds, w.seals, w.labels, w.lemmas) for x in from_part(t)}
    kinds = collections.defaultdict(list)
    for k, o, *x in out:
        kinds[k].append((o, born[x[0]] if x else first))
    return [(k, rng.choice(v)) for k, v in kinds.items()]


def edits(rng, w, blocks, first, last):
    here = [x for x in w.defs if w.defs[x][2] == w.tag and first <= w.defs[x][1] <= last]
    if not here:
        return
    x = rng.choice(here)
    body, i, _ = w.defs[x]
    use = ("theorem", "bad", ("def", x), eq(BOOL, const(x), body))
    other = conj(T, conj(T, T))
    for at in sorted({i, last, min(last + 1, len(blocks) - 1)}):
        bad = [list(b) for b in blocks]
        bad[at] += [("define", x, other), ("theorem", "bad", ("def", x), eq(BOOL, const(x), other))]
        yield "other definition with a use", bad
        rest = [("theorem", "rest", ("refl", T), eq(BOOL, T, T))]
        bad = [[o for o in b if o[:2] != ("define", x)] for b in blocks]
        bad[i] += rest
        bad[at].append(use)
        yield "definition removed", bad
        bad = [list(b) for b in bad]
        bad[at][-1:] = [("define", x, other), use]
        yield "definition replaced", bad
    bad = [list(b) for b in blocks]
    bad[rng.randint(min(first, i), i)].insert(0, use)
    yield "used before its definition", bad


def prologue(base):
    end = base.index("\nCOMPUTE ")
    start = base.rindex("begin\n", 0, end)
    lines = base[start:end].splitlines()
    first = max(i for i, x in enumerate(lines) if not x.startswith("SEALED ")) + 1
    return base[:start], [x.split()[1] for x in lines[first:]]


def unclosed(length):
    t = eq(BOOL, ("v", "x", BOOL), ("v", "x", BOOL))
    first, open_one, last = Block(0), Block(1), Block(2)
    first.op(("define", "one", eq(B1, same(BOOL), same(BOOL))))
    open_one.rule(f"REFL {open_one.term(t)}")
    last.op(("fill", 1, length))
    last.op(("theorem", "two", ("def", "one"), eq(BOOL, const("one"), eq(B1, same(BOOL), same(BOOL)))))
    return "\n".join(["pel-hol-4", *first.lines, *open_one.lines, *last.lines, "end", ""])


def ask(binary, logic, files):
    try:
        r = subprocess.run([binary, "--digest", "--logic", logic, *files], capture_output=True, timeout=120)
    except subprocess.TimeoutExpired:
        return 124, "", "no end after 120 s", []
    err = r.stderr.decode()
    took = [(int(x or 0), int(y)) for x, y in re.findall(r"^undo (?:b(\d+)|.*) b(\d+)$", err, re.M)]
    err = re.sub(r"^undo .*\n", "", err, flags=re.M)
    out = re.sub(r", \d+ nodes", "", r.stdout.decode())
    return r.returncode, out, err, took


def case(job):
    seed, big, plain, smalls, logic, folder, front = job
    rng = random.Random(seed)
    stat = collections.Counter()
    trouble = []
    base = pathlib.Path(folder) / f"{seed}"
    base.mkdir(parents=True, exist_ok=True)
    fill = rng.choice((800, 3000, 9000) if front else (60, 200, 500))
    w0, b0 = make(rng, "p", {}, None, 6, fill)
    w1, b1 = make(rng, "q", w0.lemmas, w0, rng.randint(6, 24), fill, bool(front))
    one, two = base / "one.trace", base / "two.trace"
    one.write_text(text(b0))
    two.write_text(text(b1, front))

    def compare(kind, small, name, files):
        want = ask(big, logic, files)
        reasons = REASONS.get(kind.split(", in the")[0], [""])
        if want[0] == 1 and not any(x in want[2] for x in reasons):
            trouble.append((seed, "refused for another reason", kind, want[2]))
        if want[3]:
            trouble.append((seed, "the reference undid", kind))
        got = ask(small, logic, files)
        stat[f"{name} files with an undo"] += bool(got[3])
        if got[0] == 2 and "no room" in got[2]:
            stat[f"{name} no room"] += 1
            return want, got, False
        same = want[0] == got[0] and want[2] == got[2]
        if want[0] == 0:
            same = same and want[1] == got[1]
        elif same and want[1] != got[1]:
            stat["refused, more names printed before"] += 1
            same = got[1].startswith(want[1])
        if not same:
            trouble.append((seed, name, kind, want[:3], got[:3], got[3]))
        return want, got, True

    if plain:
        a, b = ask(big, logic, [one, two]), ask(plain, logic, [one, two])
        if a[0] != b[0]:
            trouble.append((seed, "plain", a[:3], b[:3]))
    for name, small in smalls.items():
        want, got, done = compare("no fault", small, name, [one, two])
        if want[0] != 0:
            trouble.append((seed, "the file without a fault is refused", want[:3]))
            break
        stat[f"{name} accepted alike"] += done
        if not done:
            continue
        spots = [(a, b) for a, b in got[3] if 0 <= a <= b < len(b1)]
        if not spots:
            continue
        part, full = rng.choice(spots)
        places = {"in the block that filled the store": full, "in the block after it": full + 1, "in the undone part": part}
        for where, at in places.items():
            if at >= len(b1):
                continue
            for kind, (o, born) in faults(rng, w1, part, full):
                bad = [list(x) for x in b1]
                bad[max(at, born)].append(o)
                three = base / "three.trace"
                three.write_text(text(bad, front))
                want, got, done = compare(f"{kind}, {where}", small, name, [one, three])
                if want[0] != 1:
                    trouble.append((seed, "a false file is not refused", kind, where, want[:3]))
                if done and got[3]:
                    stat[f"{where}: {kind}"] += 1
                    stat[f"{name} refused after an undo"] += got[0] == 1
        for kind, bad in edits(rng, w1, b1, part, full):
            three = base / "three.trace"
            three.write_text(text(bad, front))
            want, got, done = compare(kind, small, name, [one, three])
            if want[0] != 1:
                trouble.append((seed, "a false file is not refused", kind, want[:3]))
            if done and got[3]:
                stat[f"around it: {kind}"] += 1
                stat[f"{name} refused after an undo"] += got[0] == 1
    if not trouble:
        for f in base.iterdir():
            f.unlink()
        base.rmdir()
    return stat, trouble


def main():
    big, plain, logic, base, folder, start, count, workers, *smalls = sys.argv[1:]
    front = prologue(pathlib.Path(base).read_text()) if base != "-" else None
    smalls = dict(x.split("=") for x in smalls)
    jobs = [(s, big, plain if plain != "-" else None, smalls, logic, folder, front) for s in range(int(start), int(start) + int(count))]
    stat, trouble = collections.Counter(), []
    with concurrent.futures.ThreadPoolExecutor(int(workers)) as pool:
        for s, t in pool.map(case, jobs):
            stat += s
            trouble += t
    for k in sorted(stat):
        print(f"{stat[k]:7} {k}")
    print(f"{len(trouble)} differences")
    for t in trouble[:5]:
        print(str(t)[:700])
    raise SystemExit(bool(trouble))


if __name__ == "__main__":
    main()
