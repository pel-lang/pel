import hashlib
import os
from pathlib import Path
import subprocess
import sys

HOL = Path(__file__).resolve().parents[2] / "hol"


def digest(*parts):
    text = b" ".join(p if isinstance(p, bytes) else str(p).encode() for p in parts)
    return hashlib.sha256(text).hexdigest()


NONE = digest("Tnil")
BOOL = digest("Tyapp", digest("Prim", 0), NONE)
IND = digest("Tyapp", digest("Prim", 1), NONE)


def row(items):
    out = NONE
    for item in reversed(items):
        out = digest("Tcons", item, out)
    return out


def made(name, predicate, witness, names):
    params = row([digest("Tyvar", n) for n in names])
    return digest("Made", name, digest("Comb", predicate, witness), params)


class Text:
    def __init__(self):
        self.constants = {
            b"=": digest("Con", 0, digest("Prim", 0)),
            b"@": digest("Con", 0, digest("Prim", 1)),
        }
        self.sorts = {}

    def define(self, name, role, body):
        self.constants[name] = digest("Con", role, body)

    def term(self, kind, words, types, terms):
        if kind == b"a":
            f, x = (terms[int(w)] for w in words)
            return digest("Comb", f[0], x[0]), f[1] | x[1], (f, x)
        if kind == b"l":
            left, body = types[int(words[0])][2][0], terms[int(words[1])]
            return digest("Lam", left[0], body[0]), left[1] | body[1], None
        tree, more, _ = types[int(words[1])]
        if kind == b"v":
            return digest("Free", words[0], tree), more, None
        if kind == b"b":
            return digest("Bound", int(words[0]), tree), more, None
        return digest(self.constants[words[0]], tree), more, None

    def type(self, kind, words, types):
        if kind == b"tv":
            return digest("Tyvar", words[0]), frozenset(words), None
        parts = [types[int(x)] for x in words[1:]]
        names = frozenset().union(*[p[1] for p in parts])
        trees = [p[0] for p in parts]
        if words[0] == b"fun":
            return digest("Arrow", *trees), names, parts
        if words[0] in (b"bool", b"ind"):
            return (BOOL if words[0] == b"bool" else IND), names, None
        return digest("Tyapp", self.sorts[words[0]], row(trees)), names, None

    def read(self, data):
        types, terms = [], []
        for line in data.removeprefix(b"pel-hol-4\n").split(b"\n"):
            kind, *words = line.split(b" ")
            if kind == b"begin":
                types, terms = [], []
            elif kind in (b"tv", b"ta"):
                types.append(self.type(kind, words, types))
            elif kind in (b"v", b"b", b"c", b"a", b"l"):
                terms.append(self.term(kind, words, types, terms))
            elif kind == b"define":
                self.define(words[0], 1, terms[int(words[1])][0])
            elif kind == b"deftype":
                f, x = terms[int(words[4])][2]
                self.sorts[words[0]] = made(words[0], f[0], x[0], sorted(f[1]))
                self.define(words[1], 2, self.sorts[words[0]])
                self.define(words[2], 3, self.sorts[words[0]])
            elif kind in (b"theorem", b"lemma"):
                yield kind.decode(), words[0].decode(), terms[int(words[2])][0]


def text(paths):
    reader = Text()
    return [x for path in paths for x in reader.read(Path(path).read_bytes())]


def python(paths):
    sys.path.insert(0, str(HOL))
    import check

    witnesses, owners, known, sorts = {}, {}, {}, {}
    define_type = check.define_type

    def remember(name, first, second, theorem):
        frozen = check.freeze(check.proposition(theorem[1]))
        out = define_type(name, first, second, theorem)
        witnesses[name] = frozen
        owners[first], owners[second] = (2, name), (3, name)
        return out

    def type_tree(i):
        if i not in sorts:
            item = check.types.items[i]
            if item[0] == "tv":
                sorts[i] = digest("Tyvar", item[1])
            elif item[1] == "fun":
                sorts[i] = digest("Arrow", *map(type_tree, item[2]))
            else:
                head = {"bool": digest("Prim", 0), "ind": digest("Prim", 1)}.get(item[1])
                sorts[i] = digest("Tyapp", head or new(item[1]), row([type_tree(x) for x in item[2]]))
        return sorts[i]

    def new(name):
        if ("type", name) not in known:
            nodes, (end,) = witnesses[name]
            trees = tree(nodes)
            rep = next(k for k, v in owners.items() if v == (3, name))
            fresh = check.types.items[check.consts[rep]][2][0]
            names = [check.types.items[p][1] for p in check.types.items[fresh][2]]
            _, f, x = nodes[end]
            known["type", name] = made(name, trees[f], trees[x], names)
        return known["type", name]

    def head(name):
        if name in ("=", "@"):
            return digest("Con", 0, digest("Prim", "=@".index(name)))
        if name in owners:
            role, owner = owners[name]
            return digest("Con", role, new(owner))
        if name not in known:
            known[name] = digest("Con", 1, tree(check.defs[name][0])[-1])
        return known[name]

    def tree(nodes):
        out = []
        for kind, a, b in nodes:
            if kind == "a":
                out.append(digest("Comb", out[a], out[b]))
            elif kind == "l":
                left = check.types.items[a][2][0]
                out.append(digest("Lam", type_tree(left), out[b]))
            elif kind == "c":
                out.append(digest(head(a), type_tree(b)))
            else:
                out.append(digest("Free" if kind == "v" else "Bound", a, type_tree(b)))
        return out

    check.define_type = remember
    sys.setrecursionlimit(1000000)
    rows = []
    for path in paths:
        proved, info = [], {}
        check.read(path, proved, set(), info)
        stated = {("theorem", n): t for n, t in proved}
        stated.update({("lemma", n): t for n, t in info["fresh"].items()})
        rows += [(kind, name, tree(t[0])[-1]) for (kind, name), t in stated.items()]
    return rows


def go(paths):
    command = ["go", "test", "-v", "-count=1", "-run", "^TestTreesOfStatements$"]
    command += ["check.go", "trees_test.go"]
    names = os.pathsep.join(str(Path(p).resolve()) for p in paths)
    run = subprocess.run(
        command, cwd=HOL, env={**os.environ, "PEL_TREES": names}, capture_output=True, text=True
    )
    if run.returncode:
        raise RuntimeError(run.stdout[-2000:] + run.stderr[-2000:])
    marked = [x.split(" ")[1:] for x in run.stdout.splitlines() if x.startswith("tree ")]
    return [tuple(x) for x in marked]


READERS = {"text": text, "python": python, "go": go}


def ask(reader, paths):
    command = [sys.executable, "-B", __file__, reader, *map(str, paths)]
    run = subprocess.run(command, capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stderr[-2000:])
    return sorted(set(run.stdout.splitlines()))


if __name__ == "__main__":
    for found in READERS[sys.argv[1]](sys.argv[2:]):
        print(*found)
