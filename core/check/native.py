import functools
import hashlib
from pathlib import Path
import re
import subprocess
import sys

MODEL, PIECE = 5, 8
BOOL, NUM, BYTES = ("bool",), ("num",), ("bytes",)
VISIBLE = {
    2: ("conforms", "certified", "invocation"),
    5: ("admitted", "expected", "request"),
    6: ("possible", "definition_ok", "safe_steps", "laws", "guaranteed", "offered"),
    10: ("policy",),
}


class Refused(Exception):
    pass


class Undecided(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Refused(why)


def to(*types):
    out = types[-1]
    for t in reversed(types[:-1]):
        out = ("fun", t, out)
    return out


def apply(head, *args):
    for x in args:
        head = ("a", head, x)
    return head


def quantified(kind, body):
    ty = to(kind, BOOL)
    return ("a", ("c", "!", to(ty, BOOL)), ("l", ty, body))


def equal(kind, x, y):
    return apply(("c", "=", to(kind, kind, BOOL)), x, y)


class Block:
    def __init__(self, text, at):
        start = text.rfind(b"\nbegin\n", 0, at)
        self.terms, self.types = [], []
        begin = start + 7 if start >= 0 else text.index(b"\n") + 1
        for line in text[begin:at].splitlines():
            kind, *args = line.decode("ascii").split(" ")
            if kind == "tv":
                self.types.append(("'", args[0]))
            elif kind == "ta":
                parts = (self.types[int(i)] for i in args[1:])
                self.types.append((args[0], *parts))
            elif kind == "a":
                self.terms.append(("a", int(args[0]), int(args[1])))
            elif kind == "l":
                self.terms.append(("l", self.types[int(args[0])], int(args[1])))
            elif kind in ("c", "v"):
                self.terms.append((kind, args[0], self.types[int(args[1])]))
            elif kind == "b":
                self.terms.append(("b", int(args[0]), self.types[int(args[1])]))

    def term(self, t, room=200):
        need(room > 0, "the statement is too large")
        kind, x, y = self.terms[t]
        if kind == "a":
            return "a", self.term(x, room // 2), self.term(y, room - 1)
        if kind == "l":
            return "l", x, self.term(y, room - 1)
        return kind, x, y


class File:
    def __init__(self, path, sha):
        self.path = path
        self.sha = sha
        self.lines = {}
        for line in re.finditer(rb"^(define|lemma|theorem) .*$", self.read(), re.M):
            kind, name, *_ = line[0].decode("ascii").split(" ")
            found = line.start(), line[0].decode("ascii").split(" ")
            self.lines.setdefault((kind, name), []).append(found)

    def read(self):
        text = Path(self.path).read_bytes()
        need(hashlib.sha256(text).hexdigest() == self.sha, f"changed proof {self.path}")
        return text

    def defines(self, name):
        return self.lines.get(("define", name), ())

    def lemma(self, name):
        return self.lines.get(("lemma", name), ())

    @functools.cache
    def definition(self, name):
        lines = self.defines(name)
        need(len(lines) == 1, f"missing definition of {name}")
        start, words = lines[0]
        return Block(self.read(), start), int(words[2])

    def statement(self, lines):
        need(len(lines) == 1, f"expected one statement in {self.path}")
        start, (_, label, _, term) = lines[0]
        return label, Block(self.read(), start).term(int(term))

    def theorem(self):
        kinds = (v for (kind, _), v in self.lines.items() if kind == "theorem")
        lines = [line for found in kinds for line in found]
        need(len(lines) == 1, f"expected one theorem in {self.path}")
        return self.statement(lines)


INFIX = {
    "=": 3,
    "==>": 1,
    "\\/": 2,
    "/\\": 2,
    "<": 3,
    "<=": 3,
    "+": 4,
    "-": 4,
    "*": 5,
    "DIV": 5,
    "MOD": 5,
}
BINDERS = {"!": "!", "?": "?", "@": "@"}


def spine(block, t):
    args = []
    while block.terms[t][0] == "a":
        _, t, x = block.terms[t]
        args.append(x)
    return t, args[::-1]


def digits(block, t):
    value, place = 0, 1
    while block.terms[t][0] == "a":
        _, head, t = block.terms[t]
        kind, name, _ = block.terms[head]
        if kind != "c" or name not in ("BIT0", "BIT1"):
            return None
        value, place = value + place * (name == "BIT1"), place * 2
    kind, name, _ = block.terms[t]
    return value if kind == "c" and name == "0" else None


def spelled(block, t, bound=0, level=0):
    value = digits(block, t)
    if value is not None:
        return str(value)
    kind, x, y = block.terms[t]
    if kind == "b":
        return f"x{bound - 1 - x}"
    if kind in ("c", "v"):
        return x
    if kind == "l":
        text = f"\\x{bound}. {spelled(block, y, bound + 1)}"
        return f"({text})" if level else text
    head, args = spine(block, t)
    kind, name, _ = block.terms[head]
    name = name if kind == "c" else ""
    if name in BINDERS and len(args) == 1 and block.terms[args[0]][0] == "l":
        body = spelled(block, block.terms[args[0]][2], bound + 1)
        text = f"{BINDERS[name]}x{bound}. {body}"
        return f"({text})" if level else text
    if name == "COND" and len(args) == 3:
        parts = [spelled(block, x, bound, 1) for x in args]
        return "(if {} then {} else {})".format(*parts)
    if name in INFIX and len(args) == 2:
        mine = INFIX[name]
        left = spelled(block, args[0], bound, mine + 1)
        right = spelled(block, args[1], bound, mine if mine < 3 else mine + 1)
        text = f"{left} {name} {right}"
        return f"({text})" if level > mine else text
    text = " ".join(spelled(block, x, bound, 9) for x in (head, *args))
    return f"({text})" if level > 8 else text


def told_definition(file, name):
    block, t = file.definition(name)
    bound = 0
    names = []
    while block.terms[t][0] == "l":
        names.append(f"x{bound}")
        bound, t = bound + 1, block.terms[t][2]
    return f"{' '.join([name, *names])} :=\n  {spelled(block, t, bound)}"


def told_claim(files, pieces):
    out = []
    for i, file in enumerate(files):
        role = i if i < PIECE else i - pieces
        if i < 5 or PIECE <= i < PIECE + pieces:
            continue
        names = [name for kind, name in file.lines if kind == "define"]
        if role in (5, 6, 10) or role >= 12 and role % 3 == 0:
            out += [told_definition(file, name) for name in names]
        for (kind, label), ((start, words),) in file.lines.items():
            if kind == "theorem":
                shown = spelled(Block(file.read(), start), int(words[3]))
                out.append(f"theorem {label}: {shown}")
    return "\n".join(out)


def claim(file, label, statement):
    found = file.theorem()
    need(found == (label, statement), f"expected the statement {label}")


def joined_bytes(files):
    end = ("c", "End", BYTES)
    join = ("c", "join", to(BYTES, BYTES, BYTES))
    byte = ("c", "Byte", to(NUM, BYTES, BYTES))
    y = ("b", 0, BYTES)
    base = quantified(BYTES, equal(BYTES, apply(join, end, y), y))
    b, x = ("b", 2, NUM), ("b", 1, BYTES)
    left = apply(join, apply(byte, b, x), y)
    right = apply(byte, b, apply(join, x, y))
    step = quantified(BYTES, quantified(BYTES, equal(BYTES, left, right)))
    step = quantified(NUM, step)
    both = apply(("c", "/\\", to(BOOL, BOOL, BOOL)), base, step)
    known = [f for f in files if f.lemma("join_def")]
    need(len(known) == 1, "missing lemma join_def")
    found = known[0].statement(known[0].lemma("join_def"))
    need(found == ("join_def", both), "unexpected concatenation of bytes")


def number(block, t):
    bits = []
    while block.terms[t][0] == "a":
        _, head, t = block.terms[t]
        kind, name, _ = block.terms[head]
        need(kind == "c" and name in ("BIT0", "BIT1"), "expected a byte")
        bits.append(name == "BIT1")
    need(block.terms[t][:2] == ("c", "0"), "expected a byte")
    need(not bits or bits[-1], "expected a byte")
    value = sum(1 << i for i, bit in enumerate(bits) if bit)
    need(value < 256, "expected a byte")
    return value


def fragment(files, name):
    known = [f for f in files if f.defines(name)]
    need(len(known) == 1, f"missing definition of {name}")
    return known[0].definition(name)


def image(files, name):
    block, t = files[-1].definition(name)
    out, pending, joined, leaf = bytearray(), [], False, False
    while True:
        kind, head, rest = block.terms[t]
        if kind == "c" and head == "End":
            if not pending:
                return bytes(out)
            (block, t), leaf = pending.pop(), False
        elif kind == "c":
            need(joined and not leaf and rest == BYTES, "expected a byte fragment")
            (block, t), leaf = fragment(files, head), True
        else:
            need(kind == "a" and block.terms[head][0] == "a", "expected bytes")
            _, make, first = block.terms[head]
            kind, make, _ = block.terms[make]
            need(kind == "c", "expected bytes")
            if make == "join":
                need(not leaf and len(pending) < 3, "expected fragments of bytes")
                if not joined:
                    joined_bytes(files)
                    joined = True
                pending.append((block, rest))
                t = first
            else:
                need(make == "Byte", "expected bytes")
                out.append(number(block, first))
                t = rest


def dependencies(i, pieces):
    if i < PIECE:
        return list(range(i))
    if i <= PIECE + pieces:
        return [*range(6), *range(PIECE, i)]
    role = i - pieces
    if role == 10 or role >= 12 and role % 3 == 0:
        return list(range(MODEL))
    if role >= 13 and role % 3 == 1:
        before = 10 if role == 13 else role - 4
        return [*range(MODEL), before + pieces, i - 1]
    return list(range(i))


def ranges(numbers):
    out = []
    for n in numbers:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return [f"{a}-{b}" for a, b in out]


def predicate(name, kind=BYTES):
    return ("c", name, to(kind, BOOL))


def inspect(role, files, data):
    file = files[-1]
    for name in VISIBLE.get(role, ()):
        need(len(file.defines(name)) == 1, f"missing definition of {name}")
    body = ("c", "body", BYTES)
    if role == 7:
        claim(file, "source_valid", ("c", "definition_ok", BOOL))
    elif role in (8, 9, 11):
        label, name = {
            8: ("exact_image", "request"),
            9: ("delivered", "guaranteed"),
            11: ("applies", "policy"),
        }[role]
        claim(file, label, apply(predicate(name), body))
        if role == 8:
            return image(files, "body")
    elif role >= 12:
        level, part = divmod(role - 12, 3)
        policy = f"policy{level + 1}"
        if part == 0:
            need(len(file.defines(policy)) == 1, f"missing definition of {policy}")
        elif part == 1:
            front = f"front{level + 1}"
            before = f"policy{level}" if level else "policy"
            target = ("b", 0, BYTES)
            join = ("c", "join", to(BYTES, BYTES, BYTES))
            whole = apply(join, ("c", front, BYTES), target)
            rule = apply(
                ("c", "==>", to(BOOL, BOOL, BOOL)),
                apply(predicate(before), target),
                apply(predicate(policy), whole),
            )
            claim(file, f"transforms{level + 1}", quantified(BYTES, rule))
            start = image(files, front)
            need(start and len(start) % 4 == 0, "invalid caller image")
            return start + data
        else:
            name = f"image{level + 1}"
            statement = apply(predicate(policy), ("c", name, BYTES))
            claim(file, f"assembled{level + 1}", statement)
            need(image(files, name) == data, "unexpected composition of images")
    return data


def accept(checker, logic, files, pieces):
    command = [checker, "--digest", "--logic", logic]
    for i, file in enumerate(files):
        seen = set(dependencies(i, pieces))
        for part in ranges(j + 1 for j in range(i) if j not in seen):
            command += ["--hide", part]
        command.append(file.path)
    try:
        run = subprocess.run(command, capture_output=True, text=True)
    except OSError as e:
        raise Undecided(f"cannot run holrecords: {e}") from e
    if run.returncode not in (0, 1):
        raise Undecided(run.stderr.strip() or f"holrecords: status {run.returncode}")
    need(run.returncode == 0, run.stderr.strip())
    rows = [x for x in run.stdout.splitlines() if not x.startswith("  ")]
    need(len(rows) == len(files) + 1, "unexpected output of holrecords")
    for row, file in zip(rows[1:], files, strict=True):
        ok = row.startswith(f"{file.path}: ")
        ok = ok and row.endswith(f", sha256 {file.sha}")
        need(ok, f"holrecords read another file than {file.path}")


def replay(checker, logic, binary, sha, *arguments, show=False):
    pieces = 0
    if arguments[0] == "--pieces":
        pieces = int(arguments[1])
        arguments = arguments[2:]
        need(0 < pieces <= 48, "invalid piece count")
    files = [
        File(path, identity)
        for path, identity in zip(arguments[::2], arguments[1::2], strict=True)
    ]
    count = len(files) - pieces
    need(
        count == 10 or 12 <= count <= 36 and count % 3 == 0,
        "invalid proof count",
    )
    expected = Path(binary).read_bytes()
    need(
        0 < len(expected) < 1 << 20
        and len(expected) % 4 == 0
        and hashlib.sha256(expected).hexdigest() == sha,
        "invalid executable image",
    )
    accept(checker, logic, files, pieces)
    data = b""
    for i in range(len(files)):
        if PIECE <= i < PIECE + pieces:
            continue
        role = i if i < PIECE else i - pieces
        seen = [files[j] for j in dependencies(i, pieces)]
        data = inspect(role, [*seen, files[i]], data)
    need(data == expected, "the proof establishes a different image")
    if show:
        print(told_claim(files, pieces))


def main():
    try:
        show = sys.argv[1] == "--claim"
        replay(*sys.argv[1 + show :], show=show)
    except Refused as e:
        print(f"rejected: {e}", file=sys.stderr)
        return 1
    except Undecided as e:
        print(f"no verdict: {e}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
