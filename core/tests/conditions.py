import argparse
import collections
import ctypes
import os
import random
import re
import signal
import sys
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import containers
from cache import encode

FILES = "log cache pool table row entries peers ledger kinds".split()
TOKEN = re.compile(r"\s*(\d+|b'(?:\\.|[^'])'|\w+|\.\.|&&|\|\||==|!=|<=|>=|<<|>>|[-+*/%<>&|^!(){}\[\],.])")
ORDER = [["||"], ["&&"], ["==", "!=", "<", ">", "<=", ">="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]
WORDS = {"||": "or", "&&": "and", "/": "//", "true": "True", "false": "False"}
FULL = (1 << 64) - 1


class View:
    def __init__(self, data, start=0, size=None):
        self.data, self.start, self.size = data, start, len(data) if size is None else size

    def __getitem__(self, at):
        return self.data[self.start + at] if 0 <= at < self.size else 0

    def part(self, a, b):
        return View(self.data, self.start + a, max(0, b - a))

    def read(self, at, n):
        if at < 0 or at + n > self.size:
            return 0
        return int.from_bytes(self.data[self.start + at : self.start + at + n], "little")


class Reader:
    def __init__(self, text):
        self.tokens, at = [], 0
        while text[at:].strip():
            found = TOKEN.match(text, at)
            if not found:
                raise ValueError(text[at : at + 20])
            self.tokens.append(found[1])
            at = found.end()
        self.at = 0

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self, want=None):
        token = self.peek()
        if token is None or want and token != want:
            raise ValueError((want, token))
        self.at += 1
        return token

    def expression(self, level=0):
        if level == len(ORDER):
            return self.primary()
        left = self.expression(level + 1)
        while self.peek() in ORDER[level]:
            sign = self.take()
            left = f"({left} {WORDS.get(sign, sign)} {self.expression(level + 1)})"
        return left

    def block(self):
        self.take("{")
        value = self.expression()
        self.take("}")
        return value

    def primary(self):
        token = self.take()
        if token == "(":
            value = self.expression()
            self.take(")")
        elif token == "if":
            test = self.expression()
            yes = self.block()
            self.take("else")
            no = self.expression() if self.peek() == "if" else self.block()
            value = f"({yes} if {test} else {no})"
        elif token.startswith("b'"):
            value = str(eval(token)[0])
        elif self.peek() == "(":
            values = self.arguments()
            value = f"{token}({', '.join(values)})"
            if token in ("only", "unless"):
                value = f"({values[2]} if {values[0]} {'==' if token == 'only' else '!='} {values[1]} else 0)"
        else:
            value = WORDS.get(token, token)
        while self.peek() in ("[", "."):
            if self.take() == "[":
                start = self.expression()
                if self.peek() == "..":
                    self.take()
                    value = f"{value}.part({start}, {self.expression()})"
                else:
                    value = f"{value}[{start}]"
                self.take("]")
                continue
            name, inside = self.take(), ', '.join(self.arguments())
            if name == "len":
                value = f"{value}.size"
            elif name.startswith("read_u"):
                value = f"{value}.read({inside}, {int(name[6:8].rstrip('_')) // 8})"
            else:
                value = f"(({value} {'*' if name == 'wrapping_mul' else '+'} {inside}) & {FULL})"
        return value

    def arguments(self):
        self.take("(")
        values = []
        while self.peek() != ")":
            values.append(self.expression())
            if self.peek() == ",":
                self.take()
        self.take(")")
        return values


def keep(function):
    known = {}

    def call(*args):
        if args not in known:
            known[args] = function(*args)
        return known[args]

    call.cache_clear, call.plain = known.clear, function
    return call


def load(folder):
    scope, caches = {}, []
    for name in FILES:
        scope = dict(scope)
        text = (folder / f"{name}.pel").read_text()
        for constant, value in re.findall(r"^const (\w+): usize = (\d+);", text, re.M):
            scope[constant] = int(value)
        for whole in re.finditer(r"^spec fn (\w+)\((.*?)\) -> \w+ (\{[^\n]*\}|\{.*?\n\})$", text, re.M | re.S):
            names = [part.split(":")[0].strip() for part in whole[2].split(",") if part.strip()]
            try:
                code = f"def {whole[1]}({', '.join(names)}):\n    return {Reader(whole[3]).block()}\n"
            except ValueError:
                continue
            exec(code, scope)
            scope[whole[1]] = keep(scope[whole[1]])
            caches.append(scope[whole[1]])
    return scope, caches


class Probe:
    def __init__(self, seen, scale=1):
        self.seen, self.scale = seen, scale

    def __hash__(self):
        return id(self)

    def __eq__(self, other):
        if isinstance(other, int) and other:
            self.seen[other // self.scale if other % self.scale == 0 else -1] += 1
        return self is other

    def __rmul__(self, by):
        return Probe(self.seen, by)


def records(t, m):
    for b in range(t[5]):
        at = t[32 + b]
        while at >= t[3]:
            s = at - t[1] if at >= t[1] else at + t[25] - t[1]
            yield s
            at = m.read(s, 8)


def judge(scope, caches, t, whole, rng):
    for cache in caches:
        cache.cache_clear()
    call = type("Call", (), {"__getattr__": lambda _, name: scope[name]})()
    base = t[27]
    m, p = View(whole[:base]), View(whole[base:])
    room = p.size // 16
    if not call.pool_whole(p):
        return "pool"
    if not call.ring_closed(p):
        return "roots"
    if not all(call.grave_right(p, n) for n in range(0, room, 200)):
        return "dead"
    if not call.agenda_whole(p):
        return "agenda"
    seen = collections.Counter()
    call.uses(p, Probe(seen))
    busy, at = set(), 1424
    while at < p.read(0, 8):
        if call.busy(p, at):
            busy.add(at // 16)
        at += 16 * call.units(p, at)
    if dict(seen) != dict.fromkeys(busy, 1):
        return "owners"
    for x in rng.sample(sorted(busy), min(2, len(busy))) + [rng.randrange(1, room)]:
        assert call.owned(p, x), x
    found = list(records(t, m))
    if not all(call.record_right(m, p, s) for s in found):
        return "records"
    typed = [s for s in found if m[s + 29]]
    if not all(call.records_differ(m, a, b) for i, a in enumerate(typed) for b in typed[:i]):
        return "shared"
    return None


def verdict(local):
    child = os.fork()
    if child == 0:
        signal.alarm(5)
        got = local.call(local.lib.kinds_right, local.table, local.cells, local.memory, local.whole, local.marks, len(local.marks))
        os._exit(1 if got else 0)
    return os.waitpid(child, 0)[1] != 0


def damage(local, rng, scope):
    base = local.table[27]
    p = View(bytes(local.memory[base : local.whole]))
    starts, at = [], 1424
    while at < p.read(0, 8):
        starts.append(at)
        at += 16 * scope["units"](p, at)
    used = [b for b in starts if scope["busy"](p, b)]
    if not used:
        return
    if rng.random() < 0.1:
        m = View(bytes(local.memory[:base]))
        typed = [s for s in records(local.table, m) if m[s + 29]]
        small = [s for s in typed if m.read(s + 20, 4) != 8]
        typed = [s for s in typed if m.read(s + 20, 4) == 8]
        if small and rng.random() < 0.6:
            s = rng.choice(small)
            at = s + 32 + m.read(s + 16, 4) + rng.choice([0, 1, rng.randrange(m.read(s + 20, 4))])
            local.memory[at] = rng.choice([m[at] ^ 1 << rng.randrange(8), m[at] + 1 & 255, m[at] - 1 & 255])
        elif len(typed) > 1:
            a, c = rng.sample(typed, 2)
            local.memory[a + 29] = m[c + 29]
            for at in (a + 24, a + 32 + m.read(a + 16, 4))[rng.randrange(2) :]:
                there = at - a if at == a + 24 else 32 + m.read(c + 16, 4)
                ctypes.memmove(ctypes.addressof(local.memory) + at, m.read(c + there, 4).to_bytes(4, "little"), 4)
        return
    free = [b for b in starts if not scope["busy"](p, b)]
    b = rng.choice(used)
    dead = p.read(24, 4)
    if dead and rng.random() < 0.2:
        b = 16 * rng.choice([dead, p.read(16 * dead + 16, 4) or dead])
        b = b if b in used else 16 * dead
    size = 16 * scope["units"](p, b)
    kind = rng.randrange(7)
    def write(at, new):
        return ctypes.memmove(
            ctypes.addressof(local.memory) + base + at, (new & 0xFFFFFFFF).to_bytes(4, "little"), 4)
    if kind == 6:
        small = [a for a in free if scope["units"](p, a) * 16 + 16 <= size]
        if not small:
            return
        real = rng.choice(small)
        units, after, before = scope["units"](p, real), p.read(real + 4, 4), p.read(real + 8, 4)
        for at, new in ((b + 16, p.read(real, 4)), (b + 20, after), (b + 24, before), (b + 12 + 16 * units, units)):
            write(at, new)
        if after:
            write(after * 16 + 8, b // 16 + 1)
        c = units if units < 32 else units.bit_length() * 8 + (units >> units.bit_length() - 4 & 7) - 16
        write(before * 16 + 4 if before else 72 + 4 * c, b // 16 + 1)
        return
    if kind == 0:
        at, new = b + rng.choice(range(4, max(5, size - 3), 2)), rng.choice(used) // 16
    elif kind == 1:
        at = b + rng.choice(range(4, max(5, min(size, 44) - 3), 4))
        new = p.read(at, 4) + rng.choice([-1, 1])
    elif kind == 2:
        at = rng.choice([0, 8, 16, 20, 24, 28, 40, 48, 72 + 4 * rng.randrange(60), 1400, 1408, 1412])
        new = p.read(at, 4) + rng.choice([-1, 1])
    elif kind == 3:
        at = rng.choice(starts)
        new = p.read(at, 4) ^ rng.choice([1, 2, 4])
    elif kind == 4:
        at = b + rng.randrange(4, size - 3)
        new = p.read(at, 4) ^ 1 << rng.randrange(32)
    else:
        at = b + rng.randrange(4, size - 3)
        new = p.read(b + rng.randrange(4, size - 3), 4)
    write(at, new)


def run(options):
    rng = random.Random(options.seed)
    scope, caches = load(Path(__file__).parent.parent / "examples")
    counts, started = collections.Counter(), time.monotonic()
    while time.monotonic() - started < options.seconds:
        local = containers.Local(options.library, 1 << 16, 1 << 16, 1)
        for _ in range(rng.choice([5, 40, 200, 600])):
            args = containers.request_mix(rng) if rng.random() < 0.5 else rng.choice(
                [containers.request, containers.request_list, containers.request_sorted, containers.request_stream, containers.request_group, containers.request_group, containers.request_time, containers.request_time, containers.request_once, containers.request_once])(rng)
            local.ask(encode(args))
            local.table[0] += 1
        whole = bytes(local.memory)
        got = judge(scope, caches, local.table, whole, rng)
        assert got is None and not verdict(local), (got, verdict(local))
        counts["right"] += 1
        for _ in range(8):
            damage(local, rng, scope)
            if bytes(local.memory) == whole:
                continue
            try:
                got = judge(scope, caches, local.table, bytes(local.memory), rng)
            except RecursionError:
                got = "endless"
            code = verdict(local)
            if (got is None) == code:
                kept = local.table[27], whole, bytes(local.memory)
                changed = [i - kept[0] for i in range(kept[0], len(whole)) if whole[i] != kept[2][i]]
                raise AssertionError((got, "the native check disagrees", changed))
            counts[got] += 1
            ctypes.memmove(local.memory, whole, len(whole))
    print(dict(counts))


def main():
    options = argparse.ArgumentParser()
    options.add_argument("library")
    options.add_argument("--seconds", type=int, default=60)
    options.add_argument("--seed", type=int, default=1)
    options = options.parse_args()
    sys.setrecursionlimit(60000)
    threading.stack_size(1 << 29)
    failed = []

    def work():
        try:
            run(options)
        except BaseException:
            failed.append(1)
            raise

    thread = threading.Thread(target=work)
    thread.start()
    thread.join()
    sys.exit(len(failed))


if __name__ == "__main__":
    main()
