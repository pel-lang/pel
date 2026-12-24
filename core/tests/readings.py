import random
import re
import subprocess

WORD = 1 << 64
TOKEN = re.compile(r"\s*(\d+|[A-Za-z_]\w*|<=|/\\|[()+*<=~])")
EDGES = (0, 1, 2, 63, 64, 255, 256, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, WORD - 1, WORD, WORD + 1, 2 * WORD, 2**65 + 7, 2**127 + 5)
SIZES = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
METHODS = ("wrapping_add", "wrapping_sub", "wrapping_mul", "mul_high", "add_high")


def signed(x, bits=64):
    x %= 1 << bits
    return x - (1 << bits) if x >> (bits - 1) else x


def toward(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


class Maker:
    def __init__(self, rng, names):
        self.rng, self.names = rng, names

    def constant(self):
        rng = self.rng
        n = rng.choice((0, 0, 1, 1, 2, 7, 255, 65535, 1 << rng.randrange(64), (1 << rng.randrange(1, 65)) - 1, rng.getrandbits(64)))
        return str(n), lambda env: n

    def leaf(self):
        if self.rng.random() < 0.3:
            return self.constant()
        name = self.rng.choice(self.names)
        return name, lambda env: env[name]

    def number(self, depth):
        rng = self.rng
        if depth == 0:
            return self.leaf()
        kind = rng.randrange(10)
        a, f = self.number(depth - 1)
        b, g = self.number(depth - 1) if rng.random() < 0.6 else self.constant()
        if kind == 0:
            op = rng.choice("+-*")
            run = {"+": lambda x, y: x + y, "-": lambda x, y: max(x - y, 0), "*": lambda x, y: x * y}[op]
            return f"({a} {op} {b})", lambda env: run(f(env), g(env))
        if kind == 1:
            n = max(1, rng.choice((1, 2, 10, 256, WORD - 1, rng.getrandbits(40))))
            op = rng.choice("/%")
            return f"({a} {op} {n})", lambda env: f(env) // n if op == "/" else f(env) % n
        if kind == 2:
            op = rng.choice("&|^")
            run = {"&": lambda x, y: x & y, "|": lambda x, y: x | y, "^": lambda x, y: x ^ y}[op]
            return f"({a} {op} {b})", lambda env: run(f(env) % WORD, g(env) % WORD)
        if kind == 3:
            n, left = rng.choice((0, 0, 1, 7, 32, 63)), rng.random() < 0.5
            if rng.random() < 0.4:
                n = rng.choice((1, 63, 64, 200))
                k = rng.choice(self.names)
                if left:
                    return f"({a} << {k} % {n})", lambda env: (f(env) << env[k] % n) % WORD
                return f"({a} >> {k} % {n})", lambda env: f(env) >> env[k] % n
            if left:
                return f"({a} << {n})", lambda env: (f(env) << n) % WORD
            return f"({a} >> {n})", lambda env: f(env) >> n
        if kind in (4, 5):
            name = rng.choice(METHODS)
            run = {
                "wrapping_add": lambda x, y: (x + y) % WORD,
                "wrapping_sub": lambda x, y: (x - y) % WORD,
                "wrapping_mul": lambda x, y: x * y % WORD,
                "mul_high": lambda x, y: x * y >> 64,
                "add_high": lambda x, y: x + y >> 64,
            }[name]
            return f"({a}).{name}({b})", lambda env: run(f(env) % WORD, g(env) % WORD)
        if kind == 6:
            size = rng.choice(tuple(SIZES))
            return f"(({a}) as {size})", lambda env: f(env) % (1 << SIZES[size])
        if kind == 7:
            return f"(!({a}))", lambda env: WORD - 1 - f(env) % WORD
        if kind == 8:
            if rng.random() < 0.5:
                return f"({a}).swap_bytes()", lambda env: int.from_bytes((f(env) % WORD).to_bytes(8, "little"), "big")
            n = rng.randrange(1, 32)
            return f"({a}).rotate_left_u32({n})", lambda env: ((f(env) % 2**32 << n) | (f(env) % 2**32 >> (32 - n))) % 2**32
        c, h = self.signed(depth - 1)
        return f"(({c}) as u64)", lambda env: h(env) % WORD

    def signed(self, depth):
        rng = self.rng
        if depth == 0 or rng.random() < 0.4:
            a, f = self.number(max(depth - 1, 0))
            bits = rng.choice((8, 16, 32, 64, 64))
            return f"(({a}) as i{bits})", lambda env: signed(f(env), bits)
        a, f = self.signed(depth - 1)
        b, g = self.signed(depth - 1)
        kind = rng.randrange(6)
        if kind == 0:
            n = rng.choice((1, 2, 10, 1000))
            op = rng.choice("/%")
            return f"({a} {op} {n})", lambda env: signed(toward(f(env), n)) if op == "/" else f(env) - n * toward(f(env), n)
        if kind == 1:
            n = rng.choice((0, 1, 9, 63))
            return f"({a} >> {n})", lambda env: f(env) >> n
        if kind == 2:
            return f"(!({a}))", lambda env: ~f(env)
        if kind == 3:
            bits = rng.choice((8, 32, 64))
            return f"(({a}) as i{bits})", lambda env: signed(f(env), bits)
        op = rng.choice(METHODS[:3])
        run = {"wrapping_add": lambda x, y: x + y, "wrapping_sub": lambda x, y: x - y, "wrapping_mul": lambda x, y: x * y}[op]
        return f"({a}).{op}({b})", lambda env: signed(run(f(env), g(env)))

    def body(self, depth):
        a, f = self.number(depth)
        b, g = self.number(depth - 1)
        if self.rng.random() < 0.6:
            return a, f
        side = self.signed if self.rng.random() < 0.6 else self.number
        (c, h), (d, k) = side(depth - 1), side(depth - 1)
        op = self.rng.choice(("<", "<=", "==", "!="))
        run = {"<": lambda x, y: x < y, "<=": lambda x, y: x <= y, "==": lambda x, y: x == y, "!=": lambda x, y: x != y}[op]
        return f"if ({c}) {op} ({d}) {{ {a} }} else {{ {b} }}", lambda env: f(env) if run(h(env), k(env)) else g(env)


def leading(x):
    return 64 - (x % WORD).bit_length()


def shifted(x, a):
    return WORD - 1 - ((WORD - 1 - x) >> a) if x >> 63 & 1 else x >> a


def divided(x, y):
    if y == 0:
        return 0
    a, b = (WORD - v if v >> 63 & 1 else v for v in (x, y))
    q = a // b
    return max(WORD - q, 0) if (x >> 63 & 1) != (y >> 63 & 1) else q


RULES = {
    "MOD": lambda a, b: a % b,
    "DIV": lambda a, b: a // b,
    "DIFF": lambda a, b: max(a - b, 0),
    "BAND": lambda a, b: (a & b) % WORD,
    "BOR": lambda a, b: (a | b) % WORD,
    "BXOR": lambda a, b: (a ^ b) % WORD,
    "WSUB": lambda a, b: (a + max(WORD - b, 0)) % WORD,
    "pow2": lambda a: 1 << a,
    "up": lambda a: (a + 2**63) % WORD,
    "asx": lambda k, v: v if v < 1 << k - 1 else v + WORD - (1 << k),
    "aone": lambda s, op, x: int.from_bytes((x % WORD).to_bytes(8, "little"), "big") if op == 3 else leading(x),
    "aasr": lambda s, x, a: shifted(x, a),
    "asdiv": lambda s, x, y: divided(x, y),
}
PAIRS = {"+": lambda a, b: a + b, "*": lambda a, b: a * b, "<": lambda a, b: a < b, "<=": lambda a, b: a <= b, "=": lambda a, b: a == b, "/\\": lambda a, b: a and b}


class Text:
    def __init__(self, text):
        self.tokens, self.at = TOKEN.findall(text) + ["end"], 0

    def next(self):
        self.at += 1
        return self.tokens[self.at - 1]

    def term(self, env):
        token = self.next()
        if token == "(":
            value = self.inner(env)
            assert self.next() == ")"
            return value
        if token == "~":
            return not self.term(env)
        if token == "if":
            self.at -= 1
            return self.inner(env)
        return int(token) if token.isdigit() else env[token]

    def inner(self, env):
        if self.tokens[self.at] == "if":
            self.next()
            test = self.inner(env)
            assert self.next() == "then"
            yes = self.inner(env)
            assert self.next() == "else"
            no = self.inner(env)
            return yes if test else no
        if self.tokens[self.at] in RULES:
            rule, args = RULES[self.next()], []
            while self.tokens[self.at] not in (")", "then", "else", "end") and self.tokens[self.at] not in PAIRS:
                args.append(self.term(env))
            value = rule(*args)
        else:
            value = self.term(env)
        while self.tokens[self.at] in PAIRS:
            value = PAIRS[self.next()](value, self.term(env))
        return value


def program(rng, count, depth):
    names = ("x", "y", "z", "w")
    made = [Maker(rng, names).body(depth) for _ in range(count)]
    specs = [f"spec fn part{i}(x: usize, y: usize, z: usize, w: u16) -> usize {{ {body} }}" for i, (body, _) in enumerate(made)]
    claims = ", ".join(f"part{i}(0, 0, 0, 0) == part{i}(0, 0, 0, 0)" for i in range(count))
    return "\n".join([*specs, f"fn f(n: usize) -> usize\n    ensures {claims}\n{{\n    return n;\n}}\n"]), made


def compare(binary, work, seed, count=40, rounds=60, depth=3):
    rng = random.Random(seed)
    source, made = program(rng, count, depth)
    work.mkdir(parents=True, exist_ok=True)
    path = work / "readings.pel"
    path.write_text(source)
    run = subprocess.run([binary, "reference", path, work], capture_output=True, text=True)
    if run.returncode:
        raise AssertionError(run.stderr + source)
    text = (work / "reference.thy").read_text()
    wrong = []
    for i, (body, meaning) in enumerate(made):
        found = re.search(rf"define spec_part{i} ([^=]*) = (.*);", text)
        names = re.findall(r"(\w+):num", found[1])
        for _ in range(rounds):
            values = [rng.choice(EDGES) if rng.random() < 0.6 else rng.getrandbits(rng.choice((8, 64, 70, 130))) for _ in "xyzw"]
            own = Text(found[2]).inner(dict(zip(names, values)))
            want = meaning(dict(zip("xyzw", values)))
            if own != want:
                wrong.append((body, values, want, own, found[2]))
                break
    return wrong
