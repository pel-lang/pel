import re

from document import rebuilt

TOKEN = re.compile(r"\s*(\d+|[A-Za-z_]\w*|==|!=|<=|>=|&&|\|\||\.\.|.)", re.S)
LEVELS = (
    ("||",),
    ("&&",),
    ("==", "!=", "<", "<=", ">", ">="),
    ("+", "-"),
    ("*", "/", "%"),
)
PYTHON = {"||": "or", "&&": "and", "/": "//", "true": "True", "false": "False"}


class Reader:
    def __init__(self, source):
        self.tokens = TOKEN.findall(source)
        self.at = 0

    def next(self):
        self.at += 1
        return self.tokens[self.at - 1]

    def peek(self):
        return self.tokens[self.at]

    def expect(self, token):
        found = self.next()
        if found != token:
            raise ValueError(f"expected {token}, found {found}")

    def block(self):
        self.expect("{")
        if self.peek() == "let":
            self.next()
            name = self.next()
            self.expect("=")
            value = self.expression()
            self.expect(";")
            self.at -= 1
            self.tokens[self.at] = "{"
            return f"(lambda {name}: {self.block()})({value})"
        value = self.expression()
        self.expect("}")
        return value

    def expression(self, level=0):
        if level == len(LEVELS):
            return self.primary()
        left = self.expression(level + 1)
        while self.peek() in LEVELS[level]:
            op = self.next()
            right = self.expression(level + 1)
            if op == "-":
                left = f"_minus({left}, {right})"
            else:
                left = f"({left} {PYTHON.get(op, op)} {right})"
        return left

    def primary(self):
        token = self.next()
        if token == "(":
            value = self.expression()
            self.expect(")")
        elif token == "if":
            test = self.expression()
            yes = self.block()
            self.expect("else")
            no = self.primary() if self.peek() == "if" else self.block()
            return f"({yes} if {test} else {no})"
        else:
            value = PYTHON.get(token, token)
        while self.peek() in ("(", "[", "."):
            opened = self.next()
            if opened == ".":
                self.expect("len")
                self.expect("(")
                self.expect(")")
                value = f"len({value})"
                continue
            closed = {"(": ")", "[": "]"}[opened]
            items = []
            while self.peek() != closed:
                items.append(self.expression())
                if self.peek() in (",", ".."):
                    self.next()
            self.next()
            if opened == "(":
                value += f"({', '.join(items)})"
            elif len(items) == 2:
                value = f"_part({value}, {items[0]}, {items[1]})"
            else:
                value = f"_read({value}, {items[0]})"
        return value


def _minus(a, b):
    if a < b:
        raise ValueError("a specification subtracts below zero")
    return a - b


def _read(items, k):
    if not 0 <= k < len(items):
        raise ValueError("a specification reads past a slice")
    return items[k]


def _part(items, start, end):
    if not 0 <= start <= end <= len(items):
        raise ValueError("a specification takes a slice past the end")
    return items[start:end]


def climbing(name, call, known):
    def run(*args):
        key = tuple(a if isinstance(a, (int, bytes)) else id(a) for a in args)
        found = known.get((name, key))
        if found is None:
            found = known[name, key] = call(*args)
        return found

    return run


def load(source):
    space, known = {"_minus": _minus, "_read": _read, "_part": _part}, {}
    for name, value in re.findall(r"^const (\w+): usize = (\d+);", source, re.M):
        space[name] = int(value)
    pattern = re.compile(
        r"^spec fn (\w+)\(([^)]*)\) -> \w+ (\{.*?\})\n(?=\n|\Z)", re.M | re.S
    )
    for name, params, body in pattern.findall(source):
        names = [p.split(":")[0].strip() for p in params.split(", ")]
        text = f"lambda {', '.join(names)}: {Reader(body + ' ').block()}"
        space[name] = climbing(name, eval(text, space), known)
    space["power"] = lambda b, n: b ** min(n, 6000)
    space["known"] = known
    return space


def check(meaning, text, code, at, tape, out, spare=200):
    meaning["known"].clear()
    if code == 1:
        return not meaning["valid"](text)
    if code == 2:
        return meaning["too_large"](text, at)
    if code == 3:
        return meaning["too_short"]([0] * (len(text) + spare), text)
    n = len(text)
    if at > n + spare:
        return False
    return meaning["represents"](tape, out, text, at)


def changed(text, at, tape, out):
    for k in range(at):
        for bit in (0, 9, 63):
            words = list(tape)
            words[k] ^= 1 << bit
            yield tuple(words), out
    for k in range(len(out)):
        yield tape, out[:k] + bytes([out[k] ^ 1]) + out[k + 1 :]


def survey(meaning, found):
    refused = 0
    for text, (code, at, tape, out) in found:
        if not check(meaning, text, code, at, tape, out):
            raise AssertionError((text, code, at, tape))
        if code == 0 and len(text) < 60:
            for words, data in changed(text, at, tape, out):
                try:
                    same = check(meaning, text, code, at, words, data)
                except ValueError:
                    same = False
                if same and rebuilt(text, words, data, False) != rebuilt(
                    text, tape, out
                ):
                    raise AssertionError((text, words, data))
                refused += not same
    return refused
