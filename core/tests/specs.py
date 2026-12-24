import re

TOKEN = re.compile(
    r"\s*(?:(b'(?:\\.|[^'])')|(\d+)|([A-Za-z_]\w*)|(\.\.|&&|\|\||==|!=|<=|>=|<<|>>|->|[-+*/%&|^<>!=.,;:(){}\[\]]))"
)
LEVELS = (
    ("||",),
    ("&&",),
    ("==", "!=", "<", "<=", ">", ">="),
    ("|",),
    ("^",),
    ("&",),
    ("<<", ">>"),
    ("+", "-"),
    ("*", "/", "%"),
)
ESCAPES = {"n": 10, "r": 13, "t": 9, "0": 0, "\\": 92, "'": 39, '"': 34}
SUPPORT = """typedef unsigned __int128 num;
typedef struct { const unsigned char *at; num n; } view;
static int unspecified;
static inline num item(view s, num i) {
  if (i < s.n) return s.at[i];
  unspecified = 1;
  return 0;
}
static inline view cut(view s, num a, num b) {
  if (a <= b && b <= s.n) return (view){s.at + a, b - a};
  unspecified = 1;
  return (view){s.at, 0};
}
static inline num less(num a, num b) {
  if (a < b) unspecified = 1;
  return a < b ? 0 : a - b;
}
"""


def split(text):
    depth = 0
    for i, c in enumerate(text):
        depth += (c in "({") - (c in ")}")
        if not depth and text.startswith(" : ", i):
            return text[:i], text[i + 3 :]
    raise ValueError(f"no second case in {text!r}")


class Specs:
    def __init__(self, source, prefix):
        source = source.decode()
        self.prefix = prefix
        self.consts = dict(re.findall(r"^const (\w+): usize = (\d+);", source, re.M))
        self.source = {
            m[1]: m[0]
            for m in re.finditer(
                r"^spec fn (\w+)\((?:[^\n]*\}$|.*?^\}$)", source, re.M | re.S
            )
        }
        self.done, self.out = set(), []
        self.name = self.params = self.toks = self.at = None

    def emit(self, *names):
        for name in names:
            if name not in self.done:
                self.done.add(name)
                kept = self.__dict__.copy()
                text = self.function(name)
                self.__dict__.update(kept)
                self.out.append(text)
        return "\n".join(self.out) + "\n"

    def function(self, name):
        text, self.toks, self.at, at = self.source[name], [], 0, 0
        while text[at:].strip():
            m = TOKEN.match(text, at)
            if not m:
                raise ValueError(f"unknown token in {name}: {text[at : at + 20]!r}")
            self.toks.append(m[m.lastindex])
            at = m.end()
        self.name = name
        for word in ("spec", "fn", name, "("):
            self.take(word)
        self.params = []
        while self.next() != ")":
            param = self.take()
            self.take(":")
            kind = ""
            while self.next() not in (",", ")"):
                kind += self.take()
            self.params.append((param, "view" if kind == "&[u8]" else "num"))
            if kind not in ("&[u8]", "usize", "u8"):
                raise ValueError(f"unknown type {kind}")
            if self.next() == ",":
                self.take()
        self.take(")")
        self.take("->")
        self.take()
        body = self.block()
        if self.at != len(self.toks):
            raise ValueError(f"text after {name}")
        head = ", ".join(f"{kind} {param}" for param, kind in self.params)
        opened = f"static num {self.prefix}_{name}({head})"
        if "was" not in re.findall(r"\w+", body):
            return f"{opened} {{ return {body}; }}"
        last = self.params[-1][0]
        start = f"(({last} == (num)0u) ? "
        first, rest = (
            split(body[len(start) : -1]) if body.startswith(start) else ("was", "")
        )
        if "was" in first:
            raise ValueError(f"{name} does not start with 'if {last} == 0'")
        stays = rest.startswith("(((was == 1) && ") and rest.endswith(" : 0)")
        go = " && was" if stays or rest.startswith("(was && ") else ""
        return (
            f"{opened} {{\n  num was = {first}, top = {last};\n"
            f"  for ({last} = 1; {last} <= top{go}; {last}++) was = {rest};\n  return was;\n}}"
        )

    def next(self):
        return self.toks[self.at] if self.at < len(self.toks) else None

    def take(self, want=None):
        found = self.next()
        if want and found != want or found is None:
            raise ValueError(f"{self.name}: {found!r} instead of {want!r}")
        self.at += 1
        return found

    def block(self):
        self.take("{")
        lets = ""
        while self.next() == "let":
            self.take()
            word = self.take()
            self.take("=")
            lets += f"num {word} = {self.binary(0)}; "
            self.take(";")
        value = self.binary(0)
        self.take("}")
        return f"({{ {lets}{value}; }})" if lets else value

    def binary(self, level):
        if level == len(LEVELS):
            return self.postfix()
        left = self.binary(level + 1)
        while self.next() in LEVELS[level]:
            op = self.take()
            right = self.binary(level + 1)
            left = f"less({left}, {right})" if op == "-" else f"({left} {op} {right})"
        return left

    def postfix(self):
        value = self.primary()
        while self.next() in ("[", "."):
            if self.take() == ".":
                self.take("len")
                self.take("(")
                self.take(")")
                value += ".n"
                continue
            first = self.binary(0)
            if self.next() == "..":
                self.take()
                value = f"cut({value}, {first}, {self.binary(0)})"
            else:
                value = f"item({value}, {first})"
            self.take("]")
        return value

    def primary(self):
        word = self.take()
        if word == "(":
            value = self.binary(0)
            self.take(")")
            return f"({value})"
        if word == "!":
            return f"!{self.postfix()}"
        if word == "if":
            test = self.binary(0)
            yes = self.block()
            self.take("else")
            no = self.primary() if self.next() == "if" else self.block()
            return f"({test} ? {yes} : {no})"
        if word.isdigit():
            return f"(num){word}u"
        if word.startswith("b'"):
            return str(ESCAPES[word[3]] if word[2] == "\\" else ord(word[2]))
        if word in ("true", "false"):
            return str(int(word == "true"))
        if self.next() != "(":
            return f"(num){self.consts[word]}u" if word in self.consts else word
        self.take()
        args = []
        while self.next() != ")":
            args.append(self.binary(0))
            if self.next() == ",":
                self.take()
        self.take(")")
        if word == self.name:
            *same, last = (p for p, _ in self.params)
            if args != [*same, f"less({last}, (num)1u)"]:
                raise ValueError(f"{word} calls itself with {args}")
            return "was"
        self.emit(word)
        return f"{self.prefix}_{word}({', '.join(args)})"
