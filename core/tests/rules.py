import re
import sys
from pathlib import Path

TOKEN = re.compile(r"\s*(\d+|\w+|\.\.|&&|\|\||==|!=|<=|>=|<<|>>|[-+*/%<>&|^!(){}\[\],.])")
ORDER = [["||"], ["&&"], ["==", "!=", "<", ">", "<=", ">="], ["|"], ["^"], ["&"], ["<<", ">>"], ["+", "-"], ["*", "/", "%"]]


class Reader:
    def __init__(self, text, slices):
        self.tokens, self.slices, at = [], slices, 0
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
            raise ValueError((want, token, self.tokens[self.at - 5 : self.at + 5]))
        self.at += 1
        return token

    def expression(self, level=0):
        if level == len(ORDER):
            return self.primary()
        left = self.expression(level + 1)
        while self.peek() in ORDER[level]:
            sign = self.take()
            right = self.expression(level + 1)
            if right in ("true", "false") and sign in ("==", "!="):
                left = left if (right == "true") == (sign == "==") else f"(!{left})"
            else:
                left = f"({left} {sign} {right})"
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
            return value
        if token == "if":
            test, yes = self.expression(), self.block()
            self.take("else")
            no = self.expression() if self.peek() == "if" else self.block()
            return f"({test} ? {yes} : {no})"
        if token in self.slices:
            if self.peek() == "[":
                self.take()
                place = self.expression()
                self.take("]")
                return f"at({token}, {token}_n, {place})"
            if self.peek() == ".":
                for want in (".", "len", "(", ")"):
                    self.take(want)
                return f"{token}_n"
            return f"{token}, {token}_n"
        if self.peek() == "(":
            self.take()
            values = []
            while self.peek() != ")":
                values.append(self.expression())
                if self.peek() == ",":
                    self.take()
            self.take(")")
            return f"rule_{token}({', '.join(values)})"
        if token.isdigit():
            return f"(N){token}"
        return token if token in ("true", "false") else f"RULE_{token}"


def translate(paths):
    out = [
        "#include <stdint.h>",
        "#include <stdbool.h>",
        "typedef int64_t N;",
        "static void failed(const char *, int, const char *);",
        "#define at(s, n, i) ((i) >= 0 && (i) < (n) ? (N)(s)[i] : (failed(__FILE__, __LINE__, #s), (N)0))",
    ]
    known = set()
    for path in paths:
        text = Path(path).read_text()
        for name, value in re.findall(r"^const (\w+): usize = ([^;\"]+);", text, re.M):
            if name not in known:
                known.add(name)
                out.append(f"#define RULE_{name} {Reader(value, ()).expression()}")
        for whole in re.finditer(r"^spec fn (\w+)\((.*?)\) -> (\w+) (\{[^\n]*\}|\{.*?\n\})$", text, re.M | re.S):
            parts = [part.split(":") for part in whole[2].split(",")]
            slices = {a.strip(): b.strip()[2:-1] for a, b in parts if "&" in b}
            names = [a.strip() for a, _ in parts]
            args = [f"const {slices[a]} *{a}, N {a}_n" if a in slices else f"N RULE_{a}" for a in names]
            args = [a.replace("u64", "uint64_t").replace("u8", "uint8_t") for a in args]
            unused = "".join(f"(void){a}; " for a in slices)
            kind = "bool" if whole[3] == "bool" else "N"
            body = Reader(whole[4], slices).block()
            out.append(f"static inline {kind} rule_{whole[1]}({', '.join(args)}) {{ {unused}return {body}; }}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    print(translate(sys.argv[1:]), end="")
