import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from conditions import ORDER, Reader

FILES = ("btree_page", "btree_store", "btree_check")
HEAD = """#include <stdint.h>
typedef struct { const uint8_t *p; uint64_t n; } View;
typedef uint64_t U;
static U rd(View v, U at, U size) {
    U x = 0;
    if (at > v.n || size > v.n - at) return 0;
    while (size--) x = x << 8 | v.p[at + size];
    return x;
}
static U byte(View v, U at) { return at < v.n ? v.p[at] : 0; }
static U wide(View v, U at) { return at < v.n ? ((const U *)v.p)[at] : 0; }
static View part(View v, U a, U b) { return a <= b && b <= v.n ? (View){v.p + a, b - a} : (View){v.p, 0}; }
"""


class Writer(Reader):
    def __init__(self, text, long):
        super().__init__(text)
        self.long = long

    def expression(self, level=0):
        if level == len(ORDER):
            return self.primary()
        left = self.expression(level + 1)
        while self.peek() in ORDER[level]:
            sign = self.take()
            left = f"({left} {sign} {self.expression(level + 1)})"
        return left

    def primary(self):
        token = self.take()
        if token == "(":
            value = self.expression()
            self.take(")")
        elif token == "if":
            test, yes = self.expression(), self.block()
            self.take("else")
            no = self.expression() if self.peek() == "if" else self.block()
            value = f"({test} ? {yes} : {no})"
        elif self.peek() == "(":
            value = f"s_{token}({', '.join(self.arguments())})"
        elif token in ("true", "false"):
            value = str(int(token == "true"))
        elif token.isupper() or "_" in token and token.upper() == token:
            value = f"K_{token}"
        else:
            value = f"{token}ull" if token.isdigit() else token
        while self.peek() in ("[", "."):
            if self.take() == "[":
                start = self.expression()
                if self.peek() == "..":
                    self.take()
                    value = f"part({value}, {start}, {self.expression()})"
                else:
                    value = f"{'wide' if value in self.long else 'byte'}({value}, {start})"
                self.take("]")
                continue
            name, given = self.take(), self.arguments()
            if name == "len":
                value = f"{value}.n"
            elif name == "wrapping_mul":
                value = f"({value} * {given[0]})"
            else:
                value = f"rd({value}, {given[0]}, {int(name[6:8].rstrip('_')) // 8})"
        return value


def layouts(text):
    found = {}
    for name, unit, body in re.findall(r"^layout (\w+)(: u64)? \{(.*?)\}", text, re.M | re.S):
        fields, end = {}, 0
        for field in filter(None, map(str.strip, body.split(","))):
            own, kind, start = re.fullmatch(r"(\w+)(?:: (\S+))?(?: at (\d+))?", field).groups()
            start = int(start or end)
            size = 0 if kind and kind[0] == "[" else 8 if unit else int(kind[1:]) // 8
            end = start + (int(kind[1:-1]) if size == 0 else 1 if unit else size)
            fields[own] = start, 0 if unit else size
        found[name] = fields | {"SIZE": (end, 0)}
    return found


def plain(text, known):
    while found := re.search(r"(\w+)::at\((\w+)(, )?", text):
        end, depth = found.end(), 1
        while depth:
            depth += {"(": 1, ")": -1}.get(text[end], 0)
            end += 1
        place = text[found.end() : end - 1] or "0"
        field = re.match(r"\.(\w+)", text[end:])
        start, size = known[found[1]][field[1]]
        slice, at = found[2], f"({place}) + {start}"
        read = f"{slice}[{at}]" if size < 2 else f"{slice}.read_u{8 * size}_le({at})"
        text = text[: found.start()] + read + text[end + field.end() :]
    return re.sub(r"(\w+)::(\w+)", lambda m: str(known[m[1]][m[2]][0]), text)


def translate(folder):
    out, bodies = [HEAD], []
    texts = [(folder / f"{name}.pel").read_text() for name in FILES]
    known = layouts("\n".join(texts))
    for text in texts:
        for constant, value in re.findall(r"^const (\w+): usize = (\d+|\w+::\w+);", text, re.M):
            out.append(f"#define K_{constant} {plain(value, known)}ull")
        for found in re.finditer(r"^spec fn (\w+)\((.*?)\) -> \w+ (\{[^\n]*\}|\{.*?\n\})$", text, re.M | re.S):
            given = [[x.strip() for x in part.split(":")] for part in found[2].split(",") if part.strip()]
            long = {n for n, kind in given if kind == "&[u64]"}
            words = ", ".join(("View " if "&" in kind else "U ") + n for n, kind in given)
            out.append(f"U s_{found[1]}({words});")
            bodies.append(f"U s_{found[1]}({words}) {{ return {Writer(plain(found[3], known), long).block()}; }}")
    return "\n".join(out + bodies) + "\n"


if __name__ == "__main__":
    print(translate(Path(__file__).parent.parent / "examples"), end="")
