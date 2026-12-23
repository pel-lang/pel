import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from conditions import Reader, View, keep

HERE = Path(__file__).parent


TOKEN = re.compile(r"\s*(\d+|\w+|\.\.|&&|\|\||==|!=|<=|>=|<<|>>|[-+*/%<>&|^!(){}\[\],.;=])")


class Meaning(Reader):
    def __init__(self, text):
        self.tokens, self.at = TOKEN.findall(text), 0

    def block(self):
        self.take("{")
        names = []
        while self.peek() == "let":
            self.take()
            name = self.take()
            self.take("=")
            names.append((name, self.expression()))
            self.take(";")
        value = self.expression()
        self.take("}")
        for name, inner in reversed(names):
            value = f"(lambda {name}: {value})({inner})"
        return value


def load(*files):
    scope = {}
    for file in files:
        text = (HERE.parent / f"examples/{file}.pel").read_text()
        for name, value in re.findall(r"^const (\w+): usize = (\d+);", text, re.M):
            scope[name] = int(value)
        for found in re.finditer(r"^spec fn (\w+)\((.*?)\) -> \w+ (\{[^\n]*\}|\{.*?\n\})$", text, re.M | re.S):
            names = [part.split(":")[0].strip() for part in found[2].split(",") if part.strip()]
            exec(f"def {found[1]}({', '.join(names)}):\n    return {Meaning(found[3]).block()}\n", scope)
            scope[found[1]] = keep(scope[found[1]])
    return type("Specs", (), {k: staticmethod(v) if callable(v) else v for k, v in scope.items()})


def vectors(file):
    text = (HERE / file).read_text()
    for name, body in re.findall(r"static const \w+ (\w+)\[\] = \{\n(.*?)\n\};", text, re.S):
        rows = []
        for row in re.findall(r"^    \{(.*?)\},$", body, re.S | re.M):
            parts = re.findall(r"((?:\"[0-9a-f]*\"\s*)+)|(\d+)", row)
            rows.append([int(n) if n else bytes.fromhex("".join(re.findall(r'"([^"]*)"', s))) for s, n in parts])
        yield name, rows


def changed(data, at):
    data = bytearray(data)
    data[at // 8] ^= 1 << at % 8
    return View(bytes(data))


def main():
    sys.setrecursionlimit(20000)
    chacha, curve = load("poly", "chacha"), load("curve")
    count = 0
    for name, rows in [*vectors("chacha.h"), *vectors("curve.h")]:
        for row in rows:
            count += 1
            if name == "streams":
                secret, start, text, out = View(row[0]), row[1], row[2], row[3]
                assert all(out[i] == text[i] ^ chacha.stream_byte(secret, start, i) for i in range(len(text)))
            elif name == "marks":
                key, text, tag = map(View, row)
                assert chacha.poly_tag(tag, key, text)
                assert not chacha.poly_tag(changed(row[2], count), key, text)
            elif name == "seals":
                secret, extra, text, out = map(View, row)
                n = text.size
                assert all(out[i] == text[i] ^ chacha.stream_byte(secret, 1, i) for i in range(n))
                assert chacha.seal_tag(out, n, secret, extra, out, n)
                assert not chacha.seal_tag(out, n, secret, changed(row[1], count), out, n)
                assert not chacha.seal_tag(changed(row[3], 8 * n + count), n, secret, extra, out, n)
            elif name == "curves":
                secret, point, out = map(View, row)
                assert curve.curve_right(out, secret, point)
                assert not curve.curve_right(changed(row[2], count), secret, point)
    print(count, "vectors satisfy the specifications")


if __name__ == "__main__":
    main()
