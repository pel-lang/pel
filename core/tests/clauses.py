import re

TOKEN = re.compile(
    r"\s*(\d+|\w+|\.\.|==>|&&|\|\||==|!=|<=|>=|<<|>>|[-+*/%<>&|^!(){}\[\],.:])"
)
ROOMS = "h", "a", "s", "told"
ORDER = ["||"], ["&&"], ["==", "!=", "<", ">", "<=", ">="], ["|"], ["^"], ["&"]
ORDER += ["<<", ">>"], ["+", "-"], ["*", "/", "%"]


class Reader:
    def __init__(self, text, now=()):
        self.tokens, at = [], 0
        while text[at:].strip():
            found = TOKEN.match(text, at)
            if not found:
                raise ValueError(text[at : at + 20])
            self.tokens.append(found[1])
            at = found.end()
        self.at, self.now, self.old = 0, now, False

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else None

    def take(self, want=None):
        token = self.peek()
        if token is None or want and token != want:
            raise ValueError((want, token))
        self.at += 1
        return token

    def rule(self):
        left = self.expression()
        if self.peek() != "==>":
            return left
        self.take()
        return f"(!{left} || {self.rule()})"

    def expression(self, level=0):
        if level == len(ORDER):
            return self.primary()
        left = self.expression(level + 1)
        while self.peek() in ORDER[level]:
            left = f"({left} {self.take()} {self.expression(level + 1)})"
        return left

    def block(self):
        self.take("{")
        value = self.expression()
        self.take("}")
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
        elif token == "old":
            self.old = True
            (value,) = self.arguments()
            self.old = False
        elif self.peek() == "(":
            value = f"spec_{token}({', '.join(self.arguments())})"
        elif token.isdigit():
            value = token + "u"
        else:
            value = {"true": "1u", "false": "0u"}.get(token, token)
            value += "_old" if self.old and token in self.now else ""
            value = f"C_{value}" if token.isupper() else value
        while self.peek() in ("[", "."):
            if self.take() == "[":
                start = self.expression()
                if self.peek() == "..":
                    self.take()
                    value = f"part({value}, {start}, {self.expression()})"
                else:
                    value = f"cell({value}, {start})"
                self.take("]")
                continue
            name, inside = self.take(), self.arguments()
            if name == "len":
                value = f"{value}.size"
            else:
                sign = {"wrapping_mul": "*", "wrapping_add": "+"}[name]
                value = f"({value} {sign} {inside[0]})"
        return value


def split(text):
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    return [" ".join(x.split()) for x in (*parts, text[start:]) if x.strip()]


def clauses(source, name):
    head = source[re.search(rf"^(?:pub )?fn {name}\(", source, re.M).start() :]
    head = head[head.index("ensures ") + 8 : head.index("\n{")]
    return split(head)


def specs(source):
    whole = r"^spec fn (\w+)\((.*?)\) -> \w+ (\{[^\n]*\}|\{.*?\n\})$"
    for found in re.finditer(whole, source, re.M | re.S):
        given = [x.split(":") for x in found[2].split(",") if x.strip()]
        given = [("View " if "[" in t else "u64 ") + n.strip() for n, t in given]
        yield found[1], ", ".join(given), found[3]


def idle(given):
    return "".join(f"(void){x.split()[-1]}; " for x in given.split(", "))


def header(sources, name):
    text = "\n".join(sources)
    out = ["typedef struct { const u32 *data; u64 size; } View;"]
    out.append("#define MAYBE __attribute__((unused)) static")
    out.append("MAYBE u64 cell(View v, u64 i) { return i < v.size ? v.data[i] : 0; }")
    out.append("MAYBE View part(View v, u64 a, u64 b) {")
    out.append("  return (View){v.data + a, b < a || b > v.size ? 0 : b - a}; }")
    found = dict(re.findall(r"^const (\w+): usize = (\d+);", text, re.M))
    out += [f"#define C_{key} {value}ull" for key, value in found.items()]
    made, unread = {}, {}
    for title, given, body in specs(text):
        try:
            made[title] = given, Reader(body).block()
        except (ValueError, KeyError) as e:
            unread[title] = e
    rules = clauses(sources[-1], name)
    wanted, queue = set(), [*rules]
    while queue:
        for title in re.findall(r"(\w+)\(", queue.pop()):
            title = title.removeprefix("spec_")
            if title in unread:
                raise ValueError((title, unread[title]))
            if title in made and title not in wanted:
                wanted.add(title)
                queue.append(made[title][1])
    chosen = [(n, *made[n]) for n in made if n in wanted]
    out += [f"MAYBE u64 spec_{n}({given});" for n, given, _ in chosen]
    out += [
        f"MAYBE u64 spec_{n}({given}) {{ {idle(given)}return {body}; }}"
        for n, given, body in chosen
    ]
    out.append(
        "static u64 failed(View h, View a, View a_old, View s, View s_old, View told, View told_old,"
    )
    out.append("  u64 result, u64 *place) {")
    out.append(
        "  (void)h; (void)a; (void)a_old; (void)s; (void)s_old; (void)told; (void)told_old;"
    )
    for i, rule in enumerate(rules):
        loop = re.match(r"forall (\w+) in (.*?): (.*)", rule)
        body = loop[3] if loop else rule
        test = Reader(body, ROOMS).rule()
        if loop:
            low, high = (Reader(x, ROOMS).expression() for x in loop[2].split(".."))
            deep = any(f"{x}(" in body for x in ("new", "fine", "came"))
            step = f"steps({low}, {high})" if deep else "1"
            out.append(f"  for (u64 {loop[1]} = {low}, to_ = {high}, by_ = {step};")
            out.append(f"       {loop[1]} < to_;")
            last = f"{loop[1]} + 1 < to_ && {loop[1]} + by_ >= to_"
            out.append(f"       {loop[1]} = {last} ? to_ - 1 : {loop[1]} + by_)")
            out.append(f"    if (!{test}) {{ *place = {loop[1]}; return {i + 1}; }}")
        else:
            out.append(f"  if (!{test}) return {i + 1};")
    out.append("  return 0;\n}")
    return "\n".join(out) + "\n", rules
