import re

WORDS = ("requires", "ensures", "decreases", "stack", "with")
NUMBERS = {"usize": "size_t", "error": "size_t", "bool": "bool"} | {
    f"{sign}{bits}": f"{'u' if sign == 'u' else ''}int{bits}_t"
    for sign in "ui"
    for bits in (8, 16, 32, 64)
}
WIDE = {f"i{bits}": "int64_t" for bits in (8, 16, 32, 64)}
HEAD = """#ifndef {guard}
#define {guard}

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {{
#endif

{body}
#ifdef __cplusplus
}}
#endif

#endif
"""


def split(text, mark=","):
    parts, depth, last = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{") - (c in ")]}")
        if c == mark and depth == 0:
            parts.append(text[last:i])
            last = i + 1
    return [" ".join(part.split()) for part in (*parts, text[last:]) if part.strip()]


def names(items):
    return " and ".join(filter(None, (", ".join(items[:-1]), *items[-1:])))


def closing(text, at):
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] in "([{") - (text[i] in ")]}")
        if depth == 0:
            return i
    return len(text)


def definitions(text):
    for m in re.finditer(r"^(?:pub )?(?:const|enum|struct|layout|spec fn) (\w+)", text, re.M):
        plain = " const " in f" {m[0]}"
        end = text.find(";" if plain else "{", m.end())
        while plain and text.count("[", m.end(), end) > text.count("]", m.end(), end):
            end = text.find(";", end + 1)
        yield m[1], text[m.start() : (end if plain else closing(text, end)) + 1]


def meanings(own, used):
    found, twice = dict(definitions(own)), set()
    for part in used:
        for name, text in definitions(part):
            if name not in found:
                found[name] = text
            elif found[name] != text and not re.search(rf"\b{name}\b", " ".join(dict(definitions(own)))):
                twice.add(name)
    return found, twice


def functions(text, *used, private=False):
    text = re.sub(r"//[^\n]*", "", text)
    used = [re.sub(r"//[^\n]*", "", part) for part in used]
    whole = "\n".join((text, *used))
    known, twice = meanings(text, used)
    enums = {}
    for name, body in re.findall(r"^(?:pub )?enum (\w+)\s*\{([^}]*)\}", whole, re.M):
        enums.setdefault(name, re.findall(r"\w+", body))
    tables = bool(re.search(r"^(?:pub )?const \w+: \[", whole, re.M))
    all_of = {m[2]: Contract(text, m, enums, tables) for m in re.finditer(r"^(pub )?fn (\w+)", text, re.M)}
    for contract in all_of.values():
        contract.known, contract.twice = known, twice
        seen, waiting = {contract.name}, [contract.name]
        while waiting:
            more = set(re.findall(r"\b(\w+)\(", all_of[waiting.pop()].body)) & all_of.keys() - seen
            seen |= more
            waiting += sorted(more)
        contract.helpers = [k for k, c in all_of.items() if k in seen and not c.public and c.ensures and k != contract.name]
    if private:
        return all_of
    public = {name: contract for name, contract in all_of.items() if contract.public}
    return public or dict(list(all_of.items())[-1:])


class Contract:
    def __init__(self, text, found, enums, tables):
        self.name, self.enums, self.tables = found[2], enums, tables
        self.public, self.helpers = bool(found[1]), []
        start = text.find("(", found.end())
        end = closing(text, start)
        self.parameters = []
        for part in split(text[start + 1 : end]):
            name, _, kind = part.partition(":")
            self.parameters.append((name.strip(), kind.strip()))
        clauses = {"result": []}
        current, block, at = "result", 0, end + 1
        while at < len(text):
            word = re.compile(r"\w+").match(text, at)
            if text[at] == "{":
                if not block:
                    break
                block -= 1
                stop = closing(text, at) + 1
            elif text[at] in "([":
                stop = closing(text, at) + 1
            elif text[at] == ";":
                break
            elif word:
                stop = word.end()
                if word[0] in ("if", "match"):
                    block += 1
                elif word[0] == "else" and not re.match(r"\s*if\b", text[stop:]):
                    block += 1
                elif word[0] in WORDS:
                    current = word[0]
                    clauses.setdefault(current, []).append("")
                    at = stop
                    continue
            else:
                stop = at + 1
            clauses[current].append(text[at:stop])
            at = stop
        self.body = text[at : closing(text, at)] if text[at : at + 1] == "{" else ""
        made = {key: "".join(parts).strip() for key, parts in clauses.items()}
        self.result = made["result"].removeprefix("->").strip()
        self.requires = split(made.get("requires", ""))
        self.ensures = split(made.get("ensures", ""))
        self.stack = made.get("stack", "")
        self.acts = made.get("with", "").split(",")[0].strip() == "io"

    @property
    def read(self):
        return [name for name, kind in self.parameters if kind.startswith("&") and not kind.startswith("&mut")]

    @property
    def written(self):
        return [name for name, kind in self.parameters if kind.startswith("&mut")]

    @property
    def slices(self):
        return self.read + self.written

    def meaning(self):
        kinds = [kind for _, kind in self.parameters]
        seen, waiting = [], [*self.requires, *self.ensures, self.result, *kinds]
        while waiting:
            for word in re.findall(r"(?<![.\w])[A-Za-z_]\w*", waiting.pop(0)):
                if word in self.known and word not in seen:
                    seen.append(word)
                    waiting.append(self.known[word].split(" ", 1)[1])
        order = {name: k for k, name in enumerate(self.known)}
        for name in sorted(seen, key=order.get):
            yield f"{name} is defined in several files, see reference.thy" if name in self.twice else self.known[name]

    def told(self, everything=False):
        slices = self.slices
        values = any(kind == "bool" or kind in self.enums for _, kind in self.parameters)
        valid = " and ".join(["slices"] * bool(slices) + ["values"] * values)
        when = "For every call" + (f" with valid {valid}" if valid else "")
        if self.written and len(slices) > 1:
            when += f", where {names(self.written)} {'overlaps' if len(self.written) == 1 else 'overlap'} no other slice"
        lines = [when + (" and" * bool(valid) + " with" if self.requires else "") + ":"]
        lines += [f"    {text}" for text in self.requires]
        if self.requires:
            lines.append("this holds:")
        access = f"it reads only {names(slices)}" if slices else "it reads no memory" if not self.tables else "it reads nothing"
        access += " and its own constant tables" * self.tables
        access += f" and writes only {names(self.written)}" if self.written else " and writes nothing"
        stack, *cleared = self.stack.split()[:2] or [""]
        access += f", with up to {stack} bytes of stack" if stack else ""
        lines.append(f"  - {access}")
        if self.acts:
            lines.append("  - it makes only the system calls that its files declare, each with allowed arguments")
            lines.append("  - it never hangs between two calls" + (", and if it returns:" if self.ensures else ""))
        else:
            lines.append("  - it always returns" + (", and then:" if self.ensures else ""))
        lines += [f"      {text}" for text in self.ensures]
        if cleared:
            lines.append("  - before it returns, it clears the registers and the stack that it used")
        rows = [row for text in self.meaning() for row in text.split("\n")]
        if rows and (everything or len(rows) <= 40):
            lines += ["In these lines:", *(f"    {row}" for row in rows)]
        elif rows:
            lines.append(f"The definitions of the names in these lines take {len(rows)} lines, --verbose shows them")
        silent = self.silent()
        lines += ["Not said: " + silent[0]] if len(silent) == 1 else ["Not said:", *(f"  - {text}" for text in silent)]
        return "\n".join(lines)

    def silent(self):
        text = " ".join(self.ensures)
        words = set(re.findall(r"\w+", text))
        silent = ["what the result means"] if self.result and "result" not in words else []
        unknown = [name for name in self.written if name not in words]
        silent += [f"what {names(unknown)} {'holds' if len(unknown) == 1 else 'hold'} afterwards"] * bool(unknown)
        if self.acts:
            silent += ["what it prints or writes to files"] * ("io" not in words)
            silent.append("that it ends whatever the system answers")
        if self.helpers:
            few = ", ".join(self.helpers[:3]) + (" and others" if len(self.helpers) > 3 else "")
            silent.append(f"the contracts of helpers ({few}), which are proved but not visible to a recipient")
        if not self.ensures:
            silent[0] += " (write 'ensures' to say it)"
        return silent or ["anything beyond these lines"]

    def fields(self, kind):
        found = re.match(r"(?:pub )?struct \w+\s*\{(.*)\}$", self.known.get(kind, ""), re.S)
        if not found:
            return [("", kind)]
        parts = [part.partition(":")[::2] for part in split(found[1])]
        return [
            ("_" + name.strip() + more, inner)
            for name, text in parts
            for more, inner in self.fields(text.strip())
        ]

    def plain(self, kind):
        if kind in self.enums:
            return "uint8_t"
        return WIDE.get(kind) or NUMBERS[kind]

    def header(self):
        layouts, given, enums = {}, [], []
        for name, kind in self.parameters:
            found = re.fullmatch(r"&(mut )?\[(\w+)\]", kind)
            if not found:
                for more, inner in self.fields(kind):
                    enums += [inner] * (inner in self.enums)
                    given.append(f"{self.plain(inner)} {name}{more}")
                continue
            cell = NUMBERS.get(found[2])
            if not cell:
                rows = self.fields(found[2])
                if rows == [("", found[2])]:
                    raise KeyError(found[2])
                layouts[found[2]] = "".join(f"    {NUMBERS[inner]} {more[1:]};\n" for more, inner in rows)
                cell = f"struct {found[2]}"
            given += [f"{'' if found[1] else 'const '}{cell} *{name}", f"size_t {name}_len"]
        back = split(self.result[1:-1]) if self.result.startswith("(") else [self.result][: bool(self.result)]
        words = [
            (more[1:] if len(back) == 1 else (("first", "second", "")[min(k, 2)] + more), inner)
            for k, kind in enumerate(back)
            for more, inner in self.fields(kind)
        ]
        if len(words) > 2:
            raise KeyError(self.result)
        enums += [inner for _, inner in words if inner in self.enums]
        lines = [f" * {word} {text}" for word, texts in (("requires", self.requires), ("ensures", self.ensures)) for text in texts]
        rows = [row for text in self.meaning() for row in text.split("\n")]
        lines += [" *", " * In these lines:", *(f" *   {row}".rstrip() for row in rows)] if rows else []
        if self.slices:
            lines += [" *", " * For the caller: a slice is a pointer and the number of elements behind it."]
            lines.append(" * It may be read, has less than 2^63 bytes and does not pass the end of memory.")
            if self.written:
                many = len(self.written) > 1
                lines.append(f" * {names(self.written)} may also be written and {'overlap' if many else 'overlaps'} no other slice.")
        lines = lines[1:] if lines[:1] == [" *"] else lines
        body = ""
        for name in dict.fromkeys(enums):
            tags = ", ".join(f"{name}_{tag} = {k}" for k, tag in enumerate(self.enums[name]))
            body += f"#ifndef PEL_{name}\n#define PEL_{name}\nenum {name} {{ {tags} }};\n#endif\n\n"
        for name, rows in layouts.items():
            body += f"#ifndef PEL_{name}\n#define PEL_{name}\nstruct {name} {{\n{rows}}};\n#endif\n\n"
        for _, inner in words:
            self.plain(inner)
        if len(words) == 2:
            rows = "".join(f"    {WIDE.get(inner, 'uint64_t')} {name};\n" for name, inner in words)
            body += f"struct {self.name}_result {{\n{rows}}};\n\n"
            head = f"struct {self.name}_result"
        else:
            head = self.plain(words[0][1]) if words else "void"
        body += "/*\n" + "\n".join(lines).replace("*/", "* /") + "\n */\n" if lines else ""
        body += f"{head} {self.name}({', '.join(given) or 'void'});\n"
        return HEAD.format(guard=f"{self.name.upper()}_H", body=body)
