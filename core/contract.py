import json
import re
import subprocess
import tempfile
from functools import cached_property
from pathlib import Path

CORE = Path(__file__).resolve().parent.parent / "target/release/pel-core"
STACK = 4096
ANYTHING = "may hold anything afterwards, also data that the function has read"
END = r"(?:[^,:()]|\((?:[^()]|\([^()]*\))*\))"
CLAUSES = ("decreases", "requires", "example", "ensures", "releases")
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


class Unsaid(Exception):
    pass


def ask(action, text, *rest, used=()):
    """What the compiler reads in this source: it resolves the names, this file only prints them."""
    with tempfile.TemporaryDirectory() as folder:
        files = [Path(folder) / f"{k}.pel" for k in range(len(used) + 1)]
        for path, part in zip(files, (text, *used)):
            path.write_text(part)
        done = subprocess.run([CORE, action, files[0], *rest, *files[1:]], capture_output=True, text=True)
    if done.returncode:
        raise Unsaid(done.stderr.strip() or f"internal error, please report: pel-core {action} gave no answer")
    return json.loads(done.stdout)


def listed(text, kind="fn"):
    return [row for row in ask("names", text) if row["kind"] == kind]


def functions(text, *used, private=False):
    rows = [row for row in listed(text) if not row["inline"]]
    chosen = rows if private else [row for row in rows if row["public"]] or rows[-1:]
    return {row["name"]: Contract(row, text, used) for row in chosen}


def names(items):
    return " and ".join(filter(None, (", ".join(items[:-1]), *items[-1:])))


class Contract:
    def __init__(self, row, text, used):
        self.name, self.public = row["name"], row["public"]
        self.source = text, used

    @cached_property
    def answer(self):
        try:
            return ask("told", self.source[0], self.name, used=self.source[1]), ""
        except Unsaid as e:
            return None, str(e)

    @property
    def problem(self):
        return self.answer[1]

    @property
    def row(self):
        if self.problem:
            raise Unsaid(self.problem)
        return self.answer[0]

    @property
    def clauses(self):
        return {word: [text for kind, text in self.row["clauses"] if kind == word] for word in CLAUSES}

    requires = property(lambda self: self.clauses["requires"])
    ensures = property(lambda self: self.clauses["ensures"])
    releases = property(lambda self: self.clauses["releases"])
    acts = property(lambda self: self.row["io"])
    stack = property(lambda self: self.row["stack"])
    cleared = property(lambda self: self.row["cleared"])
    tables = property(lambda self: self.row["tables"])
    parameters = property(lambda self: [(p["name"], p["type"]) for p in self.row["parameters"] if not p["ghost"]])
    ghosts = property(lambda self: [(p["name"], p["type"]) for p in self.row["parameters"] if p["ghost"]])

    @property
    def result(self):
        kinds = self.row["results"]
        return kinds[0] if len(kinds) == 1 else f"({', '.join(kinds)})"

    @cached_property
    def known(self):
        return {each["name"]: each for each in self.row["definitions"]}

    @cached_property
    def enums(self):
        return {name: each["parts"] for name, each in self.known.items() if each["kind"] == "enum"}

    def sure(self):
        return self.row

    @property
    def aside(self):
        return [f"{word} {', '.join(self.clauses[word])}" for word in ("decreases", "example") if self.clauses[word]]

    @property
    def signature(self):
        order = [f"{'ghost ' * p['ghost']}{p['name']}: {p['type']}" for p in self.row["parameters"]]
        return f"{self.name}({', '.join(order)}) -> {self.result}"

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
        for each in self.row["definitions"]:
            first, line, rest = each["text"].partition("\n")
            yield first + f"  // {each['file']}" * bool(each["file"]) + line + rest

    def page(self):
        self.sure()
        found = [each["text"] for each in self.row["definitions"]]
        return "\n\n".join((*found, self.row["head"] + ";\n"))

    def told(self, everything=False, room=None, moves=False):
        self.sure()
        slices = self.slices
        values = any(kind == "bool" or kind in self.enums for _, whole in self.parameters for _, kind in self.fields(whole))
        valid = " and ".join(["slices"] * bool(slices) + ["values"] * values)
        when = "For every call" + (f" with valid {valid}" if valid else "")
        if self.written and len(slices) > 1:
            when += f", where {names(self.written)} {'overlaps' if len(self.written) == 1 else 'overlap'} no other slice"
        if self.ghosts:
            when += f", and for any {names([name for name, _ in self.ghosts])} (not passed by the call),"
        lines = [self.signature, when + (" and" * bool(valid) + " with" if self.requires else "") + ":"]
        lines += [f"    {text}" for text in self.requires]
        if self.requires:
            lines.append("this holds:")
        stack, cleared = self.stack, self.cleared
        covered = (stack or room) and not cleared and not self.acts and not any(kind == "&mut Threads" for _, kind in self.parameters)
        if covered:
            access = f"it reads only {names([*slices, 'its own code with its tables'])}"
        else:
            access = f"it reads only {names(slices)}" if slices else "it reads no memory" if not self.tables else "it reads nothing"
            access += " and its own constant tables" * self.tables
        access += f" and writes only {names(self.written)}" if self.written else " and writes nothing"
        if stack == "0":
            access += ", also nothing on the stack"
        elif stack or room:
            access += f", with up to {stack or room} bytes of stack"
        lines.append(f"  - {access}")
        if self.acts:
            lines.append("  - it makes only the system calls that its files declare, each with allowed arguments")
            lines.append("  - it never hangs between two calls" + (", and if it returns:" if self.ensures else ""))
        else:
            lines.append("  - it always returns" + (", and then:" if self.ensures else ""))
        lines += [f"      {text}" for text in self.ensures]
        lines += [f"  - {text}" for text in self.free()]
        if covered:
            lines.append("  - the same holds if signal handlers run on this stack at any time during the call, if each returns and changes neither the slices nor the saved registers, and if no slice lies below the stack pointer")
        if cleared:
            lines.append("  - before it returns, it writes zeros to the registers and the stack that it used")
        if self.aside:
            lines.append(f"Not part of the claim: {'; '.join(self.aside)}")
        rows = [row for text in self.meaning() for row in text.split("\n")]
        if rows and (everything or len(rows) <= 40):
            lines += ["In these lines:", *(f"    {row}" for row in rows)]
        elif rows:
            lines.append(f"The definitions of the names in these lines take {len(rows)} lines, --verbose shows them")
        silent = self.silent((stack or room or moves) and not covered, room)
        lines += ["Not said: " + silent[0]] if len(silent) == 1 else ["Not said:", *(f"  - {text}" for text in silent)]
        return "\n".join(lines)

    def free(self):
        for text in self.releases:
            when, _, part = text.rpartition("==>")
            yield f"{'if ' + when.strip() + ', ' if when else ''}{part.strip()} {ANYTHING}"

    def unspoken(self):
        for name in self.written:
            if any(re.search(rf"\b{name}\b", text) for text in self.releases if "==>" not in text):
                continue
            spoken = [text for text in self.ensures if re.search(rf"\b{name}\s*(?!\.len\b)", text)]
            parts = [re.match(rf"forall (\w+) in 0\s*\.\.({END}+?)[,:].*\b{name}\[\1\]", text) for text in spoken]
            end = parts[0][2].strip() if len(parts) == 1 and parts[0] else f"{name}.len()"
            same = {f"{name}.len() == {end}", f"{end} == {name}.len()"} & set(self.requires)
            if end != f"{name}.len()" and not same:
                yield f"{name}[{end}..{name}.len()]"

    def loose(self):
        parts = list(self.unspoken())
        for name in self.written:
            spoken = [text for text in self.ensures if re.search(rf"\b{name}\s*(?!\.len\b)", text)]
            whole = [text for text in spoken if re.match(rf"forall (\w+) in 0\s*\.\..+?:.*\b{name}\[\1\]", text)]
            free = [text for text in self.releases if "==>" not in text]
            if any(re.search(rf"\b{name}\b", text) for text in [*parts, *free]) or len(spoken) == len(whole) == 1:
                continue
            parts.append(f"each element of {name}" + " that these lines do not name" * bool(spoken))
        return [f"{part} {ANYTHING}" for part in parts]

    def silent(self, shared=False, alone=False):
        text = " ".join(self.ensures)
        words = set(re.findall(r"\w+", text))
        silent = ["what the result means"] if self.result and "result" not in words else []
        unknown = [name for name in self.written if name not in words]
        if alone or self.row["spills"]:
            silent += self.loose()
        else:
            silent += [f"what {part} holds afterwards (if it may hold anything: 'releases {part}')" for part in self.unspoken()]
            silent += [f"what {names(unknown)} {'holds' if len(unknown) == 1 else 'hold'} afterwards"] * bool(unknown)
        if self.acts:
            silent += ["what it prints or writes to files"] * ("io" not in words)
            silent.append("that it ends whatever the system answers")
        if self.row["history"]:
            silent.append("what the names after 'io.' stand for, see 'system io' in the files that it uses")
        helpers = self.row["helpers"]
        if helpers:
            few = ", ".join(helpers[:3]) + (" and others" if len(helpers) > 3 else "")
            silent.append(f"the contracts of helpers ({few}), which are proved but not visible to a recipient")
        if silent and not self.ensures:
            silent[0] += " (write 'ensures' to say it)"
        if shared:
            silent.append("what happens if a signal handler runs on this stack during the call")
        return silent or ["anything beyond these lines"]

    def fields(self, kind):
        found = self.known.get(kind)
        if not found or found["kind"] != "struct":
            return [("", kind)]
        return [(f"_{name}{more}", inner) for name, text in found["parts"] for more, inner in self.fields(text)]

    def plain(self, kind):
        if kind in self.enums:
            return "uint8_t"
        return WIDE.get(kind) or NUMBERS[kind]

    def header(self):
        self.sure()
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
        back = self.row["results"]
        words = [
            (more[1:] if len(back) == 1 else (("first", "second", "")[min(k, 2)] + more), inner)
            for k, kind in enumerate(back)
            for more, inner in self.fields(kind)
        ]
        if len(words) > 2:
            raise KeyError(self.result)
        enums += [inner for _, inner in words if inner in self.enums]
        lines = [f" * {word} {text}" for word, texts in (("requires", self.requires), ("ensures", self.ensures), ("releases", self.releases)) for text in texts]
        lines += [" * with io"] * self.acts
        lines += [f" * stack {self.stack}{' cleared' * self.cleared}"] * bool(self.stack)
        lines += [f" * {text}" for text in self.aside]
        lines += [f" * for any {name}: {kind}, which the call does not pass" for name, kind in self.ghosts]
        loose = [*self.free(), *(self.loose() if self.row["spills"] else [])]
        lines += [" *", *(f" * For the caller: {text}." for text in loose)] if loose else []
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
