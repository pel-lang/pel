import json
import re
import subprocess
import tempfile
from functools import cached_property
from pathlib import Path
from typing import NamedTuple

CORE = Path(__file__).resolve().parent.parent / "target/release/pel-core"
STACK = 4096
ANYTHING = "may hold anything afterwards, also data that the function has read"
VALUE = "it may be any value, also data that the function has read"
END = r"(?:[^,:()]|\((?:[^()]|\([^()]*\))*\))"
CHANGES = r"changes(?=\s+\w+\s*[\[.])"
CLAUSES = ("macos", "same", "decreases", "requires", "example", "ensures", "releases")
EXTENDED = {"u8": "char", "u16": "short", "bool": "bool"}
NUMBERS = {"usize": "size_t", "error": "size_t", "bool": "bool"} | {
    f"{sign}{bits}": f"{'u' if sign == 'u' else ''}int{bits}_t"
    for sign in "ui"
    for bits in (8, 16, 32, 64)
}
WIDE = {f"i{bits}": "int64_t" for bits in (8, 16, 32, 64)}
C_INTEGERS = {"intptr", "intmax"} | {
    f"{stem}{width}" for stem in ("int", "int_fast", "int_least") for width in (8, 16, 32, 64)
}
C_INTEGERS |= {"u" + stem for stem in C_INTEGERS}
C_RESERVED = set("""
    alignas alignof and and_eq asm auto bitand bitor bool break case catch char char8_t char16_t char32_t
    class compl concept const consteval constexpr constinit const_cast continue co_await co_return co_yield
    decltype default delete do double dynamic_cast else enum explicit export extern false float for friend
    goto if inline int long mutable namespace new noexcept not not_eq nullptr operator or or_eq private
    protected public register reinterpret_cast requires restrict return short signed sizeof static
    static_assert static_cast struct switch template this thread_local throw true try typedef typeid
    typename typeof typeof_unqual union unsigned using virtual void volatile wchar_t while xor xor_eq
    NULL offsetof max_align_t ptrdiff_t nullptr_t size_t
""".split())
C_RESERVED.update(stem + "_t" for stem in C_INTEGERS)
C_LIMITS = {stem.upper() for stem in C_INTEGERS} | {"SIZE", "PTRDIFF", "SIG_ATOMIC", "WCHAR", "WINT"}
C_RESERVED.update(f"{stem}_{suffix}" for stem in C_LIMITS for suffix in ("MAX", "WIDTH"))
C_RESERVED.update(stem + "_MIN" for stem in C_LIMITS if not stem.startswith("U") and stem != "SIZE")
C_RESERVED.update(f"{prefix}{width}_C" for prefix in ("INT", "UINT") for width in (8, 16, 32, 64, "MAX"))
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


VALID = "A slice is valid if the caller gives a pointer and the number of elements behind it that may be read, for &mut also written. It has less than 2^63 bytes."


class Unsaid(Exception):
    pass


def reserved_in_c(name):
    return name in C_RESERVED or "__" in name or name.startswith("_") and name[1:2].isupper()


class HeaderNames:
    def __init__(self, declared, reserved):
        self.declared = set(declared)
        self.used = set(reserved)

    def take(self, name, *, generated=False):
        if not generated:
            self.declared.discard(name)
        if reserved_in_c(name):
            name = "pel_" + re.sub("_+", "_", name).lstrip("_")
        candidate = name
        suffix = 1
        while candidate in self.declared or candidate in self.used:
            suffix += 1
            candidate = f"{name.rstrip('_')}_{suffix}"
        self.used.add(candidate)
        return candidate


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


PASSED = {"u8", "u16", "u32", "u64", "i64", "bool", "enum"}
SMALL = {"i8", "i16", "i32"}


class Declarations(NamedTuple):
    functions: tuple
    lemmas: tuple


def declarations(text, *, reader=None):
    return declaration_rows((reader or ask)("names", text))


def declaration_rows(rows):
    return Declarations(
        tuple(row for row in rows if row["kind"] == "fn"),
        tuple(row["name"] for row in rows if row["kind"] == "lemma"),
    )


def functions(text, *used, private=False, declared=None):
    items = declared if declared is not None else declarations(text)
    rows = [row for row in items.functions if not row["inline"]]
    chosen = rows if private else [row for row in rows if row["public"]] or rows[-1:]
    return {row["name"]: Contract(row, text, used) for row in chosen}


def names(items):
    return " and ".join(filter(None, (", ".join(items[:-1]), *items[-1:])))


def alike(kinds, own):
    """One number, or two of which one has 64 bits: only these were compared with C and found the same."""
    return len(kinds) in (1, 2) and set(kinds) <= own and (len(kinds) == 1 or bool({"u64", "i64"} & set(kinds)))


def argument_words(rows):
    return sum(2 if kind in ("slice", "threads") else 1 for _, kind in rows)


class Contract:
    def __init__(self, row, text, used):
        self.name, self.public = row["name"], row["public"]
        self.may_alias = row.get("aliasing", True)
        self.source = text, used

    def checked(self, reader):
        row = reader("told", self.source[0], self.name, used=self.source[1])
        if any(kind == "beside" for kind, _ in row["clauses"]):
            raise Unsaid(f"the clause 'beside' of '{self.name}' is written by the tool from a linked file, leave it out")
        return row

    @cached_property
    def answer(self):
        try:
            return self.checked(ask), ""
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
    macos = property(lambda self: self.clauses["macos"])
    acts = property(lambda self: self.row["io"])
    stack = property(lambda self: self.row["stack"])
    cleared = property(lambda self: self.row["cleared"])
    tables = property(lambda self: self.row["tables"])
    parameters = property(lambda self: [(p["name"], p["type"]) for p in self.row["parameters"] if not p["ghost"]])
    counts = property(lambda self: {p["name"]: p["count"] for p in self.row["parameters"] if "count" in p})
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

    def sure(self, *, reader=None):
        if reader:
            self.answer = self.checked(reader), ""
        return self.row

    @property
    def aside(self):
        return [f"{word} {', '.join(self.clauses[word])}" for word in ("decreases", "example") if self.clauses[word]]

    @property
    def signature(self):
        order = [f"{'ghost ' * p['ghost']}{p['name']}: {p['type']}" for p in self.row["parameters"]]
        return f"{self.name}({', '.join(order)}) -> {self.result}"

    @cached_property
    def buffers(self):
        found = {
            name + path: kind
            for name, whole in self.parameters
            for path, kind in self.fields(whole, ".")
            if kind.startswith("&")
        }
        physical = {name for _, rows in self.passed for name, kind in rows if kind in ("slice", "pointer", "threads")}
        if physical != found.keys():
            raise Unsaid(f"the slice names in the contract of '{self.name}' disagree with its parameters")
        return found

    @property
    def read(self):
        return [name for name, kind in self.buffers.items() if not kind.startswith("&mut")]

    @property
    def written(self):
        return [name for name, kind in self.buffers.items() if kind.startswith("&mut")]

    @property
    def twins(self):
        return [[part.strip() for part in text.split("apart", 1)[1].split(",")] for text in self.clauses["same"]]

    @property
    def near(self):
        kinds = self.buffers
        return [(h, g) for h in self.written for g in self.read if h in self.counts and kinds[g] == kinds[h].replace("&mut ", "&") and [h, g] not in self.twins and [g, h] not in self.twins]

    @property
    def apart(self):
        return f"{'overlaps' if len(self.written) == 1 else 'overlap'} no other slice"

    def alone(self):
        text = f"{names(self.written)} {self.apart}"
        if not self.twins:
            return text
        rest = [name for pair in self.twins for name in pair if name not in self.written]
        both = " and ".join(f"{a} and {b} are the same memory or do not overlap" for a, b in self.twins)
        return both if len(self.slices) == len(rest) + 1 else f"{text} but {names(rest)}, and {both}"

    @property
    def sizes(self):
        found = {name: re.search(r"; (.+)\]$", kind) for name, kind in self.parameters if name in self.counts}
        return {name: each[1] for name, each in found.items() if each}

    @property
    def slices(self):
        return self.read + self.written

    @property
    def lasting(self):
        return [name for name, count in self.counts.items() if isinstance(count, int)]

    @property
    def named(self):
        found = {}
        for name, count in self.counts.items():
            if isinstance(count, str):
                found.setdefault(count, []).append(name)
        return found

    def fixed(self, all):
        return f"{names(all)} {'is' if len(all) == 1 else 'are'} only a pointer: the type says how many elements are behind it, and no register holds the number."

    def shared(self):
        return [f"{names(all)} {'is only a pointer' if len(all) == 1 else 'are only pointers'}: {count} says how many elements are behind {'it' if len(all) == 1 else 'each'}." for count, all in self.named.items()]

    @property
    def valid(self):
        loose = [name for name in self.slices if name not in self.counts]
        if not loose and len(self.lasting) == len(self.counts):
            return "A slice is valid if the caller gives a pointer to as many elements as its type says. They may be read, for &mut also written. No register holds the number."
        said = VALID if loose else "A slice is valid if the caller gives a pointer to its elements. They may be read, for &mut also written. It has less than 2^63 bytes."
        return " ".join([said, *([self.fixed(self.lasting)] if self.lasting else []), *self.shared()])

    def meaning(self):
        for each in self.row["definitions"]:
            first, line, rest = each["text"].partition("\n")
            yield first + f"  // {each['file']}" * bool(each["file"]) + line + rest

    @property
    def extended(self):
        known = {text.partition(":")[0].strip(): " ".join(text.partition(":")[2].split()) for text in self.macos}
        return {name: known.get(name, EXTENDED[kind]) for name, kind in self.parameters if kind in EXTENDED}

    @property
    def guesses(self):
        first = self.extended
        plain = {name: f"unsigned {kind}" if kind in ("char", "short") else kind for name, kind in first.items()}
        return [first] if self.macos or plain == first else [first, plain]

    def page(self, extended=None):
        self.sure()
        found = [each["text"] for each in self.row["definitions"]]
        head = self.row["head"]
        if extended is not None:
            own = r"\s*,\s*".join(re.escape(text) for text in self.macos)
            head = re.sub(rf"\s+macos\s+{own}", "", head, count=1) if own else head
            if extended:
                at = re.search(rf"\s+(?:same or|requires|ensures|{CHANGES}|example|decreases|releases)\b|$", head).start()
                said = ", ".join(f"{name}: {kind}" for name, kind in extended.items())
                head = f"{head[:at]} macos {said}{head[at:]}"
            text = "\n\n".join((*found, head + ";\n"))
            if functions(text)[self.name].macos != [f"{name}: {kind}" for name, kind in extended.items()]:
                raise Unsaid(f"the clause 'macos' of '{self.name}' cannot be changed")
            return text
        return "\n\n".join((*found, head + ";\n"))

    @property
    def passed(self):
        """The numbers of each value that is passed, by the kinds that the compiler found."""
        return [(p["name"], p["passed"]) for p in self.row["parameters"] if not p["ghost"]]

    @cached_property
    def threaded(self):
        return any(kind == "threads" for _, rows in self.passed for _, kind in rows)

    @cached_property
    def stacked(self):
        if self.threaded:
            return 0
        return max(0, sum(argument_words(rows) for _, rows in self.passed) - 8)

    @property
    def given(self):
        return [row for rows in self.row["given"] for row in rows]

    @property
    def filled(self):
        """Signed numbers of a small type: the claim is about the whole register, and C fills only 32 bits of it."""
        return {name: kind for _, rows in self.passed for name, kind in rows if kind in SMALL}

    def foreign(self):
        """What C passes in another way: all that is not in the lists of what was compared with C."""
        for name, rows in self.passed:
            kinds = ["u32" if kind in SMALL else kind for _, kind in rows]
            if kinds not in (["slice"], ["pointer"]) and not alike(kinds, PASSED):
                yield name, kinds
        kinds = [kind for _, kind in self.given]
        if not alike(kinds, PASSED | SMALL):
            yield "the result", kinds

    def places(self):
        """For a caller in C: where the numbers are, if a value goes another way there."""
        foreign = dict(self.foreign())
        own, moved, at = [], [], 0
        for name, rows in self.passed:
            size = argument_words(rows)
            where = names([f"x{k}" if k < 8 or self.threaded else f"place {k - 8} on the stack" for k in range(at, at + size)])
            vector = any(kind == "vector" for _, kind in rows)
            own.append(f"nothing for {name}, which takes the place of {where}" if vector else f"{name} in {where}")
            if name in foreign or at == 7 and len(rows) == 2:
                moved.append(name)
            at += size
        if moved:
            yield f"this code takes {names(own)}, one number each. C passes {names(moved)} in another way, and then also what stands behind"
        if "the result" in foreign:
            yield f"this code gives the result back in {names([f'x{k}' for k in range(len(self.given))])}, one number each. C returns a struct with such numbers in another way"

    def duties(self):
        if self.threaded:
            yield "the thread launcher supplies the worker entry points and the thread room"
        if self.stacked:
            yield f"the stack pointer is a multiple of 16 and the {8 * self.stacked} bytes starting there are readable"
        for name in self.filled:
            yield f"{name} is passed as int64_t: the caller fills all 64 bits"
        for text in self.macos:
            name, kind = (part.strip() for part in text.split(":"))
            how = "with zeros" if kind == "bool" or kind.startswith("unsigned") else "with zeros or with copies of its sign"
            yield f"for macOS only: the caller has extended {name}, a C '{kind}', to 32 bits {how}, as compilers for macOS do"

    def told(self, everything=False, room=None, moves=False, beside=False):
        self.sure()
        slices = self.slices
        values = any(kind == "bool" or kind in self.enums for _, whole in self.parameters for _, kind in self.fields(whole))
        valid = " and ".join(["slices"] * bool(slices) + ["values"] * values)
        when = "For every call" + (f" with valid {valid}" if valid else "")
        if self.written and len(slices) > 1:
            when += f", where {self.alone()}"
        if self.ghosts:
            when += f", and for any {names([name for name, _ in self.ghosts])} (not passed by the call),"
        lines = [self.signature, when + (" and" * bool(valid) + " with" if self.requires else "") + ":"]
        lines[1] = lines[1][:-1] + (" and" * bool(valid) + " with:") if (duties := [*self.duties()]) and not self.requires else lines[1]
        lines += [f"    {text}" for text in (*self.requires, *duties)]
        if self.requires or duties:
            lines.append("this holds:")
        stack, cleared = self.stack, self.cleared
        covered = (stack or room) and not cleared and not self.acts and not self.threaded
        reads = list(slices)
        if self.stacked:
            reads.append("the last argument word on the stack" if self.stacked == 1 else f"the last {self.stacked} argument words on the stack")
        if covered or self.tables:
            reads.append("its own code with its tables")
        if covered and beside:
            reads.append("the constants named below")
        access = f"it reads only {names(reads)}" if reads else "it reads no memory"
        access += f" and writes only {names(self.written)}" if self.written else " and writes nothing"
        if stack == "0":
            access += ", with no stack frame" if self.stacked else ", also nothing on the stack"
        elif stack or room:
            access += f", with up to {stack or room} bytes " + ("below the stack pointer" if self.stacked else "of stack")
        lines.append(f"  - {access}")
        if self.threaded:
            if self.ensures:
                lines.append("  - if the function returns:")
        elif self.acts:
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
            if any(re.search(rf"\b{re.escape(name)}\b", text) for text in self.releases if "==>" not in text):
                continue
            spoken = [text for text in self.ensures if re.search(rf"\b{re.escape(name)}\s*(?!\.len\b)", text)]
            parts = [re.match(rf"forall (\w+) in 0\s*\.\.({END}+?)[,:].*\b{re.escape(name)}\[\1\]", text) for text in spoken]
            end = parts[0][2].strip() if len(parts) == 1 and parts[0] else f"{name}.len()"
            same = {f"{name}.len() == {end}", f"{end} == {name}.len()"} & set(self.requires)
            same = same or end in (str(self.counts.get(name)), self.sizes.get(name))
            if end != f"{name}.len()" and not same:
                yield f"{name}[{end}..{name}.len()]"

    def loose(self):
        parts = list(self.unspoken())
        for name in self.written:
            spoken = [text for text in self.ensures if re.search(rf"\b{re.escape(name)}\s*(?!\.len\b)", text)]
            whole = [text for text in spoken if re.match(rf"forall (\w+) in 0\s*\.\..+?:.*\b{re.escape(name)}\[\1\]", text)]
            free = [text for text in self.releases if "==>" not in text]
            if any(re.search(rf"\b{re.escape(name)}\b", text) for text in [*parts, *free]) or len(spoken) == len(whole) == 1:
                continue
            parts.append(f"each element of {name}" + " that these lines do not name" * bool(spoken))
        return [f"{part} {ANYTHING}" for part in parts]

    @cached_property
    def conditions(self):
        literal = r"""b"(?:\\.|[^"\\])*"|b'(?:\\.|[^'\\])*'"""
        return [re.sub(r"\s*\.\s*", ".", re.sub(literal, "?", text)) for text in self.ensures]

    def mentions(self, name):
        return any(re.search(rf"(?<![\w\]]\.)(?<!::)\b{re.escape(name)}\b", text) for text in self.conditions)

    def unnamed(self):
        return [] if not self.result or self.mentions("result") else [f"the result: {VALUE}"]

    def short_status(self):
        for text in self.conditions:
            if re.search(r"==>|\|\||!\s*\(|\b(if|forall)\b", text):
                continue
            for part in text.split("&&"):
                bound = re.fullmatch(r"result\s*(<=?|==)\s*(\d\w*)", part.strip())
                if bound:
                    limit = int(bound[2], 16 if bound[2].startswith("0x") else 10)
                    if limit < 256 or limit == 256 and bound[1] == "<":
                        return True
        return False

    def silent(self, shared=False, alone=False):
        silent = self.unnamed()
        unknown = [name for name in self.written if not self.mentions(name)]
        if alone or self.row["spills"]:
            silent += self.loose()
        else:
            silent += [f"what {part} holds afterwards (if it may hold anything: 'releases {part}')" for part in self.unspoken()]
            silent += [f"what {names(unknown)} {'holds' if len(unknown) == 1 else 'hold'} afterwards"] * bool(unknown)
        if self.threaded:
            silent.append("whether all threads finish or the function returns")
        elif self.acts:
            if not self.mentions("io"):
                silent.append("what it prints or writes to files")
            silent.append("that it ends whatever the system answers")
            if self.result == "usize" and self.mentions("result") and not self.short_status():
                silent.append("that only the result 0 is status 0: a command ends with the lowest 8 bits, 256 is 0 too (write 'result <= 255')")
        if self.row["history"]:
            silent.append("what the names after 'io.' stand for, see 'system io' in the files that it uses")
        helpers = self.row["helpers"]
        if helpers:
            few = ", ".join(helpers[:3]) + (" and others" if len(helpers) > 3 else "")
            silent.append(f"the contracts of helpers ({few}), which are outside the claim for {self.name}")
        if silent and not self.ensures:
            silent[0] += f" (write 'ensures' to say {'which' if self.unnamed() else 'it'})"
        if shared:
            silent.append("what happens if a signal handler runs on this stack during the call")
        return silent or ["anything beyond these lines"]

    def fields(self, kind, separator="_"):
        found = self.known.get(kind)
        if not found or found["kind"] != "struct":
            return [("", kind)]
        return [(f"{separator}{name}{more}", inner) for name, text in found["parts"] for more, inner in self.fields(text, separator)]

    def plain(self, kind):
        if kind in self.enums:
            return "uint8_t"
        return WIDE.get(kind) or NUMBERS[kind]

    def header(self):
        self.sure()
        if reserved_in_c(self.name):
            raise Unsaid(f"cannot use '{self.name}' as a function name in a C and C++ header")
        guard = f"{self.name.upper()}_H"
        macros = {guard, *(f"PEL_{tag}" for tag in self.known)}
        arguments = HeaderNames((name for name, _ in self.parameters), macros)
        layouts, given, enums = {}, [], []
        for name, kind in self.parameters:
            found = re.fullmatch(r"&(mut )?\[(\w+)(; .+)?\]", kind)
            if not found:
                for more, inner in self.fields(kind):
                    enums += [inner] * (inner in self.enums)
                    label = arguments.take(name + more, generated=bool(more))
                    given.append(f"{self.plain(inner)} {label}")
                continue
            cell = NUMBERS.get(found[2])
            if not cell:
                rows = self.fields(found[2])
                if rows == [("", found[2])]:
                    raise KeyError(found[2])
                fields = HeaderNames((more[1:] for more, _ in rows), macros)
                layouts[found[2]] = "".join(f"    {NUMBERS[inner]} {fields.take(more[1:])};\n" for more, inner in rows)
                cell = f"struct {found[2]}"
            cell = ("" if found[1] else "const ") + cell
            label = arguments.take(name)
            if name in self.lasting:
                given.append(f"{cell} {label}[{self.counts[name]}]")
            else:
                given.append(f"{cell} *{label}")
                if name not in self.counts:
                    length = arguments.take(label + "_len", generated=True)
                    given.append(f"size_t {length}")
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
        lines += [f" * {text}" for text in self.duties()]
        lines += [" * with io"] * self.acts
        lines += [f" * stack {self.stack}{' cleared' * self.cleared}"] * bool(self.stack)
        lines += [f" * {text}" for text in self.aside]
        lines += [f" * for any {name}: {kind}, which the call does not pass" for name, kind in self.ghosts]
        loose = [*self.unnamed(), *self.free(), *(self.loose() if self.row["spills"] else [])]
        lines += [" *", *(f" * For the caller: {text}." for text in loose)] if loose else []
        rows = [row for text in self.meaning() for row in text.split("\n")]
        lines += [" *", " * In these lines:", *(f" *   {row}".rstrip() for row in rows)] if rows else []
        if self.slices:
            loose = len(self.slices) > len(self.counts)
            told = ["a slice is a pointer and the number of elements behind it."] * loose
            told += [f"{name} is a pointer to {self.counts[name]} element{'s' * (self.counts[name] > 1)}; no argument holds the number." for name in self.lasting]
            told += self.shared()
            lines += [" *", f" * For the caller: {told[0]}", *(f" * {text}" for text in told[1:])]
            lines.append(f" * {'Each' if len(self.slices) > 1 else 'It'} may be read, has less than 2^63 bytes and does not pass the end of memory.")
            if self.written:
                lines.append(f" * {names(self.written)} may also be written; {self.alone()}." if self.twins else f" * {names(self.written)} may also be written and {self.apart}.")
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
            fields = HeaderNames((name for name, _ in words), macros)
            rows = "".join(f"    {WIDE.get(inner, 'uint64_t')} {fields.take(name)};\n" for name, inner in words)
            body += f"struct {self.name}_result {{\n{rows}}};\n\n"
            head = f"struct {self.name}_result"
        else:
            head = self.plain(words[0][1]) if words else "void"
        body += "/*\n" + "\n".join(lines).replace("*/", "* /") + "\n */\n" if lines else ""
        body += f"{head} {self.name}({', '.join(given) or 'void'});\n"
        return HEAD.format(guard=guard, body=body)
