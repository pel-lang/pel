from bisect import bisect_left, bisect_right
from dataclasses import dataclass, replace
from functools import cache
import operator
from pathlib import Path
import struct
import subprocess

from run import ROOT, require

HERE = Path(__file__).resolve().parent
APPS = ("location", "records", "size_diff", "indexed_file", "cat", "deframe", "reverse_lines", "tail_bytes")
SYMBOLS = ("after", "delimiter", "field", "mask")
FRESH = ("control", "value", "read", "write")


def change(text, old, new):
    require(text.count(old) == 1, f"expected one occurrence of {old!r}")
    return text.replace(old, new)


@cache
def project():
    files = {p.name: p.read_text() for p in (HERE / "toolbox").glob("*.pel")}
    files["slices.pel"] = (ROOT / "lib/slice.pel").read_text()
    for app in APPS:
        for path in (ROOT / "examples" / app).glob("*.pel"):
            name, text = path.name, path.read_text().replace("use slice:", "use slices:")
            if name == "main.pel":
                name = app + ".pel"
                text = change(text, "fn main()", f"fn run_{app}()").replace("use process:", "use cmdline:")
            require(name not in files, "duplicate module " + name)
            files[name] = text
    files["records.pel"] = "use fields: SEPARATOR;\n" + files["records.pel"]
    return files


@dataclass(frozen=True)
class Edition:
    lower: bool = False
    default: int = 10
    separator: int | None = None
    inclusive: bool = False
    load: str = "le"
    offset: int = 0
    op: str = "^"
    value: int = 255
    extra: str = ""
    space: bool = False

    def field(self):
        i = self.offset
        if self.load == "byte":
            return f"if data.len() > {i} {{ return data[{i}]; }}\n    return 0;"
        if self.load == "guard":
            return (f"if data.len() < {i + 1} {{ return 0; }}\n"
                    f"    if data[{i}] == 0 {{ return 1; }}\n    return data[{i}];")
        return f"if data.len() < {i + 2} {{ return 0; }}\n    return data[{i}: {self.load} u16];"

    def sources(self):
        files = project().copy()
        if self.lower:
            files["location.pel"] = change(files["location.pel"], "starts[i] > pos", "starts[i] >= pos")
        read = "SEPARATOR" if self.separator is None else self.separator
        records = change(files["records.pel"], "data[i] == 10", f"data[i] == {read}")
        if self.inclusive:
            records = change(records, "length > width", "length >= width")
        files["records.pel"] = records
        fields = change(files["fields.pel"], "u8 = 10;", f"u8 = {self.default};")
        fields = change(fields, Edition().field(), self.field())
        fields = change(fields, "dst[i] ^ 255", f"dst[i] {self.op} {self.value}")
        if self.extra:
            fields = change(fields, "requires n <= dst.len()", f"requires n <= dst.len()\n    ensures {self.extra}")
        if self.space:
            fields = change(fields, "return n;", "return  n;")
        files["fields.pel"] = fields
        return {name: text.encode() for name, text in files.items()}

    def read_laws(self):
        i = self.offset
        if self.load == "byte":
            return f"""data.len() > {i} ==> {i} < data.len(),
                data.len() > {i} ==> result == data[{i}], data.len() <= {i} ==> result == 0"""
        if self.load == "guard":
            bound = f"data.len() >= {i + 1}"
            return f"""data.len() < {i + 1} ==> result == 0,
                {bound} ==> {i} < data.len(),
                {bound} && data[{i}] == 0 ==> result == 1,
                {bound} && data[{i}] != 0 ==> {i} < data.len(),
                {bound} && data[{i}] != 0 ==> result == data[{i}]"""
        return f"""data.len() < {i + 2} ==> result == 0,
            data.len() >= {i + 2} ==> result == data[{i}: {self.load} u16]"""

    def contracts(self):
        test, opposite = (">=", "<") if self.lower else (">", "<=")
        sep = self.default if self.separator is None else self.separator
        extra = self.extra + ", " if self.extra else ""
        return {
            "after": f"""fn after(starts: &[u64], pos: usize) -> usize stack 0
                requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
                ensures result <= starts.len(), result < starts.len() ==> starts[result] {test} pos,
                forall j in 0..result: starts[j] {opposite} pos;""",
            "delimiter": f"""fn delimiter(data: &[u8], start: usize) -> usize stack 0
                ensures result <= data.len(), result < data.len() ==> data[result] == {sep},
                start <= data.len() ==> start <= result, data.len() <= start ==> result == data.len(),
                forall j in start..result: data[j] != {sep};""",
            "field": f"fn field(data: &[u8]) -> usize stack 0 ensures {self.read_laws()};",
            "mask": f"""fn mask(dst: &mut [u64], n: usize) -> usize stack 0
                requires n <= dst.len() ensures {extra}result == n,
                forall j in 0..n: dst[j] == old(dst[j]) {self.op} {self.value},
                forall j in n..dst.len(): dst[j] == old(dst[j]);""",
        }


def edits(quick, requests):
    current = Edition()
    yield "cold", None, current
    current = replace(current, default=9)
    yield "dependency", "delimiter", current
    current = replace(current, inclusive=True)
    yield "caller", None, current
    current = replace(current, extra="result <= dst.len()")
    yield "declaration", "mask", current
    for n in (0, 1):
        yield "invalid", "mask", replace(current, extra=f"result == {n}")
        yield "recovery", "mask", current
    updates = [("control", "after", dict(lower=True))]
    separators = (44, 58, 0, 124, 13, 30, 59, 32, 31, 47)
    reads = (("guard", 1), ("be", 2), ("byte", 5), ("le", 3), ("guard", 7),
             ("be", 6), ("byte", 12), ("le", 8), ("guard", 15), ("be", 14))
    writes = (("&", 255), ("|", 32), ("^", 127), ("&", 4095), ("|", 256),
              ("^", 32768), ("&", 65535), ("|", 1024), ("^", 85), ("&", 15))
    for sep, (load, offset), (op, value) in zip(separators, reads, writes, strict=True):
        updates.extend([("value", "delimiter", dict(separator=sep)),
                        ("control" if load in ("guard", "byte") else "read", "field", dict(load=load, offset=offset)),
                        ("write", "mask", dict(op=op, value=value))])
    for i, (kind, name, changes) in enumerate(updates[:7] if quick else updates):
        previous = current
        current = replace(current, **changes)
        yield kind, name, current
        if i % 8 == 0:
            yield "earlier", name, previous
            yield "earlier", name, current
        if requests:
            yield "unchanged", None, current
        else:
            current = replace(current, space=not current.space)
            yield "whitespace", None, current


def exercise(app, edit):
    def expect(command, *args, data=b"", answer, status=0):
        done = subprocess.run([app, command, *args], input=data, capture_output=True, timeout=10)
        require((done.returncode, done.stdout, done.stderr) == (status, answer, b""), f"wrong {command} output for {edit}")

    def words(values):
        return b"".join(struct.pack("<Q", x) for x in values)

    index, queries = app.parent / "index", app.parent / "queries"
    starts = [0, 4, 4, 11, 13]
    positions = [1, 4, 11, 12, 4, 13]
    index.write_bytes(words([0x3158494C, 13, *starts]))
    queries.write_bytes(words(positions))
    search = bisect_left if edit.lower else bisect_right
    lines = [search(starts, pos) for pos in positions]
    expect("location", index, queries,
           answer=b"".join(words([line, 1 + pos - starts[line - 1]]) for pos, line in zip(positions, lines)))

    queries.write_bytes(words([0]))
    expect("location", index, queries, status=int(edit.lower), answer=b"" if edit.lower else words([1, 1]))

    text = bytes(range(256)) * 2
    lines = text.split(bytes([edit.default if edit.separator is None else edit.separator]))
    lengths = [len(part) + 1 for part in lines[:-1]] + ([len(lines[-1])] if lines[-1] else [])
    longest = max(lengths)
    first = sum(lengths[:lengths.index(longest)])
    over = sum(x >= 10 if edit.inclusive else x > 10 for x in lengths)
    index.write_bytes(text)
    expect("records", index, "10", answer=f"{len(lengths)} {over} {longest} {first}\n".encode())

    i = edit.offset
    for data in (b"", bytes(24), bytes(range(1, 25)), bytes(range(i + 1))):
        if edit.load in ("le", "be"):
            value = int.from_bytes(data[i:i + 2], "little" if edit.load == "le" else "big") if len(data) >= i + 2 else 0
        elif i < len(data):
            value = data[i] or int(edit.load == "guard")
        else:
            value = 0
        expect("field", data=data, answer=words([value]))

    values = [0, 2**64 - 1, 127, 32768, *range(19)]
    op = {"&": operator.and_, "|": operator.or_, "^": operator.xor}[edit.op]
    for n in (0, 17):
        result = [op(x, edit.value) for x in values[:n]] + values[n:]
        expect("mask", str(n), data=words(values), answer=words(result))
