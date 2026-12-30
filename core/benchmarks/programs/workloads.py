from array import array
from bisect import bisect_right
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import re
import shutil
import subprocess

import elf


@dataclass
class Case:
    program: str
    name: str
    args: tuple
    expected: bytes = b""
    unit: str = ""
    count: int = 0
    status: int = 0
    stderr: bytes = b""


def corpus(root):
    suffixes = (".thy", ".py", ".go", ".h", ".c")
    folders = ("core", "compiler", "hol", "prover", "tools")
    if (root / ".git").exists():
        listed = subprocess.check_output(["git", "-C", root, "ls-files", "-z", "--", *folders])
        paths = (root / name.decode() for name in listed.split(b"\0") if name)
    else:
        paths = (path for folder in folders for path in (root / folder).rglob("*") if path.is_file())
    groups = bytearray(), bytearray()
    files = {}
    seen = set()
    for path in sorted(paths, key=lambda p: p.as_posix()):
        if path.suffix not in suffixes or path.is_relative_to(Path(__file__).parent):
            continue
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        if digest not in seen:
            files[str(path.relative_to(root))] = digest
            seen.add(digest)
            groups[int(path.suffix != ".thy")].extend(data)
    if not all(groups):
        raise ValueError("expected theory files and tool sources in the Pel source tree")
    return files, bytes(groups[0]), bytes(groups[1])


def write(path, data):
    path.write_bytes(data)
    return path


def words(items):
    return array("Q", items).tobytes()


def sample(n, limit):
    state = 0x81d93a47
    for _ in range(n):
        state = (1664525 * state + 1013904223) % 2**32
        yield state * limit >> 32


def queries(text):
    tokens = array("Q")
    for match in re.finditer(rb"[a-zA-Z_][a-zA-Z_0-9]*", text):
        tokens.extend(match.span())
    spans = (tokens[2 * i + k] for i in sample(65536, len(tokens) // 2) for k in (0, 1))
    return {"scatter": words(sample(131072, len(text) + 1)), "spans": words(spans)}


def answers(starts, size, offsets):
    if len(offsets) % 8:
        raise ValueError("incomplete offset")
    result = array("Q")
    for offset in array("Q", offsets):
        if offset > size:
            raise ValueError("offset outside source")
        line = bisect_right(starts, offset)
        result.extend((line, offset - starts[line - 1] + 1))
    return result.tobytes()


def locations(folder, prefix, text, batches):
    starts = array("Q", [0])
    starts.extend(match.end() for match in re.finditer(b"\n", text))
    index = b"LIX1\0\0\0\0" + words([len(text)]) + starts.tobytes()
    source = write(folder / "source", text)
    table = write(folder / "index", index)
    yield Case("location", prefix + "index", ("--index", source), index, "bytes", len(text))
    for name, offsets in batches.items():
        requests = write(folder / name, offsets)
        result = answers(starts, len(text), offsets)
        yield Case("location", prefix + name, (table, requests), result, "offsets", len(offsets) // 8)


def records(folder, name, data, width, prefix=""):
    start = count = over = longest = first = 0
    for line in BytesIO(data):
        count += 1
        over += len(line) > width
        if len(line) > longest:
            longest = len(line)
            first = start
        start += len(line)
    stats = f"{count} {over} {longest} {first}\n".encode()
    path = write(folder / name, data)
    return Case("records", prefix + name, (path, str(width)), stats, "bytes", len(data))


def sizes(name, pair):
    result, symbols = elf.report(pair)
    return Case("size_diff", name, pair, result, "symbols", symbols)


def external(folder, number, directory):
    if not directory.is_dir():
        raise ValueError(f"input directory missing at {directory}")
    prefix = f"extra{number}-"
    pairs = (("source", "offsets"), ("records", "width"), ("before.o", "after.o"))
    found = False
    for a, b in pairs:
        first, second = directory / a, directory / b
        if not first.exists() and not second.exists():
            continue
        if not first.is_file() or not second.is_file():
            raise ValueError(f"expected both {a} and {b} in {directory}")
        found = True
        if a == "source":
            yield from locations(folder, prefix, first.read_bytes(), {"offsets": second.read_bytes()})
        elif a == "records":
            width = shutil.copyfile(second, folder / b).read_bytes().strip()
            if not width.isdigit() or len(width) > 20 or int(width) >= 2**64:
                raise ValueError(f"invalid width in {directory}")
            yield records(folder, "records", first.read_bytes(), int(width), prefix)
        else:
            pair = tuple(shutil.copyfile(p, folder / p.name) for p in (first, second))
            yield sizes(prefix + "objects", pair)
    if not found:
        raise ValueError(f"expected source, records or object files in {directory}")


def prepare(root, data, objects, inputs):
    files, theories, tools = corpus(root)
    text = theories + tools
    cases = list(locations(data, "", text, queries(text)))
    cases.extend([records(data, "theories", theories, 80), records(data, "tools", tools, 100),
                  sizes("program", objects), sizes("large", elf.large_pair(data))])
    for number, directory in enumerate(inputs, start=1):
        folder = data / f"extra{number}"
        folder.mkdir()
        cases.extend(external(folder, number, directory))
    return files, cases


def controls(folder):
    def fail(app, name, *args, stderr=b""):
        return Case(app, name, args, status=1, stderr=stderr)

    missing = folder / "absent"
    empty = write(folder / "empty", b"")
    yield fail("records", "arguments")
    yield fail("records", "missing", missing, "10")
    yield fail("records", "width", empty, "-1")
    yield fail("records", "overflow", empty, str(2**64))
    yield Case("records", "empty", (empty, "0"), b"0 0 0 0\n")
    mixed = write(folder / "mixed", b"\0\r\n\nxy\nend")
    yield Case("records", "ties", (mixed, "2"), b"4 3 3 0\n")
    yield Case("records", "maximum-width", (mixed, str(2**64 - 1)), b"4 0 3 0\n")
    long = write(folder / "long", b"\n" + b"x" * 131072 + b"\n" + b"y" * 131073)
    yield Case("records", "blocks", (long, "131072"), b"3 2 131073 1\n")

    yield fail("location", "arguments", stderr=b"usage: location --index SOURCE | location INDEX OFFSETS\n")
    yield fail("location", "missing", "--index", missing)
    magic = 0x3158494c
    yield Case("location", "empty", ("--index", empty), words([magic, 0, 0]))
    yield Case("location", "mixed", ("--index", mixed), words([magic, 10, 0, 3, 4, 7]))
    dense = write(folder / "dense", b"\n" * 1025)
    yield Case("location", "dense", ("--index", dense), words([magic, 1025, *range(1026)]))
    maximum = 2**63 - 1
    starts = [0, 0, 1, 2**62, 2**62, maximum]
    table = write(folder / "duplicates", words([magic, maximum, *starts]))
    queries = words(starts * 2 + [maximum - 1, 2, 0])
    points = write(folder / "points", queries)
    yield Case("location", "duplicates", (table, points), answers(starts, maximum, queries))
    yield Case("location", "no-queries", (table, empty))
    bad = write(folder / "unsorted", words([magic, 2, 0, 2, 1]))
    yield fail("location", "order", bad, points, stderr=b"invalid index\n")
    partial = write(folder / "partial", queries + b"\0")
    yield fail("location", "partial", table, partial, stderr=b"incomplete offset\n")
    yield fail("location", "precedence", bad, partial, stderr=b"invalid index\n")
    beyond = write(folder / "beyond", words([0] * 15 + [maximum + 1]))
    yield fail("location", "range", table, beyond, stderr=b"offset outside source\n")

    before, after = folder / "left.o", folder / "right.o"
    elf.emit(before, bytes(256), [(b"z", 3, 0, 18, 1), (b"a", 4, 0, 18, 1), (b"z", 5, 0, 18, 1),
                                  (b"z", 1, 0, 18, 0), (b"a", 1, 0, 17, 1), (b"big", 256, 0, 18, 1)])
    elf.emit(after, bytes(12), [(b"a", 12, 0, 18, 1), (b"new", 8, 0, 18, 1)])
    expected = elf.HEADER + b"256\t0\tbig\n8\t0\tz\n4\t12\ta\n0\t8\tnew\n"
    if elf.report((before, after)) != (expected, 6):
        raise ValueError("incorrect ELF reference report")
    yield Case("size_diff", "ties", (before, after), expected)
    blank = folder / "blank.o"
    elf.emit(blank, b"", [])
    yield Case("size_diff", "empty", (blank, blank), elf.HEADER)
    yield fail("size_diff", "arguments", stderr=b"usage: size_diff BEFORE.o AFTER.o\n")
    yield fail("size_diff", "missing", before, missing)
    short = write(folder / "short.o", before.read_bytes()[:-1])
    yield fail("size_diff", "truncated", short, after)
    for name, key, n in [("name", b"a\tb", 4), ("extent", b"a", 5)]:
        path = folder / (name + ".o")
        elf.emit(path, bytes(4), [(key, n, 0, 18, 1)])
        yield fail("size_diff", name, before, path)
