import argparse
import ast
import operator
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import switches
from verify import ROOT, SYSTEM, Worker, compiled, decided, digest, left_out, word
from verify import shared_cache, tool_hashes, toolchain, used_files

TOOL = ROOT / "target/release/pel-core"
CODE = 0x400000
HEAD = 0x1000
FIXED_ADDRESS = 0x10000000
ROOMS = {"&mut [u8]": 1, "&mut [u16]": 2, "&mut [u32]": 4, "&mut [u64]": 8}
THREADS = "&mut Threads"
REGION = 131072
GUARD = 16384
SYSTEMS = {
    "linux": {
        "name": "_start",
        "entry": "ldr x19, [sp]\n    add x20, sp, #8",
        "map": "mov x3, #0x4022\n    mov x8, #222\n    svc #0\n    cmn x0, #4095\n    b.hs",
        "say": "mov x8, #64\n    svc #0",
        "leave": "mov x8, #94\n    svc #0",
        "shut": "mov x8, #226\n    svc #0",
    },
    "macos": {
        "name": "_main",
        "entry": "stp x29, x30, [sp, #-80]!\n    stp x19, x20, [sp, #16]\n"
        "    stp x21, x22, [sp, #32]\n    stp x23, x24, [sp, #48]\n"
        "    str x25, [sp, #64]\n"
        "    mov x19, x0\n    mov x20, x1",
        "map": "mov x3, #0x1042\n    mov x16, #197\n    svc #0x80\n    b.hs",
        "say": "mov x16, #4\n    svc #0x80",
        "shut": "mov x16, #74\n    svc #0x80",
        "leave": "ldr x25, [sp, #64]\n    ldp x23, x24, [sp, #48]\n"
        "    ldp x21, x22, [sp, #32]\n    ldp x19, x20, [sp, #16]\n"
        "    ldp x29, x30, [sp], #80\n    ret",
    },
}

SYSTEMS["hosted"] = SYSTEMS["macos"] | {
    "name": "main",
    "map": SYSTEMS["linux"]["map"],
    "say": SYSTEMS["linux"]["say"],
    "shut": SYSTEMS["linux"]["shut"],
}

START = """.text
.p2align 4
.globl {name}
{name}:
    {entry}
{rooms}
    mov x0, #0
    mov x1, #0
    cbz x19, 2f
    ldr x0, [x20]
    sub x8, x19, #1
    ldr x8, [x20, x8, lsl #3]
1:  ldrb w9, [x8], #1
    cbnz w9, 1b
    sub x1, x8, x0
    tbnz x1, #63, 6f
2:
{given}
    bl 8f
{restore}7:  {leave}
{refused}
6:  adr x1, 5f
    mov x2, #{much}
    b 9f
9:  mov x0, #2
    {say}
    mov x0, #125
    b 7b
{texts}
5:  .ascii "{long}"
    .p2align 4
8:
"""
LONG = "the arguments do not lie in order\\n"


STUBS = {
    "macos": """pel.threads.spawn:
    stp x29, x30, [sp, #-160]!
    stp x16, x17, [sp, #16]
    stp q8, q9, [sp, #32]
    stp q10, q11, [sp, #64]
    stp q12, q13, [sp, #96]
    stp q14, q15, [sp, #128]
    stp x1, x2, [x0, #80]
    mov x3, x0
    add x0, x0, #64
    mov x1, #0
    adr x2, 1f
    bl _pthread_create
    ldp q14, q15, [sp, #128]
    ldp q12, q13, [sp, #96]
    ldp q10, q11, [sp, #64]
    ldp q8, q9, [sp, #32]
    ldp x16, x17, [sp, #16]
    ldp x29, x30, [sp], #160
    ret
1:  stp x29, x30, [sp, #-32]!
    str x19, [sp, #16]
    mov x19, sp
    mov x1, x0
    ldp x0, x2, [x1, #80]
    add x8, x1, #32, lsl #12
    mov sp, x8
    blr x2
    mov sp, x19
    mov x0, #0
    ldr x19, [sp, #16]
    ldp x29, x30, [sp], #32
    ret
pel.threads.finish:
    stp x29, x30, [sp, #-160]!
    stp x16, x17, [sp, #16]
    stp q8, q9, [sp, #32]
    stp q10, q11, [sp, #64]
    stp q12, q13, [sp, #96]
    stp q14, q15, [sp, #128]
    ldr x0, [x0, #64]
    mov x1, #0
    bl _pthread_join
    ldp q14, q15, [sp, #128]
    ldp q12, q13, [sp, #96]
    ldp q10, q11, [sp, #64]
    ldp q8, q9, [sp, #32]
    ldp x16, x17, [sp, #16]
    ldp x29, x30, [sp], #160
    ret
""",
    "linux": """pel.threads.spawn:
    mov x9, x0
    mov x10, x1
    mov x11, x2
    movz x0, #0x0f00
    movk x0, #0x0035, lsl #16
    add x1, x9, #32, lsl #12
    add x2, x9, #64
    mov x3, #0
    mov x4, x2
    mov x8, #220
    svc #0
    cbz x0, 1f
    asr x0, x0, #63
    ret
1:  mov x0, x10
    mov x1, x9
    blr x11
    mov x0, #0
    mov x8, #93
    svc #0
pel.threads.finish:
    add x9, x0, #64
1:  ldar w2, [x9]
    cbz w2, 2f
    mov x0, x9
    mov x1, #0
    mov x3, #0
    mov x8, #98
    svc #0
    b 1b
2:  ret
""",
}
STUBS["hosted"] = STUBS["macos"].replace("_pthread", "pthread")
ENTRY = """    .p2align 4
    nop
    nop
    b pel.threads.spawn
    b pel.threads.finish
8:
"""


def guards(system, k, size):
    if size < REGION:
        return []
    return [
        f"    add x29, x{21 + k}, #{GUARD // 4096}, lsl #12",
        number(30, size // REGION),
        f"1:  mov x0, x29\n    mov x1, #{GUARD}\n    mov x2, #0",
        f"    {SYSTEMS[system]['shut']}\n    cbnz x0, {30 + k}f",
        f"    add x29, x29, #{REGION // 4096}, lsl #12",
        "    subs x30, x30, #1\n    b.ne 1b",
    ]


def entry(text, function, system):
    found = re.search(rf"^[ \t]*pub fn {re.escape(function)}\(([^)]*)\) -> usize with io\b", text, re.MULTILINE)
    if not found:
        raise ValueError(f"expected 'pub fn {function}(...) -> usize with io'")
    parts = [p.strip() for p in found[1].split(",") if p.strip()]
    if any(":" not in part for part in parts):
        raise ValueError(f"expected named parameters for '{function}'")
    kinds = [re.sub(r"\s+", " ", p.split(":", 1)[1].strip()) for p in parts]
    names = [p.split(":", 1)[0].strip() for p in parts]
    if kinds == ["&mut [u8]"]:
        if system != "linux":
            raise ValueError("a program with a single mutable byte room and no command line needs --system linux")
        return [(names[0], 1, False)], True
    if kinds[:1] != ["&[u8]"]:
        raise ValueError("the first parameter of a program is its command line, '&[u8]'")
    for name, kind in zip(names[1:], kinds[1:]):
        if kind not in ROOMS and kind != THREADS:
            raise ValueError(f"'{name}: {kind}' cannot be a buffer of a program, use {', '.join(ROOMS)}")
    return [
        (name, ROOMS.get(kind, 8), kind == THREADS)
        for name, kind in zip(names[1:], kinds[1:])
    ], False


def parameters(text, function, system=SYSTEM):
    return entry(text, function, system)[0]


def number(register, value):
    lanes = [(value >> 16 * k) & 0xFFFF for k in range(4)]
    out = [f"    movz x{register}, #{lanes[0]}"]
    out += [
        f"    movk x{register}, #{lane}, lsl #{16 * k}"
        for k, lane in enumerate(lanes)
        if k and lane
    ]
    return "\n".join(out)


def assemble(text, folder, target):
    source, made = folder / "start.s", folder / "start.o"
    source.write_text(text)
    command = ["cc", "-c", source, "-o", made]
    if target == "linux" and sys.platform == "darwin":
        command[1:1] = ["-target", "aarch64-linux-gnu"]
    subprocess.run(command, check=True)
    return made


def section(data, wanted):
    table, count, names = (
        struct.unpack_from("<Q", data, 40)[0],
        *struct.unpack_from("<HH", data, 60),
    )
    rows = [
        struct.unpack_from("<IIQQQQIIQQ", data, table + 64 * k) for k in range(count)
    ]
    for row in rows:
        start = rows[names][4] + row[0]
        if data[start : data.index(0, start)] == wanted:
            return data[row[4] : row[4] + row[5]]
    raise ValueError("missing section")


def start(system, rooms):
    own = SYSTEMS[system]
    lines, given, refused, texts = [], [], [], []
    for k, (name, size, width, _) in enumerate(rooms):
        lines += [
            "    mov x0, #0",
            number(1, size),
            "    mov x2, #3\n    mov x4, #-1\n    mov x5, #0",
            f"    {own['map']} {30 + k}f\n    mov x{21 + k}, x0",
        ]
        text = (
            f"cannot reserve {size} bytes for the room {name}: "
            f"allow more address space or build with a smaller --room {name}=BYTES"
        )
        refused += [
            f"{30 + k}: adr x1, {40 + k}f",
            number(2, len(text) + 1),
            "    b 9f",
        ]
        texts += [f'{40 + k}: .ascii "{text}\\n"']
        given += [f"    mov x{2 * k + 2}, x{21 + k}", number(2 * k + 3, size // width)]
    crew = [k for k, room in enumerate(rooms) if room[3]]
    for k in crew:
        lines += guards(system, k, rooms[k][1])
    stacked = 0 if crew else 16 * max(0, len(rooms) - 3)
    if stacked:
        given.append(f"    sub sp, sp, #{stacked}")
        for k in range(3, len(rooms)):
            given.append(f"    stp x{2 * k + 2}, x{2 * k + 3}, [sp, #{16 * (k - 3)}]")
    text = START.format(
        restore=f"    add sp, sp, #{stacked}\n" if stacked else "",
        name=own["name"],
        entry=own["entry"],
        leave=own["leave"],
        rooms="\n".join(lines),
        given="\n".join(given),
        refused="\n".join(refused),
        say=own["say"],
        texts="\n".join(texts),
        long=LONG,
        much=len(LONG) - 1,
    )
    return text.replace("    .p2align 4\n8:\n", "    .p2align 2\n" + STUBS[system] + ENTRY) if crew else text


def split_ranges(ranges):
    points = sorted({point for start, size, _ in ranges for point in (start, start + size)})
    following = dict(zip(points, points[1:]))
    return {name for start, size, name in ranges if following[start] < start + size}


FUNCTION_LABEL = re.compile(r"[a-zA-Z_][a-zA-Z_0-9]{0,254}")


def reserved_labels(system, rooms):
    names = {"_mh_execute_header"} if system == "macos" else {"_start"}
    if system != "linux":
        names.add("main")
        if any(room[3] for room in rooms):
            names.update(("pthread_create", "pthread_join"))
    return names


def code_ranges(body, symbols, system, rooms, spans=()):
    symbols = tuple(symbols)
    if not symbols:
        return []
    reserved = reserved_labels(system, rooms)
    names = set()
    ranges = []
    for row in symbols:
        try:
            name, offset, size = row
        except (TypeError, ValueError):
            raise ValueError("a function symbol needs a name, byte offset and size") from None
        if not isinstance(name, str) or not FUNCTION_LABEL.fullmatch(name):
            raise ValueError(f"invalid function name {name!r}")
        if name in reserved:
            raise ValueError(f"the {system} startup reserves function name '{name}'")
        if name in names:
            raise ValueError(f"function name '{name}' is already used")
        if type(offset) is not int or type(size) is not int or offset < 0 or size <= 0 or offset % 4 or size % 4:
            raise ValueError(f"'{name}' needs a nonempty range of whole instructions")
        if offset + size > len(body):
            raise ValueError(f"'{name}' extends past the program body")
        names.add(name)
        ranges.append((offset, size, name))
    ranges.sort()
    for (offset, size, name), (next_offset, _, other) in zip(ranges, ranges[1:]):
        if next_offset == offset or (next_offset < offset + size and name not in spans):
            raise ValueError(f"'{name}' overlaps '{other}'")
    if spans:
        crossed = split_ranges(ranges).difference(spans)
        if crossed:
            raise ValueError(f"'{min(crossed)}' overlaps a retained endpoint")
    return ranges


def linux_sections(table, length, base, ranges):
    labels = b"\0.text\0.symtab\0.strtab\0.shstrtab\0"
    names = bytearray(b"\0")
    symbols = bytearray(24)
    for offset, size, name in ranges:
        symbols.extend(struct.pack("<IBBHQQ", len(names), 0x12, 0, 1, base + offset, size))
        names.extend(name.encode() + b"\0")
    row = struct.Struct("<IIQQQQIIQQ")
    functions = table + 5 * row.size
    strings = functions + len(symbols)
    sections = bytes(row.size)
    sections += row.pack(labels.index(b".text"), 1, 6, CODE + HEAD, HEAD, length, 0, 0, 16, 0)
    sections += row.pack(labels.index(b".symtab"), 2, 0, 0, functions, len(symbols), 3, 1, 8, 24)
    sections += row.pack(labels.index(b".strtab"), 3, 0, 0, strings, len(names), 0, 0, 1, 0)
    sections += row.pack(labels.index(b".shstrtab"), 3, 0, 0, strings + len(names), len(labels), 0, 0, 1, 0)
    return sections + symbols + names + labels


def prefix(text, folder):
    return section(assemble(text, folder, "linux").read_bytes(), b".text")


def fixed_size(n):
    if type(n) is not int or not 1 <= n <= 0xFFFFFFFF:
        raise ValueError("a fixed room has 1 to 4294967295 bytes")
    return n


def linux(body, rooms, folder, *, symbols=(), startup=prefix, fixed_entry=None, spans=(), fixed_start=False):
    fixed = fixed_entry is not None
    if fixed_start:
        if not fixed or any(room[2:] != (1, False) for room in rooms) or len(rooms) > 3:
            raise ValueError("the Linux argument entry takes up to three mutable byte rooms")
        n = fixed_size(sum(room[1] for room in rooms) or 1)
        prefix_code = subprocess.check_output([TOOL, "fixed-start", *(str(room[1]) for room in rooms)])
        boot, decoder = prefix_code[:24], prefix_code[24:]
        retained = code_ranges(body, symbols, "linux", rooms, spans)
        body = decoder + body
        symbols = [(fixed_entry, 0, len(body))]
        symbols.extend((name, start + len(decoder), size) for start, size, name in retained)
        spans = {*spans, fixed_entry}
    elif fixed:
        symbols = tuple(symbols) or [(fixed_entry, 0, len(body))]
    ranges = code_ranges(body, symbols, "linux", rooms, spans)
    if fixed and not fixed_start:
        if len(rooms) != 1 or rooms[0][2:] != (1, False):
            raise ValueError("expected a single mutable byte room")
        n = fixed_size(rooms[0][1])
        boot = struct.pack(
            "<6I",
            0xD2A00000 | (FIXED_ADDRESS >> 16) << 5,
            0xD2800001 | (n & 65535) << 5,
            0xF2A00001 | (n >> 16) << 5,
            0x94000003, 0xD2800BC8, 0xD4000001,
        )
    if fixed:
        if len(body) < 4 or CODE + HEAD + len(boot) + len(body) > FIXED_ADDRESS:
            raise ValueError("the executable needs code that fits below the fixed room")
    else:
        boot = startup(start("linux", rooms), folder)
    code = boot + body
    ident = b"\x7fELF\x02\x01\x01"
    entry, size = CODE + HEAD, HEAD + len(code)
    table = (size + 7) & ~7 if ranges else 0
    sections = (64, 5, 4) if ranges else (0, 0, 0)
    head = struct.pack(
        "<16sHHIQQQIHHHHHH", ident, 2, 183, 1, entry, 64, table, 0, 64, 56, 3 if fixed else 2, *sections
    )
    head += struct.pack("<IIQQQQQQ", 1, 5, 0, CODE, CODE, size, size, 0x10000)
    head += struct.pack("<IIQQQQQQ", 0x6474E551, 6, 0, 0, 0, 0, 0, 16)
    if fixed:
        head += struct.pack("<IIQQQQQQ", 1, 6, 0, FIXED_ADDRESS, FIXED_ADDRESS, 0, n, 0x10000)
    image = head.ljust(HEAD, b"\0") + code
    if not ranges:
        return image
    return image.ljust(table, b"\0") + linux_sections(table, len(code), CODE + size - len(body), ranges)


def instructions(data):
    end = len(data) & ~3
    words = struct.iter_unpack("<I", data[:end])
    text = "".join(f".long {w:#x}\n" for (w,) in words)
    return text + "".join(f".byte {b:#x}\n" for b in data[end:])


def hosted(body, rooms, folder, out, system, *more, local_name=False, symbols=(), spans=(), direct=False):
    ranges = code_ranges(body, symbols, system, rooms, spans)
    labels = {}
    shared = split_ranges(ranges) if spans and system == "macos" else ()
    for offset, size, name in ranges:
        end = offset + size
        if system == "macos":
            start_label = f"_{name}:\n"
            end_label = f"pel.span.{name}:\n" if name in shared else f"pel.end.{end}:\n"
        else:
            start_label = f".type {name}, %function\n{name}:\n"
            end_label = f".size {name}, {size}\n"
        labels.setdefault(offset, []).append(start_label)
        labels.setdefault(end, []).append(end_label)

    def assembly(binary=None):
        parts = [start(system, rooms)]
        at = 0
        for pos, lines in [*sorted(labels.items()), (len(body), ())]:
            if pos > at:
                if binary:
                    parts.append(f'.incbin "{binary}", {at}, {pos - at}\n')
                else:
                    parts.append(instructions(body[at:pos]))
            parts.extend(lines)
            at = pos
        return "".join(parts)

    cwd, name = (out.parent, out.name) if local_name else (None, out)
    if direct and system == "macos" and not more:
        with tempfile.NamedTemporaryFile(dir=folder) as image:
            path = str(Path(image.name).absolute())
            if re.fullmatch(r"[\w./ +-]+", path, re.ASCII):
                image.write(body)
                image.flush()
                text = assembly(path)
            else:
                text = assembly()
            command = ["cc", "-pthread", "-x", "assembler", "-", "-o", name]
            subprocess.run(command, check=True, cwd=cwd, input=text.encode())
        return
    made = assemble(assembly(), folder, system)
    subprocess.run(["cc", "-pthread", made, *more, "-o", name], check=True, cwd=cwd)


def told(text):
    count, *rest = text.splitlines()
    print(f"{count} test{'s' * (count != '1')} at run time")
    if not rest:
        return
    own, others = {}, {}
    for row in rest:
        place, kind = row.split("\t")
        line, _, file = place.partition(" of ")
        if file:
            others[file] = others.get(file, 0) + 1
        else:
            own.setdefault(kind, []).append(line)
    print("1 condition has no test:" if len(rest) == 1 else f"{len(rest)} conditions have no test:")
    for kind, lines in own.items():
        print(f"  {kind}: line {', '.join(dict.fromkeys(lines))}")
    if others:
        print("  in used files: " + ", ".join(f"{n} in {file}" for file, n in others.items()))


SUMS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv,
    ast.LShift: operator.lshift,
}


def worked_out(text, known):
    def value(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.Name) and node.id in known:
            return known[node.id]
        if isinstance(node, ast.BinOp) and type(node.op) in SUMS:
            left, right = value(node.left), value(node.right)
            if left is not None and right is not None and 0 <= right:
                if not (isinstance(node.op, ast.LShift) and right > 63):
                    return SUMS[type(node.op)](left, right)
        return None

    try:
        found = value(ast.parse(text.strip().replace("/", "//"), mode="eval").body)
    except (SyntaxError, ZeroDivisionError):
        return None
    return found if found is not None and 0 <= found < 1 << 64 else None


def stated(texts, function, names):
    known = {}
    for text in texts:
        for name, value in re.findall(r"^const (\w+): \w+ = ([^;]*);", text, re.M):
            value = worked_out(value, known)
            if value is not None:
                known[name] = value
    head = re.search(rf"\bpub fn {function}\(.*?^{{", texts[-1], re.M | re.S)
    found = {}
    for name in names:
        for given in re.findall(rf"\b{name}\.len\(\) == ([^,\n]*)", head[0] if head else ""):
            value = worked_out(given, known)
            if value is not None:
                found.setdefault(name, value)
    return found


class Unfit(ValueError):
    pass


def guesses(count, grow):
    yield [0] * count
    if grow:
        yield from ([k] * count for k in range(1, 11))
        for at in range(count):
            yield from ([k * (at == n) for n in range(count)] for k in range(1, 11))


def fitting(folder, names, given, rooms, grow):
    def check(counts):
        met = [TOOL, "rooms", folder / "chosen.pel", *map(str, counts)]
        met = subprocess.run(met, capture_output=True, text=True)
        if met.returncode:
            return met.stderr.strip()

    return place_rooms(names, given, rooms, grow, check)


def place_rooms(names, given, rooms, grow, check):
    refused = ""
    for more in guesses(sum(n == "-" for n in given), grow):
        more = iter(more)
        sizes = []
        for (name, width, crew), n in zip(names, given, strict=True):
            size = (1 << 24) << next(more) if n == "-" else int(n) * width
            sizes.append((rooms.get(name, size), width, crew))
        if any(not 0 < n <= 1 << 40 for n, *_ in sizes):
            raise ValueError("a room has 1 to 2^40 bytes")
        error = check([size // width for size, width, _ in sizes])
        if error is None:
            return sizes
        refused = refused or error
    raise Unfit(refused)


def room_parameters(text, function, rooms, system):
    names, fixed = entry(text, function, system)
    unknown = set(rooms) - {name for name, *_ in names}
    if unknown:
        raise ValueError(f"unknown room '{min(unknown)}'")
    if len(names) > 5:
        raise ValueError("a program has up to five rooms")
    if fixed:
        name = names[0][0]
        if name not in rooms:
            raise ValueError(f"give the fixed room size with --room {name}=BYTES")
        fixed_size(rooms[name])
    return names, fixed


def room_lengths(texts, function, names, given):
    if "-" not in given:
        return given
    sizes = stated(texts, function, [name for name, *_ in names])
    return [
        str(sizes[name]) if n == "-" and name in sizes else n
        for (name, *_), n in zip(names, given, strict=True)
    ]


def regions(text, isolate):
    symbols = []
    for line in text.splitlines():
        name, offset, length = line.split("\t")
        symbols.append((name, int(offset), int(length)))
    if tuple(isolate) == ("@*",):
        return symbols
    names = (name[1:].removesuffix("+") if name.startswith("@") else name for name in isolate)
    if sorted(s[0] for s in symbols) != sorted(names):
        raise ValueError("the selected functions are missing from the executable")
    return symbols


def counted(data):
    return word(len(data)) + data


def exchange(worker, request, offer=None):
    pipe = worker.process.stdin
    pipe.write(request)
    pipe.flush()
    status = worker.read(1)
    if status == b"\2" and offer is not None:
        parts = [(worker.read(worker.count()).decode(), worker.read(worker.count()))
                 for _ in range(worker.count())]
        offer(parts)
        status = worker.read(1)
    elif offer is not None and status == b"\0":
        raise RuntimeError("missing compiler selection")
    if status == b"\1":
        return worker.read(worker.count()).decode()
    if status != b"\0":
        raise RuntimeError("unexpected compiler response")


class Builder:
    def __init__(self, function, system, rooms, without, isolate):
        self.function = function
        self.system = system
        self.rooms = rooms
        self.without = without
        self.isolate = isolate
        hashes = tool_hashes(TOOL, TOOL.parent)
        self.watch = switches.Watch(TOOL.parent, TOOL, hashes)
        self.tools = toolchain(hashes, TOOL.parent, os.environ)
        self.entry = Worker(TOOL, "launch", function, system, *isolate)
        self.stub = self.completed = None
        self.images = None
        self.previous = None

    def __enter__(self):
        return self

    def __exit__(self, kind, error, trace):
        if kind is not None:
            self.entry.stop()
            if self.images:
                self.images.stop()
        try:
            self.entry.close()
        finally:
            if self.images:
                self.images.close()

    def observe(self):
        workers = (self.entry, self.images) if self.images else (self.entry,)
        self.watch.observe(workers)

    def check(self, counts):
        return exchange(self.entry, b"!" + word(len(counts)) + b"".join(struct.pack(">Q", n) for n in counts))

    def prepare(self, inputs, offer=None):
        text = inputs.source.decode()
        names, fixed = room_parameters(text, self.function, self.rooms, self.system)
        used = inputs.imports()
        action = b"+" if offer is not None else b"?"
        query = action + word(len(used)) + counted(inputs.source) + b"".join(map(counted, used))
        error = exchange(self.entry, query, offer)
        if error is not None:
            raise ValueError(error)
        chosen = self.entry.read(self.entry.count())
        given = self.entry.read(self.entry.count()).decode().split()
        if not fixed and "-" in given:
            given = room_lengths([data.decode() for data in used] + [text], self.function, names, given)
        sizes = place_rooms(names, given, self.rooms, not fixed, self.check)
        return chosen, [(name, *size) for (name, *_), size in zip(names, sizes, strict=True)], fixed

    def compile(self, chosen):
        found = None if self.isolate else decided(shared_cache(), chosen, self.tools, self.without)
        options = left_out(self.without, found["plain"] if found else "")
        key = chosen, options
        if self.completed is not None and self.completed[0] == key:
            _, body, facts, symbols, total = self.completed
            return body, facts, symbols, total, total
        if options:
            if self.images is None or options != self.previous:
                if self.images:
                    old, self.images = self.images, None
                    old.close()
                self.images = Worker(TOOL, *options, "images", self.system, *self.isolate)
                self.previous = options
                self.observe()
            worker, request = self.images, counted(chosen)
        else:
            worker, request = self.entry, b"="
        error = exchange(worker, request)
        if error is not None:
            raise ValueError(error)
        rebuilt, total = worker.count(), worker.count()
        body, facts, table = (worker.read(worker.count()) for _ in range(3))
        symbols = regions(table.decode(), self.isolate)
        self.completed = key, body, facts, symbols, total
        return body, facts, symbols, total - rebuilt, total

    def startup(self, text, folder):
        if self.stub is None or self.stub[0] != text:
            self.stub = text, prefix(text, folder)
        return self.stub[1]

    def build(self, inputs, folder, out, local_name, offer=None):
        self.observe()
        chosen, sizes, fixed = self.prepare(inputs, offer)
        body, facts, symbols, reused, total = self.compile(chosen)
        link(
            body, sizes, folder, out, self.system, local_name, symbols, self.startup,
            fixed_entry=self.function if fixed else None, isolate=self.isolate, direct=True,
        )
        self.observe()
        return facts, reused, total


def link(body, sizes, folder, out, system, local_name, symbols, startup=prefix, *, fixed_entry=None, isolate=(), fixed_start=False, direct=False):
    spans = {n[1:-1] for n in isolate if n.startswith("@") and n.endswith("+")}
    if tuple(isolate) == ("@*",):
        reserved = reserved_labels(system, sizes)
        symbols = [row for row in symbols if FUNCTION_LABEL.fullmatch(row[0]) and row[0] not in reserved]
        spans = {name for name, _, _ in symbols}
    if system == "macos":
        hosted(body, sizes, folder, out, "macos", local_name=local_name, symbols=symbols, spans=spans, direct=direct)
    else:
        image = linux(
            body, sizes, folder, symbols=symbols, startup=startup,
            fixed_entry=fixed_entry, spans=spans, fixed_start=fixed_start,
        )
        Path(out).write_bytes(image)
        Path(out).chmod(0o755)


def shown(path):
    show_facts(path.read_text())


def show_facts(text):
    def location(row):
        line, _, module = row[0].partition(" of ")
        return module, int(line)

    rows = [row.split("\t", 2) for row in text.splitlines()]
    for line, fact, detail in sorted(rows, key=location):
        print(f"line {line}: {fact}: {detail}")
    if not rows:
        print("nothing was changed")


def build(source, function, system, out, rooms, checks=None, grow=False, say=None, without="", facts=False, report=None, isolate=(), fixed_start=False):
    if checks and system != SYSTEM:
        raise ValueError("tests at run time need the system of this machine")
    switches.check(TOOL.parent)
    if report is not None:
        source = report.paths[0]
    text = Path(source).read_text()
    names, fixed = room_parameters(text, function, rooms, system)
    if fixed_start and (fixed or system != "linux" or any(not n.startswith("@") for n in isolate) or checks or report):
        raise ValueError("--fixed-start needs a Linux command line entry without isolated functions or runtime checks")
    if fixed_start and (len(names) > 3 or any((width, crew) != (1, False) for _, width, crew in names)):
        raise ValueError("--fixed-start accepts up to three mutable byte rooms after &[u8]")
    if fixed and checks:
        raise ValueError("runtime checks need a program with a command line")
    used = used_files(Path(source), system) if report is None else report.paths[1:]
    found = None
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        subprocess.run([TOOL, "select", source, function, folder, *used], check=True)
        given = [TOOL, "sizes", folder / "chosen.pel"]
        given = subprocess.run(given, check=True, stdout=subprocess.PIPE, text=True)
        given = given.stdout.split()
        open_rooms = []
        if grow and not fixed:
            texts = [p.read_text() for p in used] + [text]
            given = room_lengths(texts, function, names, given)
            open_rooms = [
                name
                for (name, *_), n in zip(names, given, strict=True)
                if n == "-" and name not in rooms
            ]
        try:
            sizes = fitting(folder, names, given, rooms, grow and not fixed)
        except Unfit as e:
            if grow:
                raise Unfit(str(e), open_rooms) from None
            raise
        checks = "checked" if checks is True else checks
        symbols = []
        if checks and isolate:
            raise ValueError("cannot add runtime checks to isolated functions")
        if checks:
            command = [TOOL, f"compile-{checks}", folder / "chosen.pel", folder, "--system", system]
            subprocess.run(command, check=True)
        else:
            labeled = None
            if isolate:
                command = [TOOL, *left_out(without, ""), "compile-isolated", folder / "chosen.pel", folder, system, *isolate]
                result = subprocess.run(command, capture_output=True, text=True)
                if result.returncode:
                    raise ValueError(result.stderr.strip() or "could not isolate the requested functions")
                symbols = regions((folder / "symbols.tsv").read_text(), isolate)
                labeled = (folder / "body.bin").read_bytes()
            if labeled is None or fixed_start:
                image = compiled(TOOL, folder / "chosen.pel", folder, without, system)
                if labeled is not None and labeled != (folder / "body.bin").read_bytes():
                    raise ValueError("helper labels would change the ordinary program image")
            else:
                image = f"image {digest(labeled)}, no proof checked"
            if say:
                say(image)
            if facts:
                shown(folder / "facts.txt")
        body = (folder / "body.bin").read_bytes()
        sizes = [(name, *size) for (name, *_), size in zip(names, sizes, strict=True)]
        if report is not None:
            report.record(folder / "chosen.pel", body, sizes, checks)
        local_name = report is not None and report.local_name
        if checks:
            found = (folder / "checks.txt").read_text()
            own = "macos" if system == "macos" else "hosted"
            hosted(body, sizes, folder, out, own, ROOT / "core/checks.c", local_name=local_name)
        else:
            link(
                body, sizes, folder, out, system, local_name, symbols,
                fixed_entry=function if fixed or fixed_start else None,
                isolate=isolate, fixed_start=fixed_start,
            )
    return found


def main():
    p = argparse.ArgumentParser(description="Build an unproven Pel command.")
    p.add_argument("source", type=Path)
    p.add_argument("function")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--system", choices=("linux", "macos"), default=SYSTEM)
    p.add_argument("--room", action="append", default=[], metavar="NAME=BYTES")
    p.add_argument(
        "--checks",
        nargs="?",
        const="checked",
        choices=("checked", "needed"),
        help="test bounds, overflows and conditions at run time and name the line; "
        "'needed' leaves out the tests that the search shows to hold",
    )
    a = p.parse_args()
    pairs = (r.partition("=") for r in a.room)
    rooms = {name: int(size) for name, _, size in pairs}
    found = build(a.source, a.function, a.system, a.out, rooms, a.checks)
    if found:
        told(found)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError, switches.Unknown) as e:
        sys.exit(f"error: {e}")
