import argparse
import ast
import operator
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import switches
from verify import ROOT, SYSTEM, compiled, used_files

TOOL = ROOT / "target/release/pel-core"
CODE = 0x400000
HEAD = 0x1000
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
    "macos": """spawn:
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
finish:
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
    "linux": """spawn:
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
finish:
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
    b spawn
    b finish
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


def parameters(text, function):
    found = re.search(rf"\bpub fn {function}\(([^)]*)\) -> usize with io\b", text)
    if not found:
        raise ValueError(f"expected 'pub fn {function}(...) -> usize with io'")
    parts = [p.strip() for p in found[1].split(",") if p.strip()]
    kinds = [re.sub(r"\s+", " ", p.split(":", 1)[1].strip()) for p in parts]
    names = [p.split(":", 1)[0].strip() for p in parts]
    if kinds[:1] != ["&[u8]"]:
        raise ValueError("the first parameter of a program is its command line, '&[u8]'")
    for name, kind in zip(names[1:], kinds[1:]):
        if kind not in ROOMS and kind != THREADS:
            raise ValueError(f"'{name}: {kind}' cannot be a buffer of a program, use {', '.join(ROOMS)}")
    return [
        (name, ROOMS.get(kind, 8), kind == THREADS)
        for name, kind in zip(names[1:], kinds[1:])
    ]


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


def linux(body, rooms, folder):
    text = start("linux", rooms)
    code = section(assemble(text, folder, "linux").read_bytes(), b".text") + body
    ident = b"\x7fELF\x02\x01\x01"
    entry, size = CODE + HEAD, HEAD + len(code)
    head = struct.pack(
        "<16sHHIQQQIHHHHHH", ident, 2, 183, 1, entry, 64, 0, 0, 64, 56, 2, 0, 0, 0
    )
    head += struct.pack("<IIQQQQQQ", 1, 5, 0, CODE, CODE, size, size, 0x10000)
    head += struct.pack("<IIQQQQQQ", 0x6474E551, 6, 0, 0, 0, 0, 0, 16)
    return head.ljust(HEAD, b"\0") + code


def hosted(body, rooms, folder, out, system, *more, local_name=False):
    words = struct.iter_unpack("<I", body)
    text = start(system, rooms) + "".join(f".long {w:#x}\n" for (w,) in words)
    made = assemble(text, folder, system)
    cwd, name = (out.parent, out.name) if local_name else (None, out)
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
    refused = ""
    for more in guesses(sum(n == "-" for n in given), grow):
        more = iter(more)
        sizes = []
        for (name, width, crew), n in zip(names, given, strict=True):
            size = (1 << 24) << next(more) if n == "-" else int(n) * width
            sizes.append((rooms.get(name, size), width, crew))
        if any(not 0 < n <= 1 << 40 for n, *_ in sizes):
            raise ValueError("a room has 1 to 2^40 bytes")
        counts = [str(size // width) for size, width, _ in sizes]
        met = [TOOL, "rooms", folder / "chosen.pel", *counts]
        met = subprocess.run(met, capture_output=True, text=True)
        if not met.returncode:
            return sizes
        refused = refused or met.stderr.strip()
    raise Unfit(refused)


def shown(path):
    rows = [row.split("\t") for row in path.read_text().splitlines()]
    for line, fact, text in sorted(rows, key=lambda row: int(row[0])):
        print(f"line {line}: {fact}: {text}")
    if not rows:
        print("nothing was changed")


def build(source, function, system, out, rooms, checks=None, grow=False, say=None, without="", facts=False, report=None):
    if checks and system != SYSTEM:
        raise ValueError("tests at run time need the system of this machine")
    switches.check(TOOL.parent)
    if report is not None:
        source = report.paths[0]
    text = Path(source).read_text()
    names = parameters(text, function)
    unknown = set(rooms) - {name for name, *_ in names}
    if unknown:
        raise ValueError(f"unknown room '{min(unknown)}'")
    if len(names) > 5:
        raise ValueError("a program has up to five rooms")
    used = used_files(Path(source), system) if report is None else report.paths[1:]
    found = None
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        subprocess.run([TOOL, "select", source, function, folder, *used], check=True)
        given = [TOOL, "sizes", folder / "chosen.pel"]
        given = subprocess.run(given, check=True, stdout=subprocess.PIPE, text=True)
        given = given.stdout.split()
        if grow:
            texts = [p.read_text() for p in used] + [text]
            sizes = stated(texts, function, [name for name, *_ in names])
            given = [
                str(sizes[name]) if n == "-" and name in sizes else n
                for (name, *_), n in zip(names, given, strict=True)
            ]
            open_rooms = [
                name
                for (name, *_), n in zip(names, given, strict=True)
                if n == "-" and name not in rooms
            ]
        try:
            sizes = fitting(folder, names, given, rooms, grow)
        except Unfit as e:
            if grow:
                raise Unfit(str(e), open_rooms) from None
            raise
        checks = "checked" if checks is True else checks
        if checks:
            command = [TOOL, f"compile-{checks}", folder / "chosen.pel", folder, "--system", system]
            subprocess.run(command, check=True)
        else:
            image = compiled(TOOL, folder / "chosen.pel", folder, without, system)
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
        elif system == "macos":
            hosted(body, sizes, folder, out, "macos", local_name=local_name)
        else:
            Path(out).write_bytes(linux(body, sizes, folder))
            Path(out).chmod(0o755)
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
