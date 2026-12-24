import argparse
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import ROOT, SYSTEM, used_files

TOOL = ROOT / "target/release/pel-core"
CODE = 0x400000
ROOMS = {"&mut [u8]": 1, "&mut [u16]": 2, "&mut [u32]": 4, "&mut [u64]": 8}
SYSTEMS = {
    "linux": {
        "name": "_start",
        "entry": "ldr x19, [sp]\n    add x20, sp, #8",
        "map": "mov x3, #0x4022\n    mov x8, #222\n    svc #0\n    cmn x0, #4095\n    b.hs",
        "say": "mov x8, #64\n    svc #0",
        "leave": "mov x8, #94\n    svc #0",
    },
    "macos": {
        "name": "_main",
        "entry": "stp x29, x30, [sp, #-80]!\n    stp x19, x20, [sp, #16]\n"
        "    stp x21, x22, [sp, #32]\n    stp x23, x24, [sp, #48]\n"
        "    str x25, [sp, #64]\n"
        "    mov x19, x0\n    mov x20, x1",
        "map": "mov x3, #0x1042\n    mov x16, #197\n    svc #0x80\n    b.hs",
        "say": "mov x16, #4\n    svc #0x80",
        "leave": "ldr x25, [sp, #64]\n    ldp x23, x24, [sp, #48]\n"
        "    ldp x21, x22, [sp, #32]\n    ldp x19, x20, [sp, #16]\n"
        "    ldp x29, x30, [sp], #80\n    ret",
    },
}

SYSTEMS["hosted"] = SYSTEMS["macos"] | {
    "name": "main",
    "map": SYSTEMS["linux"]["map"],
    "say": SYSTEMS["linux"]["say"],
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
2:
{given}
    bl 8f
7:  {leave}
{refused}
9:  mov x0, #2
    {say}
    mov x0, #125
    b 7b
{texts}
    .p2align 4
8:
"""


def parameters(text, function):
    found = re.search(rf"\bpub fn {function}\(([^)]*)\) -> usize with io\b", text)
    if not found:
        raise ValueError(f"expected 'pub fn {function}(...) -> usize with io'")
    parts = [p.strip() for p in found[1].split(",") if p.strip()]
    kinds = [re.sub(r"\s+", " ", p.split(":", 1)[1].strip()) for p in parts]
    names = [p.split(":", 1)[0].strip() for p in parts]
    if kinds[:1] != ["&[u8]"] or any(k not in ROOMS for k in kinds[1:]):
        raise ValueError("a program takes its arguments as &[u8], then &mut rooms")
    return [(name, ROOMS[kind]) for name, kind in zip(names[1:], kinds[1:])]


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
    for k, (name, size, width) in enumerate(rooms):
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
    return START.format(
        name=own["name"],
        entry=own["entry"],
        leave=own["leave"],
        rooms="\n".join(lines),
        given="\n".join(given),
        refused="\n".join(refused),
        say=own["say"],
        texts="\n".join(texts),
    )


def linux(body, rooms, folder):
    text = start("linux", rooms)
    code = section(assemble(text, folder, "linux").read_bytes(), b".text") + body
    ident = b"\x7fELF\x02\x01\x01"
    entry, size = CODE + 0x1000, 0x1000 + len(code)
    head = struct.pack(
        "<16sHHIQQQIHHHHHH", ident, 2, 183, 1, entry, 64, 0, 0, 64, 56, 2, 0, 0, 0
    )
    head += struct.pack("<IIQQQQQQ", 1, 5, 0, CODE, CODE, size, size, 0x10000)
    head += struct.pack("<IIQQQQQQ", 0x6474E551, 6, 0, 0, 0, 0, 0, 16)
    return head.ljust(0x1000, b"\0") + code


def hosted(body, rooms, folder, out, system, *more):
    words = struct.iter_unpack("<I", body)
    text = start(system, rooms) + "".join(f".long {w:#x}\n" for (w,) in words)
    made = assemble(text, folder, system)
    subprocess.run(["cc", made, *more, "-o", out], check=True)


def told(text):
    count, *rest = text.splitlines()
    print(f"{count} tests at run time")
    if rest:
        print(f"{len(rest)} conditions have no test:")
    for row in rest[:20]:
        line, kind = row.split("\t")
        print(f"  line {line}: {kind}")


def build(source, function, system, out, rooms, checks=False):
    if checks and system != SYSTEM:
        raise ValueError("tests at run time need the system of this machine")
    text = Path(source).read_text()
    names = parameters(text, function)
    unknown = set(rooms) - {name for name, _ in names}
    if unknown:
        raise ValueError(f"unknown room '{min(unknown)}'")
    if len(names) > 5:
        raise ValueError("a program has up to five rooms")
    used = used_files(Path(source), system)
    found = None
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        subprocess.run([TOOL, "select", source, function, folder, *used], check=True)
        given = [TOOL, "sizes", folder / "chosen.pel"]
        given = subprocess.run(given, check=True, stdout=subprocess.PIPE, text=True)
        given = given.stdout.split()
        sizes = [
            (rooms.get(name, 1 << 24 if n == "-" else int(n) * width), width)
            for (name, width), n in zip(names, given, strict=True)
        ]
        if any(not 0 < n <= 1 << 40 for n, _ in sizes):
            raise ValueError("a room has 1 to 2^40 bytes")
        counts = [str(size // width) for size, width in sizes]
        met = [TOOL, "rooms", folder / "chosen.pel", *counts]
        met = subprocess.run(met, capture_output=True, text=True)
        if met.returncode:
            raise ValueError(met.stderr.strip())
        mode = "compile-checked" if checks else "compile"
        subprocess.run([TOOL, mode, folder / "chosen.pel", folder], check=True)
        body = (folder / "body.bin").read_bytes()
        sizes = [(name, *size) for (name, _), size in zip(names, sizes, strict=True)]
        if checks:
            found = (folder / "checks.txt").read_text()
            own = "macos" if system == "macos" else "hosted"
            hosted(body, sizes, folder, out, own, ROOT / "core/checks.c")
        elif system == "macos":
            hosted(body, sizes, folder, out, "macos")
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
        action="store_true",
        help="test bounds, overflows and conditions at run time and name the line",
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
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"error: {e}")
