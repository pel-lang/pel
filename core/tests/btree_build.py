import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from btree_specs import translate
from verify import used_files

CORE = Path(__file__).resolve().parents[1]
SYSTEM = "macos" if sys.platform == "darwin" else "linux"
NAMES = "open close get put delete commit undo keep leave seek edge step value check"


def part(name, out, changes, tool):
    file = "btree_check.pel" if name == "check" else "btree.pel"
    source, name = CORE / "examples" / file, "btree_" + name
    with tempfile.TemporaryDirectory() as folder:
        chosen = Path(folder) / "chosen.pel"
        select = [tool, "select", source, name, folder, *used_files(source, SYSTEM)]
        subprocess.run(select, check=True)
        text = chosen.read_text()
        for old, new in changes:
            text = text.replace(old, new)
        chosen.write_text(text)
        subprocess.run([tool, "compile", chosen, folder], check=True)
        body = Path(folder, "body.bin").read_bytes()
    symbol = "_" * (SYSTEM == "macos") + name
    lines = [f".text\n.p2align 4\n.globl {symbol}\n{symbol}:"]
    for (word,) in struct.iter_unpack("<I", body):
        trap = word & ~0x1FFFE0 == 0xD4000001
        lines.append(f".long {0xD4200000 if trap else word:#x}")
    made = out / (name + ".s")
    made.write_text("\n".join(lines) + "\n")
    return made


def build(out, changes=(), tool=CORE.parent / "target/release/pel-core"):
    out.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(4) as pool:
        parts = list(pool.map(lambda n: part(n, out, changes, tool), NAMES.split()))
    specs, exe = out / "specs.c", out / "btree"
    specs.write_text(translate(CORE / "examples"))
    flags = ["-Wall", "-Wextra", "-Werror", "-O2"]
    host = CORE / "tests/btree.c"
    subprocess.run(["cc", *flags, host, specs, *parts, "-o", exe], check=True)
    return exe


if __name__ == "__main__":
    print(build(Path(sys.argv[1])))
