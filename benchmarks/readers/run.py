import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
from statistics import median
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "core"))
from verify import Session

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BIN = ROOT / "target/release"
CORE = ROOT / "core"

MEASURE = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
BENCH = runpy.run_path(str(ROOT / "hol/runbench.py"))
ENTRY = CORE / "examples/journal/entry.pel"
FOLDS = {
    "parse_index": CORE / "examples/parse_index/numeral.pel",
    "read_be32": CORE / "examples/read_be32/word.pel",
}
NAMES = (
    "lookup",
    "prefix",
    "command",
    "header",
    "record_size",
    "find_block",
    "journal",
    "derived",
    "next_line",
    "field_end",
    *FOLDS,
    "find_from",
    "line_end",
    "common",
    "copy_bytes",
    "equal",
    "copy_value",
    "try_encode",
)
CALLS = {
    "next_line": ("find_from", ("next_line",)),
    "field_end": ("find_from", ("field_end",)),
    "equal": ("common", ("equal",)),
    "copy_value": ("copy_bytes", ("copy_if_fits", "copy_value")),
    "try_encode": ("encode_record", ("try_encode",)),
}
MODES = ("c", "rust", "pel")
CC = ["cc", "-O3", "-mcpu=native", "-Wall", "-Wextra", "-Werror"]
RUST = [
    "rustc",
    "--edition",
    "2021",
    "--crate-type",
    "lib",
    "--emit",
    "obj",
    "-C",
    "opt-level=3",
    "-C",
    "target-cpu=native",
    "-C",
    "panic=abort",
]


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    paths = [
        HERE / name for name in ("run.py", "readers.c", "reference.rs", "reference.c")
    ]
    paths.extend(BIN / name for name in ("pel-core", "pel-prover", "pel-receive"))
    paths.extend(
        [CORE / "verify.py", ROOT / "hol/measure.py", ROOT / "hol/runbench.py"]
    )
    paths.extend(FOLDS.values())
    paths.extend(CORE.glob("proof/*.thy"))
    paths.extend((ROOT / "prover/theories").glob("*.thy"))
    for name in NAMES:
        paths.extend(sources(name))
        paths.extend(interfaces(name))
    return {str(p.relative_to(ROOT)): sha(p) for p in paths}


def sources(name, folder=None):
    if name == "derived":
        return [ENTRY if folder is None else folder / "scan.pel"]
    leaf, callers = CALLS.get(name, (name, ()))
    root = CORE / "examples"
    return [root / (leaf + ".pel"), *(root / k / "main.pel" for k in callers)]


def interfaces(name):
    if name not in CALLS:
        return []
    leaf, callers = CALLS[name]
    return [CORE / "examples" / a / "interface.peli" for a in (leaf, *callers)]


def contract(name, receiving):
    if name in ("journal", "derived"):
        return dict(prefix=ENTRY.read_bytes())
    if name in FOLDS:
        return dict(fold=FOLDS[name].read_bytes())
    declaration = interfaces(name)
    if not declaration:
        return {}
    return dict(
        interface=declaration[0].read_bytes(),
        callers=[
            f.read_bytes() for f in (declaration if receiving else sources(name))[1:]
        ],
    )


def export(folder, scalar):
    with Session(BIN, ROOT / "prover/theories", scalar=scalar) as client:
        for name in NAMES:
            client.check(
                sources(name, folder)[0].read_bytes(),
                output=folder / name,
                **contract(name, False),
            )


def tool(*args):
    return subprocess.check_output(args, text=True).strip()


def symbols(obj):
    symbols = {}
    for line in tool("nm", "-n", obj).splitlines():
        words = line.split()
        if len(words) == 3 and words[1] == "T":
            symbols[words[2].lstrip("_")] = int(words[0], 16)
    return symbols


def sizes(obj):
    entry = symbols(obj)
    end = int(tool("size", "-m", obj).split("__text): ")[1].split()[0])
    starts = sorted(entry.values()) + [end]
    return {k: starts[starts.index(v) + 1] - v for k, v in entry.items()}


def link(directory):
    exe = directory / "cases"
    parts = [directory / "c.o", directory / "rust.o"]
    for name in NAMES:
        image = directory / name / "body.bin"
        obj = directory / (name + ".o")
        obj.write_bytes(
            subprocess.check_output(
                [BIN / "pel-receive", "--object", "macos", "pel_" + name],
                input=image.read_bytes(),
            )
        )
        parts.append(obj)
    subprocess.run([*CC, HERE / "readers.c", *parts, "-o", exe], check=True)
    with Session(BIN, ROOT / "prover/theories") as recipient:
        for name in NAMES:
            row = recipient.receive(
                sources(name, directory)[0].read_bytes(),
                directory / name,
                linked=(exe, "pel_" + name),
                **contract(name, True),
            )
            (directory / name / "linked.json").write_text(
                json.dumps(row, indent=2) + "\n"
            )
    (directory / "asm.txt").write_text(tool("xcrun", "llvm-objdump", "-d", exe) + "\n")
    return exe


def run(directory, quick, scalar):
    rounds, factor, builds = (1, 1, 1) if quick else (12, 48, 3)
    directory.mkdir(parents=True)
    idle = BENCH["Idle"](180)
    rows = []
    costs = {}
    result = dict(
        host=platform.platform(),
        cpu=tool("sysctl", "-n", "machdep.cpu.brand_string"),
        c=tool("cc", "--version"),
        rust=tool("rustc", "-vV"),
        c_args=CC,
        rust_args=RUST,
        snapshot=inputs(),
        quick=quick,
        scalar=scalar,
        rounds=rounds,
        factor=factor,
        builds=builds,
        runs=costs,
        time=rows,
    )

    def sample(label, cmd):
        log = directory / (label + ".txt")
        row = MEASURE(
            cmd, env=dict(os.environ), cwd=ROOT, log=log, timeout=120, interval=0.01
        )
        check(row["status"] == 0, f"failed {label}, see {log}")
        row["after"] = BENCH["cpu_share"]()
        costs[label] = row
        return log

    def record():
        check(inputs() == result["snapshot"], "benchmark inputs changed")
        (directory / "readings.json").write_text(
            json.dumps(idle.record(result), indent=2) + "\n"
        )

    def build(i, folder):
        idle.before(f"build {i}")
        c, rust = folder / "c.o", folder / "rust.o"
        sample(f"{i}-c-obj", [*CC, "-c", HERE / "reference.c", "-o", c])
        sample(f"{i}-rust-obj", [*RUST, HERE / "reference.rs", "-o", rust])
        sample(f"{i}-derive", [BIN / "pel-core", "scan", ENTRY, folder])
        source_hash = sha(folder / "scan.pel")
        check(
            source_hash == result.setdefault("scanner", source_hash), "scanner changed"
        )
        raw = folder / "raw"
        for name in NAMES:
            leaf, *callers = sources(name, folder)
            sample(
                f"{i}-raw-{name}",
                [
                    BIN / "pel-core",
                    "compile-scalar" if scalar else "compile",
                    leaf,
                    raw / name,
                    *callers,
                ],
            )
        sample(
            f"{i}-pel-proof",
            [sys.executable, "-IB", HERE / "run.py", folder, "--export"]
            + (["--scalar"] if scalar else []),
        )
        hashes = {p.name: sha(p) for p in (c, rust)}
        for name in NAMES:
            receipt = json.loads((folder / name / "receipt.json").read_bytes())
            hashes[name] = sha(folder / name / "body.bin")
            files = 9 + 3 * len(sources(name)) if name in CALLS else 10
            if name in ("journal", "derived") or name in FOLDS:
                files = 12
                relation = FOLDS.get(name, ENTRY)
                check(receipt["Relation"] == sha(relation), "reader relation changed")
                check(
                    receipt["Input"] == sha(sources(name, folder)[0]),
                    "wrong reader input",
                )
            check(
                receipt["OK"]
                and receipt["Files"] == files
                and hashes[name] == receipt["Image"] == sha(raw / name / "body.bin"),
                "image mismatch for " + name,
            )
        check(
            hashes == result.setdefault("images", hashes), "inconsistent object files"
        )
        result["sizes"] = {
            **sizes(c),
            **sizes(rust),
            **{"pel_" + n: (folder / n / "body.bin").stat().st_size for n in NAMES},
        }
        record()

    build(0, directory)
    for i in range(1, builds):
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            build(i, Path(tmp))
    exe = link(directory)
    result["executable"] = sha(exe)
    addresses = symbols(exe)
    result["placement"] = {name: addresses[name] for name in result["sizes"]}
    expected = {}
    for i in range(rounds):
        idle.before(f"round {i}")
        for j in range(3):
            idx = (i + j * (1 if i % 2 else -1)) % 3
            log = sample(f"{i}-time-{MODES[idx]}", [exe, str(idx), str(i), str(factor)])
            seen = set()
            for line in log.read_text().splitlines():
                name, *values = line.split()
                count, units, ns, cpu, checksum = map(int, values)
                check(
                    name not in seen and min(count, units, ns, cpu) > 0,
                    "invalid timing",
                )
                seen.add(name)
                data = count, units, checksum
                check(
                    data == expected.setdefault(name, data),
                    "workload mismatch for " + name,
                )
                rows.append(
                    dict(
                        index=i,
                        mode=MODES[idx],
                        case=name,
                        ns=ns,
                        cpu=cpu,
                        count=count,
                        units=units,
                        sum=checksum,
                    )
                )
            check(
                seen
                == {
                    "lookup",
                    "prefix",
                    "command",
                    "header",
                    "short",
                    "long",
                    "lines",
                    "record",
                    "block",
                    "journal",
                    "derived",
                    "newline",
                    "field",
                    "index",
                    "bigend",
                    "keys",
                    "values",
                    "bulk",
                    "match",
                    "guarded",
                    "encode",
                    "encode_large",
                },
                "incomplete timing",
            )
        check(sha(exe) == result["executable"], "linked image changed")
        record()
    print("Median ns per call   C       Rust     Pel")
    for name in expected:
        values = [
            median(
                r["ns"] / r["count"]
                for r in rows
                if r["case"] == name and r["mode"] == mode
            )
            for mode in MODES
        ]
        print(f"{name:16}", *(f"{v:8.3f}" for v in values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(
        description="Time verified readers on Apple silicon"
    )
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--scalar",
        action="store_true",
        help="disable block transfers and packed comparisons",
    )
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--export", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        parser.error("requires Apple silicon")
    if args.export:
        export(args.directory, args.scalar)
    else:
        run(args.directory.resolve(), args.quick, args.scalar)
