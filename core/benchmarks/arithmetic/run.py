import argparse
from array import array
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import random
from statistics import median
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import component
import objects
from timing import Idle, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OPERATIONS = {"advance": "%", "crossings": "/"}
PATTERNS = "mixed", "limits", "chain"
COUNT = 65536


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def cases(task, pattern):
    rng = random.Random(70203)
    data = array("Q", [COUNT])
    output = array("Q")
    previous = 0
    for i in range(COUNT):
        if pattern == "chain":
            size = 262139
            pos, delta = previous, rng.randrange(size + 1)
        elif pattern == "limits":
            size = (1, 2, 3, 17, 4096, 65536, 65537, 1 << 48, (1 << 63) - 1, 1 << 63)[i % 10]
            pos = (0, 1 % size, size - 1, size // 2)[i // 10 % 4]
            delta = (0, 1, size - 1, size, size - pos, rng.randrange(size + 1))[i // 40 % 6]
        else:
            size = rng.randint(1, 1 << rng.randint(4, 63))
            pos, delta = rng.randrange(size), rng.randrange(size + 1)
        data.extend((pos, delta, size))
        previous = (pos + delta) % size if task == "advance" else (pos + delta) // size
        output.append(previous)
    return data.tobytes() + output.tobytes()


def prepare(folder, task):
    folder.mkdir()
    expr = "(pos + delta) " + OPERATIONS[task] + " size"
    decl = f"""fn {task}(pos: usize, delta: usize, size: usize) -> usize
    requires pos < size, delta <= size, size <= 9223372036854775808
    ensures result == {expr};
"""
    (folder / "api.peli").write_text(decl)
    (folder / "expected.peli").write_text(decl.replace("    requires", "    stack 0\n    requires"))
    (folder / "body.pel").write_text(f"impl {task} {{ return {expr}; }}\n")
    for pattern in PATTERNS:
        (folder / pattern).write_bytes(cases(task, pattern))
    subprocess.run(["cc", "-O3", "-DTASK=" + task, "-c", HERE / "driver.c", "-o", folder / "driver.o"], check=True)


def compiler(name, folder, roots, assume):
    task = folder.name
    if name in roots:
        cmd = [roots[name] / "bin/pel", "build", "--library", "--contract", folder / "api.peli", folder / "body.pel"]
        if assume:
            cmd.append("--assume-inputs")
        return cmd
    switches = [(assume, "assume", "ASSUME"), (task == "advance", "remain", "REMAINDER"),
                (name.endswith("-select"), "direct", "DIRECT")]
    if name.startswith("c"):
        flags = ["-D" + define for enabled, _, define in switches if enabled]
        return ["cc", "-O3", "-DTASK=" + task, *flags, "-c", HERE / "candidate.c"]
    cfg = [arg for enabled, flag, _ in switches if enabled for arg in ("--cfg", flag)]
    return ["rustc", "--crate-type=lib", "--edition=2021", "-C", "opt-level=3", "-C", "panic=abort",
            "--emit=obj", *cfg, HERE / "candidate.rs"]


def measure(command, log, source=subprocess.DEVNULL):
    env = dict(os.environ, CCACHE_DISABLE="1", PEL_CACHE="0", PEL_MODEL="0")
    with log.open("wb") as out:
        start = time.perf_counter_ns()
        with subprocess.Popen(command, stdin=source, stdout=out, stderr=subprocess.STDOUT, env=env) as proc:
            _, status, usage = os.wait4(proc.pid, 0)
            elapsed = time.perf_counter_ns() - start
            proc.returncode = os.waitstatus_to_exitcode(status)
        require(proc.returncode == 0, f"command failed, see {log}")
    return dict(wall_ms=elapsed / 1e6, cpu_ms=1000 * (usage.ru_utime + usage.ru_stime),
                rss_mib=usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024))


def build(folder, name, index, roots, assume):
    where = folder / name
    where.mkdir(exist_ok=True)
    obj = where / f"body{index}.o"
    command = [*compiler(name, folder, roots, assume), "-o", obj]
    obs = measure(command, where / f"build{index}.log")
    data = obj.read_bytes()
    [(_, start, end, relocated)] = [row for row in objects.functions(data) if row[0] == folder.name]
    body = data[start:end]
    words = [w for w, in struct.iter_unpack("<I", body)]
    if index == 0:
        subprocess.run(["cc", folder / "driver.o", obj, "-o", where / "driver"], check=True)
    program = (where / "driver").read_bytes()
    if name in roots:
        require(component.extract(data, folder.name)[1] == body, "unexpected Pel object")
        component.match(program, folder.name, body)
    else:
        _, linked = component.extract(program, folder.name, True)
        require(len(linked) >= len(body) and all(i in relocated or linked[i:i + 4] == body[i:i + 4]
                for i in range(0, len(body), 4)), "linked code differs outside relocations")
    return dict(**obs, task=folder.name, candidate=name, trial=index, bytes=len(body),
                image=sha256(body).hexdigest(), program=sha256(program).hexdigest(), words=[hex(i) for i in words],
                divisions=sum(w & 0xffe0fc00 == 0x9ac00800 for w in words), command=list(map(str, command)))


def execute(folder, name, pattern, trial):
    where = folder / name
    log = where / f"{pattern}{trial}.log"
    with (folder / pattern).open("rb") as data:
        obs = measure([where / "driver", pattern], log, data)
    n, checked, ns, cpu = log.read_text().split()
    require(int(n) == COUNT and int(checked) == COUNT * 32, "unexpected sample count")
    return dict(**obs, task=folder.name, candidate=name, pattern=pattern, trial=trial,
                ns=float(ns), cpu_ns=float(cpu), million_per_s=1000 / float(ns))


def prove(folder, expected):
    where = folder / "pel"
    obj, exe, bundle = where / "body0.o", where / "driver", where / "proof"
    page = folder / "expected.peli"
    command = [ROOT / "bin/pel"]
    subprocess.run([*command, "check", page, "--object", obj, "--out", bundle], check=True)
    raw = subprocess.check_output([*command, "verify", bundle, page, "--object", obj,
                                   "--program", exe, "--python", "--json"])
    report = json.loads(raw)
    receipt = report["receipt"]
    require(report["accepted"] and receipt["OK"] and receipt["Python"] and receipt["Symbol"] == folder.name
            and receipt["Interface"] == digest(page) and receipt["Image"] == expected["image"]
            and receipt["Linked"] == expected["program"] == digest(exe)
            and receipt["Steps"] == receipt["Replayed"], "replay mismatch")
    (where / "verified.json").write_bytes(raw)


def rotate(names, step):
    start = step % len(names)
    return names[start:] + names[:start]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--assume-inputs", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    dest = args.out.resolve()
    dest.mkdir(parents=True)
    roots = {"pel": ROOT}
    if args.baseline:
        roots["baseline"] = args.baseline.resolve()
    names = [*roots, "c", "rust", "c-select", "rust-select"]
    folders = [dest / task for task in OPERATIONS]
    for folder in folders:
        prepare(folder, folder.name)
    versions = {tool: subprocess.check_output([tool, "--version"], text=True) for tool in ("cc", "rustc")}
    binaries = {name: root / "target/release/pel-compiler" for name, root in roots.items()}
    compilers = {name: digest(path) for name, path in binaries.items()}
    builds, runs, drivers = [], [], {}
    idle = Idle(0 if args.quick else 120)
    for repeat in range(1 if args.quick else len(names)):
        idle.before(f"build-{repeat}")
        for i, folder in enumerate(folders):
            for name in rotate(names, repeat + i):
                obs = build(folder, name, repeat, roots, args.assume_inputs)
                builds.append(obs)
                require(obs["program"] == drivers.setdefault(folder / name / "driver", obs["program"]),
                        "driver changed between builds")
    for repeat in range(1 if args.quick else 2 * len(names)):
        idle.before(f"run-{repeat}")
        for i, folder in enumerate(folders):
            for j, pattern in enumerate(PATTERNS):
                for name in rotate(names, repeat + i + j):
                    runs.append(execute(folder, name, pattern, repeat))
    require(all(digest(path) == pin for path, pin in drivers.items()), "driver changed")
    require(all(digest(binaries[k]) == pin for k, pin in compilers.items()), "compiler changed")
    results = dict(quick=args.quick, assume_inputs=args.assume_inputs, platform=platform.platform(),
                   versions=versions, compilers=compilers, builds=builds, runs=runs)
    (dest / "summary.json").write_text(json.dumps(idle.record(results), indent=2) + "\n")
    if not args.quick:
        print("task implementation bytes build_ms", *[p + "_ns" for p in PATTERNS])
        for task in OPERATIONS:
            for name in names:
                entry = [b for b in builds if (b["task"], b["candidate"]) == (task, name)]
                times = [median(r["ns"] for r in runs if (r["task"], r["candidate"], r["pattern"]) == (task, name, p))
                         for p in PATTERNS]
                print(task, name, entry[0]["bytes"], round(median(b["wall_ms"] for b in entry), 2),
                      *(round(v, 3) for v in times))
    if args.verify:
        for folder in folders:
            prove(folder, next(b for b in builds if b["task"] == folder.name and b["candidate"] == "pel"))


if __name__ == "__main__":
    main()
