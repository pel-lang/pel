import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXAMPLES = ROOT / "examples"

CASES = {
    "madd": (HERE / "madd.pel",),
    "smax": (HERE / "smax.pel",),
    "sum_six": tuple(EXAMPLES / "calllib" / name for name in
                     ("sum_six.pel", "triple.pel", "triple.peli", "together.pel", "together.peli")),
    "read32": (EXAMPLES / "netword/read32.pel", EXAMPLES / "netword/be32.peli"),
    "find_byte": (EXAMPLES / "scanlib/find_byte.pel",),
    "common_prefix": (EXAMPLES / "scanlib/common_prefix.pel",),
    "sum_bytes": (EXAMPLES / "scanlib/sum_bytes.pel",),
    "copy": (EXAMPLES / "bufferlib/copy.pel",),
    "upper": (EXAMPLES / "byteslib/upper.pel",),
    "fill": (EXAMPLES / "wordbuf/fill.pel",),
    "reverse": (EXAMPLES / "wordbuf/reverse.pel",),
}
HAND = {"madd": "given_ext", "smax": "given_signed", "copy": "wordcopy"}


def names(lane):
    return tuple(HAND if lane == "hand" else CASES)


def sources(lane):
    files = {"pel.toml": b"",
             "pel.lib.json": (json.dumps(dict(name="bench", exports=names(lane))) + "\n").encode()}
    if lane == "hand":
        for name, directory in HAND.items():
            for suffix in (".pel", ".code", ".proof", ".lemmas"):
                path = EXAMPLES / directory / (name + suffix)
                if not path.is_file() and suffix == ".lemmas":
                    continue
                text = path.read_text()
                if suffix == ".pel":
                    text = text.replace(": u64", ": usize")
                elif suffix in (".proof", ".lemmas"):
                    text = text.replace("pel_" + name + "_", "pel_main_")
                files[path.name] = text.encode()
    else:
        for paths in CASES.values():
            for path in paths:
                files[path.name] = path.read_bytes()
    return files


def prepare(path, lane):
    path.mkdir()
    files = sources(lane)
    for filename, contents in files.items():
        (path / filename).write_bytes(contents)
    return {n: hashlib.sha256(b).hexdigest() for n, b in files.items()}


LANES = ("c", "rust", "pel", "hand")
SEED = 0x50454C83
CLOCK_MS = 25
ROUNDS = 12
BUILDS = 3
BULK = 64 << 20
CFLAGS = ("-std=c17", "-O3", "-mcpu=native", "-Wall", "-Wextra", "-Werror")
RFLAGS = ("--edition=2021", "--crate-type=lib", "--emit=obj", "-Dwarnings", "-Copt-level=3",
          "-Ctarget-cpu=native", "-Ccodegen-units=1", "-Cpanic=abort")


def jobs(quick=False):
    result = [(name, 0, pattern) for name in ("floor", "madd", "smax", "sum_six") for pattern in ("full", "chain")]
    result.append(("read32", 4096, "unaligned"))
    for name in ("find_byte", "common_prefix", "sum_bytes", "copy", "upper", "fill", "reverse"):
        words = name in ("fill", "reverse")
        result.extend([(name, 248 if words else 31, "full"), (name, 4096, "full"), (name, 1 << 20, "full")])
        if name in ("find_byte", "common_prefix"):
            result.extend([(name, 4096, "first"), (name, 4096, "middle")])
        if name == "copy":
            result.append((name, 4103, "unaligned"))
        if not quick and name in ("sum_bytes", "fill", "copy"):
            result.append((name, BULK, "full"))
    return result


def missing_sources():
    lines = ['#include "bench.h"']
    for line in (HERE / "bench.h").read_text().splitlines():
        if line.startswith("size_t bench_") and line[13:].split("(")[0] not in HAND:
            lines.append(line[:-1] + " { __builtin_trap(); }")
    if len(lines) != len(CASES) - len(HAND) + 1:
        raise ValueError("unrecognized benchmark header")
    return "\n".join(lines) + "\n"


def identifier(job):
    name, size, pattern = job
    return f"{name}/{size}/{pattern}"


def digest(*args):
    key = " ".join(str(arg) for arg in args)
    return int.from_bytes(hashlib.sha256(key.encode()).digest()[:6], "little")


def schedule(rounds, quick):
    for index in range(rounds):
        for job in sorted(jobs(quick), key=lambda j: digest(SEED, identifier(j), index)):
            key = identifier(job)
            lanes = [lane for lane in LANES if job[0] == "floor" or job[0] in names(lane)]
            cycle, offset = divmod(index, len(lanes))
            lanes.sort(key=lambda lane: digest(SEED, key, cycle, lane))
            yield index, job, digest(SEED, index, key), lanes[offset:] + lanes[:offset]
