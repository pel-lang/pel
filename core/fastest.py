import contextlib
import hashlib
import json
import math
import os
import re
import struct
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SETTINGS = {"PEL_BLOCKS": "without blocks", "PEL_PLAIN": "with branches", "PEL_JUMP": "without jump tables"}
WIDTH = {"u8": 1, "i8": 1, "bool": 1, "u16": 2, "i16": 2, "u32": 4, "i32": 4, "u64": 8, "i64": 8, "usize": 8}
GAIN = 0.95
ROUNDS = 40


class Unfit(ValueError):
    pass


def data(value, kind, folder):
    if isinstance(value, dict) and set(value) == {"room"}:
        return bytes(value["room"] * WIDTH[kind])
    if isinstance(value, str) and kind == "u8":
        return value.encode()
    if isinstance(value, dict) and set(value) == {"file"}:
        return (folder / value["file"]).read_bytes()
    if isinstance(value, dict) and set(value) == {"repeat", "times"}:
        return data(value["repeat"], kind, folder) * value["times"]
    if isinstance(value, list):
        size = WIDTH[kind]
        return b"".join((int(x) % (1 << 8 * size)).to_bytes(size, "little") for x in value)
    raise Unfit(f"cannot read {json.dumps(value)[:60]} as elements of {kind}: give a list, a text, a file, a repetition or a room")


def packed(path, parameters):
    try:
        cases = json.loads(path.read_text())
    except (OSError, ValueError) as e:
        raise Unfit(f"cannot read the inputs {path}: {e}") from None
    if not isinstance(cases, list) or not cases or not all(isinstance(case, dict) for case in cases):
        raise Unfit(f"{path} needs a list of inputs, each with a value for every parameter")
    out = [struct.pack("<Q", len(cases))]
    for number, case in enumerate(cases, 1):
        names = [name for name, _ in parameters]
        if set(case) != set(names):
            raise Unfit(f"input {number} of {path} needs values for exactly: {', '.join(names)}")
        out.append(struct.pack("<Q", len(parameters)))
        for name, kind in parameters:
            found = re.fullmatch(r"&(mut )?\[(\w+)\]", kind)
            if found and found[2] in WIDTH:
                raw = data(case[name], found[2], path.parent)
                if len(raw) % WIDTH[found[2]]:
                    raise Unfit(f"'{name}' of input {number} is not a whole number of {found[2]}")
                kept = found[1] and not (isinstance(case[name], dict) and "room" in case[name])
                out += [struct.pack("<QQQ", 2 if kept else 1, len(raw) // WIDTH[found[2]], len(raw)), raw]
            elif kind in WIDTH and isinstance(case[name], int):
                out.append(struct.pack("<QQQ", 0, int(case[name]) % (1 << 64), 0))
            else:
                raise Unfit(f"cannot measure with '{name}: {kind}': only numbers and slices of numbers work")
    return b"".join(out)


@contextlib.contextmanager
def setting(names):
    before = {name: os.environ.get(name) for name in names}
    os.environ.update({name: "0" for name in names})
    try:
        yield
    finally:
        for name, value in before.items():
            if value is None:
                del os.environ[name]
            else:
                os.environ[name] = value


def variants(files, known):
    offs = [name for name in SETTINGS if name in known]
    choices = [(), *((name,) for name in offs)] + ([tuple(offs)] if len(offs) > 1 else [])
    for file in files:
        for off in choices:
            how = ", ".join(SETTINGS[name] for name in off) or "as usual"
            yield {"file": Path(file).name, "off": list(off), "name": f"{Path(file).name}, {how}"}


class Frame:
    def __init__(self, folder, receive, system, inputs):
        self.folder, self.receive, self.system = folder, receive, system
        self.inputs = folder / "inputs"
        self.inputs.write_bytes(inputs)

    def link(self, name, images, *more):
        objects = []
        for k, image in enumerate(images):
            made = subprocess.run([self.receive, "--object", self.system, f"code{k}"], input=image, capture_output=True, check=True)
            objects.append(self.folder / f"{name}{k}.o")
            objects[-1].write_bytes(made.stdout)
        rows = "".join(f"Answer code{k}(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n" for k in range(len(images)))
        table = "typedef Answer (*Code)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);\n"
        table += f"const Code codes[] = {{{', '.join(f'code{k}' for k in range(len(images)))}}};\nconst int code_count = {len(images)};\n"
        source = self.folder / f"{name}.c"
        source.write_text("#include <stdint.h>\ntypedef struct { uint64_t first, second; } Answer;\n" + rows + table)
        out = self.folder / name
        subprocess.run(["cc", "-O2", HERE / "fastest.c", source, *more, *objects, "-o", out], check=True)
        return out

    def run(self, tool, *args, seconds=600):
        return subprocess.run([tool, self.inputs, *map(str, args)], capture_output=True, text=True, timeout=seconds)


def measure(frame, images, checked):
    tested = frame.link("tested", [checked], HERE / "checks.c")
    done = frame.run(tested, "once", 0)
    if done.returncode:
        raise Unfit(f"an input does not keep the contract: {done.stderr.strip() or f'the test stopped with {done.returncode}'}")
    tool = frame.link("measured", images)
    alive = [k for k in range(len(images)) if frame.run(tool, "once", k).returncode == 0]
    if 0 not in alive:
        raise Unfit("the usual code stopped on these inputs")
    tool = frame.link("measured", [images[k] for k in alive])
    done = frame.run(tool, "time", ROUNDS)
    if done.returncode:
        raise Unfit(f"the measurement stopped with {done.returncode}")
    rows = [[float(x) for x in line.split("\t")] for line in done.stdout.splitlines()]
    return {k: [row[at] for row in rows] for at, k in enumerate(alive)}


def share(times, usual):
    return math.exp(sum(math.log(max(a, 0.001) / max(b, 0.001)) for a, b in zip(times, usual)) / len(times))


def order(times):
    shares = {k: share(row, times[0]) for k, row in times.items()}
    faster = sorted((k for k in shares if k and shares[k] <= GAIN), key=shares.get)
    return [*faster, 0], shares


def key(texts, inputs, system):
    return hashlib.sha256(b"".join(hashlib.sha256(part).digest() for part in (*texts, inputs, system.encode()))).hexdigest()

