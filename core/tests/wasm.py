import argparse
import ctypes
import mmap
import random
import re
import sys
import threading
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from conditions import Reader, keep

HEAD, STACK, PAGES = 32, 4096, 3
MORE, DONE, HOST = 0, 1, 2


class Two(ctypes.Structure):
    _fields_ = [("a", ctypes.c_uint64), ("b", ctypes.c_uint64)]


class Words:
    def __init__(self, data):
        self.data, self.size = data, len(data)

    def __getitem__(self, at):
        return self.data[at] if 0 <= at < self.size else 0


def rules():
    text = "".join((Path(__file__).parent.parent / "examples" / f).read_text() for f in ("wasm.pel", "wasm_run.pel"))
    text = re.sub(r"\bfrom\b", "start", text)
    scope, caches = {}, []
    for name, value in re.findall(r"^const (\w+): usize = ([^;]+);", text, re.M):
        value = re.sub(r'^b"(.*)"$', lambda x: str(int.from_bytes(x[1].encode(), "little")), value)
        scope.setdefault(name, eval(value.replace("/", "//"), {}, scope))
    for whole in re.finditer(r"^spec fn (\w+)\((.*?)\) -> \w+ (\{[^\n]*\}|\{.*?\n\})$", text, re.M | re.S):
        names = [part.split(":")[0].strip() for part in whole[2].split(",")]
        exec(f"def {whole[1]}({', '.join(names)}):\n    return {Reader(whole[3]).block()}\n", scope)
        scope[whole[1]] = keep(scope[whole[1]])
        caches.append(scope[whole[1]])
    return scope, caches


class Machine:
    def __init__(self, lib, words):
        self.lib, self.kept = lib, []
        self.m = self.guarded(ctypes.c_uint64 * words)
        self.work = self.guarded(ctypes.c_uint64 * (1 << 14))
        self.stack = self.guarded(ctypes.c_uint64 * STACK)
        self.mem = self.guarded(ctypes.c_uint8 * (PAGES << 16))

    def guarded(self, kind):
        page, size = mmap.PAGESIZE, ctypes.sizeof(kind)
        long = (size + page - 1) // page * page
        room = mmap.mmap(-1, long + 2 * page)
        start = ctypes.addressof(ctypes.c_char.from_buffer(room))
        for at in (start, start + page + long):
            assert ctypes.CDLL(None).mprotect(ctypes.c_void_p(at), ctypes.c_size_t(page), 0) == 0
        self.kept.append(room)
        return kind.from_buffer(room, page + long - size)

    def call(self, name, *slices, last=()):
        args = []
        for x in slices:
            args += [ctypes.byref(x) if not isinstance(x, bytes) else x, ctypes.c_uint64(len(x))]
        got = getattr(self.lib, name)(*args, *map(ctypes.c_uint64, last))
        return got.a, got.b

    def load(self, text):
        return self.call("wasm_load", self.m, self.work, text)[0]

    def used(self):
        return Words(self.m[: max(self.m[1], HEAD)])


def run(options):
    lib = ctypes.CDLL(str(Path(options.library).resolve()))
    for name in ("load", "open", "find", "call", "run"):
        getattr(lib, f"wasm_{name}").restype = Two
    scope, caches = rules()
    rng = random.Random(options.seed)
    files = sorted(Path(options.modules).glob("*.wasm"))
    counts = {"modules": 0, "damaged": 0, "states": 0, "refused": 0, "accepted": 0, "other": 0}

    def holds(name, *views):
        for cache in caches:
            cache.cache_clear()
        return scope[name](*views)

    for path in files:
        text = path.read_bytes()
        machine = Machine(lib, 1 << 15)
        assert machine.load(text) == 0, path
        assert holds("module_safe", machine.used()), path
        counts["modules"] += 1
        for _ in range(4):
            other = bytearray(text)
            other[rng.randrange(8, len(text))] = rng.randrange(256)
            twin = Machine(lib, 1 << 15)
            if twin.load(bytes(other)) == 0:
                assert holds("module_safe", twin.used()), path
                counts["damaged"] += 1
        for _ in range(3):
            other = bytearray(text)
            for _ in range(rng.randrange(1, 5)):
                other[rng.randrange(8, len(text))] = rng.randrange(256)
            other = bytes(other[: rng.randrange(8, len(text) + 1)])
            done = machine.call("wasm_open", machine.m, machine.mem, other)[0] == 0
            assert holds("module_safe", machine.used()), path
            assert not done or holds("ready", machine.used(), Words(bytes(machine.mem))), path
            machine.call("wasm_find", machine.m, other, b"f")
            counts["other"] += 1
        assert machine.call("wasm_open", machine.m, machine.mem, text)[0] == 0, path
        assert holds("ready", machine.used(), Words(bytes(machine.mem))), path
        machine.call("wasm_call", machine.m, last=(machine.m[5] - 1,))
        for _ in range(6):
            state = machine.used(), Words(machine.stack[:]), Words(bytes(machine.mem))
            assert holds("machine_safe", *state), path
            counts["states"] += 1
            end = machine.call("wasm_run", machine.m, machine.stack, machine.mem, last=(rng.randrange(1, 300),))[0]
            if end != MORE:
                break
        code = range(machine.m[22], machine.m[1])
        for _ in range(6):
            at = rng.choice(code)
            before = machine.m[at]
            machine.m[at] ^= 1 << rng.randrange(64)
            good = holds("module_safe", machine.used())
            counts["accepted" if good else "refused"] += 1
            if good:
                machine.call("wasm_open", machine.m, machine.mem, text)
                machine.call("wasm_call", machine.m, last=(machine.m[5] - 1,))
                machine.call("wasm_run", machine.m, machine.stack, machine.mem, last=(5000,))
            machine.m[at] = before
    print(counts)
    assert counts["damaged"] and counts["states"] > counts["modules"] and counts["refused"]


def main():
    options = argparse.ArgumentParser()
    options.add_argument("library")
    options.add_argument("modules")
    options.add_argument("--seed", type=int, default=1)
    options = options.parse_args()
    sys.setrecursionlimit(200000)
    threading.stack_size(1 << 29)
    failed = []

    def work():
        try:
            run(options)
        except BaseException:
            failed.append(1)
            raise

    thread = threading.Thread(target=work)
    thread.start()
    thread.join()
    sys.exit(len(failed))


if __name__ == "__main__":
    main()
