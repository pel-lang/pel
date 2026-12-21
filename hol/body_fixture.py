from functools import lru_cache
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
transfer = runpy.run_path(str(HERE / "runbudget.py"))["transfer"]
analyze = runpy.run_path(str(HERE.parent / "benchmarks/native/machine.py"))["analyze"]


@lru_cache(maxsize=1)
def words():
    return json.loads((HERE / "fixtures/bodies.json").read_bytes())


def body(digest):
    table = {}
    for raw in words()[digest].split():
        pc = 4 * len(table)
        word = int(raw, 16)
        op, delta = transfer(word)
        target = f"0x{pc + delta:x}" if delta is not None else ""
        table[pc] = (word.to_bytes(4, "little"), op or ".inst", target)
    fn, lines = analyze(table, {}, 0, 4 * len(table))
    if fn["sha256"] != digest:
        raise ValueError("function bytes differ from the verified body")
    return fn, lines
