import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import resource
import runpy
from statistics import median
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve()
MEASURE = ROOT / "hol/measure.py"
R = runpy.run_path(str(MEASURE))
W = runpy.run_path(str(ROOT / "hol/benchwork.py"))
SHAPES = {"single": (), "children": ((), (), (), ()), "nested": (((), ()), (((),),), ())}


def check(ok, why):
    if not ok:
        raise ValueError(why)


@contextmanager
def processes(shape, new_session):
    command = [sys.executable, "-I", "-B", HERE, "--child", json.dumps(shape)]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, start_new_session=new_session) as p:
        try:
            family = json.loads(p.stdout.readline())
            check(p.pid == family[0], "wrong child")
            yield family
        finally:
            p.communicate(input=b"x", timeout=20)
            check(p.returncode == 0, "child failed")


def branch(shape):
    from contextlib import ExitStack
    with ExitStack() as stack:
        pages = bytearray(b"x" * (4 << 20))
        members = [os.getpid()]
        for i, node in enumerate(shape):
            members.extend(stack.enter_context(processes(node, bool(node) or i == 1)))
        print(json.dumps(members), flush=True)
        sys.stdin.buffer.read(1)
        check(pages[0] == pages[-1], "unstable pages")


def cpu():
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time() + children.ru_utime + children.ru_stime


def table(pid):
    rows = R["guard"]["process_table"]()
    group = {pid}
    while True:
        more = {n for n, parent, pgid, _ in rows if pgid == pid or parent in group}
        if more <= group:
            return {n: size for n, _, _, size in rows if n in group}
        group |= more


def reading(sample, family):
    start = time.perf_counter()
    before = cpu()
    values = sample(family[0])
    cost = cpu() - before
    elapsed = time.perf_counter() - start
    check(set(values) == set(family), "incomplete family")
    sizes = [values[pid] for pid in family]
    check(min(sizes) > 4096, "missing resident memory")
    return dict(wall_us=round(elapsed * 1e6, 3), cpu_us=round(cost * 1e6, 3), rss_kib=sizes)


def compare(sample, family, count):
    series = {"table": table}
    if sample is not None:
        series["direct"] = sample
    for fn in series.values():
        reading(fn, family)
    rows = []
    for i in range(count):
        order = list(series) if i % 2 == 0 else list(reversed(series))
        rows.append({lane: reading(series[lane], family) for lane in order})
    return dict(members=len(family), summary=summarize(rows, series), trials=rows)


def sources():
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (HERE, MEASURE, ROOT / "hol/guard.py")}


def members(shape):
    return 1 + sum(members(node) for node in shape)


def summarize(rows, lanes):
    stats = {k: {m: median(row[k][m] for row in rows) for m in ("wall_us", "cpu_us")} for k in lanes}
    for lane, item in stats.items():
        item["rss_kib"] = median(sum(row[lane]["rss_kib"]) for row in rows)
    return stats


def validate(result, *, retained=False):
    count = result["count"]
    check(result["schema"] == "pel-sampling-1" and result["passed"] is True and type(count) is int
          and 4 <= count <= 256 and not count % 2 and type(result["baseline"]) is bool, "invalid sampling run")
    lanes = ("table",) if result["baseline"] else ("table", "direct")
    check(result["shapes"].keys() == SHAPES.keys(), "incomplete process trees")
    if retained:
        check(len(lanes) == 2 and count >= 24 and "idle" in result, "incomplete controlled run")
        check(result["sources"] == sources(), "different sampler or harness")
    if "idle" in result:
        runpy.run_path(str(ROOT / "hol/runbudget.py"))["check_pauses"](result["idle"], SHAPES)
    for name, shape in SHAPES.items():
        data = result["shapes"][name]
        rows, n = data["trials"], members(shape)
        check(len(rows) == count and data["members"] == n, "wrong trial or process count")
        for i, row in enumerate(rows):
            check(tuple(row) == (lanes if i % 2 == 0 else lanes[::-1]), "different sampling order")
            for reading in row.values():
                check(all(type(reading[key]) in (float, int) and 0 < reading[key] < float("inf")
                          for key in ("wall_us", "cpu_us")), "invalid sample duration")
                sizes = reading["rss_kib"]
                check(len(sizes) == n and all(type(x) is int and x > 4096 for x in sizes), "incomplete sizes")
        check(data["summary"] == summarize(rows, lanes), "different summary")
        if retained:
            for i in range(n):
                values = [median(row[lane]["rss_kib"][i] for row in rows) for lane in lanes]
                check(values[0] == values[1], "different median resident memory")


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--child":
        return branch(json.loads(sys.argv[2]))
    parser = argparse.ArgumentParser(description="Compare resident-memory sampling on fixed process trees.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--count", type=int, default=24)
    parser.add_argument("--baseline", action="store_true")
    args, idle = W["options"](parser)
    check(4 <= args.count <= 256 and args.count % 2 == 0, "invalid count")
    check(sys.platform == "darwin", "requires Darwin")
    sample = None if args.baseline else R["darwin_family"]
    result = dict(schema="pel-sampling-1", count=args.count, baseline=args.baseline, shapes={},
                  sources=sources())
    for name, shape in SHAPES.items():
        idle.before(name)
        with processes(shape, True) as family:
            data = result["shapes"][name] = compare(sample, family, args.count)
        print(name, data["summary"], flush=True)
    idle.record(result)
    result["passed"] = True
    validate(result)
    with args.output.open("x") as f:
        json.dump(result, f, indent=2, allow_nan=False)
        f.write("\n")


if __name__ == "__main__":
    main()
