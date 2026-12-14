from contextlib import contextmanager
import os
from pathlib import Path
import runpy
import shutil
import stat
import tempfile


def options(parser):
    bench = runpy.run_path(str(Path(__file__).with_name("runbench.py")))
    bench["idle_arg"](parser)
    args = parser.parse_args()
    if args.wait_idle < 0:
        parser.error("use a nonnegative wait time")
    return args, bench["Idle"](args.wait_idle)


def check_output(name, output, result, limit):
    stats = result["scratch"]
    actual = inventory(output)
    report = output / "result.json"
    if not (all(type(v) is int and v >= 0 for v in stats.values())
            and 0 < stats["distinct_files"] <= stats["files"]
            and 0 < stats["distinct_bytes"] <= stats["apparent_bytes"]
            and stats["retained_files"] + 1 == actual["files"]
            and stats["retained_bytes"] + report.stat().st_size == actual["apparent_bytes"]
            and stats["retained_bytes"] < stats["distinct_bytes"]
            and not any(output.glob("scratch-*.noindex"))):
        raise ValueError(f"incomplete scratch cleanup in {name}")
    if not limit:
        if "idle" in result:
            raise ValueError(f"unexpected CPU checks in {name}")
        return
    if name == "devloop":
        stages = [f"trial-{i}/{key}" for i, trial in enumerate(result["trials"], 1) for key in trial]
    elif name == "scale":
        stages = list(result["measurements"])
    elif name == "toolbench":
        stages = [f"trial-{i}-{p}/{key}" for p, trials in enumerate(result["trials"].values(), 1)
                  for i, trial in enumerate(trials, 1) for key in trial]
    elif name == "editcheck":
        stages = [f"{fixture}/{key}" for fixture, trial in result["trials"].items() for key in trial["phases"]]
    else:
        raise ValueError(f"unknown benchmark {name}")
    if not stages or result.get("idle", {}).get("limit") != limit:
        raise ValueError(f"missing CPU checks in {name}")
    budget = runpy.run_path(str(Path(__file__).with_name("runbudget.py")))
    budget["check_pauses"](result["idle"], stages)


def artifacts(path):
    with os.scandir(path) as entries:
        for entry in entries:
            info = entry.stat(follow_symlinks=False)
            if stat.S_ISDIR(info.st_mode):
                yield from artifacts(entry.path)
            elif stat.S_ISREG(info.st_mode):
                yield Path(entry.path), info


def inventory(root, keep=None):
    count = total = allocated = distinct = saved = saved_bytes = 0
    seen = set()
    for path, info in artifacts(root):
        count += 1
        total += info.st_size
        key = info.st_dev, info.st_ino
        if key not in seen:
            seen.add(key)
            distinct += info.st_size
            allocated += info.st_blocks * 512
        if keep is not None and path.suffix in {".log", ".tsv"} and not path.name.endswith(".labels.tsv"):
            target = keep / path.relative_to(root)
            target.parent.mkdir(parents=True, exist_ok=True)
            with path.open("rb") as source, target.open("xb") as dest:
                shutil.copyfileobj(source, dest)
            saved += 1
            saved_bytes += info.st_size
    return dict(files=count, distinct_files=len(seen), apparent_bytes=total, distinct_bytes=distinct,
                allocated_bytes=allocated, retained_files=count if keep is None else saved,
                retained_bytes=distinct if keep is None else saved_bytes)


@contextmanager
def workspace(output, record, compact):
    if not compact:
        yield output
        return
    with tempfile.TemporaryDirectory(dir=output, prefix="scratch-", suffix=".noindex") as tmp:
        root = Path(tmp)
        try:
            yield root
        finally:
            record["scratch"] = inventory(root, output)
