import fcntl
import fnmatch
import os
from pathlib import Path
import time
import unittest

waited = 0.0
proved = []
older = []


def once(key, work, wait=True):
    global waited
    folder = os.environ.get("PEL_SHARED")
    if not folder:
        work()
        return True
    done = Path(folder) / key
    with open(done.with_suffix(".lock"), "a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            if not wait:
                return False
            start = time.perf_counter()
            fcntl.flock(lock, fcntl.LOCK_EX)
            waited += time.perf_counter() - start
        if not done.exists():
            work()
            done.touch()
            proved.append(key[:12])
    return True


def choose(parser, case, patterns):
    names = unittest.TestLoader().getTestCaseNames(case)
    full = [f"{case.__module__}.{case.__qualname__}.{name}" for name in names]
    patterns = [f"*{p}" if "*" in p else f"*{p}*" for p in patterns]
    empty = [p for p in patterns if not fnmatch.filter(full, p)]
    if empty:
        parser.error("no test matches -k " + ", ".join(p.strip("*") for p in empty))
    return [word for p in patterns for word in ("-k", p)]


class parts:
    def __init__(self, *rows, key=0):
        self.groups = {}
        for row in rows:
            name = row[key]
            name = name.decode() if isinstance(name, bytes) else name
            self.groups.setdefault(name, []).append(row)

    def __call__(self, method):
        self.method = method
        return self

    def __set_name__(self, owner, name):
        delattr(owner, name)
        for label, rows in self.groups.items():
            part = f"{name.removesuffix('_faults')}_{label}_faults"
            if hasattr(owner, part):
                raise ValueError(f"{part} exists twice")

            def run(case, method=self.method, rows=tuple(rows)):
                method(case, rows)

            run.__name__ = part
            setattr(owner, part, run)
