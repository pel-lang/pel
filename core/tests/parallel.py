import argparse
import io
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import queue
import subprocess
import sys
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import submission
import verification

SUITES = {
    "verification": (verification, verification.Verification),
    "submission": (submission, submission.Submission),
}
LONG = (
    "terms",
    "contracts",
    "redis",
    "store",
    "linked",
    "faults",
    "mutants",
    "examples",
)
REPLY = "pel-test "


def serve():
    ready = set()
    for line in sys.stdin:
        suite, name = line.split()
        case = SUITES[suite][1]
        text = io.StringIO()
        runner = unittest.TextTestRunner(text, verbosity=0)
        start = time.perf_counter()
        if suite not in ready:
            ready.add(suite)
            case.setUpClass()
        setup = time.perf_counter() - start
        result = runner.run(case(name))
        reply = {
            "ok": result.wasSuccessful(),
            "skipped": len(result.skipped),
            "seconds": time.perf_counter() - start - setup,
            "setup": setup,
            "text": text.getvalue(),
        }
        print(REPLY + json.dumps(reply), flush=True)
    for suite in ready:
        SUITES[suite][1].doClassCleanups()


def ask(worker, suite, name):
    try:
        worker.stdin.write(f"{suite} {name}\n")
        worker.stdin.flush()
    except BrokenPipeError:
        pass
    for line in worker.stdout:
        if line.startswith(REPLY):
            return json.loads(line[len(REPLY) :])
    return None


def drain(command, tests, report):
    worker = None
    while True:
        try:
            suite, name = tests.get_nowait()
        except queue.Empty:
            break
        if worker is None:
            worker = subprocess.Popen(
                command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
            )
        reply = ask(worker, suite, name)
        if reply is None:
            code = worker.wait()
            worker = None
            reply = dict(ok=False, skipped=0, seconds=0, setup=0)
            reply["text"] = f"the worker ended with status {code}\n"
        report(suite, name, reply)
    if worker is not None:
        worker.stdin.close()
        worker.stdout.read()
        worker.wait()


def rank(test):
    return next((i for i, word in enumerate(LONG) if word in test[1]), len(LONG))


def main():
    parser = argparse.ArgumentParser(description="Run the core suites in parallel.")
    parser.add_argument("suites", nargs="*", default=list(SUITES))
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--bin", type=Path, default=verification.BIN)
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    for module, _ in SUITES.values():
        module.BIN = args.bin.resolve()
    if args.worker:
        serve()
        return
    names = [
        (suite, name)
        for suite in args.suites
        for name in unittest.defaultTestLoader.getTestCaseNames(SUITES[suite][1])
    ]
    tests = queue.Queue()
    for test in sorted(names, key=rank):
        tests.put(test)
    command = [sys.executable, "-IB", __file__, "--worker"]
    command += ["--bin", str(args.bin.resolve())]
    failed, skipped, start = [], 0, time.perf_counter()

    def report(suite, name, reply):
        nonlocal skipped
        skipped += reply["skipped"]
        state = "ok" if reply["ok"] else "FAILED"
        print(f"{state:<6} {reply['seconds']:7.1f} s  {suite}.{name}", flush=True)
        if not reply["ok"]:
            failed.append(f"{suite}.{name}")
            print(reply["text"], flush=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        for lane in [
            pool.submit(drain, command, tests, report) for _ in range(args.jobs)
        ]:
            lane.result()
    total = time.perf_counter() - start
    print(f"{len(names)} tests, {len(failed)} failed, {skipped} skipped, {total:.0f} s")
    for name in failed:
        print("FAILED", name)
    sys.exit(bool(failed) or not names)


if __name__ == "__main__":
    main()
