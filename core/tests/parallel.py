import argparse
import contextlib
import io
import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import queue
import re
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import applications
import build_obligations
import command
import component_guards
import components
import contract_disclosure
import execution_alignment
import execution_arguments
import execution_budget
import execution_calls
import execution_event_calls
import execution_events
import execution_loans
import execution_local
import execution_process
import execution_replay
import execution_sharing
import execution_stack
import execution_tree
import execution_words
import header_names
import host_calls
import layout_replay
from paused import checked
import program_symbols
import projected_entries
import read_claims
import read_result
import retained
import shared
import squeeze
import stack_planning
import submission
import verification
import wc_bytes
import without_search
import switches
import verify

SUITES = {
    "applications": (applications, applications.Applications),
    "component_guards": (component_guards, component_guards.ComponentGuards),
    "components": (components, components.Components),
    "contract_disclosure": (contract_disclosure, contract_disclosure.ContractDisclosure),
    "execution_alignment": (execution_alignment, execution_alignment.ExecutionAlignment),
    "execution_arguments": (execution_arguments, execution_arguments.ExecutionArguments),
    "execution_budget": (execution_budget, execution_budget.ExecutionBudget),
    "execution_calls": (execution_calls, execution_calls.ExecutionCalls),
    "execution_event_calls": (execution_event_calls, execution_event_calls.EventCalls),
    "execution_events": (execution_events, execution_events.ExecutionEvents),
    "execution_loans": (execution_loans, execution_loans.ExecutionLoans),
    "execution_local": (execution_local, execution_local.LocalCalls),
    "execution_process": (execution_process, execution_process.ProgramEntry),
    "execution_replay": (execution_replay, execution_replay.ExecutionReplay),
    "execution_sharing": (execution_sharing, execution_sharing.ExecutionSharing),
    "execution_stack": (execution_stack, execution_stack.ExecutionStack),
    "execution_tree": (execution_tree, execution_tree.OrdinaryTree),
    "execution_words": (execution_words, execution_words.ExecutionWords),
    "layout_replay": (layout_replay, layout_replay.LayoutReplay),
    "projected_entries": (projected_entries, projected_entries.ProjectedEntries),
    "program_symbols": (program_symbols, program_symbols.ProgramSymbols),
    "read_result": (read_result, read_result.ReadResult),
    "squeeze": (squeeze, squeeze.Squeeze),
    "without_search": (without_search, without_search.WithoutSearch),
    "read_claims": (read_claims, read_claims.ReadClaims),
    "retained": (retained, retained.Retained),
    "header_names": (header_names, header_names.HeaderNames),
    "host_calls": (host_calls, host_calls.HostCalls),
    "verification": (verification, verification.Verification),
    "wc_bytes": (wc_bytes, wc_bytes.ByteCount),
    "wc_bytes_process": (wc_bytes, wc_bytes.ByteCountProcess),
    "stack_planning": (stack_planning, stack_planning.StackPlanning),
    "submission": (submission, submission.Submission),
    "command": (command, command.Command),
    "build_obligations": (build_obligations, build_obligations.BuildObligations),
}
HOSTED = Path(__file__).with_name("hosted.json")
NEW = 60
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
        before = shared.waited
        shared.proved.clear()
        shared.older.clear()
        result = runner.run(case(name))
        idle = shared.waited - before
        reply = {
            "ok": result.wasSuccessful(),
            "skipped": [reason for _, reason in result.skipped],
            "seconds": time.perf_counter() - start - setup - idle,
            "setup": setup,
            "text": text.getvalue(),
            "proved": shared.proved,
            "older": shared.older,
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


def allowed():
    """Asks the command in PEL_BEFORE before each test. It may wait; if it fails, no further test starts."""
    command = os.environ.get("PEL_BEFORE")
    return not command or subprocess.run(command, shell=True, stdin=subprocess.DEVNULL).returncode == 0


def drain(command, tests, report):
    worker = None
    while tests.qsize() and allowed():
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
            reply = dict(ok=False, skipped=[], seconds=0, setup=0)
            reply["text"] = f"the worker ended with status {code}\n"
        report(suite, name, reply)
    if worker is not None:
        worker.stdin.close()
        worker.stdout.read()
        worker.wait()


def divide(names, times, part, count):
    def seconds(test):
        return times.get(".".join(test), NEW)

    loads, mine = [0] * count, []
    for test in sorted(names, key=lambda test: (-seconds(test), test)):
        lane = loads.index(min(loads))
        loads[lane] += seconds(test)
        if lane == part:
            mine.append(test)
    return mine


def learn(logs):
    times = {}
    for log in logs:
        found = re.findall(r"\bok +([\d.]+) s  (\w+\.test_\w+)", log.read_text())
        times |= {name: round(float(seconds)) for seconds, name in found}
    HOSTED.write_text(json.dumps(times, indent=1, sort_keys=True) + "\n")


def last_times(record):
    try:
        return json.loads(record.read_text())
    except (OSError, ValueError):
        return {}


def keep_times(record, times):
    try:
        record.parent.mkdir(parents=True, exist_ok=True)
        made = record.with_suffix(f".{os.getpid()}")
        made.write_text(
            json.dumps(last_times(record) | times, indent=1, sort_keys=True)
        )
        made.replace(record)
    except OSError as e:
        print("the times are not kept:", e)


def half(text):
    part, count = map(int, text.split("/"))
    if not 1 <= part <= count:
        raise ValueError(text)
    return part - 1, count


def main():
    parser = argparse.ArgumentParser(description="Run the core suites in parallel.")
    parser.add_argument("suites", nargs="*", default=list(SUITES))
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--bin", type=Path, default=verification.BIN)
    parser.add_argument("--resume", action="store_true", help="run only paused tests")
    parser.add_argument("--part", type=half, default=(0, 1), help="such as 1/2")
    parser.add_argument(
        "--learn",
        nargs="+",
        type=Path,
        metavar="LOG",
        help="write hosted.json from the logs of the hosted jobs",
    )
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.learn:
        learn(args.learn)
        return
    for module, case in SUITES.values():
        module.BIN = args.bin.resolve()
        case.resume = args.resume
    if args.worker:
        serve()
        return
    switches.begin(args.bin.resolve(), verify.shared_cache())
    names = [
        (suite, name)
        for suite in args.suites
        for name in unittest.defaultTestLoader.getTestCaseNames(SUITES[suite][1])
    ]
    waiting = checked(
        (suite, name)
        for suite, (_, case) in SUITES.items()
        for name in unittest.defaultTestLoader.getTestCaseNames(case)
    )
    held = {name.split("/")[0] if args.resume else name for name in waiting}
    names = [test for test in names if (".".join(test) in held) == args.resume]
    hosted = json.loads(HOSTED.read_text())
    names = divide(names, hosted, *args.part)
    cache = verify.shared_cache()
    record = cache / "times.json" if cache else None
    known = hosted | (last_times(record) if record else {})
    names.sort(key=lambda test: -known.get(".".join(test), float("inf")))
    tests = queue.Queue()
    for test in names:
        tests.put(test)
    command = [sys.executable, "-IB", __file__, "--worker"]
    command += ["--bin", str(args.bin.resolve())]
    command += ["--resume"] * args.resume
    failed, skipped, times, start = [], 0, {}, time.perf_counter()
    older = []

    def report(suite, name, reply):
        nonlocal skipped
        skipped += len(reply["skipped"])
        older.extend(reply.get("older", ()))
        why = "; ".join(reply["skipped"])
        state = "FAILED" if not reply["ok"] else "skipped" if why else "ok"
        end = f" - {why}" if why else ""
        print(f"{state:<7} {reply['seconds']:6.1f} s  {suite}.{name}{end}", flush=True)
        for key in reply.get("proved", ()):
            print(f"       proved the shared source {key}: {name}", flush=True)
        if reply["ok"] and not reply["skipped"]:
            times[f"{suite}.{name}"] = round(reply["seconds"], 1)
        if not reply["ok"]:
            failed.append(f"{suite}.{name}")
            print(reply["text"], flush=True)

    given = os.environ.get("PEL_SHARED")
    if given:
        print(f"{len(os.listdir(given))} proofs of sources are given, each for one compiler and prover")
    room = contextlib.nullcontext(given) if given else tempfile.TemporaryDirectory()
    with room as folder, ThreadPoolExecutor(args.jobs) as pool:
        os.environ["PEL_SHARED"] = folder
        for lane in [
            pool.submit(drain, command, tests, report) for _ in range(args.jobs)
        ]:
            lane.result()
    total = time.perf_counter() - start
    if record:
        keep_times(record, times)
    left = tests.qsize()
    print(f"{len(names)} tests, {len(failed)} failed, {skipped} skipped, {total:.0f} s")
    if left:
        print(f"STOPPED by PEL_BEFORE: {left} tests did not run")
    print(switches.line(args.bin.resolve(), "allowed" if cache else "off"))
    print(f"{len(waiting)} paused")
    for name, reason in waiting.items():
        print("paused", name, "-", reason)
    for line in older:
        print(line)
    for name in failed:
        print("FAILED", name)
    sys.exit(bool(failed) or bool(left) or not names and not args.resume)


if __name__ == "__main__":
    main()
