import argparse
import json
import math
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile
import time
import uuid


def failures(root, build_id):
    for path in sorted((root / "build").glob("*.link.json")):
        try:
            with path.open() as f:
                header = f.readline()
                if build_id not in header or '"proved": false' not in header:
                    continue
                obj = json.loads(header + f.read())
            if obj["schema"] != "pel-link-1" or obj["build_id"] != build_id or obj["proved"]:
                continue
            for row in obj["labels"]:
                if row["status"] in ("failed", "unfinished", "stale", "admitted"):
                    yield dict(function=obj["function"], label=row["label"], hash=row["hash"],
                               status=row["status"], source=row["source"], details=str(path))
        except (OSError, ValueError, KeyError):
            continue


def stop(child):
    try:
        os.killpg(child.pid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError):
        if child.poll() is None:
            child.terminate()
    try:
        child.wait(timeout=1)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            child.kill()
        child.wait()


def build(pel, args, tmp, result):
    control = tmp / "decision"
    env = dict(os.environ, PEL_BUILD_ID=result["build_id"], PEL_BUILD_CONTROL=str(control))
    memory = None
    if args.memory_mb:
        memory = runpy.run_path(str(Path(__file__).with_name("guard.py")))["family_mb"]
    interrupted = []
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, lambda s, _: interrupted.append(s))
    deadline = time.monotonic() + args.timeout if args.timeout else None
    with (tmp / "output").open("w+b") as log:
        child = subprocess.Popen([pel, "build", args.project], env=env, start_new_session=True,
                                 stdout=log if args.json else None, stderr=log if args.json else None)
        try:
            while child.poll() is None:
                reason = None
                if interrupted:
                    reason = ("interrupted", f"received signal {interrupted[0]}")
                elif deadline and time.monotonic() >= deadline:
                    reason = ("timeout", f"build exceeded {args.timeout:g} seconds")
                elif memory:
                    peak = result["peak_process_mib"] = max(result.get("peak_process_mib", 0), memory(child.pid))
                    if peak > args.memory_mb:
                        reason = ("memory", f"observed {peak} MiB, limit {args.memory_mb} MiB per process")
                if reason:
                    try:
                        control.touch(exist_ok=False)
                    except FileExistsError:
                        child.wait()
                        break
                    stop(child)
                    return reason
                wait = 0.1 if deadline is None else max(0, min(0.1, deadline - time.monotonic()))
                try:
                    child.wait(timeout=wait)
                except subprocess.TimeoutExpired:
                    pass
        finally:
            if child.poll() is None:
                stop(child)
        if child.returncode:
            if not args.json:
                return "build", ""
            log.seek(max(0, log.tell() - 16384))
            text = log.read().decode(errors="replace").strip()
            goals = result["failed_goals"] = list(failures(args.project, result["build_id"]))
            kind = "proof" if goals else "build"
            if "cannot lock project build directory" in text:
                kind = "busy"
            if any(issue in text for issue in ("contracts differ from", "proved facts are worse than",
                                               "PEL_APPROVED is set and there is no", "approved.text does not agree",
                                               "approved.text has entries missing")):
                kind = "approval"
            start = text.find("error: ")
            return kind, text[start:] if start >= 0 else text or f"build returned {child.returncode}"
    if args.json:
        report = subprocess.run([pel, "report", args.project, "--json"], capture_output=True)
        if report.returncode:
            return "receipt", report.stderr.decode(errors="replace").strip()
        data = json.loads(report.stdout)
        if data.get("build_id") != result["build_id"]:
            return "receipt", "the project was rebuilt before the receipt could be read"
        result["report"] = data
    return None


def main():
    parser = argparse.ArgumentParser(prog="pel build", allow_abbrev=False)
    parser.add_argument("project", type=Path)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--memory-mb", type=int)
    args = parser.parse_args(sys.argv[2:])
    if args.timeout is not None and (not math.isfinite(args.timeout) or args.timeout <= 0):
        parser.error("--timeout needs a positive duration in seconds")
    if args.memory_mb is not None and args.memory_mb <= 0:
        parser.error("--memory-mb needs a positive number of MiB")
    result = dict(schema="pel-build-1", build_id=uuid.uuid4().hex, report=None, failed_goals=[], error=None)
    started = time.monotonic()
    try:
        with tempfile.TemporaryDirectory(prefix="pel-build-") as tmp:
            error = build(sys.argv[1], args, Path(tmp), result)
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        error = ("tool", str(e))
    result.update(ok=error is None, elapsed_ms=round((time.monotonic() - started) * 1000))
    if error:
        kind, message = error
        result["error"] = dict(kind=kind, message=message)
        if not args.json and message:
            print(f"error: {message}", file=sys.stderr)
    if args.json:
        print(json.dumps(result, indent=2))
    if error:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
