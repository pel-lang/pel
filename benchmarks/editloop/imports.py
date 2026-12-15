import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


worker = runpy.run_path(str(Path(__file__).with_name("worker.py")))
require, sha, send, exports = (worker["require"], worker["sha"], worker["worker_call"], worker["stages"]["outputs"])


def test(tool, body, work, pipeline=False):
    name = body.stem.removesuffix("_body")
    require(name and body.stem == name + "_body", "expected a function body")
    stats = work / "stats"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_FAST="1", PEL_STATS=str(stats), PEL_NO_DIAGNOSE="1")
    commands = {}
    fields = {}
    for part in ("code", "body"):
        unit = name + "_" + part
        paths = (body.parent / (unit + ".uses")).read_text().splitlines()
        require(Path(paths[0]).name == "base.lib", "the test needs a base library")
        fields[part] = paths
        commands[part] = ["--save", str(work / (unit + ".lib")), str(body.parent / (unit + ".thy")),
                          "--export", str(work / (unit + ".holproof"))]
    original = Path(fields["body"][0])
    require(str(original) == fields["code"][0], "different machine models")
    source = work / "models" if pipeline else work
    source.mkdir(exist_ok=True)
    base = source / "base.lib"
    raw = original.read_bytes()
    require(raw.startswith(b"reads v3 0\n"), "unknown base format")
    base.write_bytes(raw)
    stamp = base.stat()
    rows, old = {}, {}
    worker_args = [tool, "--worker"] + (["--pipeline"] if pipeline else [])
    with subprocess.Popen(worker_args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as proc:
        def start(limit, count, target=name):
            (ok, out, _), _, _ = send(proc, ["--prepare", target, str(limit)])
            require(ok and out == str(count), "unexpected number of preparations " + out)

        def run(label, part, hit=False, path=base, expect="", substitute=None):
            unit = name + "_" + part
            paths = [str(path), *fields[part][1:]]
            args = [arg for p in paths for arg in ("--use", p)] + commands[part]
            if substitute is not None:
                args[-3] = str(substitute)
            for ext in ("lib", "holproof"):
                (work / f"{unit}.{ext}").unlink(missing_ok=True)
            (ok, _, err), _, _ = send(proc, args)
            require(ok is (not expect), label + " " + err[-240:])
            if expect:
                require(expect in err and not (work / (unit + ".lib")).exists()
                        and not (work / (unit + ".holproof")).exists(), "incorrect rejection in " + label + " " + err[-200:])
                rows[label] = dict(rejected=expect)
                return
            stats_row = stats.read_text().splitlines()[-1]
            prepared = "[prepared imports] x1 " in stats_row
            proof = exports(work, unit)
            require(stats_row.startswith(str(work / (unit + ".lib"))) and hit is prepared
                    and old.setdefault(part, proof) == proof, "unexpected reuse or differing proof in " + label)
            rows[label] = dict(prepared=prepared, part=part, proof=proof)

        def automatic():
            run("initial", "code")
            run("body_after_code", "body", True)
            run("contract_only", "body", True)
            run("change_path", "body", path=original)
            run("original_path", "body", True, path=original)
            run("restore_path", "body")
            run("hit_again", "code", True)
            changed = raw.replace(b"define T ", b"define X ", 1)
            require(raw != changed, "no test declaration")
            base.write_bytes(changed)
            os.utime(base, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            run("same_size_time", "body", expect="missing or different")
            base.write_bytes(raw)
            run("reset_after_changed", "body")
            base.unlink()
            run("missing", "code", expect=str(base))
            base.write_bytes(raw)
            run("reset_after_missing", "body")
            base.write_bytes(raw.replace(b"reads v3 0\n", b"", 1))
            run("changed_summary", "body")
            base.write_bytes(raw)
            run("reverted_summary", "body")
            broken = work / "broken.thy"
            broken.write_text("theorem impossible: F proof assumption qed\n")
            run("false_code", "code", expect="impossible", substitute=broken)
            run("cancelled", "body")
            run("resumed", "body", True)

        def manual():
            start(2, 0)
            run("code", "code")
            run("body", "body")
            start(2, 2)
            run("parallel_code", "code", True)
            run("parallel_body", "body", True)
            run("consumed", "body")
            start(1, 1)
            run("ordinary_code", "code")
            run("prepared_body", "body", True)
            start(2, 2)
            start(0, 0)
            run("cancelled_code", "code")
            run("cancelled_body", "body")
            start(2, 0, name + "_other")
            run("different_target", "body")
            start(2, 2)
            run("changed_path", "body", path=original)
            run("unaffected", "code", True)
            run("copy", "body")
            start(2, 2)
            changed = raw.replace(b"define T ", b"define X ", 1)
            require(raw != changed, "no test declaration")
            base.write_bytes(changed)
            os.utime(base, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            run("same_size_time", "code", expect="missing or different")
            base.unlink()
            run("missing", "body", expect=str(base))
            base.write_bytes(raw)
            start(2, 2)
            run("restored_code", "code", True)
            run("restored_body", "body", True)
            start(1, 1)
            base.write_bytes(raw.replace(b"reads v3 0\n", b"", 1))
            run("changed_summary", "body")
            base.write_bytes(raw)
            start(1, 1)
            run("reverted_summary", "body")
            start(1, 1)
            broken = work / "broken.thy"
            broken.write_text("theorem impossible: F proof assumption qed\n")
            run("false", "body", expect="impossible", substitute=broken)
            start(1, 1)
            run("after_error", "body", True)
            start(2, 2)

        try:
            if pipeline:
                automatic()
            else:
                manual()
            proc.stdin.close()
            require(proc.wait(timeout=30) == 0, "failed to stop inactive preparations")
        finally:
            if proc.poll() is None:
                proc.kill()
    return dict(schema="pel-auto-imports-1" if pipeline else "pel-prepared-imports-1", checks=rows, tool=sha(tool), base=sha(original), passed=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--prover", type=Path, required=True)
    ap.add_argument("--body", type=Path, required=True)
    ap.add_argument("--pipeline", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="pel prepared imports ") as tmp:
        data = test(args.prover.resolve(), args.body.resolve(), Path(tmp).resolve(), args.pipeline)
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print("verified", len(data["checks"]), "import requests")


if __name__ == "__main__":
    main()
