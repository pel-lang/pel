import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


work = runpy.run_path(str(Path(__file__).with_name("workload.py")))
require, sha = work["require"], work["sha"]


def stage(source, folder):
    copied = set()

    def copy(path):
        if path.parent != source.parent:
            return path
        target = folder / path.name
        if path in copied:
            return target
        copied.add(path)
        require(not target.exists(), "overlapping local graph")
        shutil.copyfile(path, target)
        inputs = path.with_suffix(".uses")
        if inputs.exists():
            refs = [copy(Path(p).with_suffix(".holproof")) for p in inputs.read_text().splitlines()]
            target.with_suffix(".uses").write_text("".join(str(p.with_suffix(".lib")) + "\n" for p in refs))
        return target

    target = copy(source)
    identity = work["evidence"](source)
    require(identity == work["evidence"](target), "staging changed proof graph")
    return target, identity


def run(checker, first, second, folder):
    (a, x), (b, y) = stage(first, folder), stage(second, folder)
    expected = {a: x, b: y}
    rows = {}
    with subprocess.Popen([checker, "--edit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        def message(fields):
            proc.stdin.write(json.dumps(fields) + "\n")
            proc.stdin.flush()
            return json.loads(proc.stdout.readline())

        def query(label, body, *, cached=False, invalid=False, during=None):
            name = body.name.removesuffix("_body.holproof")
            fields = [str(body), name]
            require(label not in rows, "repeated case")
            if during:
                require(message(["capture", *fields, label]) == "captured", "capture failed")
                during()
                fields = ["finish", *fields, label]
            report = message(fields)
            if invalid:
                require(report["OK"] is False and report["Error"], label + " accepted invalid dependencies")
                rows[label] = dict(accepted=False)
                return
            digest, count = expected[body]
            require(report["OK"] is True and report["Evidence"] == digest and report["Files"] == count
                    and report["Name"] == name and report["Proof"] == sha(body), label + " wrong graph")
            require((report["Hits"] == count) == cached and (report["Replayed"] == 0) == cached,
                    label + " unexpected reuse")
            rows[label] = dict(accepted=True, files=count, hits=report["Hits"], evidence=digest, replayed=report["Replayed"])

        try:
            query("first", a)
            query("second", b)
            query("return", a, cached=True)
            for i, (body, other) in enumerate(((a, b), (b, a))):
                parts = [body, body.with_name(body.name.replace("_body.", "_code.")),
                         body.with_name(body.name.replace("_body.", "_face."))]
                for j, path in enumerate(parts):
                    tag = f"target_{i}_{j}"
                    raw, stamp = path.read_bytes(), path.stat()

                    def corrupt():
                        damaged = raw.replace(b"pel-hol-3", b"pel-hol-9", 1)
                        require(damaged != raw, "expected proof header")
                        path.write_bytes(damaged)
                        os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))

                    try:
                        query(tag + "_away", other, cached=True)
                        query(tag + "_during", body, invalid=True, during=corrupt)
                        query(tag + "_unrelated", other, cached=True)
                        query(tag + "_changed", body, invalid=True)
                        path.unlink()
                        query(tag + "_missing", body, invalid=True)
                    finally:
                        path.write_bytes(raw)
                        os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                    query(tag + "_restore", body, cached=True)
                links = body.with_suffix(".uses")
                original = links.read_bytes()
                try:
                    query(f"away_{i}", other, cached=True)
                    links.write_text(str(body.with_suffix(".lib")) + "\n")
                    query(f"cycle_{i}", body, invalid=True)
                    links.write_text("")
                    query(f"empty_{i}", body, invalid=True)
                finally:
                    links.write_bytes(original)
                query(f"recovered_{i}", body, cached=True)
            for i in range(34):
                query("active_" + str(i), a, cached=True)
            query("expired", b)
            query("renewed", b, cached=True)
            proc.stdin.close()
            require(proc.wait(timeout=30) == 0, "checker exited with an error")
        finally:
            if proc.poll() is None:
                proc.kill()
    return dict(schema="pel-check-return-1", passed=True, checker=sha(checker), rows=rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("bodies", type=Path, nargs=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        result = run(args.checker.resolve(), *(p.resolve() for p in args.bodies), Path(root))
    args.output.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    print("verified", len(result["rows"]), "target switches, expiration and invalidations")


if __name__ == "__main__":
    main()
