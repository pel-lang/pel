import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile


common = runpy.run_path(str(Path(__file__).with_name("workload.py")))
require, sha = common["require"], common["sha"]


def copy_closure(source, where):
    seen = {}

    def copy(proof):
        if proof in seen:
            return seen[proof]
        dst = where / proof.name
        require(not dst.exists(), f"two dependencies named {proof.name}")
        seen[proof] = dst
        shutil.copyfile(proof, dst)
        uses = proof.with_suffix(".uses")
        if not uses.is_file():
            require(proof.name == "base.holproof", "missing imports")
        else:
            libs = uses.read_text().splitlines()
            targets = [copy(Path(lib).with_suffix(".holproof")) for lib in libs]
            dst.with_suffix(".uses").write_text("".join(str(p.with_suffix(".lib")) + "\n" for p in targets))
        return dst

    body = copy(source)
    return body, len(seen)


def run(checker, source, where):
    body, count = copy_closure(source, where)
    name = body.name.removesuffix("_body.holproof")
    proc = subprocess.Popen([checker, "--edit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    rows = {}
    initial = None

    def check(label, expected, mutate=None, expected_hits=None, reason=None):
        nonlocal initial
        raw = json.dumps([str(body), name]) if mutate is None else mutate
        proc.stdin.write(raw + "\n")
        proc.stdin.flush()
        report = json.loads(proc.stdout.readline())
        require(report["OK"] is expected, f"{label}: unexpected result {str(report)[:360]}")
        hits = report["Hits"]
        rows[label] = dict(accepted=expected, hits=hits, files=report["Files"], replayed=report["Replayed"])
        if not expected:
            detail = report["Error"]
            require(detail and (not reason or reason in detail), f"{label}: unexpected rejection {detail}")
            return
        require(report["Proof"] == sha(body) and report["Files"] == count and
                0 <= hits <= count and (hits == count) == (report["Replayed"] == 0),
                f"{label}: incomplete verification")
        root, seen = common["evidence"](body)
        require(report["Evidence"] == root and seen == count and
                report["Face"] == sha(where / (name + "_face.holproof")) and
                report["Machine"] == sha(where / (name + "_code.holproof")), "wrong evidence binding")
        rows[label]["evidence"] = root
        if label in {"order", "changed_code", "transitive_face"}:
            require(root != rows["initial"]["evidence"], f"{label} did not change the evidence")
        elif label != "initial":
            require(root == rows["initial"]["evidence"], "restoration did not recover original evidence")
        if expected_hits is not None:
            require(hits == expected_hits, f"{label}: hits {hits}, expected {expected_hits}")
        comparable = {k: report[k] for k in ("Name", "Code", "Bytes", "Contract", "Steps", "Axioms", "Calls", "LocalStack")}
        if initial is None:
            initial = comparable
        require(initial == comparable, "replayed statement differs")

    def change(label, file, new, ok=False, hits=None, reason=None):
        data = file.read_bytes()
        require(data != new, f"{label}: mutation has no effect")
        stamp = file.stat()
        try:
            if new is None:
                file.unlink()
            else:
                file.write_bytes(new)
                os.utime(file, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            check(label, ok, expected_hits=hits, reason=reason)
        finally:
            file.write_bytes(data)
            os.utime(file, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        check(label + "_restore", True, expected_hits=count)

    try:
        check("initial", True, expected_hits=0)
        check("unchanged", True, expected_hits=count)
        check("syntax", False, "{", reason="expected [path,function]")
        check("name", False, json.dumps([str(body), name + "x"]), reason="path to a function body")
        check("after_invalid_request", True, expected_hits=count)
        imports = body.with_suffix(".uses")
        libs = imports.read_text().splitlines()
        require(len(libs) > 2, "expected a graph of imports")
        change("missing_imports", imports, None)
        change("cycle", imports, (str(body.with_suffix(".lib")) + "\n").encode(), reason="cyclic")
        change("relative", imports, b"bad.lib\n", reason="malformed")
        new = [libs[1], libs[0], *libs[2:]]
        change("order", imports, ("\n".join(new) + "\n").encode(), True, count - 1)
        code = next(Path(p).with_suffix(".holproof") for p in libs
                    if Path(p).stem in {name + "_code", name + "_draft"})
        remaining = [p for p in libs if p != str(code.with_suffix(".lib"))]
        change("removed_code", imports, ("\n".join(remaining) + "\n").encode())
        change("missing_body", body, None)
        change("truncated_code", code, code.read_bytes()[:-1])
        change("corrupt_body", body, body.read_bytes().replace(b"pel-hol-3", b"pel-hol-0", 1))
        change("changed_code", code, code.read_bytes().replace(b"begin\n", b"begin \n", 1), True, count - 2)
        face = where / (name + "_face.holproof")
        change("missing_face", face, None)
        change("transitive_face", face, face.read_bytes().replace(b"begin\n", b"begin \n", 1), True)
        require(rows["transitive_face"]["hits"] <= count - 3, "did not invalidate the transitive users")
        base = where / "base.holproof"
        change("model_same_size_time", base, base.read_bytes().replace(b"pel-hol-3", b"pel-hol-0", 1))
        for part, path, first, second in [("contract", body, "contract", "bytes"),
                                         ("installed", code, "installed", "sized")]:
            labels = [("lemma pel_" + name + "_" + item + " ").encode() for item in (first, second)]
            data = path.read_bytes()
            require(all(data.count(label) == 1 for label in labels), "missing expected closed lemma")
            pattern = b"|".join(map(re.escape, labels))
            swapped = re.sub(pattern, lambda m: labels[1 - labels.index(m[0])], data)
            change("wrong_" + part, path, swapped, reason="expected" if part == "installed" else "unexpected")
        change("body_newline", body, body.read_bytes() + b"\n")
        check("restored", True, expected_hits=count)
    finally:
        proc.stdin.close()
        status = proc.wait(timeout=15)
        proc.stdout.close()
    require(status == 0, "editor checker stopped after a bad input")
    return dict(schema="pel-editor-invalidation-2", checker=sha(checker), body=sha(body), files=count,
                checks=rows, passed=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--body", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="pel edit imports ") as tmp:
        data = run(args.checker.resolve(), args.body.resolve(), Path(tmp).resolve())
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Checked {len(data['checks'])} requests for {data['files']} files")


if __name__ == "__main__":
    main()
