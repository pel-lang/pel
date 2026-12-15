import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


checks = runpy.run_path(str(Path(__file__).with_name("invalidate.py")))
copy, require, sha = (checks[k] for k in ("copy_closure", "require", "sha"))


def run(checker, source, folder):
    body, count = copy(source, folder)
    name = body.name.removesuffix("_body.holproof")
    shared = folder / "common"
    shared.mkdir()
    local = folder / "base.holproof"
    model = shared / local.name
    local.rename(model)
    for uses in folder.glob("*.uses"):
        text = uses.read_text()
        uses.write_text(text.replace(str(local.with_suffix(".lib")), str(model.with_suffix(".lib"))))
    proc = subprocess.Popen([checker, "--edit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    rows = {}
    root = None
    base = [str(body), name]

    def request(fields):
        proc.stdin.write(json.dumps(fields) + "\n")
        proc.stdin.flush()
        return json.loads(proc.stdout.readline())

    def start(tag):
        require(request(["capture", *base, tag]) == "captured", "missing capture acknowledgement")

    def stage(tag):
        require(request(["stage", tag, "code"]) == "staged", "code replay was not staged")

    def check(label, tag, state=None, reason="", key=None):
        nonlocal root
        report = request(base if tag is None else ["finish", *(key or base), tag])
        require(label not in rows, "duplicate experiment")
        require(report["OK"] is (not reason), label + " " + str(report)[:260])
        if reason:
            require(reason in report["Error"], label + " " + report["Error"])
            rows[label] = dict(accepted=False, reason=reason)
            return
        if root is None:
            root = report["Evidence"]
        actual, size = checks["common"]["evidence"](body)
        captured = report.get("Captured", 0)
        require(root == actual == report["Evidence"] and size == count == report["Files"] and
                report["Proof"] == sha(body) and captured == state and
                (report["Hits"] == count or label == "initial"), f"{label} lost dependency identity, files {report['Files']}/{count}, hits {report['Hits']}, captured {captured}/{state}, closure {root == actual == report['Evidence']}, proof {report['Proof'] == sha(body)}")
        rows[label] = dict(accepted=True, files=count, captured=captured, evidence=actual)
        return report

    def corrupt(path, between):
        raw = path.read_bytes()
        stamp = path.stat()
        bad = raw.replace(b"pel-hol-3", b"pel-hol-0", 1)
        label = path.stem + ("_during" if between else "_before")
        require(raw != bad, "no proof header")
        if between:
            start(label)
        try:
            path.write_bytes(bad)
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            if not between:
                start(label)
            check(label, label, reason="unknown format")
        finally:
            path.write_bytes(raw)
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        start("back")
        check(label + "_restored", "back", 1)

    try:
        cold = subprocess.run([checker, "--edit"], input=json.dumps(base) + "\n", capture_output=True,
                              text=True, check=True, timeout=60)
        start("first")
        stage("first")
        require(check("initial", "first", 0) == json.loads(cold.stdout), "staging changed independent replay")
        start("staged")
        stage("staged")
        check("warm_stage", "staged", 1)
        start("first_stage")
        require("expired" in request(["stage", "other", "code"])["Error"], "stale stage accepted")
        check("stale_stage", "first_stage", reason="expired")
        start("invalid_kind")
        require("expired" in request(["stage", "invalid_kind", "../model"])["Error"], "invalid role")
        check("invalid_stage", "invalid_kind", reason="expired")
        start("two_stages")
        stage("two_stages")
        require("expired" in request(["stage", "two_stages", "code"])["Error"], "stage repeated")
        check("double_stage", "two_stages", reason="expired")
        start("ok")
        check("ok", "ok", 1)
        check("replay", "ok", reason="expired")
        start("one")
        check("id", "two", reason="expired")
        start("bad")
        check("name", "bad", reason="expired", key=[str(body), name + "_other"])
        check("consumed", "bad", reason="expired")
        start("previous")
        start("current")
        check("replacement", "current", 1)
        start("once")
        check("ordinary", None, 0)
        check("ordinary_consumes", "once", reason="expired")
        for proof in [model, body, folder / (name + "_face.holproof"), folder / (name + "_code.holproof")]:
            for between in (False, True):
                corrupt(proof, between)
        code = folder / (name + "_code.holproof")
        for proof in [model, code, body]:
            label = "staged_" + proof.stem
            raw, stamp = proof.read_bytes(), proof.stat()
            start(label)
            stage(label)
            try:
                proof.write_bytes(raw.replace(b"pel-hol-3", b"pel-hol-0", 1))
                os.utime(proof, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                check(label, label, reason="unknown format")
            finally:
                proof.write_bytes(raw)
                os.utime(proof, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            start("back")
            check(label + "_restored", "back", 1)
        code_edges = code.with_suffix(".uses")
        prior = code_edges.read_bytes()
        start("code_edges")
        stage("code_edges")
        try:
            code_edges.write_text(str(code.with_suffix(".lib")) + "\n")
            check("changed_code_edges", "code_edges", reason="cyclic")
        finally:
            code_edges.write_bytes(prior)
        imports = body.with_suffix(".uses")
        saved = imports.read_bytes()
        start("edges")
        try:
            imports.write_text(str(body.with_suffix(".lib")) + "\n")
            check("edges", "edges", reason="cyclic")
        finally:
            imports.write_bytes(saved)
        start("last")
        check("restored", "last", 1)
    finally:
        proc.stdin.close()
        status = proc.wait(timeout=15)
        proc.stdout.close()
    require(status == 0, "checker process exited")
    return dict(schema="pel-editor-capture-1", checker=sha(checker), body=sha(body), files=count,
                checks=rows, passed=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("output", type=Path)
    ap.add_argument("--checker", type=Path, required=True)
    ap.add_argument("--body", type=Path, required=True)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="pel capture ") as tmp:
        result = run(args.checker.resolve(), args.body.resolve(), Path(tmp).resolve())
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print("verified", len(result["checks"]), "capture requests")


if __name__ == "__main__":
    main()
