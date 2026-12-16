import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ops = runpy.run_path(str(HERE / "operand_faults.py"))
Run, base, require, scratch, different = (ops[k] for k in ("Run", "base", "require", "scratch", "different"))
FIELDS = ("Code", "Contract", "Face", "Machine", "Calls", "Axioms", "Bytes", "LocalStack")
FAULTS = ("holproof", "uses", "lib", "seal")
MODES = {"parallel": {}, "clean": {}, "serial": {"PEL_EDIT_OVERLAP": "0"}, "one": {"PEL_JOBS": "1"}}


def check(test, name, tools, result):
    target, key = "args", "args.pel"
    source = test.files[key]
    initial = test.check("initial", target)
    build = test.proof.parent
    body = build / "args_body.uses"
    leaf, install = (build / ("args_" + p + ".lib") for p in ("operand", "code"))
    seen = set()

    def step(label, n, expected=True):
        updated = different["change"](target, source.decode(), n).encode()
        receipt = test.check(label, target, {key: updated})
        require(receipt["Code"] not in seen and receipt["Machine"] != initial["Machine"], "machine code was reused")
        seen.add(receipt["Code"])
        paths = [Path(p) for p in body.read_text().splitlines()]
        loading = build / "args_loading.lib"
        paths_code = [Path(p) for p in install.with_suffix(".uses").read_text().splitlines()]
        require((loading in paths) == (loading in paths_code), "unmatched loading proof")
        test.rows[label]["loading"] = loading in paths
        active = expected and name in ("parallel", "clean")
        require((leaf in paths) == active and install in paths, f"unexpected dependency graph for {name}/{label}")
        if active:
            require(str(install) not in leaf.with_suffix(".uses").read_text().splitlines(), "operand proof used unconfirmed code")
            tests = leaf.with_suffix(".thy").read_text()
            require("pelimm" not in tests and "pel_args_operand_tri:" in tests, "expected the proposed instructions")
            test.rows[label]["operand"] = base["sha"](leaf.with_suffix(".holproof"))
        return receipt

    step("first", 30)
    test.check("repeat", target, reuse=True)
    if name == "parallel":
        proc = subprocess.run([sys.executable, "-I", "-B", HERE.parents[1] / "hol/checkall.py",
                               "--jobs", "1", "--go", tools / "pel-check", "--py", "all",
                               "--log", test.work / "replay", build], capture_output=True, timeout=180)
        require(proc.returncode == 0, f"independent replay failed: {proc.stdout[-800:]} {proc.stderr[-440:]}")
        result["independent"] = proc.stdout.decode().splitlines()[-1]
    for i, ext in enumerate(FAULTS):
        for j, lib in enumerate((install, leaf)):
            if name == "parallel":
                ops["damage"](lib.with_suffix("." + ext), j != i % 2)
            step(("machine-" if j == 0 else "operand-") + ext, 31 + 2*i + j)
    external = leaf.with_suffix(".given")
    external.write_bytes(b"external")
    step("supplied", 42, False)
    require(external.read_bytes() == b"external", "overwrote a supplied proof")
    external.unlink()
    step("resumed", 43)
    broken = ops["change"](source, b"    let p =", b"    assert 1 == 0;\n    let p =")
    test.check("invalid", target, {key: broken}, reject="could not prove that args meets its contract")
    old = test.check("restored", target, {key: source})
    require(all(initial[k] == old[k] for k in FIELDS), "restoration changed the contract or bytes")
    test.check("unchanged", target, reuse=True)


def assess(result):
    require(result["schema"] == "pel-overlap-1" and result["passed"] and set(result["runs"]) == set(MODES),
            "incomplete overlap comparison")
    replay = re.fullmatch(r"checked: (\d+) traces, (\d+) inferences, (\d+) bytes by check.go; (\d+) traces, (\d+) inferences, (\d+) bytes by check.py; unchecked: 0", result["independent"])
    require(replay and replay.groups()[:3] == replay.groups()[3:] and int(replay[1]) > 0, "incomplete overlap replay")
    rows = result["runs"]["parallel"]["rows"]
    expected = ["first", "resumed", *(part + "-" + ext for part in ("machine", "operand") for ext in FAULTS)]
    require(len({rows[k]["operand"] for k in expected}) == len(expected) and "operand" not in rows["supplied"],
            "stale operand or missing recovery")
    for mode, case in result["runs"].items():
        other = case["rows"]
        require(rows.keys() == other.keys() and other["invalid"]["stages"] == ["rejected"]
                and other["unchanged"]["stages"] == ["checked"] and other["repeat"]["stages"] == ["checked"],
                "unexpected verdicts for " + mode)
        for label, a in rows.items():
            b = other[label]
            require(all(a.get(k) == b.get(k) for k in ("inputs", "reused_from", "stages", "rejected")), "different requests")
            if "report" in a:
                require(all(a["report"][k] == b["report"][k] for k in FIELDS if k != "Machine"), f"different claims in {mode}/{label}")
                if mode == "clean":
                    require(all(a["report"][k] == b["report"][k] for k in (*FIELDS, "Proof", "Evidence"))
                            and a.get("operand") == b.get("operand"), "damage changed the proved result")
                if mode in ("serial", "one"):
                    control = result["runs"]["serial"]["rows"][label]["report"]
                    require(b["report"]["Machine"] == control["Machine"], "scheduling changed machine proof")
                    if label in expected:
                        require((a["report"]["Machine"] == b["report"]["Machine"]) == (a["loading"] == b["loading"]),
                                "unexpected machine proof change")
                if label in expected and mode in ("serial", "one"):
                    require("operand" not in b and a["report"]["Proof"] != b["report"]["Proof"], "missing serial control")
    return len(rows) * len(MODES)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    tools = args.bin.resolve()
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_JOBS="4", PEL_PROOF_CACHE_MB="0")
    result = dict(schema="pel-overlap-1", passed=False, tools=base["identity"](tools), runs={})
    try:
        with scratch["workspace"](out, result, True) as work:
            env["PEL_CACHE"] = str(work / "cache")
            files = different["caller"]["project"]("top")[0]
            for name, settings in MODES.items():
                print("Checking", name, flush=True)
                run = Run(work / name, tools, env | settings, files)
                result["runs"][name] = dict(rows=run.rows)
                result["runs"][name] = run.run(lambda active: check(active, name, tools, result))
        require(base["identity"](tools) == result["tools"], "changed tools")
        print("checked", assess(result | dict(passed=True)), "requests")
        result["passed"] = True
    finally:
        (out / "result.json").write_text(json.dumps(result, allow_nan=False, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
