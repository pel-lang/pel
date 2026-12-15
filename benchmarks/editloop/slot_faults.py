import argparse
import json
import os
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
ops = runpy.run_path(str(HERE / "operand_faults.py"))
base, require, Run, scratch = (ops[k] for k in ("base", "require", "Run", "scratch"))
caller = ops["different"]["caller"]
MODES = {"active": {}, "off": {"PEL_EDIT_OPERANDS": "0"}, "supplied": {},
         "expanded": {"PEL_EDIT_GOALS": "1"}, "isolated": {"PEL_GOALS": "1"}, "fresh": {"PEL_FRESH": "1"}}
CLAIMS = ("Code", "Contract", "Face", "Machine", "Calls", "Axioms", "Bytes", "LocalStack")


def exercise(test, mode):
    key = "main.pel"
    original = test.files[key]
    first = test.check("initial", "main")
    folder = test.proof.parent
    uses = folder / "main_body.uses"
    proof = folder / "main_operand.holproof"
    supplied = proof.with_suffix(".given")

    def source(a, b):
        trial = caller["changed"]("tree-7", original.decode(), a)
        if a != b:
            trial = caller["replace"](trial, f") - {a};", f") - {b};")
        return trial.encode()

    def step(label, value, expect=False):
        report = test.check(label, "main", {key: source(value, value)})
        imports = uses.read_text().splitlines()
        active = str(proof.with_suffix(".lib")) in imports
        require(active == expect, f"{mode}/{label} unexpected operand import")
        if active:
            require(str(folder / "main_code.lib") in imports, "missing machine")
            statement = proof.with_suffix(".thy").read_text()
            head, definition = statement.split("\n", 1)[0].split(" = ")
            require(head.count("(pelimm") == 1 and definition.count("pelimm") == 2,
                    "equal changes should share one operand")
            test.rows[label]["general"] = base["sha"](proof)
        return report

    a = step("branch", 13)
    if mode == "supplied":
        supplied.write_bytes(b"external proof input")
    b = step("paired", 15, mode == "active")
    require(len({first["Code"], a["Code"], b["Code"]}) == 3, "unchanged code")
    test.check("repeat", "main", reuse=True)
    if mode == "supplied":
        require(supplied.read_bytes() == b"external proof input", "changed supplied input")
        supplied.unlink()
    c = step("recovered", 17, mode in ("active", "supplied"))
    if mode == "active":
        require(test.rows["paired"]["general"] == test.rows["recovered"]["general"], "unstable proof")
    require(c["Code"] != b["Code"], "stale machine")
    test.check("diverge", "main", {key: source(19, 18)}, reject="no proof")
    restored = test.check("restore", "main", {key: original})
    require(all(restored[k] == first[k] for k in CLAIMS), "different machine or specification")
    test.check("restored_repeat", "main", reuse=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    require(1 <= args.jobs <= 32, "invalid jobs")
    out = args.output.resolve()
    out.mkdir(parents=True)
    tools = args.bin.resolve()
    result = dict(schema="pel-edit-slot-faults-1", passed=False, jobs=args.jobs, tools=base["identity"](tools),
                  settings=MODES, trials={})
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_JOBS=str(args.jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1", PEL_PROOF_CACHE_MB="0",
               PEL_EDIT_IMAGE="1", PEL_EDIT_OPERANDS="1")
    try:
        with scratch["workspace"](out, result, True) as root:
            env["PEL_CACHE"] = str(root / "cache")
            files, _ = caller["project"]("tree-7")
            for mode, flags in MODES.items():
                test = Run(root / mode, tools, env | flags, files)
                result["trials"][mode] = dict(rows=test.rows)
                result["trials"][mode] = test.run(lambda trial: exercise(trial, mode))
                print(mode, len(test.rows))
                control = result["trials"]["active"]["rows"]
                require(list(control) == list(test.rows), "different requests")
                for name, row in test.rows.items():
                    first = control[name]
                    require(all(row.get(k) == first.get(k) for k in ("inputs", "stages", "rejected", "reused_from")),
                            f"different verdict at {mode}/{name}")
                    if "report" in row:
                        require(all(row["report"][k] == first["report"][k] for k in CLAIMS),
                                f"different proof claims at {mode}/{name}")
        require(result["tools"] == base["identity"](tools), "tools changed")
        result["passed"] = True
    finally:
        (out / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
