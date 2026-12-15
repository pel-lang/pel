import argparse
import json
import os
from pathlib import Path
import runpy


source = runpy.run_path(str(Path(__file__).with_name("transactions.py")))
require, Run, fixture, base, scratch = (source[k] for k in ("require", "Run", "fixture", "base", "scratch"))
CASES = (("face", "lib"), ("shape", "seal"), ("code", "out"), ("code", "own"),
         ("face", "key"), ("face", "holproof"), ("shape", "holproof"),
         ("code", "holproof"), ("body", "holproof"), ("body", "lib"))


def actions(test, damage):
    leaf, target = "node_3", "node_4"
    key = leaf + ".pel"
    raw = test.files[key]
    change = source["changed"]
    clause = b"ensures r == a + b"
    check = test.check
    first = check("initial", target)
    out = test.proof.parent
    original = fixture["inspect"](out, target)

    def inactive(part, suffix):
        name = f"{target}_{part}."
        require(not any((out / (name + ext)).exists() for ext in ("uses", "lib", "holproof", "key")),
                "candidate still active " + name)
        path = out / (name + suffix + ".held")
        require(path.is_file(), "missing candidate " + path.name)
        return path

    for i, (part, suffix) in enumerate(CASES):
        pair = [(False, "content"), (True, "remove")]
        for delete, action in pair:
            label = action + "_" + part + "_" + suffix
            bound = str((1 << 32) + 2 * i + int(delete)).encode()
            updated = change(raw, clause, clause + b" && r < " + bound)
            check("invalidate_" + label, leaf, {key: updated})
            path = inactive(part, suffix)
            if damage:
                if delete:
                    path.unlink()
                else:
                    stamp = path.stat()
                    data = path.read_bytes()
                    require(data, "empty candidate " + path.name)
                    path.write_bytes(bytes([data[0] ^ 1]) + data[1:])
                    os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            report = check(label, target)
            require(report["Code"] == first["Code"] and report["Evidence"] != first["Evidence"],
                    label + " did not bind new dependencies")
            require(not any(out.glob(target + "_*.held")), label + " left a duplicate candidate")
    weak = change(raw, clause, b"ensures r <= a + b")
    check("weaken", leaf, {key: weak})
    inactive("face", "lib")
    check("cannot_assume_old_contract", target, reject="no proof")
    require(not any(out.glob("*.held")), "rejected request retained a candidate")
    restored = check("restore", target, {key: raw})
    current = fixture["inspect"](out, target)
    require(all(restored[k] == first[k] for k in first if k not in ("Proof", "Evidence"))
            and original["instructions"] == current["instructions"]
            and original["inferences"] == current["inferences"], "reproved inferences changed on restoration")
    test.rows["restore"]["exact_proof"] = original["proofs"] == current["proofs"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    require(1 <= args.jobs <= 32, "bad job count")
    output = args.output.resolve()
    output.mkdir(parents=True)
    tools = args.bin.resolve()
    result = dict(schema="pel-edit-deferred-1", tools=base["identity"](tools), passed=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(PEL_JOBS=str(args.jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1", PEL_PROOF_CACHE_MB="0")
    try:
        with scratch["workspace"](output, result, True) as root:
            env["PEL_CACHE"] = str(root / "cache")
            for name in ("clean", "damaged"):
                trial = Run(root / name, tools, env, fixture["sources"]("shared-7")[0])
                result[name] = dict(rows=trial.rows)
                result[name] = trial.run(lambda t: actions(t, name == "damaged"))
            original = result["clean"]["rows"]
            other = result["damaged"]["rows"]
            require(original.keys() == other.keys(), "different workload")
            for name, a in original.items():
                b = other[name]
                require(all(a.get(k) == b.get(k) for k in ("target", "inputs", "stages", "report", "rejected", "exact_proof")),
                        "differing evidence " + name)
        require(base["identity"](tools) == result["tools"], "tools changed")
        result["passed"] = True
        print("verified", len(original) * 2, "requests including", 2 * len(CASES), "faults")
    finally:
        (output / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
