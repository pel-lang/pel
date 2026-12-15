import argparse
import json
import os
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
projection = runpy.run_path(str(HERE / "projection.py"))
Run, base, changed, require, scratch, copy_closure = (
    projection[k] for k in ("Run", "base", "changed", "require", "scratch", "copy_closure"))
SOURCE = b"""pub fn main(input: &[u8], out: &mut [u64]) -> (r: usize)
    ensures r == input.len()
    free out
{
    put(out, 0, 0);
    let mut i: usize = 0;
    while i < input.len()
        invariant i <= input.len()
        decreases input.len() - i
    {
        i = i + 1;
    }
    return i;
}
"""


def source():
    return {"pel.toml": b'target = "function"\npath = "new"\n',
            "main.pel": SOURCE, "put.pel": (HERE.parents[1] / "examples/checker/put.pel").read_bytes()}


def exercise(test, samples):
    stats = test.work / "stats.log"
    position = 0

    def check(name, body=None, **options):
        nonlocal position
        delta = None if body is None else {"main.pel": body}
        result = test.check(name, "main", delta, **options)
        with stats.open("rb") as stream:
            stream.seek(position)
            lines = stream.read().decode()
            position = stream.tell()
        for tag in ("hint", "recorded"):
            counts = re.findall(r"\[loop " + tag + r"\] x([0-9]+)", lines)
            test.rows[name][tag] = sum(map(int, counts))
        test.rows[name]["indexed"] = sum(map(int, re.findall(r"\[indexed instructions\] x([0-9]+)", lines)))
        if samples and name in ("inside", "store_value", "repair"):
            dest = samples / name
            dest.mkdir(parents=True)
            _, count = copy_closure(test.proof, dest)
            require(count == result["Files"], "lost dependencies")
        return result

    def branch(text):
        step = b"i = i + 1;"
        return changed(SOURCE, step, text + b"\n        " + step)

    first = check("initial")
    check("unchanged", reuse=True)
    check("entry_value", changed(SOURCE, b"put(out, 0, 0)", b"put(out, 0, 1)"))
    check("exit", branch(b"if i == 4 { put(out, i, 1); return input.len(); }"))
    check("inside", branch(b"if i == 4 { put(out, i, 1); }"))
    check("guard", branch(b"if i == 5 { put(out, i, 1); }"))
    write = branch(b"put(out, i, input[i] as u32);")
    stored = check("store", write)
    updated = check("store_value", changed(write, b"input[i] as u32", b"42"))
    require(stored["Code"] != updated["Code"], "store edit lost its machine code")
    check("invariant", changed(write, b"invariant i", b"invariant 0 <= i, i"))
    check("measure", changed(write, b"decreases input.len() - i", b"decreases input.len() - i + 1"))
    check("bad_result", changed(SOURCE, b"return i;", b"return 0;"), reject="no proof")
    check("repair", changed(SOURCE, b"return i;", b"return input.len();"))
    check("repeat", reuse=True)
    restored = check("restore", SOURCE)
    require(first["Code"] == restored["Code"] and first["Proof"] == restored["Proof"], "restore changed proof")


def validate(result):
    before, after = (result[mode]["rows"] for mode in ("full", "hints"))
    require(list(before) == list(after), "different schedules")
    require(not any(row["hint"] or row["recorded"] for row in before.values()), "hints active in full search")
    require(after["initial"]["hint"] == 0 and after["initial"]["recorded"] > 0, "missing first loop")
    require(after["entry_value"]["hint"] > 0 and after["store_value"]["hint"] > 0, "no reuse after edits")
    require(after["bad_result"].get("rejected") == "no proof", "bad implementation accepted")
    require(after["invariant"]["hint"] == 0 and after["measure"]["hint"] == 0, "changed loop reused advice")
    for label, a in before.items():
        b = after[label]
        require(not a["indexed"], "instruction index active in reference run")
        if label in ("initial", "inside", "repair"):
            require(bool(b["indexed"]) == result["codemap"], "wrong instruction lookup path")
        for key in ("target", "inputs", "stages", "applied", "rejected", "reused_from"):
            require(a.get(key) == b.get(key), f"different {label} {key}")
        if "report" in a:
            for key in ("OK", "Name", "Contract", "Code", "Calls", "Bytes", "LocalStack", "Axioms"):
                require(a["report"][key] == b["report"][key], f"different {label} {key}")


def trial(work, tools, jobs, samples, codemap=False):
    result = dict(schema="pel-edit-loop-changes-2", tools=base["identity"](tools), codemap=codemap)
    for mode in ("full", "hints"):
        path = work / mode
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(projection["settings"])
        env.update(PEL_CACHE=str(path / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(path / "timing.tsv"), PEL_EDIT_LOOPS=str(int(mode == "hints")),
                   PEL_EDIT_CODEMAP=str(int(codemap and mode == "hints")), PEL_STATS=str(path / "stats.log"))
        test = Run(path, tools, env, source())
        (path / "stats.log").touch()
        result[mode] = test.run(lambda t: exercise(t, samples if mode == "hints" else None))
    validate(result)
    require(result["tools"] == base["identity"](tools), "tools changed during check")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--samples", action="store_true")
    parser.add_argument("--codemap", action="store_true")
    args = parser.parse_args()
    dest = args.output.resolve()
    dest.mkdir(parents=True)
    result = dict(passed=False)
    try:
        with scratch["workspace"](dest, result, True) as work:
            result.update(trial(work, args.bin.resolve(), args.jobs, dest / "samples" if args.samples else None, args.codemap))
        result["passed"] = True
        print("verified", len(result["hints"]["rows"]), "requests per mode")
    finally:
        (dest / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
