import argparse
import json
import os
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
transactions = runpy.run_path(str(HERE / "transactions.py"))
Run, require, base, changed, scratch = (transactions[k] for k in ("Run", "require", "base", "changed", "scratch"))
copy_closure = runpy.run_path(str(HERE / "invalidate.py"))["copy_closure"]
settings = runpy.run_path(str(HERE / "mixed.py"))["SETTINGS"]


def source():
    files = transactions["fixture"]["sources"]("shared-7")[0]
    files["node_1.pel"] = changed(files["node_1.pel"], b"node_3(a, b)", b"node_4(a, b)")
    files["node_1.pel"] = changed(files["node_1.pel"], b"total, 0", b"total, PAD")
    files["node_4.pel"] = changed(files["node_4.pel"], b"r == a + b", b"r == a + b, allowed(r)")
    files["node_3.pel"] = changed(files["node_3.pel"], b"r == a + b", b"r == a + b, hidden(r) == r")
    files["private.peli"] = b"spec fn hidden(x: nat) -> nat { x }\n"
    files["offset.peli"] = b"const PAD: usize = 0;\nspec fn skipped(x: nat) -> nat { x }\n"
    files["policy.peli"] = b"spec fn allowed(x: nat) -> bool { within_limit(x) }\n"
    files["bounds.peli"] = b"spec fn within_limit(x: nat) -> bool { x < 4294967296 }\n"
    return files


def exercise(test, projected, sample_dir):
    files = test.files.copy()
    profile = test.work / "timing.tsv"
    owner = "node_1"
    body, other = files["node_1.pel"], files["node_4.pel"]
    offset, bounds = files["offset.peli"], files["bounds.peli"]

    def request(label, changes=None, target=owner, **options):
        pos = profile.stat().st_size if profile.is_file() else 0
        answer = test.check(label, target, changes, **options)
        with profile.open("rb") as log:
            log.seek(pos)
            records = [line.decode().strip().split("\t") for line in log]
        row = test.rows[label]
        row["modules"] = sorted({line[1][6:] for line in records if line[0] == "run" and line[1].startswith("vocab_")})
        row["projected"] = any(line[:2] == ["stage", "imports"] for line in records)
        if not projected:
            require(not row["projected"], "projection escaped its setting")
        if answer and sample_dir is not None and label in ("initial", "transitive", "direct"):
            dest = sample_dir / label
            dest.mkdir(parents=True)
            _, count = copy_closure(test.proof, dest)
            require(count == answer["Files"], "copy lost dependencies")
        return answer

    initial = request("initial")
    expected = ["bounds", "policy"] if projected else ["bounds", "offset", "policy", "private"]
    require(test.rows["initial"]["modules"] == expected, "unexpected imports " + str(test.rows["initial"]["modules"]))
    require(test.rows["initial"]["projected"] is projected, "missing projection")
    request("unchanged", reuse=True)
    request("literal", {"offset.peli": changed(offset, b"= 0;", b"= 1;")}, reject="no proof")
    request("still_invalid", reject="no proof")
    require(request("literal_repair", {"offset.peli": offset}) == initial, "literal repair lost proof")
    request("conflict", {"shadow.peli": changed(offset, b"= 0;", b"= 2;")}, reject="PAD")
    require(request("remove_shadow", {"shadow.peli": None}) == initial, "shadow was retained")
    request("delete", {"bounds.peli": None}, reject="within_limit")
    require(request("restore", {"bounds.peli": bounds}) == initial, "required definition was not restored")
    request("weaken", {"node_4.pel": changed(other, b"r == a + b", b"r <= a + b")}, reject="no proof")
    require(request("strengthen", {"node_4.pel": other}) == initial, "callee contract did not recover")
    widened = request("transitive", {"bounds.peli": changed(bounds, b"4294967296", b"4294967297")})
    require(initial["Code"] == widened["Code"] and initial["Evidence"] != widened["Evidence"], "stale import graph")
    require(request("reset", {"bounds.peli": bounds}) == initial, "transitive repair failed")
    extended = changed(body, b"r == a + b", b"r == a + b, hidden(r) == r")
    dependency = request("direct", {"node_1.pel": extended})
    require("private" in test.rows["direct"]["modules"] and dependency["Evidence"] != initial["Evidence"],
            "new direct import was missed")
    request("repeat", reuse=True)
    request("break_direct", {"private.peli": changed(files["private.peli"], b"{ x }", b"{ x + 1 }")}, reject="no proof")
    require(request("repair_direct", {"private.peli": files["private.peli"]}) == dependency, "stale direct import")
    require(request("drop", {"node_1.pel": body}) == initial, "restored imports differ")
    request("final", reuse=True)


def trial(work, tools, jobs, cache, samples):
    result = dict(schema="pel-edit-projection-1", tools=base["identity"](tools))
    for key in ("complete", "focused"):
        path = work / key
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(settings)
        env.update(PEL_CACHE=str(cache or work / "cache"), PEL_JOBS=str(jobs), PEL_FAST="1", PEL_NO_DIAGNOSE="1",
                   PEL_EDIT_PROFILE=str(path / "timing.tsv"), PEL_EDIT_IMPORTS=str(int(key == "focused")))
        test = Run(path, tools, env, source())
        result[key] = test.run(lambda t: exercise(t, key == "focused", samples if key == "focused" else None))
    a, b = (result[k]["rows"] for k in ("complete", "focused"))
    require(a.keys() == b.keys(), "different mutation schedules")
    for label, left in a.items():
        right = b[label]
        require(all(left.get(k) == right.get(k) for k in ("target", "inputs", "stages", "applied", "rejected", "reused_from")),
                "different verdict " + label)
        if "report" in left:
            for key in ("Name", "Contract", "Code", "Calls", "Bytes", "LocalStack", "Axioms"):
                require(left["report"][key] == right["report"][key], "different " + label + " " + key)
    require(result["tools"] == base["identity"](tools), "tools changed during check")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--samples", action="store_true")
    args = parser.parse_args()
    dest = args.output.resolve()
    dest.mkdir(parents=True)
    result = dict(passed=False)
    try:
        with scratch["workspace"](dest, result, True) as work:
            result.update(trial(work, args.bin.resolve(), args.jobs, args.cache.resolve() if args.cache else None,
                                dest / "samples" if args.samples else None))
        result["passed"] = True
        print("verified", len(result["focused"]["rows"]), "requests per mode")
    finally:
        (dest / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
