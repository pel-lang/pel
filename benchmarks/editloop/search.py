import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve()
suite = runpy.run_path(str(HERE.with_name("loops.py")))
Run, source, changed, base, require, scratch, closure = (
    suite[k] for k in ("Run", "source", "changed", "base", "require", "scratch", "copy_closure"))
OPTIONS = ("PEL_REG_CACHE", "PEL_TRY_ORDER", "PEL_OPEN_RULES", "PEL_EDIT_CHAIN", "PEL_EDIT_LOOPS", "PEL_EDIT_CODEMAP")
SCHEMA = "pel-edit-search-1"


def schedule():
    yield "default", {}
    for option in OPTIONS:
        yield option, {option: "0"}
    yield "off", dict.fromkeys(OPTIONS, "0")
    yield "explicit", dict.fromkeys(OPTIONS, "1")
    yield "restore", {}


def attest(proof, tools, work):
    path = work / "proofs"
    path.mkdir()
    _, files = closure(proof, path)
    script = HERE.parents[2] / "hol/checkall.py"
    cmd = [sys.executable, "-I", "-B", script, "--py", "all", "--go", tools / "pel-check",
           "--jobs", "2", "--log", work / "replay", path]
    reply = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / "replay.log").write_text(reply.stdout)
    require(reply.returncode == 0, reply.stdout[-800:])
    return dict(files=files, replay=reply.stdout.splitlines()[-1])


def measure(work, tools, jobs, name, options, replay):
    folder = work / name
    env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
    env.update(options, PEL_CACHE=str(work / "cache"), PEL_JOBS=str(jobs),
               PEL_EDIT_PROFILE=str(folder / "profile.tsv"))
    test = Run(folder, tools, env, source())
    result = dict(options=options)

    def run(session):
        raw = session.files["main.pel"]
        initial = session.check("initial", "main")
        result["key"] = session.proof.with_suffix(".key").read_text()
        result["own"] = session.proof.with_suffix(".own").read_text()
        session.check("repeat", "main", reuse=True)
        if name != "default":
            return
        if replay:
            result["independent"] = attest(session.proof, tools, folder)
        different = changed(raw, b"put(out, 0, 0);", b"put(out, 0, 7);")
        altered = session.check("operand", "main", {"main.pel": different})
        require(altered["Code"] != initial["Code"], "edit retained the machine code")
        session.check("invalid", "main", {"main.pel": changed(raw, b"return i;", b"return 0;")},
                      reject="could not prove that main meets its contract")
        repaired = session.check("repair", "main", {"main.pel": different})
        require(repaired["Code"] == altered["Code"] and repaired["Proof"] == altered["Proof"],
                "repair did not restore the checked proof")
        session.check("repeated_repair", "main", reuse=True)
        session.check("original", "main", {"main.pel": raw})

    result.update(test.run(run))
    runs = [row.split("\t") for row in (folder / "profile.tsv").read_text().splitlines()]
    result["bodies"] = [row[4] for row in runs if row[:2] == ["run", "main_body"]]
    return result


def validate(result, replay=False):
    require(result["schema"] == SCHEMA and result["passed"] is True, "incomplete search experiment")
    require(type(result["jobs"]) is int and 1 <= result["jobs"] <= 32
            and result["tools"].keys() == {"pel", "pel-prover", "pel-check"}
            and all(re.fullmatch("[a-f0-9]{64}", value) for value in result["tools"].values()),
            "missing edit tools or jobs")
    runs = result["runs"]
    require(list(runs) == [name for name, _ in schedule()], "incomplete option coverage")
    first = runs["default"]["rows"]["initial"]
    require(first["report"]["Name"] == "main" and first["report"]["Files"] > 0 and first["report"]["Steps"] > 0
            and set(first["report"]["Axioms"]) <= {"eta", "infinity", "select"}, "bad proof coverage")
    snap = base["snap"]
    files = source()
    raw = files["main.pel"]
    edited = changed(raw, b"put(out, 0, 0);", b"put(out, 0, 7);")
    invalid = changed(raw, b"return i;", b"return 0;")
    expected = [snap["identity"](snap["root"](files | {"main.pel": content}))
                for content in (raw, raw, edited, invalid, edited, edited, raw)]
    seen = set()
    own = set()
    for name, options in schedule():
        run = runs[name]
        labels = ["initial", "repeat"]
        if name == "default":
            labels.extend(["operand", "invalid", "repair", "repeated_repair", "original"])
        require(list(run["rows"]) == labels, "different request schedule")
        for i, row in enumerate(run["rows"].values(), 1):
            require(row["id"] == i and row["target"] == "main" and row["applied"] is True
                    and row["inputs"] == expected[i - 1], "unbound edit response")
            if "rejected" not in row:
                require(row["report"]["OK"] is True and row["report"]["Name"] == "main"
                        and row["report"]["Contract"] == first["report"]["Contract"]
                        and row["report"]["Axioms"] == first["report"]["Axioms"]
                        and all(re.fullmatch("[0-9a-f]{64}", row["report"][k]) for k in ("Code", "Proof")),
                        "invalid machine proof or changed contract")
        initial = run["rows"]["initial"]
        repeated = run["rows"]["repeat"]
        require(run["options"] == options and run["session"]["status"] == 0, "different proof settings")
        require(initial["inputs"] == first["inputs"] == repeated["inputs"]
                and initial["stages"] == ["generated", "checked"] and initial["report"]["OK"] is True
                and repeated["stages"] == ["checked"] and repeated["reused_from"] == initial["id"]
                and initial["report"] == repeated["report"], "wrong snapshot reuse")
        require(all(initial["report"][k] == first["report"][k] for k in
                    ("Name", "Contract", "Code", "Calls", "LocalStack", "Axioms")), "proof settings changed the claim")
        if name == "default":
            entries = run["bodies"]
            require(entries[:2] == ["proved", "proved"] and entries[-2:] == ["shared", "shared"]
                    and entries[2:-2] and set(entries[2:-2]) == {"failed"}, "bad cold, invalid or recovery proof")
        else:
            event = "shared" if name in ("explicit", "restore") else "proved"
            require(run["bodies"] == [event], "unrelated or missing proof reuse")
        for field in ("key", "own"):
            require(len(run[field]) == 64 and all(c in "0123456789abcdef" for c in run[field]), "missing proof key")
        if name in ("explicit", "restore"):
            require(run["key"] == runs["default"]["key"] and run["own"] == runs["default"]["own"]
                    and initial["report"]["Proof"] == first["report"]["Proof"]
                    and run["bodies"] == ["shared"], "equivalent options missed the original proof")
        else:
            require(run["key"] not in seen and run["own"] not in own and run["bodies"][0] == "proved",
                    "proof restored across incompatible search options")
            seen.add(run["key"])
            own.add(run["own"])
    rows = runs["default"]["rows"]
    for label in ("operand", "repair", "original"):
        require(rows[label]["stages"] == ["generated", "checked"], "missing machine proof check")
    require(rows["invalid"].get("rejected") == "could not prove that main meets its contract"
            and "report" not in rows["invalid"] and rows["repeated_repair"]["stages"] == ["checked"]
            and rows["repeated_repair"]["report"] == rows["repair"]["report"]
            and rows["invalid"]["stages"] == ["rejected"] and rows["invalid"]["applied"] is True
            and rows["operand"]["inputs"] == rows["repair"]["inputs"] != first["inputs"]
            and rows["repair"]["report"]["Proof"] == rows["operand"]["report"]["Proof"] != first["report"]["Proof"]
            and rows["repair"]["report"]["Code"] == rows["operand"]["report"]["Code"] != first["report"]["Code"]
            and rows["repeated_repair"]["reused_from"] == rows["repair"]["id"]
            and rows["original"]["inputs"] == first["inputs"]
            and rows["original"]["report"]["Proof"] == first["report"]["Proof"], "incomplete failure recovery")
    if replay or "independent" in runs["default"]:
        audit = runs["default"]["independent"]
        files = first["report"]["Files"]
        steps = first["report"]["Steps"]
        counts = f"{files} traces, {steps} inferences, "
        pattern = rf"checked: {counts}([1-9][0-9]*) bytes by check\.go; {counts}\1 bytes by check\.py; unchecked: 0"
        require(audit["files"] == files and re.fullmatch(pattern, audit["replay"]),
                "incomplete dual replay")


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("output", type=Path)
    cli.add_argument("--bin", type=Path, required=True)
    cli.add_argument("--jobs", type=int, default=4)
    cli.add_argument("--replay", action="store_true")
    args = cli.parse_args()
    tools = args.bin.resolve()
    out = args.output.resolve()
    out.mkdir(parents=True)
    result = dict(schema=SCHEMA, jobs=args.jobs, tools=base["identity"](tools), passed=False, runs={})
    try:
        with scratch["workspace"](out, result, True) as work:
            for name, options in schedule():
                result["runs"][name] = measure(work, tools, args.jobs, name, options, args.replay)
                print(name, result["runs"][name]["bodies"], flush=True)
        require(result["tools"] == base["identity"](tools), "tools changed during check")
        validate(dict(result, passed=True), args.replay)
        result["passed"] = True
    finally:
        (out / "result.json").write_text(json.dumps(result, allow_nan=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
