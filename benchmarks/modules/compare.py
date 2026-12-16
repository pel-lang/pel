import argparse
import json
from pathlib import Path
import platform
import runpy
import sys


ROOT = Path(__file__).resolve().parents[2]
loop = runpy.run_path(str(ROOT / "hol/devloop.py"))
Trial = loop["Trial"]
require = loop["require"]
replaced = loop["replaced"]
sha = loop["sha"]


def fixture(project, selected):
    project.mkdir()
    source = ROOT / "examples/checker"
    for path in sorted(source.glob("*.peli")):
        if selected and path.name != "lex.peli":
            continue
        (project / path.name).write_bytes(path.read_bytes())
    (project / "header.pel").write_bytes((source / "header.pel").read_bytes())
    (project / "main.pel").write_text("""pub fn main(s: &[u8]) -> (r: usize)
    ensures hdr(s) ==> r == 1, !hdr(s) ==> r == 0
{
    let value = header(s);
    return value as usize;
}
""")
    (project / "pel.toml").write_text('path = "driver"\ntarget = "function"\nexact = true\n')
    return project


def graph(build):
    result = {}
    for file in sorted(build.glob("vocab_*.uses")):
        edges = [Path(k).stem for k in file.read_text().splitlines() if Path(k).stem.startswith("vocab_")]
        require(file.stem not in edges and len(set(edges)) == len(edges), "invalid dependencies")
        result[file.stem] = sorted(edges)
    require(result and all(set(needs) <= result.keys() for needs in result.values()), "missing proof modules")
    return result


def bench(work, tools, jobs, replay):
    rows = {}
    trial = Trial(work, tools, jobs, rows)
    trial.env.update(PEL_NO_DIAGNOSE="1", PEL_FAST="1")
    project = fixture(work / "checker", False)
    small = fixture(work / "consumer", True)
    before = trial.build("bootstrap", small, shape="arm64")
    cold = trial.build("cold", project, shape="arm64")
    files = graph(project / "build")
    print("modules", len(files), "edges", sum(map(len, files.values())), flush=True)
    require(len(files) == len(list(project.glob("*.peli"))) + 1, "missing module proofs")
    require(cold["code"] == before["code"], "extra vocabulary changed the program")
    warm = trial.build("warm", project, shape="arm64", PEL_NO_SEARCH="1")
    require(warm == cold, "warm build changed")
    lex = project / "lex.peli"
    original = lex.read_text()
    lex.write_text(replaced(original, "c <= 126", "c <= 125"))
    edit = trial.build("unrelated", project, shape="arm64")
    require(edit["code"] == cold["code"] and edit["proof_sha256"]["vocab_lex"] != cold["proof_sha256"]["vocab_lex"],
            "unused predicate change did not stay isolated")
    require(not rows["unrelated"]["bodies"]["searched"], "reproved unchanged bodies")
    lex.write_text(original)
    restored = trial.build("restore", project, shape="arm64", PEL_NO_SEARCH="1")
    require(cold == restored, "failed to restore original evidence")
    if replay:
        trial.replay("replay", project, ("--py", "all") if replay == "all" else ())
    for name in ("cold", "warm", "unrelated", "restore"):
        lines = [line.split("\t") for line in (work / (name + ".tsv")).read_text().splitlines()]
        runs = [(r[1], float(r[3]), r[4]) for r in lines if r[0] == "run" and r[1].startswith("vocab_")]
        require(set(row[0] for row in runs) == files.keys(), "profile excludes a module")
        rows[name]["modules"] = loop["counts"](runs)
        rows[name]["module_seconds"] = round(sum(r[1] for r in runs), 6)
    return dict(graph=files, rows=rows)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--bin", type=Path, default=loop["DEFAULT_BIN"])
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--replay", choices=("go", "all"), default="go")
    args = parser.parse_args()
    require(1 <= args.jobs <= 64 and 1 <= args.rounds <= 100, "invalid benchmark dimensions")
    work = args.work.resolve()
    work.mkdir()
    tools = args.bin.resolve()
    data = loop["identity"](tools)
    data.update(schema="pel-modules-1", machine=platform.machine(), jobs=args.jobs, rounds=args.rounds,
                script=sha(Path(__file__)), replay=args.replay, python=sys.version)
    for i in range(args.rounds):
        data["trials"].append(bench(work / str(i), tools, args.jobs, args.replay if i == 0 else None))
        (work / "result.json").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
