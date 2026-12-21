import argparse
import json
from pathlib import Path
import platform
import runpy
import shutil
import statistics


ROOT = Path(__file__).resolve().parents[2]
loop = runpy.run_path(str(ROOT / "hol/devloop.py"))
sha, require, Trial = (loop[k] for k in ("sha", "require", "Trial"))
IMPLEMENTATIONS = {
    "start": ("main", "units/main.pel"),
    "top": ("top8", "stackread/top8.pel"),
    "read": ("peek__pel_u8", "partread/peek.pel"),
    "view": ("peek__pel_u8", "partview/peek.pel"),
    "leaf": ("get__pel_u8", "elements/get.pel"),
}


def fixture(trial):
    source = ROOT / "examples"
    api = trial.work / "interfaces"
    api.mkdir()
    for path in ("units/sequence", "cutproof", "elements"):
        for item in (source / path).glob("*.peli"):
            shutil.copyfile(item, api / item.name)
    objects = {}
    for tag, (function, path) in IMPLEMENTATIONS.items():
        part = trial.work / ("src-" + tag)
        part.mkdir()
        shutil.copyfile(source / "units/pel.toml", part / "pel.toml")
        shutil.copyfile(source / path, part / Path(path).name)
        obj = trial.work / tag
        result = json.loads(trial.run("compile-" + tag, trial.tools / "pel", "unit", part, function,
                                      "--interfaces", api, "-o", obj, PEL_OPT="registers"))
        require(result["conditional"] and not result["linked"] and result["checker"]["OK"], "invalid object")
        shutil.rmtree(part)
        objects[tag] = obj
    return api, objects


def inventory(directory):
    return {p.relative_to(directory): (s.st_ino, s.st_size, s.st_mtime_ns, sha(p))
            for p in directory.glob("model-*/*.holproof") for s in [p.stat()]}


def run(trial, api, objects, mode, tag):
    key = tag + "-" + mode
    dest = trial.work / key
    cache = trial.work / ("cache" if mode == "shared" else "cache-" + key)
    policy = ROOT / "hol/clients/unit_stack.policy"
    names = ("start", "top", tag, "leaf")
    before = inventory(cache)
    result = json.loads(trial.run(key, trial.tools / "pel", "build", "--units", api, *(objects[k] for k in names),
                                  "--policy", policy, "-o", dest, PEL_CACHE=str(cache)))
    after = inventory(cache)
    require(after and result["independent"]["unchecked"] == 0 and result["linked"] and not result["assumptions"]
            and result["policy"] == sha(policy) and result["image"] == sha(dest / "program.bin"), "unverified link")
    require(all(result["units"][IMPLEMENTATIONS[k][0]]["unit"] == sha(objects[k] / "unit.json") for k in names),
            "object changed during link")
    require(mode == "shared" or not (cache / "proofs-v1").exists(),
            "unexpected per-project proof cache")
    row = trial.rows[key]
    row.update(model_unchanged=sum(1 for k, v in after.items() if before.get(k) == v), model_files=len(after),
               components=result["replay_metrics"], checked=result["independent"], image=result["image"])
    shutil.rmtree(dest)
    if mode == "isolated":
        shutil.rmtree(cache)
    return result


def proof_state(cache):
    return {p.relative_to(cache): (s.st_ino, s.st_size, s.st_mtime_ns)
            for p in (cache / "proofs-v1").rglob("*") if p.is_file() for s in [p.stat()]}


def check_reuse(rows, tag):
    isolated, shared = (rows[tag + "-" + k] for k in ("isolated", "shared"))
    require(isolated["model_unchanged"] == 0 and isolated["model_files"] > 0
            and shared["model_unchanged"] == shared["model_files"] == isolated["model_files"],
            f"{tag}: unexpected model proof reuse")
    for row in (isolated, shared):
        components = row["components"]
        require(components.keys() == {entry for entry, _ in IMPLEMENTATIONS.values()}
                and components["get__pel_u8"]["hits"] == 0
                and all(components[name]["hits"] > 0 for name in ("main", "top8", "peek__pel_u8")),
                f"{tag}: unexpected component proof reuse")


def compare(work, tools, reverse):
    rows = {}
    trial = Trial(work, tools, 2, rows)
    api, objects = fixture(trial)
    before = proof_state(work / "cache")
    for tag in ("read", "view"):
        modes = ("isolated", "shared") if reverse == (tag == "view") else ("shared", "isolated")
        results = [run(trial, api, objects, mode, tag) for mode in modes]
        for k in ("units", "bytes", "image", "independent", "policy", "layout"):
            require(results[0][k] == results[1][k], f"cache-dependent {k}")
        require(before == proof_state(work / "cache"), "link modified a cached project proof")
        check_reuse(rows, tag)
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    work = args.directory.absolute()
    tools = args.bin.resolve(strict=True)
    require(args.rounds > 0, "positive number of rounds required")
    work.mkdir()
    results = loop["identity"](tools)
    results.update(schema="pel-unit-cache-1", system=platform.platform(), script=sha(Path(__file__)),
                   driver=sha(loop["checker_root"](tools) / "units.py"), jobs=2, rounds=args.rounds)
    for index in range(args.rounds):
        rows = compare(work / f"round-{index}", tools, bool(index % 2))
        results["trials"].append(rows)
        (work / "result.json").write_text(json.dumps(results, indent=2) + "\n")
    for mode in ("isolated", "shared"):
        data = [rows[tag + "-" + mode] for rows in results["trials"] for tag in ("read", "view")]
        print(mode, {k: statistics.median(r[k] for r in data) for k in ("wall_s", "cpu_s", "group_rss_mib")},
              sum(r["model_unchanged"] for r in data), "/", sum(r["model_files"] for r in data))


if __name__ == "__main__":
    main()
