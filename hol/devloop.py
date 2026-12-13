import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import statistics
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BIN = ROOT.parents[1] / "bin" if ROOT.parent.name == "share" else ROOT / "target/release"
PY = (sys.executable, "-I", "-B")
measure = runpy.run_path(str(ROOT / "hol/measure.py"))["measure"]
budgeting = runpy.run_path(str(ROOT / "hol/loopbudget.py"))
counts = budgeting["counts"]
METRICS = ("wall_s", "cpu_s", "peak_mib", "maxrss_mib", "group_rss_mib")
TOOLS = ("pel", "pel-prover", "pel-check", "pel-verify")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as f:
        digest = hashlib.sha256()
        for part in iter(lambda: f.read(1 << 20), b""):
            digest.update(part)
        return digest.hexdigest()


def replaced(text, old, new):
    require(text.count(old) == 1, f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def fixture(path, source, modules=()):
    path.mkdir()
    start = ROOT / "examples" / (source + ".pel")
    main = replaced(start.read_text(), f"fn {start.stem}(", "fn main(")
    (path / "pel.toml").write_text('path = "driver"\ntarget = "function"\nx86_64 = true\n')
    for module in modules:
        (path / module).write_bytes((ROOT / "examples/elements" / module).read_bytes())
    if source == "searchlib/head_sum":
        main = replaced(main, "first::<u8>(b)", "lead(b)")
        lead = (path / "first.pel").read_text()
        for a, b in [("first<T>", "lead"), ("[T]", "[u8]"), ("::<T>", "::<u8>")]:
            lead = replaced(lead, a, b)
        (path / "lead.pel").write_text(lead)
    (path / "main.pel").write_text(main)
    return path


def sources(project):
    return {p.name: sha(p) for p in sorted(project.iterdir()) if p.is_file() and p.name != "approved.lock"}


def profile(path, text):
    lines = [line.split("\t") for line in path.read_text().splitlines()]
    stages = [(r[1], float(r[2])) for r in lines if r[0] == "stage"]
    runs = [(r[1], float(r[3]), r[4]) for r in lines if r[0] == "run"]
    other = [(r[1], float(r[3]), r[4]) for r in lines if r[0] == "aux"]
    provers = [r for r in lines if r[0] == "prover"]
    require(stages and stages[0][0] == "start" and stages[-1][0] == "end" and runs,
            f"incomplete profile in {path}")
    labels = re.findall(r"searched: (\d+) labels, replayed: (\d+)", text)
    bodies = [(n[:-5], s, state) for n, s, state in runs if n.endswith("_body")]
    return dict(stages_s={k: round(b - a, 3) for (_, a), (k, b) in zip(stages, stages[1:])},
                prover_processes=len(provers), load_libraries_s=round(sum(float(p[4]) for p in provers), 3),
                prover_wall_sum_s=round(sum(float(p[3]) for p in provers), 3),
                slowest=sorted(runs, key=lambda r: -r[1])[:10], proofs=counts(runs), bodies=counts(bodies),
                auxiliary=counts(other),
                labels_searched=sum(int(s) for s, _ in labels), labels_replayed=sum(int(s) for _, s in labels))


def artifact(project):
    build = project / "build"
    report = json.loads((build / "report.json").read_text())
    require(report["contract_theorem"] == "program_machine_code" and not report["assumptions"]
            and not report["given"] and not report["open"], f"incomplete contract at {project}")
    code = {t["target"]: sha(build / t["file"]) for t in report["targets"]}
    require(code.keys() == {"arm64-function", "x86_64-function"}
            and {t["target"]: t["sha256"] for t in report["targets"]} == code
            and {t["entry_theorem"] for t in report["targets"]} == {"program_machine_code", "xprogram_machine_code"},
            f"machine code and report disagree at {project}")
    proofs = {p.stem: sha(p) for p in sorted(build.glob("*.holproof"))}
    require({"program", "xprogram", "main_body"} <= proofs.keys(), f"missing link or body proof at {project}")
    return dict(code=code, proof_sha256=proofs, proof_bytes=sum(p.stat().st_size for p in build.glob("*.holproof")))


class Trial:
    def __init__(self, work, tools, jobs, rows, checkers=None):
        self.work, self.tools, self.jobs, self.rows = work, tools, jobs, rows
        self.checkers = checkers or checker_root(tools)
        work.mkdir()
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        self.env.update(PEL_CACHE=str(work / "cache"), PEL_JOBS=str(jobs))

    def run(self, name, *command, reject=None, **settings):
        log = self.work / (name + ".log")
        metrics = measure(command, cwd=ROOT, env=self.env | settings, log=log)
        self.rows[name] = metrics
        print(f"{name:18} wall {metrics['wall_s']:8.3f} s  CPU {metrics['cpu_s']:8.3f} s  "
              f"RSS {metrics['peak_mib']:8.1f} MiB", flush=True)
        text = log.read_text()
        if reject is None:
            require(metrics["status"] == 0, f"{name} failed, see {log}")
        else:
            require(metrics["status"] == 1 and reject in text, f"expected {reject!r}, see {log}")
        return text

    def build(self, name, project, reject=None, **settings):
        tsv = self.work / (name + ".tsv")
        text = self.run(name, self.tools / "pel", "build", project, reject=reject, PEL_PROFILE=str(tsv), **settings)
        row = self.rows[name]
        row["sources"] = sources(project)
        row.update(profile(tsv, text))
        if reject is not None:
            require(not any((project / "build" / file).exists() for file in
                            ("report.json", "report.txt", "report.sha256", "lead_body.holproof")),
                    f"stale receipt or body at {name}")
            return
        output = artifact(project)
        require(row["bodies"]["count"] == sum(key.endswith("_body") for key in output["proof_sha256"])
                and not ({"failed", "timeout"} & row["proofs"]["statuses"].keys()), f"incomplete proof count at {name}")
        row.update(output)
        return output

    def replay(self, name, project, extra=()):
        command = (*PY, self.checkers / "checkall.py", "--go", self.tools / "pel-check", "--jobs", str(self.jobs),
                   "--log", self.work / (name + "-logs"), *extra, project / "build")
        text = self.run(name, *command)
        summary = text.strip().splitlines()[-1]
        numbers = re.findall(r"(\d+) traces, (\d+) inferences", summary)
        require(summary.endswith("unchecked: 0") and len(numbers) == 2
                and all(int(n) > 0 for pair in numbers[:2 if extra else 1] for n in pair),
                f"incomplete replay at {name}")
        self.rows[name]["replay"] = summary

    def deliver(self, project, before):
        pel = self.tools / "pel"
        pack = self.work / "library.pack"
        policy = self.work / "policy.json"
        self.run("approve", pel, "approve", project)
        approved = self.build("approved", project)
        require(before == approved, "approval changed the executable or proof")
        self.run("policy", pel, "policy", project, "-o", policy)
        self.run("pack", pel, "pack", project, "-o", pack)
        result = json.loads(self.run("verify", self.tools / "pel-verify", pack, "--policy", policy, "--json",
                                     PATH="/no-tools", PEL_CACHE=str(self.work / "receiver")))
        require(result["verified"] and result["policy_sha256"] == sha(policy)
                and result["function_sha256"] == before["code"]["arm64-function"]
                and result["x86_64_sha256"] == before["code"]["x86_64-function"]
                and {"program_machine_code", "xprogram_machine_code"} <= set(result["checked_theorems"])
                and result["inference_steps"] > 0 and result["shared_model_proofs"] == 0,
                "receiver did not independently verify both machine-code theorems")
        self.rows["verify"].update(pack_bytes=pack.stat().st_size, steps=result["inference_steps"],
                                   policy_sha256=sha(policy))

    def check(self, quick):
        get = ("get.pel", "get.peli")
        modules = (*get, "first.pel")
        project = fixture(self.work / "index", "searchlib/head_sum", modules)
        source = project / "lead.pel"
        original = source.read_text()
        implementation = replaced(original, "return v;", "return v % 256;")
        contract = replaced(original, "r == s[0]", "r == s[0], r < 256")
        self.build("bootstrap", fixture(self.work / "scalar", "wordlib/width"))
        cold = self.build("cold", project)
        warm = self.build("warm", project, PEL_NO_SEARCH="1")
        require(cold == warm, "warm build changed the executable or proof")
        source.write_text(original + "\n")
        require(self.build("whitespace", project) == cold, "trailing whitespace changed the output")
        source.write_text(implementation)
        edited = self.build("edit", project)
        require(all(value != edited["code"][key] for key, value in cold["code"].items()),
                "implementation edit did not change both targets")
        source.write_text(original)
        require(self.build("undo", project) == cold, "undo did not recover the original output")
        source.write_text(contract)
        changed = self.build("contract", project)
        require(changed["code"] == cold["code"] and changed["proof_sha256"]["lead_body"] != cold["proof_sha256"]["lead_body"],
                "contract edit must change the proof while preserving the code")
        if not quick:
            self.replay("contract_replay", project)
        source.write_text(replaced(original, "return v;", "return 0;"))
        self.build("invalid", project, reject="postcondition does not follow", PEL_FAST="1", PEL_NO_DIAGNOSE="1")
        source.write_text(original)
        restored = self.build("restore", project)
        require(restored["code"] == cold["code"] and restored["proof_sha256"].keys() == cold["proof_sha256"].keys(),
                "restore did not recover the original output")
        self.rows["restore"]["different_proofs"] = [p for p, digest in cold["proof_sha256"].items()
                                                   if restored["proof_sha256"][p] != digest]
        if not quick:
            self.replay("restore_replay", project)
        clone = fixture(self.work / "copy", "searchlib/head_sum", modules)
        require(self.build("relocate", clone) == cold, "moving project changed the output")
        mutable = fixture(self.work / "mutable", "editlib/replace_byte", (*get, "put.pel"))
        self.build("second_consumer", mutable)
        if not quick:
            loop = fixture(self.work / "scan", "searchlib/find_word", get)
            self.build("loop", loop)
            self.build("arena", fixture(self.work / "reserve", "scratch/fill"))
            self.run("roundtrip", *PY, ROOT / "hol/roundtrip.py", "--quiet", clone, clone / "build")
            self.replay("replay", clone, ("--py", "get__pel_u8_body"))
            self.deliver(clone, cold)
        self.rows["second_consumer"]["cache_bytes"] = sum(p.stat().st_size for p in (self.work / "cache").rglob("*")
                                                         if p.is_file())


def summarize(trials):
    summary = {}
    for key in trials[0]:
        rows = [t[key] for t in trials]
        stats = summary[key] = {metric: statistics.median(r[metric] for r in rows) for metric in METRICS}
        for cache in ("proofs", "bodies", "auxiliary"):
            if cache not in rows[0]:
                continue
            total = sum(r[cache]["count"] for r in rows)
            hits = sum(r[cache]["hits"] for r in rows)
            stats[cache] = dict(hits=hits, count=total, rate=hits / total if total else None)
    return summary


def check_reuse(rows):
    expected = dict(warm=[], whitespace=[], edit=["lead"], undo=[], contract=["lead", "main"],
                    invalid=["lead"], restore=[], relocate=[], second_consumer=["main", "put__pel_u8"])
    if "loop" in rows:
        expected.update(loop=["main"], arena=["main"], approved=[])
    for name, searched in expected.items():
        actual = rows[name]["bodies"]["searched"]
        require(actual == searched, f"{name} searched bodies {actual}, expected {searched}")
    require(rows["edit"]["code"] != rows["cold"]["code"] and rows["contract"]["code"] == rows["cold"]["code"],
            "an edit did not exercise its intended build path")
    require(not rows["restore"]["different_proofs"], "restore replaced a cached proof")
    for name in ("warm", "whitespace", "undo", "restore", "relocate"):
        row = rows[name]
        require(row["prover_processes"] == 0 and row["proofs"]["rate"] == row["auxiliary"]["rate"] == 1
                and row["bodies"]["count"] == 5, f"{name} did not reuse all proof requests")
    require(rows["relocate"]["proofs"]["statuses"] == {"shared": rows["relocate"]["proofs"]["count"]}
            and rows["second_consumer"]["bodies"]["statuses"].get("shared") == 1,
            "missing cross-project proof reuse")


def hit_rate(values):
    if not values["count"]:
        return "n/a"
    return f'{values["hits"]}/{values["count"]} ({100.0 * values["rate"]:.1f}%)'


def compare(before, after):
    require(len(before["trials"]) == len(after["trials"]), "trial counts differ")
    for a, b in zip(before["trials"], after["trials"]):
        require(a.keys() == b.keys(), "workloads differ")
        for name, old in a.items():
            for field in ("sources", "code", "status"):
                require(old.get(field) == b[name].get(field), f"{name} differs in {field}")
    ratios = {}
    for name, old in before["median"].items():
        new = after["median"][name]
        ratios[name] = {k: round(new[k] / old[k], 4) for k in METRICS if old[k]}
        print(f"{name:18} wall {new['wall_s']:8.3f}/{old['wall_s']:8.3f}  "
              f"CPU {new['cpu_s']:8.3f}/{old['cpu_s']:8.3f}  "
              f"MiB {new['peak_mib']:8.1f}/{old['peak_mib']:8.1f}")
        if "proofs" in new:
            for key in ("proofs", "bodies", "auxiliary"):
                print(f"  {key:16} {hit_rate(old[key])} -> {hit_rate(new[key])}")
    return ratios


def checker_root(tools):
    installed = tools.parent / "share/pel/hol"
    return installed if (installed / "check.py").is_file() else ROOT / "hol"


def identity(tools, checkers=None):
    directory = checkers or checker_root(tools)
    return dict(tools={t: sha(tools / t) for t in TOOLS},
                replay_tools={name: sha(directory / name) for name in ("check.py", "checkall.py", "guard.py")},
                trials=[])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, default=DEFAULT_BIN)
    parser.add_argument("--against", type=Path)
    parser.add_argument("--against-hol", type=Path, help="reference hol directory for a kit without Python replay")
    parser.add_argument("--budget", type=Path, nargs="?", const=ROOT / "hol/devloop.json")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args()
    if args.against_hol and not args.against:
        parser.error("--against-hol requires --against")
    if args.budget:
        args.strict = True
        if args.jobs != json.loads(args.budget.read_text())["jobs"]:
            parser.error("the job count must match the development loop budget")
    work, tools = args.output.resolve(), args.bin.resolve()
    if min(args.jobs, args.repeat) < 1 or work.exists():
        parser.error("choose a new output directory and positive jobs and repeat counts")
    work.mkdir(parents=True)
    result = dict(schema="pel-devloop-1", passed=False, system=platform.platform(), machine=platform.machine(),
                  cpus=os.cpu_count(), jobs=args.jobs, quick=args.quick, strict=args.strict, **identity(tools))
    builds = [("trial", tools, result, checker_root(tools))]
    if args.against:
        control = args.against.resolve()
        old = args.against_hol.resolve() if args.against_hol else checker_root(control)
        result["control"] = identity(control, old)
        builds.insert(0, ("control", control, result["control"], old))
    try:
        for n in range(args.repeat):
            for label, binaries, series, checkers in builds[::1 if n % 2 == 0 else -1]:
                print(f"Running {label} {n + 1}", flush=True)
                rows = {}
                series["trials"].append(rows)
                Trial(work / f"{label}-{n + 1}", binaries, args.jobs, rows, checkers).check(args.quick)
                if series is result and args.strict:
                    check_reuse(rows)
        for label, binaries, series, checkers in builds:
            fixed = identity(binaries, checkers)
            require(all(series[k] == fixed[k] for k in ("tools", "replay_tools")),
                    f"{label} tools changed during measurement")
            series["median"] = summarize(series["trials"])
        if args.against:
            result["ratio_to_control"] = compare(result["control"], result)
        if args.budget:
            result["budget"] = budgeting["assess"](result, json.loads(args.budget.read_text()))
            result["budget"]["sha256"] = sha(args.budget)
            require(result["budget"]["passed"], "development loop budget exceeded\n" + "\n".join(result["budget"]["failures"]))
            print(f"Passed {len(result['budget']['checks'])} development loop budgets")
        result["passed"] = True
    except (OSError, ValueError, KeyError, TypeError) as error:
        result["error"] = str(error)
        sys.exit(str(error))
    finally:
        (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {work}")


if __name__ == "__main__":
    main()
