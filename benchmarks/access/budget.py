import argparse
import json
from statistics import geometric_mean
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
report = runpy.run_path(str(HERE / "report.py"))
budget, require, sha = (report[k] for k in ("budget", "require", "sha"))
LIMITS = budget["DEFAULT_LIMITS"]


def signature(data):
    host = {key: data["host"][key] for key in ("system", "machine", "cpu", "cpus", "ram_bytes", "cc", "rustc",
                                               "objdump", "sdk", "cflags", "rustflags")}
    files = {k: v for k, v in data["inputs"]["files"].items() if not k.endswith(".py")}
    return dict(schema=data["schema"], suite=data["suite"], config=data["config"], host=host, files=files,
                policy=data["inputs"]["policy"], sources=data["inputs"]["sources"])


def warnings(data):
    return sorted(f"{key}/{lane}" for key, item in data["summary"]["timings"].items()
                  for lane, row in item["medians"].items() if row["relative_mad"] > LIMITS["noise"])


def check_runs(data):
    if "layouts" not in data["suite"]:
        return
    target = data["config"]["target_ms"] * 1000000
    for records in data["rounds"]:
        for record in records:
            for row in record["rows"].values():
                passes, cpu, runs = (row.get(k) for k in ("calibrated", "calibration_ns", "runs"))
                require(type(passes) is int and 0 < passes <= 1 << 28 and not passes & (passes - 1)
                        and type(cpu) is int and cpu >= target and row["passes"] == row["calls"] == 16 * passes
                        and isinstance(runs, list) and len(runs) == 16, "invalid range calibration")
                for run in runs:
                    require(isinstance(run, list) and len(run) == 4
                            and all(type(v) is int and v > 0 for v in run[:3])
                            and run[1] * 100 <= run[0] * 105 and run[3] == row["check"], "invalid range repetition")
                require(sum(r[0] for r in runs) == row["wall_ns"] and sum(r[1] for r in runs) == row["cpu_ns"]
                        and max(r[2] for r in runs) == row["rss_bytes"], "inconsistent range measurements")


def check_samples(data):
    if "layouts" in data["suite"]:
        runpy.run_path(str(HERE / "layouts.py"))["validate"](data)
    check_runs(data)


def capture(data):
    check_samples(data)
    require(data["passed"] is True and not data["config"]["quick"], "need a full run")
    noisy = warnings(data)
    require(not noisy, "unstable cases " + ", ".join(noisy))
    measurements = data["summary"]
    return dict(signature=signature(data), limits=LIMITS, build=measurements["build"]["pel"],
                sizes={n: f["bytes"] for n, f in data["images"]["pel"]["functions"].items()},
                total=data["images"]["pel"]["kernels_bytes"],
                jobs={k: dict(stats=v["medians"]["pel"], paired=v["pel_ratio"]) for k, v in measurements["timings"].items()},
                overall=measurements["overall"])


def evaluate(data, reference):
    check_samples(data)
    require(not data["config"]["quick"] and data["passed"] is True and "scratch" in data
            and signature(data) == reference["signature"] and reference["limits"] == LIMITS, "incompatible access reference")
    base = reference["jobs"]
    summary = data["summary"]
    now = summary["timings"]
    require(now.keys() == base.keys() and summary["build"]["pel"].keys() == reference["build"].keys()
            and data["images"]["pel"]["functions"].keys() == reference["sizes"].keys(), "incomplete access reference")
    failures = []

    def check(key, category, value, original):
        factor, slack = LIMITS[category]
        if value > factor * original + slack:
            failures.append(key)

    for stage, cost in summary["build"]["pel"].items():
        for field, value in cost.items():
            check(stage + "/" + field, field, value, reference["build"][stage][field])
    image = data["images"]["pel"]
    check("total", "total_bytes", image["kernels_bytes"], reference["total"])
    for name, fn in image["functions"].items():
        check(name + "/bytes", "bytes", fn["bytes"], reference["sizes"][name])
    for name, entry in now.items():
        row = entry["medians"]["pel"]
        old = base[name]["stats"]
        check(name + "/rss", "rss_mib", row["peak_mib"], old["peak_mib"])
        if name.startswith("floor/"):
            continue
        for metric in ("ns", "cpu_ns"):
            check(name + "/" + metric, "time_ns", row[metric], old[metric])
        factor, slack = LIMITS["paired_ns"]
        slower = all(row[field] > old[field] * factor + slack for field in ("ns", "cpu_ns"))
        if slower and all(entry["pel_ratio"]["wall_ns"][lane] >
                          base[name]["paired"]["wall_ns"][lane] * LIMITS["paired_ratio"] for lane in ("c", "rust")):
            failures.append(name + "/paired")
    times = [name for name in now if not name.startswith("floor/")]
    overall = {m: geometric_mean(now[n]["medians"]["pel"][m] / base[n]["stats"][m] for n in times) for m in ("ns", "cpu_ns")}
    if max(overall.values()) > LIMITS["suite_time"]:
        failures.append("suite/time")
    require(summary["overall"].keys() == reference["overall"].keys(), "incompatible access groups")
    for group in (("all",) if data["suite"].get("identical") else ("all", "changed")):
        ratio = summary["overall"][group]["wall_ns"]
        original = reference["overall"][group]["wall_ns"]
        if min(ratio[lane] / original[lane] for lane in ("c", "rust")) > LIMITS["suite_paired"]:
            failures.append(group + "/paired")
    return dict(passed=not failures, failures=failures, warnings=warnings(data), relative_time=overall)


def release_summary(directory, data, verdict):
    return dict(evidence_sha256=sha(directory / "result.json"), budget=verdict,
                jobs=len(data["summary"]["timings"]), overall=data["summary"]["overall"],
                samples=sum(len(row["rows"]) for group in data["rounds"] for row in group),
                code_bytes={k: image["kernels_bytes"] for k, image in data["images"].items()},
                replay=data["crosscheck"]["replay"], scratch=data["scratch"])


def assess(directory, limits):
    data = json.loads((directory / "result.json").read_bytes())
    report["validate"](directory, data, current=True)
    verdict = evaluate(data, json.loads(limits.read_bytes()))
    return data, dict(verdict, sha256=sha(limits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check access timings, build costs, memory and code size.")
    parser.add_argument("directory", type=Path)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--capture", type=Path)
    modes.add_argument("--budget", type=Path)
    args = parser.parse_args()
    if args.capture:
        data = json.loads((args.directory / "result.json").read_bytes())
        report["validate"](args.directory, data, current=True)
        reference = capture(data)
        with args.capture.open("x") as output:
            json.dump(reference, output, indent=2, allow_nan=False)
            output.write("\n")
    else:
        _, verdict = assess(args.directory, args.budget)
        print(json.dumps(verdict, indent=2, allow_nan=False))
        require(verdict["passed"], "access costs exceeded budget")
