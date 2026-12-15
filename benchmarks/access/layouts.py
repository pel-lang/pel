import argparse
import json
import os
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
bench = runpy.run_path(str(HERE / "compare.py"))
work, base, report, require, sha = (bench[k] for k in ("work", "base", "report", "require", "sha"))


def samples(build, data, idle):
    config = data["config"]
    rounds = data["rounds"] = []
    probes = base["Idle"](idle.seconds)
    cadence = data["cadence"] = dict(driver=sha(Path(__file__)))
    for i, batch in enumerate(report["plan"](data["suite"], config)):
        idle.before(f"round-{i + 1}")
        rows = []
        rounds.append(rows)
        for j, (job, seed, order) in enumerate(batch):
            records = {}
            for lane in order:
                image = build.out / ("bin-" + lane)
                probes.before(f"{i}/{j}/{lane}")
                text = bench["command"](image, *map(str, (*job, seed, config["target_ms"])))
                records[lane] = json.loads(text)
            record = dict(job=job, seed=str(seed), order=order, rows=records)
            report["check_sample"](data["suite"], config, record, job, seed, order)
            rows.append(record)
        print(f"Round {i + 1} completed, {len(rows)} cases per implementation", flush=True)
    probes.record(cadence)
    for lane in build.lanes:
        require(sha(build.out / ("bin-" + lane)) == data["images"][lane]["sha256"], "image changed during run")


def validate(data):
    record = data["cadence"]
    require(record["driver"] == sha(Path(__file__)) and ("idle" in record) == ("idle" in data), "wrong sampling driver")
    if "idle" in data:
        stages = [f"{i}/{j}/{lane}" for i, batch in enumerate(report["plan"](data["suite"], data["config"]))
                  for j, (_, _, order) in enumerate(batch) for lane in order]
        require(record["idle"]["limit"] == data["idle"]["limit"] and
                list(record["idle"]["groups"]) == stages, "incorrect load check order")
        bench["budget"]["check_pauses"](record["idle"], stages)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--suite", choices=report["suites"](), required=True)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--keep-work", action="store_true")
    args, idle = work["options"](parser)
    args.output = args.output.resolve()
    args.bin = args.bin.resolve()
    require(sys.platform == "darwin" and os.uname().machine == "arm64", "expected ARM64 macOS")
    suite, files, inputs = report["inputs"](args.suite)
    require("layouts" in suite, "expected a range benchmark")
    config = report["settings"](args.quick)
    data = dict(schema=report["SCHEMA"], passed=False, suite=suite, inputs=inputs, config=config)
    args.output.mkdir(parents=True)
    path = args.output / "result.json"
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, not args.keep_work) as scratch:
            build = bench["Access"](args, scratch, data, suite, files)
            build.run(config["builds"], args.quick, idle)
            samples(build, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        report["validate"](args.output, data, current=True)
        validate(data)
        data["passed"] = True
        base["write"](path, data)
        report["display"](data)


if __name__ == "__main__":
    main()
