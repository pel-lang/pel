import argparse
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
budget = runpy.run_path(str(HERE / "runbudget.py"))
require = budget["require"]


def paired(before, root, path):
    check = runpy.run_path(str(HERE / "runpair.py"))
    raw = json.loads(path.read_bytes())
    summary = check["audit"](before, root, raw)
    lane = raw["lane"]
    saved = json.loads((before / "result.json").read_bytes())
    assembly = budget["check_listing"](before / ("bin-" + lane + ".asm"), saved["images"][lane])
    rounds = {job: [] for job in summary["jobs"]}
    for sample in raw["samples"]:
        ns = {tag: row["wall_ns"] / row["calls"] for tag, row in sample["rows"].items()}
        rounds[sample["job"]].append([ns["before"], ns["after"]])
    change = dict(lane=lane, summary=summary, rounds=rounds, sha256=budget["sha"](path),
                  programs=raw["programs"], builds=saved["summary"]["builds"][lane], image=saved["images"][lane])
    return change, assembly


def payload(root, before=None, pair=None):
    raw = json.loads((root / "result.json").read_bytes())
    require(raw["passed"] is True and raw["summary"] == budget["summarize"](raw), "invalid native measurements")
    listing = {k: budget["check_listing"](root / ("bin-" + k + ".asm"), image)
               for k, image in raw["images"].items()}
    series = {key: {lane: [] for lane in rows} for key, rows in raw["summary"]["jobs"].items()}
    for sample in raw["samples"]:
        for lane, row in sample["rows"].items():
            series[sample["job"]][lane].append(row["wall_ns"] / row["calls"])
    control = {}
    subdir = root / "controls"
    if subdir.is_dir():
        data = json.loads((subdir / "result.json").read_bytes())
        control = runpy.run_path(str(HERE / "runcontrol.py"))["validate"](root, subdir, data)
        for label, image in data["images"].items():
            if label != "reference":
                listing[label] = budget["check_listing"](subdir / (label + ".asm"), image)
    change = None
    if pair is not None:
        change, listing["prior"] = paired(before, root, pair)
    return dict(change=change, host=raw["host"], config=raw["config"], images=raw["images"], builds=raw["summary"]["builds"],
                jobs=raw["summary"]["jobs"], traces=raw.get("crosscheck"), timings=series,
                load=raw.get("round_load"), idle=raw.get("idle"), noise=budget["DEFAULT_LIMITS"]["noise"],
                controls=control, asm=listing, sha256=budget["sha"](root / "result.json"),
                n=sum(len(x["rows"]) for x in raw["samples"]), elapsed=raw["elapsed_s"])


def render(data):
    template = (HERE / "runreport.html").read_text()
    require(template.count("@@EVIDENCE@@") == 1, "invalid native report template")
    raw = json.dumps(data, allow_nan=False, separators=(",", ":"))
    return template.replace("@@EVIDENCE@@", raw.replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026"))


def main():
    cli = argparse.ArgumentParser(description="Create a self-contained HTML comparison from a native benchmark.")
    cli.add_argument("measurements", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--before", type=Path, help="archive of the previous build")
    cli.add_argument("--pair", type=Path, help="saved, interleaved comparison with the previous build")
    args = cli.parse_args()
    if bool(args.before) != bool(args.pair):
        cli.error("--before and --pair are used together")
    html = render(payload(args.measurements, args.before, args.pair))
    with args.output.open("x") as out:
        out.write(html)
    print("Saved native performance report in", args.output)


if __name__ == "__main__":
    main()
