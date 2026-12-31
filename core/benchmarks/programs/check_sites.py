import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build
from measure import invoke


EXAMPLES = {"location": "after", "records": "pop", "size_diff": "difference"}


def command(folder, name, *args):
    out = folder / (name + ".json")
    err = folder / (name + ".log")
    cost = invoke([build.PEL, *args, "--json"], out, err, dict(os.environ), True)
    if cost["status"]:
        raise ValueError(f"{name} failed, see {out} and {err}")
    return json.loads(out.read_bytes()), cost


def check(folder, program, declaration, proposals, guide):
    bundle = folder / "proof"
    common = [declaration, "--program", program]
    interface = build.digest(declaration)
    image = build.digest(program)
    for i, proposal in enumerate(proposals):
        site = folder / "sites" / f"{i}.json"
        if json.loads(site.read_bytes()) != proposal or proposal["program"] != image:
            raise ValueError("unexpected mapping or executable")
        common.extend(("--site", site))
    produced, proof = command(folder, "check", "check", *common, *guide, "--out", bundle)
    replay, verify = command(folder, "verify", "verify", bundle, *common, "--python")
    if interface != build.digest(declaration) or image != build.digest(program):
        raise ValueError("the executable or declaration changed")
    multiple = len(proposals) > 1
    scope = "linked-sites" if multiple else "linked-site"
    for report in (produced, replay):
        sites = report["sites"] if multiple else [report["site"]]
        if (report["scope"] != scope or report["entry_status"] != "assumed" or
                report["program_status"] != "open" or sites != proposals):
            raise ValueError("unexpected proof scope or site")
    part = produced["component"]
    if not part["accepted"] or not replay["accepted"]:
        raise ValueError("the group was not accepted")
    made = part["ranges"] if multiple else [part]
    checked = replay["ranges"] if multiple else [replay]
    ranges = []
    for site, a, b in zip(proposals, made, checked, strict=True):
        receipt = b["receipt"]
        if not (a["accepted"] and b["accepted"] and b["python"] and
                a["interface"] == b["interface"] == interface and
                receipt == a["receipt"] and receipt["Accepted"] and receipt["Predicate"] == "sliced" and
                receipt["Symbol"] == site["symbol"] and receipt["Steps"] > 0 and
                receipt["Bytes"] >= site["offset"] + site["bytes"] and receipt["Linked"] == image):
            raise ValueError("a receipt differs from the selected instructions or declaration")
        print(f"{site['symbol']} +{site['offset']}  {site['bytes']} bytes  {receipt['Claim']}", flush=True)
        ranges.append(dict(site=site, interface=interface, receipt=receipt, reused=b.get("reused", {})))
    return dict(ranges=ranges, proof=proof, replay=verify)


def examine(run, output):
    summary = json.loads((run / "summary.json").read_bytes())
    if summary["pel_mode"] != "default":
        raise ValueError("use a default build, omit --keep-calls")
    builds = json.loads((run / "builds.json").read_bytes())
    programs = {name: run / "build" / name / "pel/run" for name in EXAMPLES}
    for name, path in programs.items():
        if build.digest(path) != builds[name]["pel"]["sha256"]:
            raise ValueError(f"{name} executable differs from the run")
    output.mkdir(parents=True)
    results = {}
    for name, function in EXAMPLES.items():
        app = build.ROOT / "examples" / name
        page = app / (function + ".peli")
        area = output / name
        area.mkdir()
        sites = area / "sites"
        search = [app, function] if name == "location" else [page]
        if name == "records":
            search.append("--expressions")
        report, cost = command(area, "discovery", "sites", *search, "--program", programs[name], "--out", sites)
        if report["reference"] != function or not report["proposals"]:
            raise ValueError(f"no range identified for {function}")
        if report.get("after_probe"):
            raise ValueError(f"{function} needs a separate entry condition for its first element")
        guide = ["--guide", sites / "guide.pel"] if name == "location" else []
        results[name] = check(area, programs[name], page, report["proposals"], guide)
        results[name]["discovery"] = cost
    result = dict(scope="linked-site", program_status="open", entry_status="assumed",
                  quick=summary["quick"], programs=results)
    (output / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print("Checked the selected ranges under their entry conditions. The callers remain open.")


def main():
    parser = argparse.ArgumentParser(description="Check inlined instructions in the default Pel benchmark executables.")
    parser.add_argument("run", type=Path, help="output of run.py")
    parser.add_argument("--out", type=Path, required=True, help="a new directory for proofs and receipts")
    args = parser.parse_args()
    try:
        examine(args.run.resolve(), args.out.resolve())
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
