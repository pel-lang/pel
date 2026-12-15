import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
layouts = runpy.run_path(str(HERE / "layouts.py"))
bench = layouts["bench"]
report, base, budget, work, require, sha = (bench[k] for k in ("report", "base", "budget", "work", "require", "sha"))
LANES, PROVED = report["LANES"], report["PROVED"]
SCHEMA = "pel-stack-comparison-1"


def policy(suite, lane):
    suffix = "" if lane == "previous" else "-" + suite["modes"]["after"]
    return ROOT / "hol" / "clients" / (suite["library"] + suffix + ".policy")


def claims(spec, before, after):
    left, right = deepcopy(before), deepcopy(after)
    bounds = {}
    for name in spec["widths"]:
        symbol = spec["library"] + "_" + name
        old, new = (p["exports"][symbol] for p in (left, right))
        values = [p.pop("stack_bytes") for p in (old, new)]
        require(all(type(x) is int and x >= 0 and x % 16 == 0 for x in values), "invalid stack requirement")
        keys = [p["theorem_sha256"].pop("program_machine_code") for p in (old, new)]
        require(all(budget["digest"](x) for x in keys) and (keys[0] == keys[1]) == (values[0] == values[1]),
                "machine claims disagree with stack change")
        if name in spec["stable"]:
            require(values[0] == values[1], "unstable stack control")
        bounds[name] = dict(zip(PROVED, values))
    require(left == right, "library policies have different contracts or ABI")
    return bounds


def inputs(family):
    path = HERE / f"frame-{family}.json"
    config = json.loads(path.read_bytes())
    require(config["after"] == family and config["before"] != family
            and all(re.fullmatch(r"[a-z][a-z0-9_]*", config[k]) for k in ("source", "before", "after")),
            "invalid stack comparison")
    suite, files, hashes = report["inputs"](config["source"])
    suite.pop("identical", None)
    mode = config.get("optimized", config["after"])
    require(isinstance(mode, str) and re.fullmatch(r"[a-z][a-z0-9_]*", mode)
            and mode != config["before"], "invalid optimized compiler mode")
    suite.update(config, modes=dict(before=config["before"], after=mode))
    report["groups"](suite)
    policies = {k: policy(suite, k) for k in PROVED}
    hashes["stack"] = claims(suite, *(json.loads(p.read_bytes()) for p in policies.values()))
    hashes["policy"] = {k: sha(p) for k, p in policies.items()}
    for p in (path, Path(__file__).resolve(), *policies.values()):
        hashes["files"][str(p.relative_to(ROOT))] = sha(p)
    return suite, files, hashes


def normalized(text, stack):
    head = "theorem program_machine_code:"
    require(text.count(head) == 1, "ambiguous entry theorem")
    theorem, proof, _ = text.split(head, 1)[1].partition("\nproof\n")
    require(proof and theorem.count(f"stack R W r {stack} ") == 1, "wrong stack theorem")
    body = theorem.replace(f"stack R W r {stack} ", "stack R W r <frame> ")
    body = body.replace(f"r 31 <= x + {stack} /\\ x < r 31", "r 31 <= x + <frame> /\\ x < r 31")
    for slot in range(31):
        address = f"r {slot} + i"
        suffix = f" /\\ {address} < r 31"
        start = f"r 31 <= {address} + "
        body = body.replace(start + str(stack) + suffix, start + "<frame>" + suffix)
    return hashlib.sha256(body.encode()).hexdigest()


class Build(bench["Access"]):
    def policy(self, lane):
        return policy(self.suite, lane)

    def reports(self, lane, app, kit, receipt):
        origins, roots = super().reports(lane, app, kit, receipt)
        for name, root in zip(self.suite["widths"], roots, strict=True):
            n = origins[name]["stack"]
            require(n == self.result["inputs"]["stack"][name][lane], "wrong stack bound")
            origins[name]["entry"] = normalized((root / "program.thy").read_text(), n)
        return origins, roots


def check_policy(suite, lane, receipt):
    reviewed = json.loads(policy(suite, lane).read_bytes())
    require(receipt["verified"] is True
            and all(receipt[k] == reviewed[k] for k in ("format", "name", "abi"))
            and receipt["exports"].keys() == reviewed["exports"].keys(), "wrong library identity")
    for symbol, terms in reviewed["exports"].items():
        result = receipt["exports"][symbol]
        encoded = (json.dumps(terms, indent=2, ensure_ascii=False) + "\n").encode()
        require(result["verified"] is True and result["target"] == terms["format"]
                and result["stack_bytes"] == terms["stack_bytes"]
                and result["policy_sha256"] == hashlib.sha256(encoded).hexdigest()
                and sorted(result["checked_theorems"]) == sorted(terms["theorem_sha256"]),
                "wrong export policy " + symbol)


def validate(output, data):
    config, suite = data["config"], data["suite"]
    spec, _, hashes = inputs(suite["after"])
    require(data["schema"] == SCHEMA and spec == suite and hashes == data["inputs"], "comparison inputs changed")
    require(type(config["quick"]) is bool and config == report["settings"](config["quick"])
            and data["host"]["machine"] == "arm64" and data["host"]["system"] == "Darwin"
            and tuple(data["host"]["cflags"]) == base["CFLAGS"] and tuple(data["host"]["rustflags"]) == base["RFLAGS"]
            and data["images"].keys() == data["builds"].keys() == set(LANES)
            and data["origins"].keys() == data["receipts"].keys() == set(PROVED)
            and data["harness"].keys() == {"driver", "calls", "floor"}
            and all(budget["digest"](x) for x in data["harness"].values()), "incomplete comparison")
    for lane in LANES:
        lane_inputs = dict(hashes, policy=hashes["policy"].get(lane))
        report["check_image"](output, dict(data, inputs=lane_inputs), lane)
        if lane in PROVED:
            check_policy(suite, lane, data["receipts"][lane])
    images = data["images"]
    require(len({v["dispatcher_bytes"] for v in images.values()}) == 1
            and len({v["functions"]["floor"]["sha256"] for v in images.values()}) == 1, "nonuniform driver")
    for name, bounds in hashes["stack"].items():
        for lane in PROVED:
            origin = data["origins"][lane][name]
            require(origin["stack"] == bounds[lane] and budget["digest"](origin["entry"])
                    and origin["entry"] == data["origins"]["previous"][name]["entry"], "entry theorem or stack differs")
        a, b = (images[k]["functions"][name] for k in PROVED)
        if name in suite["stable"]:
            require(a == b, "unstable control " + name)
        else:
            growth = name in suite["expanded"]
            require(a["sha256"] != b["sha256"] and (a["bytes"] < b["bytes"] if growth else a["bytes"] > b["bytes"]),
                    "unexpected code change " + name)
    if not config["quick"]:
        base["check_replay"]("stack comparison", data["crosscheck"]["replay"], "all")
        budget["check_build"](data["crosscheck"]["cost"])
    budget["check_idle"](data, config["rounds"], builds=config["builds"] + 1, replay=not config["quick"])
    for records, expected in zip(data["rounds"], report["plan"](suite, config), strict=True):
        for record, args in zip(records, expected, strict=True):
            report["check_sample"](suite, config, record, *args)
    runpy.run_path(str(HERE / "budget.py"))["check_samples"](data)
    require(data["summary"] == report["summarize"](data), "inconsistent summaries")
    stats = data["scratch"]
    require(0 < stats["retained_bytes"] < stats["distinct_bytes"] <= stats["apparent_bytes"]
            and not list(output.glob("scratch-*.noindex")), "unfinished cleanup")


def main():
    parser = argparse.ArgumentParser(description="Compare verified compiler modes with different stack requirements.")
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path)
    parser.add_argument("--suite", choices=sorted(p.stem[6:] for p in HERE.glob("frame-*.json")))
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--check", action="store_true")
    args, idle = work["options"](parser)
    args.output = args.output.resolve()
    path = args.output / "result.json"
    if args.check:
        data = json.loads(path.read_bytes())
        validate(args.output, data)
        require(data["passed"] is True, "run did not finish")
        report["display"](data)
        return
    require(args.bin and args.suite and sys.platform == "darwin" and os.uname().machine == "arm64",
            "expected --bin and --suite on ARM64 macOS")
    args.bin = args.bin.resolve()
    suite, files, hashes = inputs(args.suite)
    config = report["settings"](args.quick)
    data = dict(schema=SCHEMA, passed=False, suite=suite, inputs=hashes, config=config)
    args.output.mkdir(parents=True)
    with base["partial_result"](path, data, idle):
        with work["workspace"](args.output, data, True) as scratch:
            build = Build(args, scratch, data, suite, files)
            build.run(config["builds"], args.quick, idle)
            layouts["samples"](build, data, idle)
        idle.record(data)
        data["summary"] = report["summarize"](data)
        validate(args.output, data)
        data["passed"] = True
        base["write"](path, data)
        report["display"](data)


if __name__ == "__main__":
    main()
