import json
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
tools = runpy.run_path(str(HERE / "systems_runtime_fixture.py"))
access, token = tools["access"], tools["token"]
facts = runpy.run_path(str(HERE.parent / "benchmarks/factbench.py"))
base, report = facts["base"], facts["report"]


def directory(test):
    out = tempfile.TemporaryDirectory()
    cleanup = test.addClassCleanup if isinstance(test, type) else test.addCleanup
    cleanup(out.cleanup)
    return Path(out.name)


def trial(folder, driver, suite, inputs, policies, bodies, counts):
    folder.mkdir(exist_ok=True)
    sha = base["sha"]
    cfg = facts["common"]["settings"](False)
    data = dict(schema=driver["SCHEMA"], host=tools["host"](base), passed=True, receipts={}, origins={}, images={}, builds={},
                suite=suite, config=cfg, inputs=inputs, harness={k: token(k) for k in ("driver", "calls", "floor")})
    data["cadence"] = dict(driver=sha(report["HERE"] / "layouts.py"))
    data["rounds"] = [[access["sample"](report, suite, cfg, *job) for job in batch]
                      for batch in report["plan"](suite, cfg)]
    for lane in ("c", "rust", *facts["PROVED"]):
        codes = bodies.get(lane)
        tools["image"](folder, data, lane, suite["library"], ["floor", *suite["widths"]], codes, sha)
        if lane in facts["PROVED"]:
            policy = json.loads(policies[lane].read_bytes())
            data["builds"][lane] = tools["receipt"](data, lane, policy, inputs["policies"][lane], count=counts[lane])
        else:
            build = data["builds"][lane] = access["build"](lane, {}, cfg["builds"])
            for row in [build["first"], *build["clean"]]:
                row["object_sha256"] = token(lane + suite.get("native", ""))
    tools["crosscheck"](data)
    data["summary"] = report["summarize"](data)
    return data


def comparison(folder, driver, record, counts, *args):
    suite = driver["suite"](*args)
    inputs = driver["inputs"](*(() if "native" in suite else args))
    policies = {}
    for lane in facts["PROVED"]:
        if "POLICY" in driver:
            policies[lane] = driver["POLICY"]
        elif driver["HERE"].name in ("variants", "nested", "leaf"):
            policies[lane] = driver["policy"](*args, lane)
        else:
            policies[lane] = driver["policy"](*(() if "native" in suite else args))
    previous = record.get("baseline", record.get("before"))
    if previous is None:
        previous = {symbol: digest if symbol.removeprefix(suite["library"] + "_") in suite["stable"] else None
                    for symbol, digest in record["code"].items()}
    return trial(folder, driver, suite, inputs, policies, dict(previous=previous, pel=record["code"]),
                 dict(zip(facts["PROVED"], counts, strict=True)))


def switches(folder, driver, record, name, *args):
    tests = dict(previous=record["control"], pel=record["switches"][0]["inventory"])
    bodies = {lane: {sym: item["code"] for sym, item in items.items()} for lane, items in tests.items()}
    counts = {lane: sum(len(item["proofs"]) for item in items.values()) for lane, items in tests.items()}
    policies = dict.fromkeys(tests, driver["policy"](name))
    return trial(folder, driver, driver["suite"](name, *args), driver["inputs"](name, *args),
                 policies, bodies, counts)
