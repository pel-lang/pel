from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
suite = runpy.run_path(str(HERE / "defaults.py"))["suite"]
require = suite.require
LIMITS = {"p50_s": .175, "p95_s": .680, "cpu_p50_s": .310, "rss_mib": 1100,
          "repeat_p95_s": .020, "invalid_cpu_s": 8.0}


def inspect(data, tools=None):
    suite.validate(data)
    require(list(data["cases"]) == list(suite.projects) and data["jobs"] == 4, "incomplete snapshot workload")
    if tools is not None:
        expected = {key: tools[key] for key in ("pel", "pel-check", "pel-prover")}
        require(data["tools"] == dict.fromkeys(suite.sides, expected), "snapshot measurements used different tools")
    total = data["summary"]["total"]
    summary = {}
    for side in suite.sides:
        edit, repeat = total["edit"][side], total["repeat"][side]
        invalid = [row[side] for case in data["cases"].values() for key, row in case["rows"].items()
                   if key.endswith("/invalid")]
        require(edit["confirmed_s"]["n"] == repeat["confirmed_s"]["n"] == 49
                and edit["memoized"] == 0 and repeat["memoized"] == 49 and len(invalid) == 1
                and edit["proof"]["hits"] > 0 and edit["checker"]["Hits"] > 0
                and edit["checker"]["Replayed"] > 0, "missing changed or unchanged snapshot requests")
        summary[side] = dict(p50_s=edit["confirmed_s"]["p50"], p95_s=edit["confirmed_s"]["p95"],
                             cpu_p50_s=edit["cpu_s"]["p50"], rss_mib=edit["peak_mib"]["maximum"],
                             repeat_p95_s=repeat["confirmed_s"]["p95"], invalid_cpu_s=invalid[0]["process"]["cpu_s"],
                             within_ms=edit["within_ms"], repeated_20_ms=repeat["within_ms"]["20"],
                             proof=edit["proof"], checker=edit["checker"])
    return summary


def assess(data, tools):
    runs = inspect(data, tools)
    for metric, threshold in LIMITS.items():
        values = [item[metric] for item in runs.values()]
        require(sum(values) / len(values) <= threshold, f"snapshot regression in {metric}: {values} over {threshold}")
    return dict(passed=True, runs=runs, limits=LIMITS)
