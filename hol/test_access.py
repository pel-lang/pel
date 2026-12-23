from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "benchmarks/access"
gate = runpy.run_path(str(HERE / "budget.py"))
report = gate["report"]
LANES = report["LANES"]
trial = runpy.run_path(str(Path(__file__).with_name("access_fixture.py")))["trial"]


class AccessChecks(unittest.TestCase):
    def directory(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def test_separate_measurements(self):
        check = gate["check_runs"]
        row = dict(calibrated=64, calibration_ns=16_000_001, passes=1024, calls=1024, wall_ns=420_000_000, cpu_ns=400_000_000,
                   rss_bytes=4111, check="bf" * 8, runs=[[26_250_000, 25_000_000, 4096 + i, "bf" * 8] for i in range(16)])
        data = dict(suite={"layouts": [[7, 1]]}, config={"target_ms": 16}, rounds=[[dict(rows={"pel": row})]])
        check(data)
        for field, value in [("calibration_ns", 15_999_999), ("calibrated", True), ("calibrated", 63), ("passes", 512),
                             ("calls", 2048), ("check", "00" * 8), ("runs", row["runs"][:15]), ("runs", None),
                             ("cpu_ns", 399_999_999), ("wall_ns", 419_999_999), ("rss_bytes", 4110)]:
            with self.subTest(field=field), patch.dict(row, {field: value}), self.assertRaises(ValueError):
                check(data)
        for field, value in enumerate([0, 200_000_000, False, "cf" * 8]):
            changed = deepcopy(row["runs"])
            changed[2][field] = value
            with self.subTest(field=field), patch.dict(row, {"runs": changed}), self.assertRaises(ValueError):
                check(data)
        with patch.dict(row, {"calibrated": 63, "passes": 1008, "calls": 1008}), self.assertRaises(ValueError):
            check(data)
        check(dict(suite={}))

    def test_load_before_each_observation(self):
        driver = HERE / "layouts.py"
        verify = runpy.run_path(str(driver))["validate"]
        suite = report["inputs"]("ranges")[0]
        config = report["settings"](True)
        keys = [f"{i}/{j}/{lane}" for i, batch in enumerate(report["plan"](suite, config))
                for j, (_, _, order) in enumerate(batch) for lane in order]
        groups = {k: [0.02] for k in keys}
        groups[keys[0]] = [0.9, 0.25]
        probes = dict(limit=300, paused=1, groups=groups)
        cadence = dict(driver=gate["sha"](driver), idle=probes)
        data = dict(suite=suite, config=config, idle=dict(limit=300), cadence=cadence)
        verify(data)
        for field, value in (("driver", "0" * 64), ("idle", dict(probes, paused=2)),
                             ("idle", dict(probes, groups=dict(reversed(list(groups.items()))))),
                             ("idle", dict(probes, groups=dict(list(groups.items())[1:]))),
                             ("idle", dict(probes, groups=groups | {keys[0]: [0.8, 0.4]}))):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify(dict(data, cadence=cadence | {field: value}))

    def test_control_groups(self):
        groups = report["groups"]
        suite = dict(widths={"a": 1, "b": 1}, stable=["b"])
        self.assertEqual(groups(suite), dict(changed={"a"}, stable={"b"}, all={"a", "b"}))
        self.assertEqual(groups(dict(suite, stable=[])), dict(changed={"a", "b"}, all={"a", "b"}))
        same = dict(suite, stable=["a", "b"], identical=True)
        self.assertEqual(groups(same), dict(stable={"a", "b"}, all={"a", "b"}))
        for altered in (dict(same, identical=False), dict(suite, identical=True), dict(same, expanded=["a"]),
                        dict(same, stable=["a", "a", "b"]), dict(suite, stable=["missing"]), dict(same, identical=1)):
            with self.subTest(suite=altered), self.assertRaisesRegex(ValueError, "wrong control group"):
                groups(altered)

    def test_library_modes(self):
        env = runpy.run_path(str(ROOT / "hol/library.py"))["build_environment"]
        self.assertEqual(env({"PATH": "/bin", "PEL_FAST": "1", "PEL_APPROVED": "1"}, False),
                         {"PEL_JOBS": "2", "PATH": "/bin"})
        self.assertEqual(env({"PEL_OPT": "0", "PEL_JOBS": "3"}, True),
                         {"PEL_FAST": "1", "PEL_OPT": "0", "PEL_JOBS": "3"})
        limits = {"PEL_CLAUSE_SECS": "200", "PEL_SEP_SECS": "900"}
        self.assertEqual(env(dict(limits, PEL_ADMIT="1"), False), dict(limits, PEL_JOBS="2"))
        for mode in ("", "future", "loop ", "INLINE"):
            with self.subTest(mode=mode), self.assertRaisesRegex(ValueError, "optimization mode"):
                env({"PEL_OPT": mode}, True)
        for family in report["suites"]():
            suite = report["inputs"](family)[0]
            modes = suite.get("modes", suite)
            for key in ("before", "after"):
                mode = modes[key]
                with self.subTest(family=family, mode=mode):
                    self.assertEqual(env({"PEL_OPT": mode}, True)["PEL_OPT"], mode)

    def test_linked_bodies(self):
        locate = report["layout"]
        shared = {"a": [0, 12], "b": [0, 0], "c": [16, 8]}
        self.assertEqual(locate(shared, shared, False), {"a": "a", "b": "a", "c": "c"})
        with self.assertRaises(ValueError):
            locate(shared, shared, True)
        with self.assertRaises(ValueError):
            locate(shared, ("a", "c"), False)
        for key, loc in (("a", [0, 0]), ("a", [0, 24]), ("b", [0, 12]), ("c", [8, 4]), ("b", [4, 0]),
                         ("c", [16, 3]), ("c", [15, 8]), ("c", [16, 0]), ("c", [16, -4])):
            with self.subTest(item=key, location=loc), self.assertRaises(ValueError):
                locate({**shared, key: loc}, shared, False)

    def test_traffic(self):
        width = report["work_bytes"]
        suite = dict(layouts=[[11, 0], [11, 1]], widths={"copy": 8, "shrink": 1}, copies={"copy": [0], "shrink": []})
        self.assertEqual(width(suite, ("copy", 11, 0)), 88)
        self.assertEqual(width(suite, ("copy", 11, 1)), 0)
        self.assertEqual(width(suite, ("shrink", 11, 1)), 0)
        self.assertEqual(width(suite, ("floor", 11, 0)), 0)

    def test_schedule(self):
        settings = report["settings"](False)
        self.assertTrue(report["suites"]())
        for family in report["suites"]():
            suite, files, identity = report["inputs"](family)
            self.assertEqual(identity["sources"]["pel"], identity["sources"]["previous"])
            self.assertTrue(all(n + ".pel" in files for n in suite["widths"]))
            batches = list(report["plan"](suite, settings))
            jobs = report["jobs"](suite)
            self.assertEqual(len(batches), 12)
            self.assertEqual(batches, list(report["plan"](suite, settings)))
            for batch in batches:
                self.assertCountEqual([j for j, _, _ in batch], jobs)
            for job in jobs:
                cases = [(s, order) for batch in batches for name, s, order in batch if name == job]
                self.assertEqual(len(set(s for s, _ in cases)), 12)
                for pos in range(4):
                    self.assertEqual(Counter(o[pos] for _, o in cases), {lane: 3 for lane in LANES})
                adjacent = Counter((a, b) for _, o in cases for a, b in zip(o, o[1:]))
                self.assertEqual(adjacent, {(a, b): 3 for a in LANES for b in LANES if a != b})

    def test_timing_and_checksum(self):
        family = report["suites"]()[0]
        suite, _, _ = report["inputs"](family)
        config = report["settings"](False)
        job, seed, order = next(report["plan"](suite, config))[0]
        name, n, offset = job
        row = dict(name=name, buffer=n, start=offset, seed=seed, width=report["work_bytes"](suite, job),
                   passes=64, calls=64 if "layouts" in suite else n * 4, wall_ns=21000000, cpu_ns=20000000, rss_bytes=2000000, check="a" * 16)
        record = dict(job=job, seed=str(seed), order=order, rows={k: row.copy() for k in order})
        check = report["check_sample"]
        check(suite, config, record, job, seed, order)
        for field, value in (("name", ""), ("buffer", n + 16), ("start", offset + 1), ("seed", seed + 1),
                             ("width", 99), ("passes", 63), ("calls", 0), ("calls", True), ("wall_ns", 4000),
                             ("cpu_ns", 400), ("rss_bytes", -1), ("check", "b" * 16)):
            changed = deepcopy(record)
            changed["rows"]["pel"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                check(suite, config, changed, job, seed, order)
        with self.assertRaises(ValueError):
            check(suite, config, record, job, seed, order[::-1])

    def test_replay_and_machine_code(self):
        directory = self.directory()
        for family in report["suites"]():
            data, _ = trial(report, directory, family)
            report["validate"](directory, data, current=True)
            self.assertTrue(data["passed"])
            self.assertEqual(data["suite"]["after"], family)
            sample = data["rounds"][0][0]
            name = next(iter(data["suite"]["widths"]))
            symbol = data["suite"]["library"] + "_" + name
            replay = data["crosscheck"]["replay"]
            for field, value in (("images.pel.listing_sha256", "0" * 64),
                                 ("images.previous.kernels_bytes", 4), ("images.pel.layout", {}),
                                 (f"images.pel.functions.{name}.sha256", "0" * 64),
                                 (f"origins.previous.{name}.given", ["main"]),
                                 (f"receipts.pel.exports.{symbol}.verified", False),
                                 (f"receipts.pel.exports.{symbol}.checked_theorems", ["program_machine_code"]),
                                 (f"receipts.previous.body_sha256.{symbol}", "0" * 64),
                                 ("receipts.previous.linked", []), ("inputs.sources.pel", {}),
                                 ("harness.floor", ""), ("builds.pel.unchanged", []),
                                 ("builds.previous.first.project_proofs.reused", 1),
                                 ("crosscheck.replay", replay.replace("unchecked: 0", "unchecked: 1")),
                                 ("crosscheck.replay", replay.replace(" traces,", "0 traces,", 1)),
                                 ("rounds", [[sample]]), ("summary.overall", {})):
                with self.subTest(family=family, field=field):
                    target = data
                    *parts, last = field.split(".")
                    for part in parts:
                        target = target[part]
                    saved = target[last]
                    try:
                        target[last] = value
                        with self.assertRaises((ValueError, SystemExit)):
                            report["validate"](directory, data)
                    finally:
                        target[last] = saved

    def test_candidate_measurements(self):
        check = runpy.run_path(str(ROOT / "hol/candidate.py"))["access_costs"]
        self.assertEqual(check({}, {}, {}, {}, {}, dict(seconds={})), {})
        family = "inline"
        name = "access-" + family
        directory = self.directory()
        fixture, _ = trial(report, directory, family)
        (directory / "result.json").write_text(json.dumps(fixture, allow_nan=False))
        section = "benchmarks/access/"
        prefix = "pel-tools/share/pel/"
        budget = section + "budget-" + family + ".json"
        suite = section + "suite-" + family + ".json"
        data, verdict = gate["assess"](directory, ROOT / budget)
        files = {name + "/result.json": directory / "result.json",
                 prefix + budget: ROOT / budget, prefix + suite: ROOT / suite}
        sha = gate["sha"]
        source = dict(data["inputs"]["files"])
        source[budget] = sha(ROOT / budget)
        source.update({"examples/composelib/" + f: h for f, h in data["inputs"]["sources"]["pel"].items()})
        hashes = {prefix + p: h for p, h in source.items()}
        hashes.update({name + "/" + k + ".asm": sha(directory / (k + ".asm")) for k in LANES})
        summary = gate["release_summary"](directory, data, verdict)
        result = dict(seconds={name: 1.}, access={family: summary})
        tools = {k: v for k, v in data["host"]["tools"].items() if k.startswith("pel")}
        replay = data["host"]["checkers"]
        expected = check(files, hashes, source, tools, replay, result)
        self.assertEqual(expected[family]["jobs"], len(report["jobs"](data["suite"])))
        self.assertGreater(expected[family]["replay"]["traces"], 0)
        bad = "2" * 64
        for location, field, value in [
            (hashes, prefix + budget, bad),
            (hashes, prefix + suite, bad),
            (hashes, name + "/pel.asm", bad),
            (source, "examples/composelib/blend.pel", bad),
            (tools, "pel", bad),
            (replay, "check.py", bad),
            (summary, "samples", 0),
            (summary, "replay", ""),
            (result, "access", {}),
            (result, "seconds", {}),
        ]:
            with self.subTest(field=field), patch.dict(location, {field: value}), self.assertRaises(ValueError):
                check(files, hashes, source, tools, replay, result)

    def test_reference(self):
        directory = self.directory()
        for family in report["suites"]():
            data, reference = trial(report, directory, family)
            verdict = gate["evaluate"](data, reference)
            self.assertTrue(verdict["passed"])
            self.assertFalse(verdict["warnings"])
            baseline = json.loads(json.dumps(gate["capture"](data), allow_nan=False))
            self.assertEqual(gate["evaluate"](data, baseline),
                             dict(passed=True, failures=[], warnings=[], relative_time=dict(ns=1., cpu_ns=1.)))
            for field in ("signature", "limits", "sizes", "total"):
                self.assertEqual(baseline[field], reference[field])
            self.assertEqual(baseline["jobs"].keys(), reference["jobs"].keys())
            self.assertEqual(baseline["overall"], data["summary"]["overall"])
            self.assertEqual(baseline["build"], data["summary"]["build"]["pel"])
            for key, value in baseline["jobs"].items():
                timing = data["summary"]["timings"][key]
                self.assertEqual(value, dict(stats=timing["medians"]["pel"], paired=timing["pel_ratio"]))
            with patch.dict(data["config"], quick=True):
                with self.assertRaises(ValueError):
                    gate["capture"](data)
                with self.assertRaises(ValueError):
                    gate["evaluate"](data, reference)
            key = next(k for k in reference["jobs"] if not k.startswith("floor/"))
            timing = data["summary"]["timings"][key]
            timing["medians"]["pel"]["relative_mad"] = .99
            with self.assertRaises(ValueError):
                gate["capture"](data)
            for metric in ("ns", "cpu_ns", "peak_mib"):
                timing["medians"]["pel"][metric] = reference["jobs"][key]["stats"][metric] * 30
            for lane in ("c", "rust"):
                timing["pel_ratio"]["wall_ns"][lane] = reference["jobs"][key]["paired"]["wall_ns"][lane] * 30
                data["summary"]["overall"]["all"]["wall_ns"][lane] = reference["overall"]["all"]["wall_ns"][lane] * 30
            data["images"]["pel"]["kernels_bytes"] *= 2
            data["summary"]["build"]["pel"]["clean"]["cpu_s"] = reference["build"]["clean"]["cpu_s"] * 6
            result = gate["evaluate"](data, reference)
            self.assertFalse(result["passed"])
            self.assertEqual(result["warnings"], [key + "/pel"])
            self.assertTrue({"total", "clean/cpu_s", "all/paired", key + "/paired",
                             key + "/ns", key + "/cpu_ns", key + "/rss"} <= set(result["failures"]))


if __name__ == "__main__":
    unittest.main()
