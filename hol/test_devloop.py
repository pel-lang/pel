from copy import deepcopy
from pathlib import Path
import json
import os
import random
import runpy
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
checker = runpy.run_path(str(HERE / "checkall.py"))
groups_of = checker["groups_of"]
budget = runpy.run_path(str(HERE / "loopbudget.py"))
assess = budget["assess"]
QUICK, FULL = budget["QUICK"], budget["FULL"]


class Measurements(unittest.TestCase):
    def test_process_tree(self):
        measure = runpy.run_path(str(HERE / "measure.py"))
        rows = [(21, 20, 21, 10), (31, 29, 31, 11), (24, 1, 21, 12), (29, 21, 29, 17),
                (33, 29, 31, 19), (20, 1, 20, 25), (22, 20, 20, 90)]
        self.assertEqual(measure["group_kib"](21, rows), 69)

    def test_timeout_is_not_a_measurement(self):
        measure = runpy.run_path(str(HERE / "measure.py"))["measure"]
        with tempfile.TemporaryDirectory() as tmp, self.assertRaisesRegex(ValueError, "timeout"):
            measure([sys.executable, "-I", "-B", "-c", "import signal\nsignal.pause()"],
                    cwd=tmp, env=os.environ, log=Path(tmp) / "timeout", timeout=0.05, interval=0.01)

    def test_descendant_usage_and_status(self):
        measure = runpy.run_path(str(HERE / "measure.py"))["measure"]
        child = ("import time\n"
                 "data = bytearray(b'x') * (32 << 20)\n"
                 "end = time.process_time() + 0.12\n"
                 "while time.process_time() < end:\n"
                 "    data[0] ^= 1\n")
        parent = ("import subprocess, sys\n"
                  "subprocess.run([sys.executable, '-I', '-B', '-c', sys.argv[1]], check=True)\n"
                  "sys.exit(7)\n")
        with tempfile.TemporaryDirectory() as tmp:
            row = measure([sys.executable, "-I", "-B", "-c", parent, child],
                          cwd=tmp, env=os.environ, log=Path(tmp) / "usage")
        self.assertEqual(row["status"], 7)
        self.assertGreaterEqual(row["cpu_s"], 0.12)
        self.assertAlmostEqual(row["user_s"] + row["system_s"], row["cpu_s"], places=5)
        self.assertGreater(row["wall_s"], 0)
        self.assertGreater(row["samples"], 0)
        self.assertGreaterEqual(row["peak_mib"], 32)
        self.assertEqual(row["peak_mib"], max(row["group_rss_mib"], row["maxrss_mib"]))


class ReplayReports(unittest.TestCase):
    def setUp(self):
        self.name = "a folder: with spaces/a.holproof"
        self.file = (f"file {self.name}: 314 steps, 2 lemmas, 1 theorems, 821 bytes, "
                     f"9 sealed kept at most, 0.2 s, sha256 {'a' * 64}\n")
        self.names = f"names {self.name}: first last\n"

    def read(self, report):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "report.log"
            path.write_text(report)
            return checker["collect"](path)

    def test_replay_agreement(self):
        text = self.file + self.names
        first, errors, _ = self.read(text)
        self.assertFalse(errors)
        self.assertEqual(len(first), 1)
        changed = text.replace("0.2 s", "92.8 s").replace("first last", "last first")
        other, errors, _ = self.read(changed)
        self.assertFalse(errors)
        self.assertEqual(first, other)
        for old, new in [("314", "313"), ("2 lemmas", "3 lemmas"), ("1 theorems", "0 theorems"),
                         ("821", "822"), ("a" * 64, "b" * 64), ("first", "other")]:
            other, errors, _ = self.read(text.replace(old, new))
            self.assertFalse(errors)
            self.assertEqual(len(checker["disagreements"](first, other)), 1)

    def test_report_coverage(self):
        for invalid in (self.file, self.names, self.file * 2 + self.names, self.file + self.names * 2,
                        self.file.replace("a" * 64, "bad") + self.names):
            self.assertTrue(self.read(invalid)[1])
        good, errors, _ = self.read(self.file + f"names {self.name}: \n")
        self.assertFalse(errors)
        self.assertEqual(good[self.name][-1], frozenset())


    def test_fixed_graph(self):
        compare = runpy.run_path(str(HERE / "replaybench.py"))["summary"]
        graph = {self.name: []}
        digests = {self.name: "a" * 64}
        want = {"go": set(graph), "py": set(graph)}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = self.file + self.names
            for prefix in ("go0", "go1", "py0"):
                (root / f"{prefix}.list").write_text(json.dumps([self.name]) + "\n")
                (root / f"{prefix}.log").write_text(original)
            result, digest = compare(root, graph, digests, want)
            self.assertEqual(result["go"]["read_bytes"], 2 * result["go"]["unique_bytes"])
            self.assertEqual(result["py"]["steps"], 314)
            for prefix in ("py0", "go1"):
                path = root / f"{prefix}.log"
                path.write_text(original.replace("first", "other"))
                with self.assertRaises(ValueError):
                    compare(root, graph, digests, want)
                path.write_text(original)
            (root / "go1.list").write_text(json.dumps([self.name, "unknown"]))
            with self.assertRaises(ValueError):
                compare(root, graph, digests, want)
            (root / "go1.log").unlink()
            self.assertEqual(digest, compare(root, graph, digests, want)[1])
            (root / "py0.log").unlink()
            with self.assertRaises(ValueError):
                compare(root, graph, digests, want)


class Schedule(unittest.TestCase):
    def test_wide_root(self):
        closure = {"model": set(), "app": {"model"}}
        for i in range(100):
            closure[f"unit{i}"] = {"model"}
            closure["app"].add(f"unit{i}")
        sizes = {p: 100 if p == "model" else 1 for p in closure}
        groups = groups_of(list(closure), closure, sizes, 4)
        self.assertEqual(len(groups), 1)
        self.assertEqual(groups[0]["targets"], ["app"])
        self.assertEqual(groups[0]["files"], set(closure))
        self.assertEqual(groups[0]["cost"], sum(sizes.values()))

    def test_parallel(self):
        closure = {f"lib{i}": set() for i in range(8)}
        sizes = {p: 1 for p in closure}
        groups = groups_of(list(closure), closure, sizes, 4)
        self.assertEqual([g["cost"] for g in groups], [2] * 4)
        self.assertFalse(groups_of([], closure, sizes, 1))

    def test_bad_graph(self):
        with self.assertRaises(ValueError):
            groups_of(["x", "y"], {"x": {"y"}, "y": {"x"}}, {"x": 1, "y": 1}, 4)
        with self.assertRaises(ValueError):
            groups_of(["x"], {"x": set()}, {"x": 1}, 0)

    def test_replay_coverage(self):
        rng = random.Random(76)
        for _ in range(100):
            nodes = range(rng.randrange(1, 100))
            deps, closure = {}, {}
            for i in nodes:
                deps[i] = rng.sample(range(i), rng.randrange(min(i, 5) + 1))
                closure[i] = set(deps[i]).union(*(closure[j] for j in deps[i]))
            targets = rng.sample(nodes, rng.randrange(1, len(nodes) + 1))
            sizes = {i: rng.randrange(1, 10000) for i in nodes}
            expected = set(targets)
            todo = targets[:]
            while todo:
                for j in deps[todo.pop()]:
                    if j not in expected:
                        expected.add(j)
                        todo.append(j)
            jobs = rng.randrange(1, 8)
            groups = groups_of(targets, closure, sizes, jobs)
            self.assertLessEqual(len(groups), jobs)
            self.assertEqual(set().union(*(g["files"] for g in groups)), expected)
            self.assertEqual(groups, groups_of(targets[::-1], closure, sizes, jobs))
            for g in groups:
                self.assertTrue(set(g["targets"]) <= g["files"])
                self.assertTrue(all(set(deps[n]) <= g["files"] for n in g["files"]))
                self.assertEqual(g["cost"], sum(sizes[i] for i in g["files"]))


class ToolBudget(unittest.TestCase):
    def setUp(self):
        costs = {k: 1 for k in budget["COSTS"]}
        phases = ("cold", "warm", "compiler", "prover", "kernel")
        rows = {p: dict(**costs, status=0, targets={"a": p != "cold", "b": p == "warm"},
                        fresh=int(p != "cold") + int(p == "warm"), count=2, target_bytes=100)
                for p in phases}
        self.result = dict(schema="pel-toolbench-1", jobs=4, trials={"iterate": [rows]})
        self.budget = dict(schema="pel-toolbench-budget-1", jobs=4, profile="iterate", targets=["a", "b"],
                           limits={k: [1.5, 0.1] for k in budget["COSTS"]}, max_target_bytes=150,
                           reference={p: dict(**costs, rebuilt=2 - rows[p]["fresh"]) for p in phases})

    def test_rebuilt_targets_and_disk(self):
        self.assertTrue(budget["assess_tools"](self.result, self.budget)["passed"])
        rows = self.result["trials"]["iterate"][0]
        rows["kernel"]["target_bytes"] = 151
        rows["warm"]["targets"]["a"] = False
        with self.assertRaises(ValueError):
            budget["assess_tools"](self.result, self.budget)
        rows["warm"]["fresh"] = 1
        self.assertEqual(len(budget["assess_tools"](self.result, self.budget)["failures"]), 2)


class ScaleBudget(unittest.TestCase):
    def setUp(self):
        costs = {k: 1 for k in budget["COSTS"]}
        sources = {"pel.toml": "a", "main.pel": "b"}
        rows = {p: dict(**costs, status=int(p == "invalid")) for p in budget["SCALE"]}
        profiles = {p: dict(prover_processes=0, proof_requests=100, proof_hits=100,
                            auxiliary_requests=50, auxiliary_hits=50) for p in budget["SCALE_BUILD"]}
        self.result = dict(schema="pel-scale-1", strict=True, jobs=4, sources=sources,
                           profiles=profiles, measurements=rows)
        self.budget = dict(schema="pel-scale-budget-1", jobs=4, inputs=budget["scale_signature"](sources),
                           limits={k: [1.5, 0.1] for k in budget["COSTS"]},
                           reference={p: dict(**costs, provers=0, misses=0, auxiliary_misses=0) for p in rows})

    def test_costs_and_search(self):
        self.assertTrue(budget["assess_scale"](self.result, self.budget)["passed"])
        self.result["measurements"]["edit"]["peak_mib"] = 2
        self.result["measurements"]["replay"]["cpu_s"] = 2
        self.result["profiles"]["warm"].update(proof_hits=99, auxiliary_hits=49, prover_processes=1)
        report = budget["assess_scale"](self.result, self.budget)
        self.assertFalse(report["passed"])
        self.assertEqual(len(report["failures"]), 5)

    def test_settings_and_accounting(self):
        for edit in [dict(sources={"different": "input"}), dict(jobs=2), dict(strict=False)]:
            with self.assertRaises(ValueError):
                budget["assess_scale"](self.result | edit, self.budget)
        self.result["profiles"]["cold"]["proof_hits"] = 101
        with self.assertRaises(ValueError):
            budget["assess_scale"](self.result, self.budget)


class Budget(unittest.TestCase):
    def setUp(self):
        hits = budget["counts"]([("x", 1, "shared"), ("y", 0, "unchanged")])
        times = {k: 1 for k in budget["COSTS"]}
        rows = {p: dict(**times, status=int(p == "invalid"), sources={"program": p},
                        proofs=deepcopy(hits), bodies=deepcopy(hits), auxiliary=deepcopy(hits),
                        prover_processes=0) for p in QUICK + FULL}
        self.result = dict(schema="pel-devloop-1", strict=True, quick=False, jobs=2,
                           trials=[deepcopy(rows) for _ in range(3)])
        self.budget = dict(schema="pel-devloop-budget-1", jobs=2,
                           limits={k: [1.3, 0.1] for k in budget["COSTS"]},
                           inputs=dict(quick=budget["signature"](rows, QUICK), full=budget["signature"](rows, FULL)),
                           reference={p: dict(**times, provers=0, misses=0, auxiliary_misses=0) for p in rows})

    def test_costs(self):
        for key in budget["COSTS"]:
            trial = deepcopy(self.result)
            trial["trials"][0]["warm"][key] = 10
            self.assertTrue(assess(trial, self.budget)["passed"])
            trial["trials"][1]["warm"][key] = 10
            result = assess(trial, self.budget)
            self.assertFalse(result["passed"])
            self.assertIn(f"warm {key}", result["failures"][0])

    def test_one_repeated_search_fails(self):
        rows = self.result["trials"][0]
        rows["undo"]["proofs"] = budget["counts"]([("unit", 1, "proved"), ("x", 1, "shared"), ("y", 0, "unchanged")])
        rows["restore"]["auxiliary"] = budget["counts"]([("step", 1, "proved")])
        rows["warm"]["prover_processes"] = 1
        failures = assess(self.result, self.budget)["failures"]
        self.assertEqual(len(failures), 3)

    def test_cache_statistics(self):
        with self.assertRaises(ValueError):
            budget["counts"]([("x", 0, "missing")])
        for change in (dict(rate=0.1), dict(statuses={"kept": 2}), dict(count=2.0), dict(hits=False)):
            trial = deepcopy(self.result)
            trial["trials"][1]["edit"]["bodies"].update(change)
            with self.assertRaises(ValueError):
                assess(trial, self.budget)
        rows = self.result["trials"][0]["contract"]
        rows["bodies"] = budget["counts"]([("x", 1, "proved")])
        rows["proofs"] = budget["counts"]([("y_body", 1, "proved")])
        with self.assertRaises(ValueError):
            assess(self.result, self.budget)

    def test_input_and_accounting(self):
        rows = self.result["trials"][0]
        for key, replacement in [("status", 1), ("sources", {"program": "other"}), ("cpu_s", float("nan")),
                                 ("bodies", dict(rows["edit"]["bodies"], hits=3))]:
            with self.subTest(key=key):
                old = rows["edit"][key]
                rows["edit"][key] = replacement
                with self.assertRaises(ValueError):
                    assess(self.result, self.budget)
                rows["edit"][key] = old
        self.result["quick"] = True
        self.assertTrue(assess(self.result, self.budget)["passed"])
        self.result["strict"] = False
        with self.assertRaises(ValueError):
            assess(self.result, self.budget)


class Calibration(unittest.TestCase):
    def test_recorded_limits(self):
        evidence = HERE.parent / "experiments/devloop"
        records = json.loads((evidence / "calibration.json").read_bytes())
        loop = json.loads((evidence / "loop.json").read_bytes())
        tools = json.loads((evidence / "tools.json").read_bytes())
        self.assertEqual(records["schema"], "pel-calibration-1")
        for name, path in (("loop", "devloop.json"), ("scale", "scale.json")):
            config = json.loads((HERE / path).read_bytes())
            record = records[name]
            self.assertEqual(config["jobs"], record["jobs"])
            self.assertEqual(config["reference"].keys(), record["stages"].keys())
            for key, observed in record["stages"].items():
                if name == "loop":
                    peak = max(t[key]["peak_mib"] for t in loop["trials"])
                    self.assertEqual(observed.pop("paired_peak_mib"), peak)
                    observed["peak_mib"] = min(observed["peak_mib"], peak)
                self.assertEqual(config["reference"][key], observed)
        cfg = json.loads((HERE / "toolbench.json").read_bytes())
        for name, values in cfg["reference"].items():
            self.assertEqual({k: values[k] for k in budget["COSTS"]}, tools["median"][cfg["profile"]][name])
            self.assertEqual(values["rebuilt"], max(t[name]["count"] - t[name]["fresh"]
                                                    for t in tools["trials"][cfg["profile"]]))


if __name__ == "__main__":
    unittest.main()
