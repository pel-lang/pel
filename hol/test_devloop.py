from copy import deepcopy
from pathlib import Path
import json
import os
import random
import runpy
import statistics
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
    def test_wait_before_timed_stages(self):
        timed = runpy.run_path(str(HERE / "release.py"))["timed_stage"]
        for name in ("budget", "devloop", "toolbench", "scale", "confirm-stream", "confirm-atomic"):
            self.assertTrue(timed(name))
        for name in ("proofs", "manifest", "systems", "cachecheck", "native", "demo"):
            self.assertFalse(timed(name))

    def test_replay_uses_physical_directories_and_logical_proof_names(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            actual = root / "build"
            actual.mkdir()
            alias = root / "별칭 경로"
            alias.symlink_to(actual, target_is_directory=True)
            base, body, other = (actual / (s + ".holproof") for s in ("base", "body", "other"))
            base.write_bytes(b"base")
            body.write_bytes(b"theorem")
            other.symlink_to(body)
            (actual / "body.uses").write_text(str(alias / "base.lib") + "\n")
            (actual / "other.uses").write_text(str(actual / "body.lib") + "\n")
            graph = checker["proof_graph"]
            paths = list(map(str, (base, body, other)))
            expected = {paths[0]: [], paths[1]: [paths[0]], paths[2]: [paths[1]]}
            for dirs in ([actual], [alias], [actual, alias], [alias, actual]):
                targets, old, deps, chosen = graph(dirs, 0, ["body"])
                self.assertEqual((targets, old, deps, chosen), (paths, 0, expected, {paths[1]}))
            self.assertEqual(graph([alias], 0, [alias.name])[3], set(paths))
            self.assertEqual(graph([alias], 0, [actual.name])[3], set(paths))
            os.utime(base, (1, 1))
            targets, old, deps, chosen = graph([alias, actual], 2, ["all"])
            self.assertEqual((targets, old, deps), (paths[1:], 1, expected))
            base.unlink()
            self.assertEqual(graph([alias], 0, [])[2][paths[1]], [paths[0]])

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
                            reused_bodies=["a", "b"], proved_bodies=[], shared_bodies=["a"],
                            failed_attempts=[], timeouts=[],
                            auxiliary_requests=50, auxiliary_hits=50) for p in budget["SCALE_BUILD"]}
        self.result = dict(schema="pel-scale-1", strict=True, jobs=4, sources=sources, functions=2,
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

    def test_body_coverage(self):
        for change in (dict(reused_bodies=["a"]), dict(shared_bodies=["c"]), dict(reused_bodies=["a", "a"]),
                       dict(reused_bodies=["a", "other"]), dict(reused_bodies=["a"], proved_bodies=["b"])):
            result = deepcopy(self.result)
            result["profiles"]["warm"].update(change)
            with self.assertRaises(ValueError):
                budget["assess_scale"](result, self.budget)


class Budget(unittest.TestCase):
    def setUp(self):
        hits = budget["counts"]([("x", 1, "shared"), ("y", 0, "unchanged")])
        times = {k: 1 for k in budget["COSTS"]}
        rows = {p: dict(**times, status=int(p == "invalid"), sources={"program": p},
                        proofs=deepcopy(hits), bodies=deepcopy(hits), auxiliary=deepcopy(hits),
                        prover_processes=0) for p in QUICK + FULL}
        for name in ("contract_replay", "restore_replay", "replay"):
            python = "1 traces, 21 inferences, 117 bytes" if name == "replay" else "0 traces, 0 inferences, 0 bytes"
            rows[name]["replay"] = (f"checked: 3 traces, 56 inferences, 389 bytes by check.go; "
                                    f"{python} by check.py; unchecked: 0")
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


class ProofBenchmark(unittest.TestCase):
    def setUp(self):
        self.proof = runpy.run_path(str(HERE / "proofbench.py"))

    def test_published_shared_units(self):
        record = json.loads((HERE.parent / "experiments/devloop/shared-x86.json").read_bytes())
        self.assertTrue(record["passed"])
        a, b = record["before"], record["after"]
        for field in ("inputs", "code"):
            self.assertEqual(a[field], b[field])
        self.assertEqual(a["units"].keys(), b["units"].keys())
        self.assertEqual(len(a["units"]), len(a["inputs"]) + 1)
        for group in a, b:
            self.assertGreaterEqual(len(group["trials"]), 3)
            self.assertEqual(group["median"], self.proof["totals"](group))
            budget["check_replay"]("corpus", group["replay"], "all")
            for trial in group["trials"]:
                for row in trial.values():
                    self.assertEqual(row["status"], 0)

    def test_published_import_trials(self):
        sample = json.loads((HERE.parent / "experiments/devloop/imports.json").read_bytes())
        self.assertTrue(sample["passed"] and sample["identical"])
        old, new = sample["before"], sample["after"]
        for k in ("units", "inputs", "code", "replay"):
            self.assertEqual(old[k], new[k])
        self.assertEqual(len(old["trials"]), len(new["trials"]))
        for side in (old, new):
            self.assertGreaterEqual(len(side["inputs"]), 6)
            self.assertGreaterEqual(len(side["trials"]), 5)
            for mark in side["units"].values():
                self.assertRegex(mark["library"], r"^[a-f0-9]{64}$")
            self.assertEqual(self.proof["totals"](side), side["median"])
            budget["check_replay"]("corpus", side["replay"], "all")
            for trial in side["trials"]:
                for row in trial.values():
                    for run in row, row["imports"]:
                        self.assertEqual(run["status"], 0)
                        for k in self.proof["COSTS"]:
                            self.assertGreater(run[k], 0)

    def test_import_totals_require_complete_trials(self):
        def unit(n):
            cost = dict(wall_s=2*n, cpu_s=n, peak_mib=n+1, status=0)
            return dict(wall_s=7, cpu_s=8, peak_mib=18, imports=cost)
        sample = dict(units={"a": {"proof_bytes": 17}, "b": {"proof_bytes": 21}},
                      trials=[dict(a=unit(n), b=unit(4)) for n in (2, 11, 7)])
        result = self.proof["totals"](sample)
        self.assertEqual(result["imports"], dict(wall_s=22, cpu_s=11, peak_mib=8))
        self.assertEqual(result["wall_s"], 14)
        sample["trials"][1]["a"]["imports"]["status"] = 1
        with self.assertRaisesRegex(ValueError, "incomplete import"):
            self.proof["totals"](sample)
        del sample["trials"][1]["a"]["imports"]
        with self.assertRaisesRegex(ValueError, "incomplete import"):
            self.proof["totals"](sample)

    def test_shared_proof_charged_once(self):
        with tempfile.TemporaryDirectory(prefix="proof inputs ") as tmp:
            root = Path(tmp)
            common = root / "common data"
            common.mkdir()
            (common / "base.holproof").write_bytes(b"one")
            (common / "model.uses").write_text(str(common / "base.lib") + "\n")
            builds = {name: root / name for name in ("one", "two")}
            for build in builds.values():
                build.mkdir()
                (build / "body.holproof").write_bytes(b"two")
                (build / "body.uses").write_text(str(common / "model.lib") + "\n")
            units = self.proof["selection"](builds, ["base", "model", "body"])
            self.assertEqual(set(units), {"base@one,two", "model@one,two", "body@one", "body@two"})
            with self.assertRaisesRegex(ValueError, "missing requested"):
                self.proof["selection"](builds, ["unknown"])

    def test_trial_peak_and_median(self):
        sample = dict(units={"first": {"proof_bytes": 11}, "second": {"proof_bytes": 9}}, trials=[])
        for a, b in [(3, 9), (5, 2), (7, 3)]:
            sample["trials"].append(dict(first=dict(cpu_s=a, wall_s=a * 2, peak_mib=3),
                                         second=dict(cpu_s=b, wall_s=b * 2, peak_mib=b)))
        result = self.proof["totals"](sample)
        self.assertEqual(result, dict(wall_s=20, cpu_s=10, peak_mib=3, proof_bytes=20))
        sample["trials"][0].pop("first")
        with self.assertRaisesRegex(ValueError, "incomplete trial"):
            self.proof["totals"](sample)


class ReleaseSuites(unittest.TestCase):
    def setUp(self):
        self.release = runpy.run_path(str(HERE / "release.py"))
        self.stages = [("proofs", 1), ("milestones", 2), ("systems", 3)]

    def test_release_requires_atomic_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/atomic-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["atomic_results"]
        self.assertEqual(gate(sample, logs)["histories"], 15768)
        for key, value in (("atomics.translations", 0), ("atomics.independent", "unchecked: 0"),
                           ("atomics.instructions", []), ("atomics.source", []), ("atomics.rejected", []),
                           ("atomics.development.references_replay", "unchecked: 0"), ("atomics.laws", {}),
                           ("atomics.histories.rejected", []), ("atomics.histories.cases.queue.schedules", 175),
                           ("atomics.histories.cases.replacement.aba", 0), ("atomics.repaired", []),
                           ("atomics.shared", [0, 0]), ("atomics.wrapper_bytes", 88), ("atomics.messages", 0),
                           ("atomics.links", []), ("linux_builds", {}), ("linux_atomics", []), ("linux", []),
                           ("commands", [])):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for key, value in (("checked_theorems", []), ("stack_bytes", 32), ("linked", []), ("proofs", 0)):
            with self.subTest(receipt=key):
                changed = deepcopy(sample)
                for records in (changed["linux_atomics"], changed["atomics"]["links"]):
                    records[0][key] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, logs.replace("PEL LINUX CHECKED /atomics-1 4", ""))

    def test_atomic_interleavings(self):
        sample = json.loads((HERE.parent / "experiments/devloop/atomic-checks.json").read_bytes())
        self.assertEqual(runpy.run_path(str(HERE / "systems.py"))["ATOMICS"]["histories"](),
                         sample["atomics"]["histories"])

    def test_release_requires_call_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/call-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["calls_results"]
        self.assertEqual(gate(sample, logs)["bodies"], 9)
        for key, value in (("calls.translations", 0), ("calls.independent", "unchecked: 0"),
                           ("calls.rejected", []), ("calls.instructions", []), ("calls.bodies.calls_sum_six", {}),
                           ("calls.exports.calls_sum_six.x86_64_stack_bytes", 64), ("calls.relocation.growth", 0),
                           ("calls.relocation.repaired", []), ("calls.relocation.delivery", []), ("calls.linked", []),
                           ("linux_receivers", []), ("linux", []), ("calls.exports.calls_flag.shared_model_proofs", 0),
                           ("calls.edits.replay", "unchecked: 0"), ("calls.edits.stack", 0), ("commands", [])):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)

    def test_recorded_lowering_comparison(self):
        root = HERE.parent / "experiments/devloop"
        sample = json.loads((root / "call-lowering.json").read_bytes())
        reference = json.loads((root / "calls-before.json").read_bytes())
        old, new = (sample[k]["measurements"] for k in ("before", "after"))
        self.assertEqual(old.keys(), new.keys())
        for name in old:
            target = reference["trials"][0][name]
            self.assertEqual(sample["sources"][name], target["sources"])
            for row in (old[name], new[name]):
                self.assertEqual(len(row["runs"]), 3)
                for k in budget["COSTS"]:
                    self.assertEqual(statistics.median(r[k] for r in row["runs"]), row["median"][k])
            if name == "replay":
                for row in (old[name], new[name]):
                    budget["check_replay"](name, row["replay"], "go")
                continue
            self.assertEqual(old[name]["code"]["arm64-function"], new[name]["code"]["arm64-function"])
            self.assertEqual(new[name]["code"], target["code"])
            for k in ("x86_64_bytes", "x86_64_stack_bytes", "proof_bytes"):
                self.assertLess(new[name][k], old[name][k])
                self.assertEqual(new[name][k], target[k])

    def test_serial_failure_skips_pending_work(self):
        seen = []

        def fail(name, number):
            seen.append(name)
            if number == 2:
                raise SystemExit(name)
            return number

        with self.assertRaisesRegex(SystemExit, "milestones"):
            self.release["run_suites"](1, fail, self.stages)
        self.assertEqual(seen, ["proofs", "milestones"])

    def test_checks_run_once_in_order(self):
        for workers in (1, 2, 3):
            seen = []

            def run(name, number):
                seen.append(name)
                return number

            result = self.release["run_suites"](workers, run, self.stages)
            self.assertEqual(result, [1, 2, 3])
            self.assertCountEqual(seen, ["proofs", "milestones", "systems"])

    def test_single_slow_feature_uses_three_trials(self):
        confirm = self.release["confirm_feature"]
        sample = json.loads((HERE.parent / "experiments/devloop/feature-ownership.json").read_bytes())
        sample["replay_tools"] = {"check.py": "current"}
        rows = sample["trials"]
        fast = dict(sample, trials=[rows[0]])
        slow = deepcopy(fast)
        for metric in ("wall_s", "cpu_s"):
            slow["trials"][0]["joined"][metric] *= 3
        extra = dict(sample, strict=True, quick=False, trials=rows[1:3])
        seen = []

        def measure(label, jobs):
            seen.append((label, jobs))
            return extra

        self.assertTrue(confirm(budget, fast, measure)[1]["passed"])
        self.assertFalse(confirm(budget, slow, None)[1]["passed"])
        self.assertEqual(seen, [])
        measured, verdict = confirm(budget, slow, measure)
        self.assertTrue(verdict["passed"])
        self.assertEqual(seen, [("ownership", 2)])
        self.assertEqual(measured["trials"], slow["trials"] + rows[1:3])
        self.assertEqual(measured["confirmation"]["first"], budget["evaluate"](slow)["failures"])
        self.assertEqual(len(slow["trials"]), 1)
        more = dict(extra, trials=slow["trials"] + rows[2:3])
        result, verdict = confirm(budget, slow, lambda *args: more)
        self.assertFalse(verdict["passed"])
        self.assertTrue(verdict["timing_only"])
        self.assertFalse(confirm(budget, result, measure)[1]["passed"])
        self.assertEqual(len(seen), 1)

    def test_feature_confirmation_cannot_hide_other_failures(self):
        confirm = self.release["confirm_feature"]
        sample = json.loads((HERE.parent / "experiments/devloop/feature-ownership.json").read_bytes())
        sample["replay_tools"] = {"check.py": "current"}
        rows = sample["trials"]
        slow = dict(sample, trials=[deepcopy(rows[0])])
        slow["trials"][0]["paths"]["cpu_s"] *= 3
        extra = dict(sample, strict=True, quick=False, trials=rows[1:3])
        for key in ("peak_mib", "prover_processes"):
            first = deepcopy(slow)
            first["trials"][0]["paths"][key] += 1000
            data, verdict = confirm(budget, first, lambda *args: self.fail("unexpected repeat"))
            self.assertIs(data, first)
            self.assertFalse(verdict["passed"] or verdict["timing_only"])
            following = deepcopy(extra)
            following["trials"][1]["paths"][key] += 1000
            with self.assertRaisesRegex(SystemExit, "confirmation failed"):
                confirm(budget, slow, lambda *args: following)
        for key, value in (("passed", False), ("quick", True), ("strict", False), ("label", "stream"), ("jobs", 1),
                           ("tools", {}), ("replay_tools", {}), ("trials", rows[:1]), ("control", {})):
            with self.subTest(field=key), self.assertRaisesRegex(SystemExit, "incompatible feature confirmation"):
                confirm(budget, slow, lambda *args: dict(extra, **{key: value}))
        for key, value in (("code", {"arm64-function": "a" * 64}), ("proof_bytes", 1), ("sources", {})):
            following = deepcopy(extra)
            following["trials"][1]["paths"][key] = value
            with self.subTest(field=key), self.assertRaises(ValueError):
                confirm(budget, slow, lambda *args: following)

    def test_unexpected_replay_tools(self):
        config = json.loads((HERE / "features.json").read_bytes())
        evidence = HERE.parent / "experiments/devloop"
        samples = {name: json.loads((evidence / f"feature-{name}.json").read_bytes()) for name in config["features"]}
        for row in samples.values():
            row.update(tools={"pel": "candidate"}, replay_tools={"check.py": "current"})
        with tempfile.TemporaryDirectory() as tmp:
            check = self.release["check_features"]
            args = (HERE.parent, Path(tmp), samples, {"pel": "candidate"})
            self.assertEqual(len(check(*args, {"check.py": "current"})), len(samples))
            with self.assertRaisesRegex(SystemExit, "unexpected feature or tools"):
                check(*args, {"check.py": "old"})


class FeatureBudget(unittest.TestCase):
    def setUp(self):
        self.config = json.loads((HERE / "features.json").read_bytes())
        self.evidence = HERE.parent / "experiments/devloop"
        self.sample = json.loads((self.evidence / "feature-ownership.json").read_bytes())

    def test_wrong_body_same_cost(self):
        before = json.loads((self.evidence / "feature-stream.json").read_bytes())
        changed = deepcopy(before)
        for trial in changed["trials"]:
            row = trial["contract"]
            for group, suffix in [("bodies", ""), ("proofs", "_body")]:
                names = row[group]["searched"]
                names[names.index("main" + suffix)] = "stdin_read" + suffix
                names.sort()
        report = budget["evaluate"](changed)
        self.assertFalse(report["passed"])
        self.assertEqual(report["checks"]["contract"]["body_searches"]["unexpected"], ["stdin_read"])
        self.assertEqual(report["checks"]["contract"]["misses"], budget["evaluate"](before)["checks"]["contract"]["misses"])

    def test_changed_or_missing_output(self):
        sample = json.loads((self.evidence / "feature-region.json").read_bytes())
        for key, value in (("code", {"linux-arm64-region": "a" * 64}), ("proof_bytes", 1),
                           ("proof_sha256", {"regionentry": "b" * 64})):
            data = deepcopy(sample)
            data["trials"][-1]["touch"][key] = value
            with self.assertRaisesRegex(ValueError, "differs across trials"):
                budget["evaluate"](data)
        for step, key, val in (("touch", "code", {}), ("repeat", "proof_bytes", 0), ("sentinel", "proof_bytes", 12)):
            data = deepcopy(sample)
            for trial in data["trials"]:
                trial[step][key] = val
            with self.assertRaisesRegex(ValueError, "products"):
                budget["evaluate"](data)
        data = deepcopy(sample)
        for trial in data["trials"]:
            trial["touch"]["bodies"] = budget["counts"]([("main", 0, "proved"), ("extra", 0, "unchanged")])
        with self.assertRaisesRegex(ValueError, "number of bodies changed"):
            budget["evaluate"](data)

    def test_linked_body_size_and_stack(self):
        self.assertEqual(budget["body_name"]("xunit_map_u8_x64"), "x86_64/map_u8")
        self.assertEqual(budget["body_name"]("map_u8_body"), "map_u8")
        self.assertIsNone(budget["body_name"]("xprogram"))
        self.assertIsNone(budget["body_name"]("xunit_incomplete"))
        data = json.loads((self.evidence / "feature-calls.json").read_bytes())
        self.assertTrue(budget["evaluate"](data)["passed"])
        for key, step in [("x86_64_bytes", 1), ("x86_64_stack_bytes", 16)]:
            bigger = deepcopy(data)
            for trial in bigger["trials"]:
                trial["nested"][key] += step
            result = budget["evaluate"](bigger)
            self.assertFalse(result["passed"])
            self.assertGreater(result["checks"]["nested"][key]["maximum"], result["checks"]["nested"][key]["limit"])
            for trial in bigger["trials"]:
                del trial["nested"][key]
            with self.assertRaisesRegex(ValueError, "coverage"):
                budget["evaluate"](bigger)
        for trial in data["trials"]:
            trial["nested"]["x86_64_stack_bytes"] = 1
        with self.assertRaisesRegex(ValueError, "invalid x86-64"):
            budget["evaluate"](data)

    def test_recorded_body_searches(self):
        records = [(self.evidence / "loop-final.json", json.loads((HERE / "devloop.json").read_bytes()))]
        records.extend((self.evidence / f"feature-{name}.json", spec) for name, spec in self.config["features"].items())
        for path, spec in records:
            for trial in json.loads(path.read_bytes())["trials"]:
                searches = {k: dict(count=row["bodies"]["count"], allowed=row["bodies"]["searched"])
                            for k, row in trial.items() if "bodies" in row}
                self.assertEqual(searches, spec["body_searches"])

    def test_paired_inputs_and_outcomes(self):
        for before in self.evidence.glob("*-before.json"):
            old = json.loads(before.read_bytes())
            if old.get("schema") != "pel-feature-1":
                continue
            name = old["label"]
            new = json.loads((self.evidence / f"feature-{name}.json").read_bytes())
            self.assertRegex(old["paired_sha256"], r"^[a-f0-9]{64}$")
            self.assertEqual(old["paired_sha256"], new["paired_sha256"])
            self.assertEqual(len(old["trials"]), len(new["trials"]))
            self.assertEqual(set(budget["compare"](old, new)), set(new["trials"][0]))
            for sample in old["trials"] + new["trials"]:
                for step, row in sample.items():
                    for field in ("sources", "code", "status"):
                        self.assertEqual(row.get(field), new["trials"][0][step].get(field))

    def test_reproducible_baselines(self):
        self.assertTrue({"ownership", "layouts", "stream", "region", "calls", "atomic"} <= self.config["features"].keys())
        for label, spec in self.config["features"].items():
            record = json.loads((self.evidence / f"feature-{label}.json").read_bytes())
            self.assertEqual(record["label"], label)
            self.assertTrue(budget["evaluate"](record)["passed"])
            self.assertGreaterEqual(len(record["trials"]), 3)
            for name, ref in spec["reference"].items():
                rows = [t[name] for t in record["trials"]]
                for metric in budget["COSTS"]:
                    self.assertEqual(ref[metric], statistics.median(r[metric] for r in rows))
                if "replay" in ref:
                    for r in rows:
                        budget["check_replay"](name, r["replay"], ref["replay"])
                    continue
                self.assertEqual(ref["provers"], max(r["prover_processes"] for r in rows))
                for key, count in (("proofs", "misses"), ("auxiliary", "auxiliary_misses")):
                    self.assertEqual(ref[count], max(len(r[key]["searched"]) for r in rows))

    def test_replay_coverage(self):
        def summary(py):
            return ("checked: 5 traces, 31 inferences, 783 bytes by check.go; "
                    f"{py[0]} traces, {py[1]} inferences, {py[2]} bytes by check.py; unchecked: 0")

        check = budget["check_replay"]
        for mode, sample in [("all", (5, 31, 783)), ("selected", (3, 23, 517)), ("go", (0, 0, 0))]:
            check("verify", summary(sample), mode)
            for error in (summary(sample)[:-1] + "1", summary(sample) + " more", None):
                with self.assertRaises(ValueError):
                    check("verify", error, mode)
        for mode, sample in [("all", (5, 30, 783)), ("all", (5, 31, 782)), ("all", (4, 31, 783)),
                             ("selected", (0, 0, 0)), ("selected", (3, 100, 999)), ("go", (1, 1, 1))]:
            with self.assertRaises(ValueError):
                check("verify", summary(sample), mode)

    def test_unexpected_search_and_costs(self):
        changed = deepcopy(self.sample)
        changed["trials"][0]["restore"]["prover_processes"] += 1
        for t in changed["trials"]:
            t["joined"]["cpu_s"] *= 2
        self.assertEqual(len(budget["evaluate"](changed)["failures"]), 2)
        diff = budget["compare"](self.sample, changed)
        self.assertEqual(diff["joined"]["costs"]["cpu_s"]["ratio"], 2.0)
        self.assertEqual(diff["repeat"]["caches"]["proofs"]["after"], [24, 24])

    def test_incompatible_series(self):
        for change in (dict(label="unknown"), dict(jobs=4), dict(passed=False)):
            with self.assertRaises(ValueError):
                budget["evaluate"](self.sample | change)
        for bad in ("input", "status", "rate", "missing"):
            changed = deepcopy(self.sample)
            rows = changed["trials"][0]
            if bad == "input":
                rows["joined"]["sources"]["main.pel"] = "different"
            elif bad == "status":
                rows["paths"]["status"] = 1
            elif bad == "rate":
                rows["restore"]["bodies"]["hits"] = 0
            else:
                rows.pop("repeat")
            with self.assertRaises(ValueError):
                budget["evaluate"](changed)


class Calibration(unittest.TestCase):
    def test_compare_measurements(self):
        evidence = HERE.parent / "experiments/devloop"
        prior = json.loads((evidence / "loop.json").read_bytes())
        current = deepcopy(prior)
        current["median"] = {}
        for t in current["trials"]:
            t["edit"]["cpu_s"] *= 1.05
        current["trials"][0]["edit"]["auxiliary"] = budget["counts"]([])
        changes = budget["compare"](prior, current)
        self.assertEqual(changes["edit"]["costs"]["cpu_s"]["ratio"], 1.05)
        self.assertEqual(changes["edit"]["caches"]["bodies"], dict(
            before=[12, 15], after=[12, 15], percentage_points=0))
        self.assertLess(changes["edit"]["caches"]["auxiliary"]["after"][1],
                        changes["edit"]["caches"]["auxiliary"]["before"][1])
        self.assertEqual(changes["verify"]["caches"], {})
        for t in current["trials"]:
            t["edit"]["auxiliary"] = budget["counts"]([])
        self.assertIsNone(budget["compare"](prior, current)["edit"]["caches"]["auxiliary"]["percentage_points"])
        with self.assertRaises(ValueError):
            budget["compare"](prior, current | {"quick": True})
        with self.assertRaises(ValueError):
            budget["compare"](prior, json.loads((evidence / "tools.json").read_bytes()))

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
