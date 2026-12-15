from copy import deepcopy
from pathlib import Path
import hashlib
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


class ScratchSpace(unittest.TestCase):
    def test_private_outputs(self):
        tools = runpy.run_path(str(HERE / "benchwork.py"))
        with tempfile.TemporaryDirectory() as temp:
            parent = Path(temp)
            output = parent / "out"
            output.mkdir()
            outside = parent / "example.log"
            outside.write_text("unchanged")
            record = {}
            with self.assertRaisesRegex(ValueError, "aborted"):
                with tools["workspace"](output, record, True) as scratch:
                    folder = scratch / "trial"
                    folder.mkdir()
                    (folder / "project.log").write_text("test")
                    (folder / "sample.tsv").write_bytes(b"s\t1\n")
                    (folder / "proof.labels.tsv").write_bytes(b"huge")
                    (folder / "other.log").symlink_to(outside)
                    (folder / "cycle").symlink_to(parent)
                    proof = folder / "large.holproof"
                    proof.write_bytes(b"x" * 5000)
                    (folder / "copy").hardlink_to(proof)
                    raise ValueError("aborted")
            self.assertFalse(scratch.exists())
            self.assertEqual(outside.read_text(), "unchanged")
            self.assertEqual({p.name for p in (output / "trial").iterdir()}, {"project.log", "sample.tsv"})
            self.assertEqual((output / "trial/sample.tsv").read_bytes(), b"s\t1\n")
            report = record["scratch"]
            self.assertEqual([report[k] for k in ("files", "distinct_files", "apparent_bytes", "distinct_bytes",
                                                  "retained_files", "retained_bytes")], [5, 4, 10012, 5012, 2, 8])
            with tools["workspace"](output, record, False) as saved:
                self.assertEqual(saved, output)
                (saved / "intact").write_text("saved")
            self.assertEqual((output / "intact").read_text(), "saved")


    def test_release_cleanup(self):
        check = runpy.run_path(str(HERE / "benchwork.py"))["check_output"]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            (path / "sample.log").write_bytes(b"test")
            (path / "result.json").write_bytes(b"{}")
            stats = dict(files=5, distinct_files=4, apparent_bytes=4096, distinct_bytes=2048,
                         allocated_bytes=4096, retained_files=1, retained_bytes=4)
            for driver, data, label in (("devloop", dict(trials=[{"run": 0}]), "trial-1/run"),
                                        ("scale", dict(measurements={"run": 0}), "run"),
                                        ("toolbench", dict(trials={"iterate": [{"run": 0}]}), "trial-1-1/run"),
                                        ("editcheck", dict(trials={"lib": {"phases": {"run": 0}}}), "lib/run")):
                data.update(scratch=stats, idle=dict(limit=3, paused=1, groups={label: [.45, .21]}))
                check(driver, path, data, 3)
                with self.assertRaises(ValueError):
                    check(driver, path, data, 4)
                for groups in ({}, {label: [.1]}, {label: [.45, .26]}, {"other": [.4, .1]}):
                    with self.assertRaises(ValueError):
                        check(driver, path, data | {"idle": dict(data["idle"], groups=groups)}, 3)
            check("cachecheck", path, {"scratch": stats}, 0)
            with self.assertRaises(ValueError):
                check("cachecheck", path, {"scratch": stats | dict(retained_bytes=5)}, 0)
            (path / "scratch-failed.noindex").mkdir()
            with self.assertRaises(ValueError):
                check("cachecheck", path, {"scratch": stats}, 0)


class Measurements(unittest.TestCase):
    def test_linux_receiver_before_compilation(self):
        import subprocess
        path = HERE / "systems.py"
        receiver = runpy.run_path(str(path))["receiver_path"]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            kit = root / "bin"
            scratch = root / "iterate"
            for folder in (kit, scratch):
                folder.mkdir()
                expected = (root / "share/pel" if folder == kit else folder) / "linux-arm64/pel-verify"
                self.assertEqual(receiver(folder), expected)
                cmd = [sys.executable, "-I", "-B", path, "--bin", folder, "--phase", "integer",
                       "--receiver", "--kernel", root / "absent"]
                for error in (str(expected), "Linux kernel file missing"):
                    result = subprocess.run(cmd, text=True, capture_output=True, timeout=10)
                    self.assertEqual(result.returncode, 2)
                    self.assertIn(error, result.stderr)
                    self.assertNotIn("Testing", result.stdout)
                    expected.parent.mkdir(parents=True, exist_ok=True)
                    expected.touch()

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
    def test_batch_images(self):
        with tempfile.TemporaryDirectory() as tmp:
            a, b, log = (Path(tmp) / key for key in ("a.bin", "b.bin", "checks"))
            a.write_bytes(b"a")
            b.write_bytes(b"b")
            bindings = [(self.name, "code", a), ("second.holproof", "code", b)]
            def line(i):
                return f"image code 1 {hashlib.sha256(bindings[i][2].read_bytes()).hexdigest()} binding {i}\n"
            one, two = line(0), line(1)
            x = self.file + self.names
            y = x.replace(self.name, "second.holproof")
            def failures(text):
                log.write_text(text)
                return checker["collect"](log, bindings)[1]
            self.assertFalse(failures(one + x + two + y))
            self.assertFalse(failures(two + y + one + x))
            self.assertEqual(checker["selected_images"]({"files": {self.name}}, bindings), bindings[:1])
            for report in (two + x + one + y, x + two + y, one + two + x + y, two + y + x + one,
                           one + x + one + y, one + x + two.replace("binding 1", "binding 0") + y):
                self.assertTrue(failures(report))
            b.write_bytes(b"a")
            self.assertTrue(failures(one + x + two + y))

    def test_extracted_images(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "image.bin"
            log = Path(tmp) / "replay.log"
            out.write_bytes(b"\x02\x04")
            binding = ("program.holproof", "program_machine", out)
            line = f"image program_machine 2 {hashlib.sha256(out.read_bytes()).hexdigest()}\n"
            log.write_text(line)
            self.assertFalse(checker["collect"](log, binding)[1])
            self.assertTrue(checker["collect"](log)[1])
            for data in ("", line + line, line.replace(" 2 ", " 3 "), line.replace("program_", "other_")):
                log.write_text(data)
                self.assertTrue(checker["collect"](log, binding)[1])
            log.write_text(line)
            out.write_bytes(b"\x04\x02")
            self.assertTrue(checker["collect"](log, binding)[1])

    def test_wait_before_timed_stages(self):
        timed = runpy.run_path(str(HERE / "release.py"))["timed_stage"]
        for name in ("budget", "devloop", "toolbench", "scale", "editcheck", "confirm-stream", "confirm-atomic"):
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


    def test_optimizer_experiments(self):
        paths = HERE.parent / "benchmarks/optimizer"
        evidence = HERE.parent / "experiments/devloop"
        build = runpy.run_path(str(paths / "build.py"))
        data = json.loads((evidence / "optimizer-build.json").read_bytes())
        self.assertTrue(data["passed"])
        self.assertEqual(data["schema"], "pel-optimizer-build-1")
        self.assertEqual(data["jobs"], 4)
        self.assertEqual(len(data["trials"]["module"]), 3)
        self.assertEqual(build["summary"](data["trials"]), data["median"])
        data["trials"]["crate"][0]["helper"]["source"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "unequal optimizer edits"):
            build["summary"](data["trials"])
        flow = runpy.run_path(str(paths / "flow.py"))
        data = json.loads((evidence / "optimizer-flow.json").read_bytes())
        self.assertEqual(data["schema"], "pel-flow-1")
        self.assertEqual(flow["compare"](data), data["speedup"])
        data["trials"]["batch"]["groups"]["predicates-512"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different instructions"):
            flow["compare"](data)

    def test_optimizer_invalidation(self):
        result = json.loads((HERE.parent / "experiments/devloop/tools-m84.json").read_bytes())
        cfg = json.loads((HERE / "toolbench.json").read_bytes())
        previous = json.loads((HERE / "toolbench-v1.json").read_bytes())
        self.assertEqual(cfg["limits"], previous["limits"])
        self.assertEqual(cfg["max_target_bytes"], previous["max_target_bytes"])
        for name, reference in cfg["reference"].items():
            trial = result["trials"][cfg["profile"]]
            for k in budget["COSTS"]:
                observed = statistics.median(t[name][k] for t in trial)
                old = previous["reference"].get(name, {}).get(k, observed)
                self.assertEqual(reference[k], min(old, observed))
            self.assertEqual(reference["rebuilt"], max(t[name]["count"] - t[name]["fresh"] for t in trial))
        self.assertTrue(budget["evaluate"](result)["passed"])
        self.assertEqual(set(budget["compare"](result, result)), set(cfg["reference"]))
        with self.assertRaisesRegex(ValueError, "wrong toolchain budget"):
            budget["assess_tools"](result, previous)
        for mistake in ("phase", "target", "stale", "changed", "input"):
            other = deepcopy(result)
            stages = other["trials"]["iterate"][0]
            row = stages["optimizer"]
            if mistake == "phase":
                del stages["optimizer"]
            if mistake == "target":
                row["targets"].update({"pel_optimizer/lib": True, "pel_prover/lib": False})
            if mistake == "stale":
                row["binaries"] = stages["compiler"]["binaries"].copy()
                row["changed"] = []
            if mistake == "changed":
                row["changed"].append("pel-cpu/bin")
            if mistake == "input":
                row["binaries"]["pel/bin"] = ""
            with self.assertRaises(ValueError, msg=mistake):
                budget["evaluate"](other)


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

    def test_layout_reuse(self):
        live = {"program_pack0": "kept", "program_pack1": "unchanged", "program_support": "shared"}
        self.budget["layout"] = "paired"
        self.result["schema"] = "pel-scale-2"
        self.result["profiles"]["edit"]["link_groups"] = live
        self.result["profiles"]["shift"] = deepcopy(self.result["profiles"]["edit"])
        self.result["profiles"]["shift"]["link_groups"]["program_pack1"] = "proved"
        digest = lambda n: {k: str(n) * 64 for k in ("checker", "checker.linux", "program.holproof")}
        replay = "checked: 6 traces, 77 inferences, 100 bytes by check.go; 0 traces, 0 inferences, 0 bytes by check.py; unchecked: 0"
        self.result.update(link_groups={k + ".holproof": "a" * 64 for k in live},
                           original=digest(1), edited=digest(2), shifted=digest(3),
                           edited_linked_bytes=40, linked_bytes=40, shifted_linked_bytes=52,
                           edit_replay=replay, shift_replay=replay,
                           changed_groups=[], shifted_groups=["program_pack1.holproof"])
        for label in ("shift", "shift_replay"):
            self.result["measurements"][label] = self.result["measurements"][label.replace("shift", "edit")].copy()
        self.assertTrue(budget["assess_scale"](self.result, self.budget)["passed"])
        for key, value in (("shifted_linked_bytes", 40), ("edited_linked_bytes", 44), ("changed_groups", ["program_pack0.holproof"]),
                           ("shifted_groups", []), ("shifted", digest(2)), ("shift_replay", replay.replace("unchecked: 0", "unchecked: 1"))):
            with self.assertRaises(ValueError, msg=key):
                budget["assess_scale"](self.result | {key: value}, self.budget)
        short = deepcopy(self.result)
        short["schema"] = "pel-scale-1"
        del short["profiles"]["shift"]
        del short["measurements"]["shift"]
        del short["measurements"]["shift_replay"]
        compare = budget["compare"]
        def evaluate(record):
            return budget["assess_scale"](record, self.budget)
        from unittest.mock import patch
        with patch.dict(compare.__globals__, evaluate=evaluate):
            self.assertEqual(set(compare(short, self.result)), set(budget["SCALE"]))
            full = compare(self.result, self.result)
            self.assertEqual(set(full), set(budget["SCALE"]) | {"shift", "shift_replay"})
            self.assertEqual(full["shift"]["caches"]["bodies"]["after"], [2, 2])
            linked = deepcopy(self.result)
            linked["schema"] = "pel-scale-3"
            linked["images"] = {}
            for row in linked["profiles"].values():
                row.update(proposals={"a": 1, "b": 2}, proposal_methods=["native"], draft_runs=0)
            for i, p in enumerate(("original", "edited", "shifted"), 1):
                code = str(i + 3) * 64
                linked[p]["program.bin"] = code
                linked["images"][p] = dict(sha256=code, bytes=52 if i == 3 else 40, other=1,
                                           get=str(i) * 64, others_sha256="0" * 64,
                                           offsets={"checker": 144, "checker.linux": 288})
            linked["edited"]["program.holproof"] = linked["original"]["program.holproof"]
            self.assertTrue(evaluate(linked)["passed"])
            for mutation in (dict(proposal_methods=["theory"]), dict(draft_runs=1), dict(proposals={"a": 1}),
                             dict(proposals={"a": 0, "b": 2}), dict(proposals={"a": 3, "b": 2})):
                bad = deepcopy(linked)
                bad["profiles"]["restore"].update(mutation)
                with self.assertRaises(ValueError):
                    evaluate(bad)
            for earlier in (short, self.result, linked):
                self.assertEqual(set(compare(earlier, linked)), set(evaluate(earlier)["checks"]))
            with self.assertRaises(ValueError):
                compare(linked, self.result)
            for field, replacement in (("sha256", "0" * 64), ("get", "1" * 64), ("other", 0),
                                       ("others_sha256", "9" * 64), ("offsets", {}), ("bytes", 41)):
                bad = deepcopy(linked)
                bad["images"]["edited"][field] = replacement
                with self.assertRaises(ValueError, msg=field):
                    evaluate(bad)
            for label, key in (("shifted", "program.holproof"), ("edited", "checker"), ("shifted", "program.bin")):
                bad = deepcopy(linked)
                bad[label][key] = bad["original"][key]
                with self.assertRaises(ValueError):
                    evaluate(bad)
            with self.assertRaises(ValueError):
                compare(self.result, short)
        self.result["measurements"]["shift"]["cpu_s"] = 2
        self.assertFalse(budget["assess_scale"](self.result, self.budget)["passed"])
        for phase, state in (("edit", "proved"), ("shift", "failed"), ("shift", "unchanged")):
            bad = deepcopy(self.result)
            bad["profiles"][phase]["link_groups"]["program_pack1"] = state
            with self.assertRaises(ValueError):
                budget["assess_scale"](bad, self.budget)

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

    def test_library_rebinding_profile(self):
        keep = ["rebind", "pack", "2.5", "0.01", "kept"]
        retry = ["rebind", "user", "2.6", "0.15", "changed"]
        read = budget["rebindings"]
        self.assertEqual(read([keep, ["prover"], retry]), dict(kept=["pack"], changed=["user"], wall_sum_s=0.16))
        for bad in (keep[:-1], keep[:-1] + ["missing"], keep[:3] + ["-1", "kept"], keep[:3] + ["nan", "kept"]):
            with self.assertRaises(ValueError):
                read([bad])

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

    def test_release_requires_bulk_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/bulk-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["bulk_results"]
        result = gate(sample, logs)
        self.assertEqual(result["bytes"], {"ranges": 416, "bulk": 484})
        self.assertEqual((result["invalidated"], result["reused"]), (15, 63))
        self.assertEqual((result["stride"], result["cycle"], result["rejections"]), (8, 12, 35))
        self.assertEqual((result["fill"]["cycle"], result["fill"]["stride"]), (9, 8))
        self.assertEqual((result["within"]["forward"]["exit"], result["within"]["backward"]["exit"]), (4, 5))
        for key, value in (("modes.bulk.sizes.ranges_from8", 44),
                           ("modes.bulk.within.rejections", {}), ("modes.bulk.within.bytes", "00"),
                           ("modes.bulk.within.costs.forward.stride", 1), ("modes.bulk.within.costs.backward.entry", 3),
                           ("modes.bulk.within.bound", ""), ("modes.bulk.within_steps.loops", 1),
                           ("modes.bulk.within_steps.theorem", "other"), ("modes.ranges.within_steps.shown", ""),
                           ("modes.bulk.approvals.ranges_within8", []), ("modes.bulk.sizes.ranges_within8", 156),
                           ("bulk_work.ranges_within8.regenerated", []), ("switches.undo.ranges_within8.reused", []),
                           ("modes.bulk.steps.loops", 2), ("modes.ranges.steps.shown", ""),
                           ("modes.bulk.approvals.ranges_from8", []),
                           ("modes.bulk.image.rejections", {}), ("modes.bulk.image.bytes", "00"),
                           ("modes.bulk.image.bound", ""), ("modes.bulk.image.costs.cycle", 11),
                           ("modes.bulk.proofs.ranges_from8.main_body", "0" * 64),
                           ("modes.bulk.fill.rejections", {}), ("modes.bulk.fill.bytes", "00"),
                           ("modes.bulk.fill.costs.per_element", 1), ("modes.bulk.fill_steps.shown", ""),
                           ("modes.bulk.fill_steps.theorem", "other"), ("modes.ranges.fill_steps.loops", 0),
                           ("modes.bulk.approvals.ranges_fill8", []), ("modes.bulk.sizes.ranges_fill8", 80),
                           ("edits.fill.direct.offset", "0" * 64), ("edits.fill.shared", "0" * 64),
                           ("edits.fill.restored", ""), ("edits.fill.changed", {}),
                           ("edits.fill.replay", "unchecked: 0"),
                           ("edits.within.replay", "unchecked: 0"), ("edits.within.restored", ""),
                           ("edits.within.direct.same", "0" * 64), ("edits.within.ranges", {}),
                           ("modes.ranges.translations", 1280), ("modes.bulk.independent", "unchecked: 0"),
                           ("edits.changed", {}), ("edits.sibling", {}), ("edits.same", []),
                           ("edits.rule.bytes", 0), ("edits.rule.damaged_sha256", ""),
                           ("edits.rule.restored_sha256", "f" * 64), ("edits.rule.direct", {}),
                           ("bulk_work.ranges_from8.regenerated", []),
                           ("switches.undo.ranges_from8.reused", []), ("rust_cases", 0), ("c_cases", 0)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["bulk"]
                *names, last = key.split(".")
                for n in names:
                    node = node[n]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for field in ("commands", "linux_receivers", "linux"):
            with self.subTest(field=field), self.assertRaises((ValueError, SystemExit)):
                gate(dict(sample, **{field: sample[field][:-1]}), logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, "")
        for field, value in (("phase", "ranges"), ("images", sample["linux_receivers"][1]["images"])):
            changed = deepcopy(sample)
            changed["linux_receivers"][0][field] = value
            with self.assertRaises((ValueError, SystemExit)):
                gate(changed, logs)

    def test_loop_instruction_mutations(self):
        sample = json.loads((HERE.parent / "experiments/devloop/bulk-checks.json").read_bytes())
        check = runpy.run_path(str(HERE / "bulkcheck.py"))["checked_image"]
        for key, layout in (("image", (0, 2, 3, 5, 6)), ("fill", (0, 2, 3, 4)), ("within", (0, 2, 3, 4))):
            image = sample["bulk"]["modes"]["bulk"][key]
            source = bytes.fromhex(image["bytes"])

            def verify(raw, args):
                return check(dict(image, bytes=raw.hex()), hashlib.sha256(raw).hexdigest(),
                             len(raw), args, fill=key == "fill", within=key == "within")

            self.assertEqual(verify(source, layout), image["costs"])
            with self.assertRaises(ValueError):
                verify(source, tuple(reversed(layout)))
            for bit in range(8 * len(source)):
                altered = bytearray(source)
                altered[bit // 8] ^= 1 << (bit % 8)
                with self.subTest(function=key, bit=bit), self.assertRaises(ValueError):
                    verify(altered, layout)

    def test_byte_argument_round_trip(self):
        accept = runpy.run_path(str(HERE / "roundtrip.py"))["byte_argument"]
        var = ("var", "value")
        guard = ("bin", "<", var, ("num", 256))
        req = ("bin", "<", ("var", "i"), ("len", ("var", "s")))
        kinds = [("s", "& mut [ u8 ]"), ("i", "usize")]
        fns = {"main": dict(params=kinds + [("value", "usize")], requires=[guard, req]),
               "put": dict(params=kinds + [("value", "u8")], requires=[req])}
        prefix = "(v_value < 256) /\\ "
        marker = " r 3 < 256 /\\"
        binders = [("s_s", "seq"), ("v_i", "num"), ("v_value", "num")]
        claim = "(v_i < sq_len s_s)"
        found = {"main": dict(requires=(binders, prefix + claim)), "put": dict(requires=(binders, claim))}
        layout = ("frame /\\" + marker + "\n    pel_main_call x", "frame /\\\n    pel_main_call x")
        face = ("\n  " + claim + ";\n" + layout[0], "\n  " + prefix + claim + ";\n" + layout[1])
        self.assertTrue(accept(found, fns, "put", face, layout))
        for index, token, replacement in (
                (0, "r 3", "r 4"), (0, "256", "255"), (1, "256", "257"), (1, "v_value", "v_i"),
                (2, marker, marker * 2), (2, marker, ""), (3, "frame", "other"), (3, "call x", "call y")):
            texts = [*face, *layout]
            texts[index] = texts[index].replace(token, replacement)
            self.assertFalse(accept(found, fns, "put", texts[:2], texts[2:]))
        for key, field, value in (("main", "requires", [req]), ("main", "params", kinds + [("value", "i32")]),
                                  ("put", "params", kinds + [("value", "u16")]), ("put", "ensures", [req])):
            other = deepcopy(fns)
            other[key][field] = value
            self.assertFalse(accept(found, other, "put", face, layout))
        self.assertFalse(accept(found, {}, "put", face, layout))
        altered = deepcopy(found)
        altered["put"]["ensures"] = binders, claim
        self.assertFalse(accept(altered, fns, "put", face, layout))

    def test_release_requires_range_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/ranges-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["ranges_results"]
        result = gate(sample, logs)
        self.assertEqual(result["bytes"], {"stores": 676, "ranges": 416})
        self.assertEqual((result["invalidated"], result["reused"]), (5, 73))
        self.assertEqual((result["translations"], result["buffer_translations"]), (2562, 1305))
        for key, value in (("modes.ranges.sizes.ranges_within64", 144),
                           ("modes.ranges.entries.ranges_from64", "copy_from__pel_u8"),
                           ("modes.stores.entries.ranges_fill8", "fill_range__pel_u8"),
                           ("modes.ranges.approvals.ranges_fill8", []),
                           ("modes.stores.bounds.ranges_from64", {}),
                           ("modes.ranges.bounds.ranges_within8.loops", 1),
                           ("modes.ranges.rejected_steps", []), ("modes.ranges.rejections", []),
                           ("modes.ranges.proofs.ranges_from8.main_body", "0" * 64),
                           ("modes.stores.translations", 1280), ("modes.ranges.independent", "unchecked: 0"),
                           ("edits.changed", {}), ("edits.sibling", {}), ("edits.same", []),
                           ("ranges_work.ranges_within8.regenerated", []),
                           ("switches.undo.ranges_from64.reused", []), ("rust_cases", 0), ("c_cases", 0),
                           ("buffers.policy_sha256", ""), ("buffers.exports.rangebuf_insert64.verified", False),
                           ("buffers.functions.rangebuf_erase8.proofs", {}), ("buffers.c_cases", 0),
                           ("buffers.rust_cases", 0), ("buffers.independent", ""), ("buffers.linked", []),
                           ("buffers.rejections", []), ("buffers.translations", 1304)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["ranges"]
                *names, last = key.split(".")
                for name in names:
                    node = node[name]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for field in ("commands", "linux_receivers", "linux"):
            with self.subTest(field=field), self.assertRaises((ValueError, SystemExit)):
                gate(dict(sample, **{field: sample[field][:-1]}), logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, "")

    def test_release_requires_stores_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/stores-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["stores_results"]
        result = gate(sample, logs)
        self.assertEqual(result["bytes"], {"packed": 664, "stores": 168})
        self.assertEqual((result["invalidated"], result["reused"]), (35, 37))
        self.assertEqual(result["translations"], 2720)
        for key, value in (("modes.packed.sizes.stores_send32", 16),
                           ("modes.stores.oracle.image_sha256", "f" * 64),
                           ("modes.stores.oracle.bytes", 140), ("modes.stores.rules.stores.users", []),
                           ("modes.stores.rules.packed.users", []), ("modes.stores.updates.bytes", 0),
                           ("modes.packed.updates.users", []), ("modes.packed.rules", {"stores": {}}), ("edits.rule.recovered_sha256", ""),
                           ("edits.rule.restored_sha256", ""), ("edits.reused", {}),
                           ("edits.rule.damaged_sha256", sample["stores"]["edits"]["rule"]["sha256"]),
                           ("modes.stores.independent", "unchecked: 0"), ("edits.replay", ""),
                           ("modes.packed.translations", 1359), ("modes.stores.translations", 1359),
                           ("modes.stores.proofs.stores_two.program", "0" * 64),
                           ("stores_work.stores_emit16.regenerated", []),
                           ("switches.repeat.stores_send64.bytes", 0),
                           ("switches.undo.stores_header.reused", []), ("rust_cases", 0), ("c_cases", 0)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["stores"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for broken, output in ((dict(sample, commands=[r for r in sample["commands"]
                                                       if "missing or different" not in r["rejection"]]), logs),
                               (sample, "")):
            with self.assertRaises((ValueError, SystemExit)):
                gate(broken, output)

    def test_release_requires_packed_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/packed-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["packed_results"]
        result = gate(sample, logs)
        self.assertEqual(result["bytes"], {"inline": 532, "packed": 144})
        self.assertEqual((result["invalidated"], result["reused"]), (30, 34))
        self.assertEqual(result["translations"], 1998)
        for key, value in (("modes.inline.sizes.packed_network32", 16),
                           ("modes.packed.oracle.image_sha256", "f" * 64),
                           ("modes.packed.oracle.bytes", 140), ("modes.packed.rules.packed.users", []),
                           ("modes.inline.rules", {"packed": {}}), ("edits.rule.recovered_sha256", ""),
                           ("edits.rule.restored_sha256", ""), ("edits.reused", {}),
                           ("edits.rule.damaged_sha256", sample["packed"]["edits"]["rule"]["sha256"]),
                           ("modes.packed.independent", "unchecked: 0"), ("edits.replay", ""),
                           ("modes.inline.translations", 998), ("modes.packed.translations", 998),
                           ("modes.packed.proofs.packed_split.program", "0" * 64),
                           ("packed_work.packed_little16.regenerated", []),
                           ("switches.repeat.packed_network64.bytes", 0),
                           ("switches.undo.packed_leading16.reused", []), ("rust_cases", 0), ("c_cases", 0)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["packed"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for broken, output in ((dict(sample, commands=[r for r in sample["commands"]
                                                       if "missing or different" not in r["rejection"]]), logs),
                               (sample, "")):
            with self.assertRaises((ValueError, SystemExit)):
                gate(broken, output)

    def test_release_requires_composition_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/compose-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["compose_results"]
        result = gate(sample, logs)
        self.assertEqual(result["bytes"], {"loop": 860, "inlined": 140})
        self.assertEqual((result["invalidated"], result["reused"]), (35, 102))
        self.assertEqual(sorted(result["instructions"].values()), [2, 3, 3, 3, 3])
        for key, value in (("instructions.compose_blend", 1), ("modes.inlined.images.compose_row_at", "ff"),
                           ("modes.loop.locks.compose_blend", ["0" * 64, "1" * 64]),
                           ("modes.inlined.exports.compose_blend.stack_bytes", 0),
                           ("modes.inlined.proofs.compose_blend.main_body", "0" * 64),
                           ("modes.inlined.proofs.compose_row_at.combined_entry_body", ""),
                           ("modes.loop.sizes.compose_difference", 8), ("modes.inlined.translations", 1077), ("modes.loop.translations", 938),
                           ("modes.loop.independent", "unchecked: 0"), ("edits.same", ["pair_scale_body"]),
                           ("edits.changed", sample["compose"]["edits"]["inlined"]),
                           ("inlined_work.compose_remaining.reused", []), ("edits.replay", ""),
                           ("switches.undo.compose_pair_scale.regenerated", []),
                           ("switches.repeat.compose_longest.bytes", 0), ("rust_cases", 0), ("c_cases", 0)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["compose"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, "")

    def test_composition_rejects_control_flow_in_decoded_arithmetic(self):
        check = runpy.run_path(str(HERE / "codegen.py"), init_globals={"require": self.release["require"]})["composition_images"]
        sample = json.loads((HERE.parent / "experiments/devloop/compose-checks.json").read_bytes())["compose"]["modes"]
        name = "compose_blend"
        image = bytes.fromhex(sample["inlined"]["images"][name])
        for index, word in ((0, 0x14000002), (1, 0xd63f03a0), (2, 0xd503201f)):
            with self.subTest(position=index):
                bad = image[:index * 4] + word.to_bytes(4, "little") + image[index * 4 + 4:]
                sample["inlined"]["images"][name] = bad.hex()
                sample["inlined"]["exports"][name]["function_sha256"] = hashlib.sha256(bad).hexdigest()
                with self.assertRaises((ValueError, SystemExit)):
                    check(sample)

    def test_release_requires_loop_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/loop-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["loop_results"]
        result = gate(sample, logs)
        self.assertEqual((result["invalidated"], result["reused"]), (20, 28))
        self.assertEqual(result["bytes"]["integer"], result["bytes"]["rotated"])
        self.assertEqual(set(result["profiles"]), {"loop_cap", "loop_suffix", "loop_invert", "loop_zip_add"})
        for item in result["profiles"].values():
            self.assertEqual(item["before"]["cycle"], 1 + item["after"]["cycle"])
        self.assertEqual(set(result["exits"]), {"find_byte", "find_word", "first_zero", "find_from", "clear_until", "copy_until"})
        for key, value in (("exits.functions.find_byte.driver.rules", []), ("exits.functions.find_word.loop.proofs", {}),
                           ("exits.functions.find_from.driver.source", "1" * 64), ("exits.functions.clear_until.integer.bound", "2"),
                           ("exits.functions.common_prefix.driver.bytes", "ff"), ("exits.functions.copy_until.loop.bytes", "ff"),
                           ("exits.profiles.copy_until.after.cycle", 0), ("exits.independent", "unchecked: 0"),
                           ("exits.translations", 3116), ("profiles.loop_cap.after.entry", 0), ("profiles.loop_invert.before.cycle", 0),
                           ("profiles.loop_zip_add.measure", "other"), ("modes.rotated.loops.loop_cap.bytes", "ff"),
                           ("modes.rotated.loops.loop_suffix.bound", "8"), ("modes.rotated.loops.loop_width.bytes", ""),
                           ("modes.integer.proofs.loop_mismatch.main_body", "0" * 64),
                           ("modes.rotated.sizes.loop_zip_add", 12), ("modes.integer.independent", "unchecked: 0"),
                           ("modes.rotated.translations", 757), ("modes.rotated.exports.loop_cap.stack_bytes", 8),
                           ("c_cases", 0), ("rust_cases", 0), ("edits.replay", "unchecked: 0"),
                           ("edits.images", []), ("rotated_work.loop_cap.reused", []),
                           ("switches.undo.loop_invert.regenerated", []), ("switches.repeat.loop_width.bytes", 1)):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["loop"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        for field, value in (("bound", "4"), ("bytes", "00"), ("body", sample["loop"]["edits"]["images"][0]["body"])):
            with self.subTest(image=field):
                changed = deepcopy(sample)
                changed["loop"]["edits"]["images"][1][field] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, "")

    def test_exit_check_uses_each_machine_bit(self):
        import hashlib
        compare = runpy.run_path(str(HERE / "loopcheck.py"))["compare_exits"]
        exits = json.loads((HERE.parent / "experiments/devloop/loop-checks.json").read_bytes())["loop"]["exits"]
        for name, profile in exits["profiles"].items():
            items = exits["functions"][name]
            left, right = items["integer"], items["loop"]
            self.assertEqual(compare(left, right), profile)
            image = bytes.fromhex(right["bytes"])
            for bit in range(len(image) * 8):
                data = bytearray(image)
                data[bit // 8] ^= 1 << (bit % 8)
                changed = dict(right, bytes=data.hex(), sha256=hashlib.sha256(data).hexdigest())
                with self.subTest(name=name, bit=bit), self.assertRaises((ValueError, SystemExit)):
                    compare(left, changed)

    def test_rotation_check_uses_instructions_and_proof_bounds(self):
        check = runpy.run_path(str(HERE / "loopcheck.py"))
        compare = check["compare_loop"]
        first, second = dict(bound="((1 + 6) + (6 * n))"), dict(bound="((2 + 5) + (5 * n))")
        before = [0xD2800005, 0xEB0100BF, 0x540000A2, 0x3865680B, 0x3825684B,
                  0x910004A5, 0x17FFFFFB, 0xAA0103E0, 0xD65F03C0]
        after = [0xD2800005, 0x14000004, 0x3865680B, 0x3825684B, 0x910004A5,
                 0xEB0100BF, 0x54FFFF83, 0xAA0103E0, 0xD65F03C0]
        self.assertEqual(compare(first, second, before, after)["after"], dict(entry=2, cycle=5, exit=4))
        for word in range(len(after)):
            for bit in range(32):
                broken = after.copy()
                broken[word] ^= 1 << bit
                with self.assertRaises(ValueError):
                    compare(first, second, before, broken)
        for bound in ("((2 + 5) + (5 * m))", "((2 + 4) + (4 * n))", "((1 + 5) + (5 * n))"):
            with self.assertRaises(ValueError):
                compare(first, dict(bound=bound), before, after)

    def test_guarded_proof_recovery(self):
        sample = json.loads((HERE.parent / "experiments/devloop/integer-checks.json").read_bytes())
        gate = self.release["integer_results"]
        logs = "\n".join(sample["linux_log"])
        del sample["schema"]
        drivers = sample["integer"]["edits"]["guards"]
        trial = {}
        for label, record in drivers.items():
            record["restored"] = 6
            hashes = {name: "0" * 64 for name in ("main_code", "main_face", "main_facts", "main_shape", "program", "vocab_digits")}
            hashes["main_body"] = record["body"]
            row = dict(proof_sha256=hashes, code={"arm64-function": record["code"]}, status=0)
            trial[label] = row
            trial[label + "_restore"] = dict(deepcopy(row), proofs=dict(count=6, hits=6, rate=1, searched=[]),
                                             labels_searched=0, prover_processes=0)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, logs)
        sample["features"] = {"integer": {"trials": [trial]}}
        gate(sample, logs)
        for key, value in (("proofs.count", 7), ("proofs.hits", 5), ("proofs.rate", 0), ("proofs.searched", ["main_body"]),
                           ("labels_searched", 1), ("prover_processes", 1), ("code.arm64-function", "b" * 64),
                           ("status", 1), ("proof_sha256.program", "c" * 64)):
            with self.subTest(field=key):
                corrupt = deepcopy(trial)
                node = corrupt["outside_restore"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                node[last] = value
                sample["features"]["integer"]["trials"] = [trial, corrupt]
                with self.assertRaises((ValueError, SystemExit)):
                    gate(sample, logs)
        del trial["inside"]["proof_sha256"]["main_facts"]
        del trial["inside_restore"]["proof_sha256"]["main_facts"]
        sample["features"]["integer"]["trials"] = [trial]
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, logs)

    def test_release_requires_integer_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/integer-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["integer_results"]
        result = gate(sample, logs)
        self.assertEqual((result["invalidated"], result["reused"]), (40, 32))
        self.assertEqual(result["bytes"]["selected"], 92)
        before = sample["integer"]["modes"]["flow"]
        for key, value in (("modes.selected.oracle.bytes", 4), ("modes.selected.oracle.source_sha256", "a" * 64),
                           ("modes.selected.oracle.image_sha256", "b" * 64),
                           ("modes.selected.rules.integerops.users", []),
                           ("modes.selected.rules.choices.sha256", "c" * 64),
                           ("modes.flow.rules", {"duplicate": True}),
                           ("modes.selected.proofs.integer_product.main_body", "d" * 64),
                           ("modes.selected.proofs.integer_same.main_steps", before["proofs"]["integer_same"]["main_steps"]),
                           ("modes.selected.sizes.integer_stride", 12),
                           ("modes.flow.independent", "unchecked: 0"), ("modes.selected.independent", "unchecked: 0"),
                           ("modes.selected.translations", 1153), ("modes.flow.sizes.integer_join", 32), ("modes.flow.exports.integer_join.stack_bytes", 8),
                           ("modes.selected.exports.integer_high.checked_theorems", []), ("c_cases", 0),
                           ("selected_work.integer_signed_pick.reused", []), ("switches.undo.integer_same.regenerated", []),
                           ("switches.repeat.integer_priority.bytes", 1), ("drivers", "unchecked: 0"),
                           ("edits.replay", "unchecked: 0"), ("edits.reuse.accum", {}),
                           ("edits.rules.choices.restored_sha256", "f" * 64),
                           ("edits.rules.integerops.damaged_sha256", sample["integer"]["edits"]["rules"]["integerops"]["sha256"]),
                           ("edits.boundary.limit", 4), ("edits.boundary.at_limit", {}), ("edits.boundary.below", {}),
                           ("edits.boundary.body", sample["integer"]["edits"]["boundary"]["baseline"]),
                           ("edits.guards.inside.restored", 0), ("edits.guards.outside.bytes", 0),
                           ("edits.guards.outside.code", sample["integer"]["edits"]["guards"]["inside"]["code"])):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed["integer"]
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                self.assertIn(last, node)
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, "")

    def test_release_requires_codegen_evidence(self):
        sample = json.loads((HERE.parent / "experiments/devloop/codegen-checks.json").read_bytes())
        logs = "\n".join(sample["linux_log"])
        gate = self.release["codegen_results"]
        result = gate(sample, logs)
        self.assertEqual(result["invalidated"], 30)
        self.assertLess(result["bytes"]["flow"], result["bytes"]["basic"])
        basic, flow = (sample["codegen"]["modes"][key] for key in ("basic", "flow"))
        for key, value in (("codegen.modes.flow.translations", 0), ("codegen.modes.basic.independent", "unchecked: 0"),
                           ("codegen.modes.flow.independent", "unchecked: 0"), ("codegen.modes.basic.linked", []),
                           ("codegen.modes.flow.sizes.branch_before", basic["sizes"]["branch_before"]),
                           ("codegen.modes.flow.proofs.branch_mask.main_code", basic["proofs"]["branch_mask"]["main_code"]),
                           ("codegen.modes.basic.proofs.branch_clip.main_face", "e" * 64),
                           ("codegen.modes.basic.exports.branch_band.checked_theorems", []),
                           ("codegen.modes.flow.exports.branch_affine.stack_bytes", 16),
                           ("codegen.modes.basic.exports.branch_before.function_sha256",
                            flow["exports"]["branch_before"]["function_sha256"]),
                           ("codegen.flow_work.branch_clip.reused", []), ("codegen.switches.repeat.branch_clip.bytes", 1),
                           ("codegen.switches.undo.branch_clip.regenerated", []), ("codegen.edits.bytes", [4, 4]),
                           ("codegen.edits.flow", {}), ("codegen.edits.replay", "unchecked: 0"), ("codegen.c_cases", 0),
                           ("linux_receivers", []), ("linux", []), ("commands", sample["commands"][:1])):
            with self.subTest(field=key):
                changed = deepcopy(sample)
                node = changed
                *fields, last = key.split(".")
                for part in fields:
                    node = node[part]
                node[last] = value
                with self.assertRaises((ValueError, SystemExit)):
                    gate(changed, logs)
        with self.assertRaises((ValueError, SystemExit)):
            gate(sample, logs.replace("PEL LINUX CHECKED /libraries-1 4", ""))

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

    def test_feature_failures_precede_timing_confirmations(self):
        directory = HERE.parent / "experiments/devloop"
        config = json.loads((HERE / "features.json").read_bytes())
        samples = {name: json.loads((directory / f"feature-{name}.json").read_bytes()) for name in config["features"]}
        for row in samples.values():
            row.update(tools={"pel": "candidate"}, replay_tools={"check.py": "current"})
        original = samples["ownership"]
        slow = dict(original, trials=[deepcopy(original["trials"][0])])
        slow["trials"][0]["joined"]["wall_s"] *= 10
        cases = dict(samples, ownership=slow)
        cases["integer"] = deepcopy(cases["integer"])
        for row in cases["integer"]["trials"]:
            row["accum"]["peak_mib"] *= 10
        calls = []

        def confirm(label, jobs):
            calls.append((label, jobs))
            return dict(original, strict=True, quick=False, trials=original["trials"][1:3])

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            args = (HERE.parent, out, cases, {"pel": "candidate"}, {"check.py": "current"})
            check = self.release["check_features"]
            with self.assertRaisesRegex(SystemExit, "integer performance regression accum peak_mib"):
                check(*args, confirm=confirm)
            self.assertEqual(calls, [])
            for name, sample in cases.items():
                self.assertEqual(json.loads((out / f"feature-{name}.json").read_bytes()), sample)
            cases["integer"] = samples["integer"]
            self.assertEqual(len(check(*args, confirm=confirm)), len(samples))
            self.assertEqual(calls, [("ownership", 2)])
            measured = json.loads((out / "feature-ownership.json").read_bytes())
            self.assertEqual(measured["trials"], slow["trials"] + original["trials"][1:3])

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
        self.assertTrue({"ownership", "layouts", "stream", "region", "calls", "atomic", "codegen", "integer", "loop"} <= self.config["features"].keys())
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
        cfg = json.loads((HERE / "toolbench-v1.json").read_bytes())
        for name, values in cfg["reference"].items():
            self.assertEqual({k: values[k] for k in budget["COSTS"]}, tools["median"][cfg["profile"]][name])
            self.assertEqual(values["rebuilt"], max(t[name]["count"] - t[name]["fresh"]
                                                    for t in tools["trials"][cfg["profile"]]))


class LinkCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = HERE.parent
        cls.check = staticmethod(runpy.run_path(str(root / "benchmarks/editloop/linkcost.py"))["validate"])
        cls.result = json.loads((root / "experiments/devloop/linkcost-m85.json").read_bytes())

    def test_retained(self):
        self.check(self.result, retained=True)

    def test_retained_proposal_measurements(self):
        path = HERE.parent / "experiments/devloop/proposal-cost-m85.json"
        data = json.loads(path.read_bytes())
        self.assertEqual(data["schema"], "pel-proposal-cost-1")
        self.check(data, retained=True)
        pair = data["cases"]["calllib/byte_pair"]["trials"][0]
        after = pair["after"]["build"]
        earlier = pair["before"]["build"]
        self.assertEqual(len(after["proposals"]), 2)
        self.assertEqual(earlier["prover_processes"] - after["prover_processes"], 2)
        for fields, value in (
            ("schema", "pel-link-cost-1"),
            ("idle.groups", {}),
            ("kits.after.tools.pel", "2" * 64),
            ("checks.before.replay", "unchecked: 0"),
            ("warmup.after.calllib/byte_pair.build.proposals", {}),
            ("cases.calllib/byte_pair.trials.0.before.build.proposals.main.instructions", 0),
            ("cases.calllib/byte_pair.trials.0.after.build.prover_processes", earlier["prover_processes"]),
            ("cases.calllib/byte_pair.trials.0.after.repeat.proofs.hits", 0),
            ("cases.wordlib/get.trials.1.after.build.proof_sha256", {}),
            ("cases.integerlib/join.summary.after.repeat.wall_s", 0),
        ):
            with self.subTest(field=fields):
                result = deepcopy(data)
                current = result
                *parents, field = fields.split(".")
                for key in parents:
                    current = current[int(key) if isinstance(current, list) else key]
                current[field] = value
                with self.assertRaises(ValueError):
                    self.check(result, retained=True)

    def test_compare_proposals(self):
        name = "calllib/byte_pair"
        group = deepcopy(self.result["cases"][name]["trials"][0])
        verify = self.check.__globals__["confirm_proposals"]
        for key, mode in (("before", "theory"), ("after", "native")):
            fresh = group[key]["build"]
            for step in ("build", "repeat"):
                entry = group[key][step]
                entry["proposals"] = {n: dict(kind=mode, instructions=11) for n in fresh["bodies"]["searched"]}
        after = group["after"]
        proof = after["build"]["proofs"]
        proof["searched"] = [k for k in proof["searched"] if not k.endswith("_draft")]
        removed = proof["count"] - len(proof["searched"])
        self.assertEqual(removed, 2)
        after["build"]["prover_processes"] -= removed
        proof["count"] -= removed
        proof["statuses"]["proved"] -= removed
        repeat = after["repeat"]["proofs"]
        repeat["count"] -= removed
        repeat["hits"] -= removed
        repeat["statuses"]["unchanged"] -= removed
        verify(name, group)
        for fields, value in (
            ("after.build.proposals.main.instructions", 0),
            ("after.repeat.proposals.get_byte.kind", "theory"),
            ("before.build.proposals", {}),
            ("before.build.prover_processes", 0),
            ("after.build.proofs.searched", proof["searched"][:-1] + ["different"]),
            ("before.build.proof_sha256", {"main_draft": "1" * 64}),
            ("before.repeat.proofs.hits", 0),
        ):
            changed = deepcopy(group)
            target = changed
            *parents, last = fields.split(".")
            for key in parents:
                target = target[key]
            target[last] = value
            with self.subTest(field=fields), self.assertRaises(ValueError):
                verify(name, changed)

    def test_record_changes(self):
        for key, value in (
            ("passed", False),
            ("count", 3),
            ("cases", {}),
            ("checks.after.process.status", 1),
            ("checks.after.replay", "unchecked: 0"),
            ("kits.before.tools.pel-check", "1" * 64),
            ("warmup.before.integerlib/accum.repeat.status", 1),
            ("cases.wordlib/get.summary.after.build.cpu_s", 0),
            ("cases.integerlib/accum.trials.0.after.build.link_overlap_s", 1),
            ("cases.integerlib/join.trials.0.after.build.peak_mib", 1),
            ("cases.wordlib/put.trials.0.after.repeat.sample_interval_s", .01),
            ("cases.calllib/byte_pair.trials.1.before.repeat.prover_processes", 1),
            ("cases.calllib/byte_pair.trials.0.after.build.code", {}),
            ("cases.branchlib/clip.trials.0.after.build.proof_sha256", {}),
        ):
            with self.subTest(key=key):
                data = deepcopy(self.result)
                fields = key.split(".")
                target = data
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((ValueError, SystemExit)):
                    self.check(data, retained=True)



if __name__ == "__main__":
    unittest.main()
