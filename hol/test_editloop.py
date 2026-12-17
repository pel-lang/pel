from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


HERE = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]() / "hol"
budget = runpy.run_path(str(HERE / "editbudget.py"))
assess = budget["assess"]
record = json.loads((HERE.parent / "experiments/devloop/edit-m88.json").read_bytes())
limits = json.loads((HERE / "edit.json").read_bytes())


class CheckerSnapshot(unittest.TestCase):
    def test_archived_edits_and_live_budget_use_their_own_inputs(self):
        source = Path(__file__).resolve().parent
        current = runpy.run_path(str(source / "editbudget.py"))
        active = json.loads((source / "edit.json").read_bytes())
        for key in current["FIXTURES"]:
            with self.subTest(key=key):
                inputs = current["workload"](key, active["edits"])[3]
                self.assertEqual(inputs, active["fixtures"][key]["inputs"])
                if key == "checker":
                    self.assertNotEqual(inputs, limits["fixtures"][key]["inputs"])
        self.assertEqual(active["fixtures"]["checker"]["limits"], limits["fixtures"]["checker"]["limits"])

    def test_new_checker_with_the_original_limits_and_new_fingerprint(self):
        source = Path(__file__).resolve().parent
        check = runpy.run_path(str(source / "editbudget.py"))["assess"]
        config = (source / "edit.json").read_bytes()
        data = json.loads((source.parent / "experiments/devloop/edit-guards-m109.json").read_bytes())
        verdict = check(data, json.loads(config))
        self.assertTrue(data["passed"] and verdict["passed"])
        self.assertEqual(data["budget"], dict(verdict, sha256=hashlib.sha256(config).hexdigest()))
        old = deepcopy(data)
        old["trials"]["checker"]["files"] = record["trials"]["checker"]["files"]
        with self.assertRaises(ValueError):
            check(old, json.loads(config))

    def test_missing_changed_and_extra_input_and_budget_are_rejected(self):
        script = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))
        data = json.loads((HERE.parent / "experiments/devloop/checker-source-m88.json").read_bytes())
        for which in ("missing", "changed", "extra", "budget"):
            sample = deepcopy(data)
            files = sample["files"]
            if which == "missing":
                del files["get.pel"]
            if which == "changed":
                files["tm_new.pel"] += " "
            if which == "extra":
                files["unexpected.pel"] = files["get.pel"]
            if which == "budget":
                sample["budget"] += " "
            with self.subTest(which=which), TemporaryDirectory() as directory:
                with self.assertRaises(ValueError):
                    script["recorded_project"](Path(directory), sample, record)
                self.assertFalse(list(Path(directory).iterdir()))


class GraphCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/graphs.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/graphs-m88.json").read_bytes())

    def test_independent_graphs(self):
        self.validate(self.report, retained=True)
        work = {k: lane["work"] for k, lane in self.report["summary"].items()}
        for k in ("traces", "bytes", "steps"):
            self.assertLess(work["combined"][k], work["separate"][k])

    def test_graph_changes(self):
        report = deepcopy(self.report)
        project = report["projects"]["copy"]
        row = report["trials"][0]["combined"][0]
        separate = report["trials"][0]["separate"][1]
        for target, key, value in [
            (report, "passed", False),
            (report["tools"], "pel-check", ""),
            (report["idle"], "groups", {}),
            (project, "link", "0" * 64),
            (project["sources"], "main.pel", "1" * 64),
            (project, "files", project["files"][1:]),
            (project["cost"], "status", 1),
            (report["inventory"]["copy/build/program.holproof"], "steps", -1),
            (row, "proofs", "2" * 64),
            (row["outputs"], "copy", "3" * 64),
            (row, "cases", list(reversed(row["cases"]))),
            (row, "replay", "unchecked: 0"),
            (row["cost"], "status", 1),
            (separate, "proofs", row["proofs"]),
            (separate["cost"], "wall_s", 0),
            (report["summary"]["combined"]["cost"], "cpu_s", -1),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(report, retained=True)


class SearchCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/search.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/search-m88.json").read_bytes())

    def test_search_and_independent_replay(self):
        self.assertIn("preparation", self.report)
        self.validate(self.report, retained=True)

    def test_search_rejects_changed_evidence(self):
        report = deepcopy(self.report)
        name = "copy"
        sample = report["cases"][name]
        pair = sample["trials"][0]
        ref = report["inputs"][name]
        checked, = [check for check in report["verification"] if name in check["cases"]]
        for target, key, value in [
            (report, "count", 1),
            (report["tools"], "after", report["tools"]["before"]),
            (report["preparation"]["tools"], "pel-check", "0" * 64),
            (report["preparation"]["builds"][name], "status", 1),
            (report["idle"], "groups", {}),
            (sample["median"]["after"], "cpu_s", 0),
            (pair["after"], "peak_mib", 0),
            (pair["before"], "user_s", pair["before"]["cpu_s"] + 1),
            (pair["before"]["outputs"], ".lib", "2" * 64),
            (pair["after"]["outputs"], ".holproof", "3" * 64),
            (ref["sources"], "main.pel", "4" * 64),
            (ref, "dependencies", []),
            (ref, "places", "missing"),
            (checked, "link", "0" * 64),
            (checked, "program", "0" * 64),
            (checked, "replay", "unchecked: 0"),
            (checked["bodies"][name], "steps", 0),
            (checked["bodies"][name], "bytes", 0),
            (checked["bodies"][name], "proof", "0" * 64),
            (checked["cost"], "status", 1),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(report, retained=True)


class SearchReplacements(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/search.py"
        cls.module = runpy.run_path(str(source))
        cls.report = json.loads((HERE.parent / "experiments/devloop/search-m94.json").read_bytes())

    def test_independent_replacements(self):
        self.module["validate"](self.report, retained=True)
        self.assertEqual(self.report["schema"], "pel-search-replay-1")
        names = self.module["projects"](self.report["preparation"]["exports"])
        self.assertEqual(set(self.report["cases"]), set(names))
        self.assertTrue(self.report["replacements"])
        self.assertTrue(any(k.startswith("resizelib/") for k in
                            (item.split("=")[1] for item in self.report["preparation"]["exports"])))
        self.assertTrue(any(c["profile"]["after"]["totals"].get("auto separated", 0)
                            for c in self.report["cases"].values()))

    def test_invalid_exports(self):
        spec = self.report["preparation"]["exports"][0]
        for items in [[spec, spec], ["copy=" + spec.split("=")[1]], ["case=resizelib/../foo"],
                      ["name=folder"], ["bad=name/../../function"], ["demo=resizelib/missing/foo"]]:
            with self.subTest(items=items), self.assertRaises(ValueError):
                self.module["exports"](items)

    def test_bad_profile(self):
        for text in ("", "nothing here", " made=20 trace=1 [auto read] x1 [auto read] x2",
                     " made=10 trace=2 [key] x3\n made=10 trace=2 [key] x1"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.module["counters"](text)

    def test_reject_replacement_changes(self):
        report = deepcopy(self.report)
        one = report["replacements"][0]
        name = one["cases"][0]
        old = report["inputs"][name]["files"]
        body = one["bodies"][name]
        data = report["cases"][name]
        prof = data["profile"]["after"]
        trial = data["trials"][1]["after"]
        self.assertNotEqual(body["proof"], old[".holproof"])
        for target, key, value in [
            (report, "schema", "pel-search-3"),
            (report, "replacements", []),
            (report, "replacements", report["replacements"] * 2),
            (report["preparation"], "exports", []),
            (one, "program", "1" * 64),
            (one, "link", "2" * 64),
            (one, "replay", "unchecked: 0"),
            (one, "bodies", {}),
            (one["cost"], "status", 1),
            (body, "proof", old[".holproof"]),
            (body, "bytes", body["bytes"] + 1),
            (body, "steps", body["steps"] + 1),
            (trial, "proof_bytes", trial["proof_bytes"] + 1),
            (trial["outputs"], ".holproof", old[".holproof"]),
            (trial["outputs"], ".lib", "a" * 64),
            (prof["cost"]["outputs"], ".holproof", old[".holproof"]),
            (prof["cost"], "proof_bytes", 0),
            (prof["totals"], "made", 0),
            (prof["totals"], "trace", body["bytes"] + 1),
            (prof["totals"], "auto read closed", prof["totals"].get("auto read", 0) + 1),
            (prof["totals"], "arith rational miss", -1),
            (prof, "caches", {}),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.module["validate"](report, retained=True)


class CallerEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/callers.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/callers-m88.json").read_bytes())

    def test_inputs_scope_and_machine_contracts(self):
        self.validate(self.report, retained=True)

    def test_updated_proofs_match_the_same_edits(self):
        path = HERE.parent / "experiments/devloop/callers-proof-m88.json"
        updated = json.loads(path.read_bytes())
        self.validate(updated, retained=True)
        self.assertEqual(self.report["drivers"], updated["drivers"])
        self.assertEqual(self.report["count"], updated["count"])
        shrank = 0
        for case, sample in updated["cases"].items():
            earlier = self.report["cases"][case]["phases"]
            for name, row in sample["phases"].items():
                self.assertEqual(row["snapshot"], earlier[name]["snapshot"])
                if "claims" not in row["after"]:
                    continue
                prior, current = (r["after"]["claims"] for r in (earlier[name], row))
                for field in ("contract", "calls", "stack", "axioms"):
                    self.assertEqual(current[field], prior[field])
                self.assertLessEqual(current["size"], prior["size"])
                if current["size"] < prior["size"]:
                    shrank += 1
                    self.assertNotEqual(current["code"], prior["code"])
                    self.assertNotEqual(current["instructions"], prior["instructions"])
                else:
                    self.assertEqual(current, prior)
        self.assertGreater(shrank, 0)

    def test_reject_mixed_or_missing_results(self):
        data = deepcopy(self.report)
        case = data["cases"]["top"]
        rows = case["phases"]
        edit = rows["edit-0"]
        sample = edit["after"]
        other = data["cases"]["shared-1025"]["phases"]["edit-0"]
        for target, key, value in [
            (data, "count", 19),
            (data["drivers"], "callers", "f" * 64),
            (data["idle"], "limit", 0),
            (case, "control", "interfaces"),
            (case, "files", 0),
            (edit, "snapshot", rows["initial"]["snapshot"]),
            (edit["before"]["claims"], "code", "f" * 64),
            (sample["claims"], "contract", "a" * 64),
            (sample, "searched", []),
            (sample["check"], "Replayed", 0),
            (sample["evidence"], "files", 0),
            (sample["seconds"], "front", -1),
            (edit["before"]["seconds"], "boundary", 1),
            (rows["repeat-0"]["after"], "reused_from", 0),
            (rows["restore"]["after"]["evidence"], "graph", "f" * 64),
            (case["sessions"]["before"], "status", 1),
            (case["summary"]["edit"]["after"]["confirmed_s"], "p95", 0),
            (other["after"]["evidence"], "proof", "f" * 64),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class SnapshotEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = HERE.parent / "benchmarks/editloop"
        data = HERE.parent / "experiments/devloop"
        cls.validate = staticmethod(runpy.run_path(str(folder / "pairs.py"))["validate"])
        cls.compare = staticmethod(runpy.run_path(str(folder / "unrelated.py"))["compare"])
        cls.pairs = json.loads((data / "snapshots-m88.json").read_bytes())
        cls.archive = (data / "unrelated-m88.json").read_bytes()
        cls.unrelated = json.loads((data / "retain-m88.json").read_bytes())

    def test_same_tools_and_edit_schedule(self):
        self.assertEqual(self.pairs["tools"]["before"], self.pairs["tools"]["after"])
        self.validate(self.pairs, retained=True)
        self.assertEqual(hashlib.sha256(self.archive).hexdigest(), "30db78f8043cc29e70cd056b8fb6eeafa267c9e7d53e2235fba57fd25d203ce6")
        self.compare(**self.unrelated, retained=True)

    def test_snapshot_evidence_and_timings(self):
        data = deepcopy(self.pairs)
        read = data["cases"]["read"]
        rows = read["phases"]
        edit = rows["edit-0"]
        repeat = rows["repeat-0"]
        mixed = data["cases"]["mixed"]
        for target, key, value in [
            (data, "passed", False),
            (data["drivers"], "snapshot", "0" * 64),
            (data["modes"], "after", "disk"),
            (data["idle"], "limit", 0),
            (read, "lines", 0),
            (read["after"], "cpu_s", -1),
            (read["before"]["session"], "status", 1),
            (edit, "first", "after" if edit["first"] == "before" else "before"),
            (edit, "snapshot", "0" * 64),
            (edit["after"], "inputs", rows["initial"]["snapshot"]),
            (edit["after"], "searched", []),
            (edit["before"], "generated_s", 0),
            (edit["after"]["process"], "confirmed_s", 0),
            (edit["after"]["process"], "peak_mib", 0),
            (edit["after"]["process"], "cpu_s", -1),
            (edit["after"]["check"], "Replayed", 0),
            (edit["after"]["check"], "ObligationHits", 1 << 30),
            (edit["before"]["check"], "SavedSteps", 1 << 30),
            (edit["evidence"], "steps", 1),
            (repeat["after"], "reused_from", 1),
            (repeat["evidence"], "graph", rows["initial"]["evidence"]["graph"]),
            (rows["restore"]["evidence"], "proof", "0" * 64),
            (rows["invalid"], "evidence", edit["evidence"]),
            (read["summary"]["edit"]["after"]["confirmed_s"], "p95", 0),
            (mixed["phases"]["edit-0-callee"]["evidence"], "machine", "0" * 64),
            (mixed["by_kind"], "callee", {}),
            (data["idle"]["groups"], "read/before/initial", [1.0]),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(data, retained=True)

    def test_unrelated_edits_keep_exact_targets(self):
        data = deepcopy(self.unrelated)
        before, after = data["before"], data["after"]
        case = after["cases"]["checker"]
        rows = case["phases"]
        for target, key, value in [
            (before, "reuse", True),
            (after, "shared", True),
            (after["drivers"], "unrelated", "0" * 64),
            (after["tools"], "pel", "0" * 64),
            (after["idle"], "limit", 0),
            (case, "changed", case["targets"][0] + ".pel"),
            (case, "cpu_s", -1),
            (case["session"], "status", 1),
            (rows["initial"], "replayed", 0),
            (rows["edit-0"], "input", rows["initial"]["input"]),
            (rows["switch-0"], "evidence", rows["edit-0"]["evidence"]),
            (rows["switch-0"], "target", rows["edit-0"]["target"]),
            (rows["edit-0"], "reused", None),
            (rows["switch-0"], "replayed", 1),
            (rows["edit-0"]["process"], "prepare_s", -1),
            (case["summary"]["switch"]["confirmed_s"], "maximum", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.compare(**data, retained=True)


class SamplingCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/sample_cost.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.cases = [json.loads((HERE.parent / "experiments/devloop" / f"sampling-{name}-m88.json").read_bytes())
                     for name in ("build", "dense")]

    def test_measurement_controls(self):
        ordinary, dense = self.cases
        for result, interval in zip(self.cases, (.05, .005)):
            self.validate(result, retained=True)
            self.assertEqual(result["interval"], interval)
            self.assertEqual(result["case"], "calllib/byte_pair")
        for key in ("kit", "case", "drivers", "count", "replay"):
            self.assertEqual(ordinary[key], dense[key])
        for key in ("sources", "proof_sha256", "code"):
            self.assertEqual(ordinary["trials"][0]["table"]["build"][key],
                             dense["trials"][0]["direct"]["build"][key])

    def test_measurement_changes(self):
        report = deepcopy(self.cases[0])
        pair = report["trials"][0]
        direct = pair["direct"]["build"]
        repeat = pair["table"]["repeat"]
        for target, key, value in [
            (report, "passed", False),
            (report, "case", "integerlib/join"),
            (report, "replay", "unchecked: 0"),
            (report["verification"], "status", 1),
            (report["drivers"], "measure.py", "1" * 64),
            (report["kit"]["tools"], "pel", ""),
            (report["summary"]["direct"]["build"], "samples", 0),
            (direct, "methods", {"table": direct["samples"]}),
            (direct, "monitor_s", -1),
            (direct, "sample_interval_s", .1),
            (direct, "user_s", direct["cpu_s"] + 1),
            (direct, "proof_bytes", 0),
            (direct, "code", {}),
            (direct, "prover_processes", 1),
            (direct["proofs"], "rate", 1.0),
            (repeat, "peak_mib", 0),
            (repeat, "prover_processes", 1),
            (repeat, "proof_sha256", {}),
            (repeat["auxiliary"], "hits", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(report, retained=True)


class OperandEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/operands.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/operands-m88.json").read_bytes())

    def test_generalization_cost_is_part_of_every_summary(self):
        self.validate(self.report, retained=True)
        self.assertEqual(self.report["tools"]["before"], self.report["tools"]["after"])
        groups = self.report["partitions"]
        total = sum(item["after"]["confirmed_s"]["n"] for item in groups.values())
        self.assertEqual(total, 160)
        self.assertEqual(groups["first"]["after"]["confirmed_s"]["n"], 3)
        self.assertEqual(groups["reuse"]["after"]["confirmed_s"]["n"], 54)

    def test_missing_proof_wrong_argument_or_unbound_work(self):
        data = deepcopy(self.report)
        rows = data["cases"]["arg1"]["phases"]
        first = rows["edit-0"]["after"]
        lane = rows["edit-1"]["after"]
        for target, key, wrong in [
            (data["modes"], "before", "1"),
            (first, "attempt", "unchanged"),
            (lane, "general", None),
            (lane["general"], "statement", "5" * 64),
            (lane["general"], "proof", "5" * 64),
            (lane["general"], "specialized", first["general"]["specialized"]),
            (lane["check"], "Files", lane["check"]["Files"] - 1),
            (lane["claims"], "instructions", "5" * 64),
            (rows["edit-1"], "snapshot", rows["initial"]["snapshot"]),
            (data["partitions"]["first"]["after"]["confirmed_s"], "maximum", .2),
            (data["summary"]["edit"]["after"]["within_ms"], "500", 160),
            (data["summary"]["repeat"]["after"]["confirmed_s"], "p95", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: wrong}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class ScaleEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/scale.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/scale-m88.json").read_bytes())

    def test_partitioned_by_project_and_first_use(self):
        self.validate(self.report, retained=True)
        for group, size in (("real", 120), ("generated", 80)):
            bucket = self.report["groups"][group]
            for side in ("before", "after"):
                for phase in ("edit", "repeat"):
                    self.assertEqual(bucket["summary"][phase][side]["confirmed_s"]["n"], size)
                self.assertEqual(sum(p[side]["confirmed_s"]["n"] for p in bucket["partitions"].values()), size)
        self.assertEqual(self.report["cases"]["shared-16383"]["source"]["files"], 16384)

    def test_reject_different_code_proof_or_workload(self):
        data = deepcopy(self.report)
        item = data["cases"]["do_s"]
        rows = item["phases"]
        proposed = rows["edit-2"]["after"]
        totals = data["groups"]["real"]
        for target, key, wrong in [
            (data["modes"]["after"], "PEL_EDIT_IMAGE", "0"),
            (data["drivers"], "scale.py", "5" * 64),
            (item["source"], "files", 1),
            (rows["edit-2"], "snapshot", rows["edit-1"]["snapshot"]),
            (proposed, "definition", rows["edit-1"]["after"]["definition"]),
            (rows["edit-2"]["before"], "image", True),
            (proposed["general"], "proof", "7" * 64),
            (proposed["claims"], "contract", "6" * 64),
            (proposed["check"], "Files", rows["edit-2"]["before"]["check"]["Files"]),
            (totals["partitions"]["first"]["after"]["confirmed_s"], "n", 0),
            (totals["summary"]["edit"]["after"]["within_ms"], "500", 120),
            (totals["summary"]["repeat"]["after"]["confirmed_s"], "maximum", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: wrong}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class MixedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/mixed.py"
        cls.suite = runpy.run_path(str(driver))
        cls.report = json.loads((HERE.parent / "experiments/devloop/mixed-m88.json").read_bytes())

    def test_mixed_latency_with_switches_and_failure_recovery(self):
        self.suite["validate"](self.report, retained=True)
        summary = self.report["summary"]
        for side in ("before", "after"):
            self.assertEqual(summary["total"]["edit"][side]["confirmed_s"]["n"], 49)
            self.assertEqual(summary["total"]["repeat"][side]["within_ms"]["20"], 49)
            for phase, count in (("entry", 5), ("switch", 10), ("invalid", 1), ("recovery", 1), ("restore", 15)):
                self.assertEqual(summary["phases"][phase][side]["confirmed_s"]["n"], count)
            for kind, count in (("structural", 21), ("caller", 12), ("value", 16)):
                self.assertEqual(summary["categories"][kind]["edit"][side]["confirmed_s"]["n"], count)
        switches = summary["phases"]["switch"]
        self.assertLess(switches["after"]["vocabulary_proofs"], switches["before"]["vocabulary_proofs"])

    def test_mutations_of_mixed_measurements(self):
        data = deepcopy(self.report)
        phases = data["summary"]["phases"]
        report = data["cases"]["checker"]["rows"]
        target = report["get/edit-read"]["after"]
        repeat = report["get/repeat-read"]["after"]
        proof = target["evidence"]
        for obj, key, value in (
            (data, "binding", "e" * 64),
            (data["drivers"], "mixed", "f" * 64),
            (data["settings"], "PEL_EDIT_IMPORTS", "0"),
            (phases["switch"]["after"], "vocabulary_proofs", 0),
            (phases["entry"]["after"]["confirmed_s"], "p50", 0),
            (phases["recovery"]["before"]["confirmed_s"], "n", 0),
            (data["summary"]["total"]["edit"]["after"]["within_ms"], "250", 0),
            (target["claims"], "instructions", "a" * 64),
            (target["check"], "Steps", True),
            (target, "prechecked", True),
            (target["seconds"], "code", -1),
            (repeat, "reused_from", 0),
            (proof, "machine", "9" * 64),
            (proof, "inferences", "7" * 64),
            (report["arg1/initial"]["after"]["process"], "confirmed_s", 0),
            (report["args/restore"]["after"]["evidence"], "face", "0" * 64),
        ):
            with self.subTest(key=key), patch.dict(obj, {key: value}), self.assertRaises(ValueError):
                self.suite["validate"](data, retained=True)

    def test_invalidation_without_trusting_the_binding(self):
        data = deepcopy(self.report)
        rows = data["cases"]["checker"]["rows"]
        for name, edit, source, field in (
            ("clean", "edit-invariant", "proof", "face"),
            ("tm_hash", "edit-contract", "face", "face"),
            ("get", "edit-read", "proof", "proof"),
            ("get", "edit-read", "graph", "graph"),
        ):
            evidence = rows[f"{name}/{edit}"]["after"]["evidence"]
            other = rows[f"{name}/initial"]["after"]["evidence"]
            with self.subTest(name=name, field=field), patch.dict(evidence, {field: other[source]}):
                with patch.dict(data, {"binding": self.suite["binding"](data)}), self.assertRaises(ValueError):
                    self.suite["validate"](data, retained=True)


class StructuralEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/structural.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/structural-m88.json").read_bytes())

    def test_structural_edits_and_independent_replay(self):
        self.validate(self.report, retained=True)
        for side in ("before", "after"):
            for phase in ("edit", "repeat"):
                self.assertEqual(self.report["summary"][phase][side]["confirmed_s"]["n"], 21)
        self.assertGreater(self.report["summary"]["edit"]["after"]["prechecked"], 0)

    def test_structural_receipt_changes(self):
        data = deepcopy(self.report)
        phases = data["cases"]["checker"]["phases"]
        update = phases["get"]["edit-read"]
        edited = update["after"]
        totals = data["summary"]["edit"]["after"]
        for target, key, wrong in [
            (data["modes"]["after"], "PEL_EDIT_STREAM", "0"),
            (data["drivers"], "structural", "4" * 64),
            (update, "snapshot", phases["get"]["initial"]["snapshot"]),
            (update["before"], "prechecked", 1),
            (edited, "prechecked", edited["check"]["Replayed"] + 1),
            (edited, "prechecked", True),
            (edited["claims"], "contract", "6" * 64),
            (phases["get"]["restore"]["after"]["evidence"], "proof", "c" * 64),
            (phases["get"]["repeat-read"]["after"], "prechecked", 0),
            (data["cases"]["heap_list"]["phases"]["drive"]["invalid"]["after"], "prechecked", 1),
            (totals, "prechecked", 0),
            (totals["confirmed_s"], "p95", 0),
            (totals["within_ms"], "500", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: wrong}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class VariedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/varied.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/varied-m88.json").read_bytes())

    def test_real_edit_sequence(self):
        self.validate(self.report, retained=True)

    def test_consecutive_comparisons_use_the_same_inputs_and_proofs(self):
        previous = self.report
        for name in ["varied-index", "varied-search"]:
            current = json.loads((HERE.parent / f"experiments/devloop/{name}-m88.json").read_bytes())
            self.validate(current, retained=True)
            self.assertEqual(previous["tools"]["after"], current["tools"]["before"])
            for field in ["source", "count", "jobs", "drivers"]:
                self.assertEqual(previous[field], current[field])
            for case, sample in previous["cases"].items():
                for label, row in sample["phases"].items():
                    repeated = current["cases"][case]["phases"][label]
                    self.assertEqual(row["snapshot"], repeated["snapshot"])
                    for key in ["claims", "evidence", "searched", "check"]:
                        self.assertEqual(row["after"].get(key), repeated["before"].get(key), (case, label, key))
            previous = current
    def test_reject_stale_claims_and_incomplete_comparisons(self):
        data = deepcopy(self.report)
        rows = data["cases"]["get"]["phases"]
        pair = rows["edit-0"]
        initial = rows["initial"]["after"]
        lane = pair["after"]
        for target, key, value in [
            (data, "count", 19),
            (data, "jobs", 2),
            (data["drivers"], "varied", "a" * 64),
            (data["source"], "lines", 100),
            (data["source"], "snapshot", "0" * 64),
            (data["tools"], "after", data["tools"]["before"]),
            (data["sessions"]["after"], "status", 1),
            (data["idle"], "limit", 0),
            (pair, "snapshot", rows["initial"]["snapshot"]),
            (pair["before"]["claims"], "instructions", "f" * 64),
            (lane, "inputs", rows["initial"]["snapshot"]),
            (lane, "searched", ["get_body"] * len(lane["searched"])),
            (lane["claims"], "code", initial["claims"]["code"]),
            (lane["claims"], "contract", "0" * 64),
            (lane["check"], "Replayed", 0),
            (lane["check"], "ObligationHits", lane["check"]["Obligations"] + 1),
            (lane["seconds"], "bodies", -1),
            (lane["process"], "confirmed_s", 0),
            (lane["evidence"], "face", initial["evidence"]["face"]),
            (lane["evidence"], "machine", initial["evidence"]["machine"]),
            (rows["repeat-0"]["after"], "reused_from", 0),
            (rows["restore"]["after"]["evidence"], "proof", "0" * 64),
            (data["summary"]["edit"]["after"]["confirmed_s"], "p95", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(data, retained=True)

    def test_contract_and_invariant_have_separate_invalidation(self):
        data = deepcopy(self.report)
        for target, field in [("tm_hash", "machine"), ("clean", "face")]:
            rows = data["cases"][target]["phases"]
            lane = rows["edit-0"]["after"]
            with self.subTest(target=target), patch.dict(lane["evidence"], {field: "0" * 64}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class SharedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/editloop/compare.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/batch-m88.json").read_bytes())

    def test_paired_sessions(self):
        self.validate(self.report, retained=True)

    def test_reject_changes(self):
        report = deepcopy(self.report)
        after = report["trials"][0]["after"]
        row = after["phases"]["edit-0"]
        env = self.validate.__globals__["E"]
        work = env["workload"](report["fixture"], report["edits"])
        with patch.dict(env, workload=lambda fixture, count: work):
            for target, key, value in [
                (report, "jobs", 1),
                (report, "inputs", "1" * 64),
                (report, "graph", {}),
                (report, "changed_tools", []),
                (report, "summary", {}),
                (report["idle"], "groups", {}),
                (after, "cache", "preexisting"),
                (after, "harness", {}),
                (after["tools"], "pel-check", "0" * 64),
                (row["profile"]["seconds"], "inputs", -1),
                (row["checker"], "Machine", "2" * 64),
                (row["checker"], "Proof", "2" * 64),
                (row["process"], "cpu_s", 0),
                (after["phases"]["invalid"], "stages", ["checked"]),
                (after["phases"]["restore"]["checker"], "Hits", 0),
            ]:
                with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                    self.validate(report, retained=True)


class IdleCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/editloop/idle.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/idle-m88.json").read_bytes())

    def test_suspended_editor(self):
        self.validate(self.report, retained=True)

    def test_incomplete_or_mismatched_samples(self):
        report = deepcopy(self.report)
        after = report["requests"]["after"]
        row = after["resume-0"]
        for target, key, value in [
            (report, "seconds", 1),
            (report, "order", sorted(report["order"])),
            (report["idle"], "groups", {}),
            (report["sources"], "copy.pel", "0" * 64),
            (report["versions"]["after"]["tools"], "pel-prover", "1" * 64),
            (report["summary"]["after"], "idle_cpu_s", -1),
            (report["sessions"]["after"], "status", 1),
            (after["initial"]["checker"], "Replayed", 0),
            (row, "body", "failed"),
            (row["checker"], "Proof", "2" * 64),
            (row["checker"], "Replayed", 1),
            (row["checker"], "Hits", 0),
            (row["proof"], "count", 0),
            (row["process"], "idle_cpu_s", -1),
            (row["quiet"], "cpu_s", row["process"]["idle_cpu_s"] + .01),
            (row["quiet"], "wall_s", report["seconds"] - .1),
            (row["quiet"], "end_mib", float("nan")),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(report, retained=True)


class SessionCPU(unittest.TestCase):
    def test_between_commands(self):
        from io import BytesIO
        from types import SimpleNamespace

        session = budget["sessions"]
        editor = session["Session"]((), {}, None)
        editor.p = SimpleNamespace(stdin=BytesIO(), pid=5)
        editor.started = 0.
        editor.messages.put((1., dict(id=1, name="f", linked=False, stage="rejected")))
        editor.messages.put((8.25, dict(id=2, name="f", linked=False, stage="rejected")))
        readings = iter(((1., 1024), (3.5, 1024), (3.75, 1024)))
        fake = SimpleNamespace(monotonic=lambda: 8.)
        with patch.dict(editor.request.__globals__, snapshot=lambda pid: next(readings), time=fake):
            _, first = editor.request("f")
            _, next_row = editor.request("f")
        self.assertEqual(first["idle_cpu_s"], 0.)
        self.assertEqual((next_row["wall_s"], next_row["cpu_s"], next_row["idle_cpu_s"]), (.25, .25, 2.5))
        rows = dict(initial=dict(process=first), warm=dict(process=next_row))
        summary = dict(total_cpu_s=3.8, last_snapshot_cpu_s=editor.total, shutdown_cpu_s=.05, cpu_tick_s=.001,
                       idle_cpu_s=editor.idle_cpu, cpu_boundary="request")
        self.assertEqual(session["cpu_account"](rows, summary), 1.25)
        for key, change in (("idle_cpu_s", 0), ("cpu_boundary", "response"), ("total_cpu_s", 1.25),
                            ("last_snapshot_cpu_s", 3.5), ("shutdown_cpu_s", 0), ("idle_cpu_s", float("nan"))):
            with self.subTest(field=key), self.assertRaises(ValueError):
                session["cpu_account"](rows, {**summary, key: change})
        for value in (0, -1, 12, True, float("nan")):
            with self.subTest(idle=value), self.assertRaises(ValueError):
                session["cpu_account"](dict(rows, warm=dict(process=dict(next_row, idle_cpu_s=value))), summary)

    def test_request_boundary_cannot_move_backwards(self):
        from types import SimpleNamespace

        editor = budget["sessions"]["Session"]((), {}, None)
        editor.p = SimpleNamespace(pid=4)
        editor.number = 1
        editor.total = 1.
        with patch.dict(editor.request.__globals__, snapshot=lambda pid: (0., 1024)):
            with self.assertRaisesRegex(ValueError, "regressed"):
                editor.request("f")


class ColdStart(unittest.TestCase):
    def test_each_editor_starts_after_its_idle_wait(self):
        from tempfile import TemporaryDirectory

        run = runpy.run_path(str(HERE.parent / "benchmarks/editloop/rejections.py"))["run"]
        events = []

        class Monitor:
            def before(self, key):
                events.append(key)

        class Editor:
            def __init__(self, command, env, log):
                self.lane = command[0].parent.name
                self.summary = {}

            def __enter__(self):
                events.append("start/" + self.lane)
                return self

            def __exit__(self, *exc):
                events.append("stop/" + self.lane)

        def request(editor, file, original, statement, label, profile, offset, value):
            events.append(label + "/" + editor.lane)
            checker = dict.fromkeys(("Name", "Machine", "Code", "Calls", "Contract", "Face", "Hits", "Replayed", "Files"), 0)
            return dict(checker=checker, process=dict(wall_s=1.), source="source", stages=[], reason="error"), offset

        lanes = ("before", "after")
        with TemporaryDirectory() as tmp, patch.dict(run.__globals__, Session=Editor, measure=request,
                                                    summary=lambda rows: {}, print=lambda *args, **keys: None):
            run(Path(tmp), "copy", {lane: Path(lane) for lane in lanes}, 1, 1, Monitor())
        self.assertEqual(events[:6], [event for lane in lanes for event in
                                     ("copy/initial/" + lane, "start/" + lane, "initial/" + lane)])
        self.assertEqual([e for e in events if e.startswith("start/")], ["start/before", "start/after"])
        self.assertEqual(events[-2:], ["stop/after", "stop/before"])


class RejectedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/editloop/rejections.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = json.loads((HERE.parent / "experiments/devloop/rejections-m88.json").read_bytes())

    def test_reject_and_restore(self):
        self.validate(self.report)

    def test_comparison_rejects_changed_inputs_or_outcomes(self):
        sample = deepcopy(self.report)
        case = sample["cases"]["copy"]
        new = case["requests"]["after"]
        bad = new["reject-1"]
        restore = new["restore-1"]
        for target, key, value in [
            (case["files"], "main.pel", "0" * 64),
            (case["order"], "reject-1", []),
            (case["summary"]["after"], "count", 0),
            (sample["versions"]["before"]["tools"], "pel", "1" * 64),
            (bad, "stages", ["checked"]),
            (bad, "reason", "parse error"),
            (bad, "source", new["reject-0"]["source"]),
            (bad["proof"], "searched", []),
            (bad["proof"], "rate", 1.0),
            (restore["checker"], "Replayed", 1),
            (restore["checker"], "Hits", 0),
            (restore["checker"], "Machine", "2" * 64),
            (new["initial"]["checker"], "Replayed", 0),
            (sample["idle"], "groups", {}),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.validate(sample)


class EditChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = {k: budget["workload"](k, record["edits"]) for k in budget["FIXTURES"]}

    def setUp(self):
        self.sample = deepcopy(record)
        self.slice = self.sample["trials"]["slice"]
        self.edit = self.slice["phases"]["edit-0"]
        self.worker = self.sample["worker"]

    def rejects(self, changes):
        with patch.dict(assess.__globals__, workload=lambda fixture, _: self.work[fixture]):
            for obj, key, value in changes:
                with self.subTest(key=key):
                    old = obj[key]
                    try:
                        obj[key] = value
                        with self.assertRaises(ValueError):
                            assess(self.sample, limits)
                    finally:
                        obj[key] = old

    def test_candidate(self):
        validate = runpy.run_path(str(HERE / "candidate.py"))["edit_costs"]
        self.assertEqual(validate({}, {}, {}, {}, {}, dict(seconds={})), {})
        prefix = "pel-tools/share/pel/"
        folder = "benchmarks/editloop/"
        source = {folder + name: sha for name, sha in record["full"]["harness"].items()}
        source["hol/edit.json"] = record["budget"]["sha256"]
        hashes = {prefix + key: value for key, value in source.items()}
        files = {"editcheck.json": HERE.parent / "experiments/devloop/edit-m88.json",
                 prefix + "hol/edit.json": HERE / "edit.json"}
        result = dict(seconds=dict(editcheck=1.), editcheck=dict(budget=source["hol/edit.json"],
                      checks=record["budget"]["checks"], scratch=record["scratch"]))
        tools, replay = record["tools"].copy(), record["replay_tools"].copy()
        costs = validate(files, hashes, source, tools, replay, result)
        self.assertEqual(set(costs), set(budget["FIXTURES"]))
        self.assertTrue(all(row["values"]["wall_p95_s"] <= .5 for row in costs.values()))
        bad = "1" * 64
        for location, key, change in [
            (hashes, prefix + "hol/edit.json", bad),
            (hashes, prefix + folder + "session.py", bad),
            (source, folder + "monitor.py", bad),
            (result, "seconds", {}),
            (result["editcheck"], "checks", {}),
            (tools, "pel-check", bad),
            (replay, "check.py", bad),
        ]:
            with self.subTest(key=key), patch.dict(location, {key: change}), self.assertRaises(ValueError):
                validate(files, hashes, source, tools, replay, result)

    def test_exact_series(self):
        result = assess(record, limits)
        self.assertTrue(result["passed"] and record["passed"])
        self.assertEqual(record["budget"], result | dict(sha256=hashlib.sha256((HERE / "edit.json").read_bytes()).hexdigest()))
        self.assertTrue(record["comparison"]["same_inferences"])
        self.assertGreaterEqual(result["checks"]["checker"]["graph"]["local_sources"], 200)
        self.assertGreaterEqual(result["checks"]["shared-1025"]["graph"]["direct_callers"], 500)
        self.assertEqual(result["checks"]["tree-205"]["graph"]["direct_callers"], 1)
        self.assertEqual(result["checks"]["shared-8191"]["graph"], dict(local_sources=8191, direct_callers=4096))

    def test_measurements_and_limits(self):
        tighter = deepcopy(limits)
        for name, rule in tighter["fixtures"].items():
            for key in budget["FIELDS"]:
                rule["limits"][key] = 1 if key.endswith("_rate") else .000001
        result = assess(record, tighter)
        self.assertFalse(result["passed"])
        self.assertEqual(len(result["failures"]), len(budget["FIELDS"]) * len(budget["FIXTURES"]))
        for key, value in (("wall_p95_s", .50001), ("cpu_p50_s", float("inf")), ("proof_rate", 1.1)):
            bad = deepcopy(limits)
            bad["fixtures"]["slice"]["limits"][key] = value
            with self.assertRaises(ValueError):
                assess(record, bad)

    def test_time_accounting(self):
        process = self.edit["process"]
        session = self.slice["session"]
        self.rejects([(process, "wall_s", .000001), (process, "cpu_s", 0), (process, "samples", -1),
                      (process, "peak_mib", float("inf")), (self.edit, "generated_s", process["wall_s"]),
                      (self.slice["summary"]["wall_s"], "p95", 0), (self.slice, "request_cpu_s", 1e6),
                      (session, "total_wall_s", .001), (session, "interval_s", 0), (session, "shutdown_cpu_s", 8),
                      (session, "peak_mib", .001), (session, "total_cpu_s", .001), (session, "samples", 0)])

    def test_stage_costs(self):
        stats = self.edit["profile"]
        values = stats["seconds"]
        self.rejects([(values, "inputs", -1), (values, "checked", float("nan")),
                      (values, "replayed", self.edit["process"]["wall_s"]),
                      (stats, "seconds", {k: v for k, v in values.items() if k != "generated"}),
                      (stats, "seconds", dict(reversed(list(values.items())))),
                      (self.edit, "generated_s", .000001)])
        metrics = self.slice["phases"]["invalid"]["profile"]
        self.rejects([(metrics, "seconds", dict(metrics["seconds"], checked=0))])

    def test_workload(self):
        phases = self.slice["phases"]
        self.rejects([(self.slice, "fixture", "other"), (self.slice, "files", {}),
                      (self.slice, "cache", "empty"), (self.slice, "tools", {}), (self.slice, "harness", {}),
                      (self.slice, "compiler", dict(budget["MODE"], prover="process")),
                      (self.slice, "phases", dict(reversed(list(phases.items())))),
                      (self.slice, "phases", {k: v for k, v in phases.items() if k != "warm"}),
                      (self.edit, "source", phases["initial"]["source"]), (self.edit, "inputs", phases["initial"]["inputs"]),
                      (phases["invalid"], "stages", ["checked"]), (self.sample, "jobs", 1)])

    def test_independent_check(self):
        phases = self.slice["phases"]
        check = self.edit["checker"]
        self.rejects([(self.edit, "linked", True), (self.edit, "stages", ["generated"]),
                      (self.edit, "calls", ["f"]), (self.edit["local"], "instructions", "ab" * 32),
                      (check, "OK", False), (check, "Proof", "12" * 32), (check, "Face", "34" * 32),
                      (check, "Machine", "56" * 32), (check, "Axioms", ["unknown"]), (check, "Contract", ""),
                      (check, "Hits", check["Files"]), (check, "Bytes", 3), (check, "LocalStack", -4),
                      (check, "Evidence", phases["initial"]["checker"]["Evidence"]),
                      (phases["initial"]["checker"], "Hits", 1), (phases["warm"]["checker"], "Replayed", 1),
                      (phases["restore"]["checker"], "Code", "78" * 32)])

    def test_profile(self):
        row = self.edit["profile"]
        proposal, = row["proposals"]
        self.rejects([(row, "body_status", "kept"), (row, "link_cost_s", {"program": .01}),
                      (row["proof"], "hits", 0), (row["body"], "searched", []), (row, "proposals", []),
                      (row["target"], "rate", 1), (row, "target_cost_s", {"main_draft": .001}),
                      (proposal, "kind", "theory"), (proposal, "instructions", 0),
                      (self.slice["phases"]["warm"]["profile"], "workers", 1)])

    def test_full_replay(self):
        full = self.sample["full"]
        rows = full["phases"]
        control = rows["edit-0"]
        local = control["evidence"]["local"]
        self.rejects([(full, "replay", False), (full, "proposal", "native"),
                      (control["profile"]["proposals"][0], "instructions", 0),
                      (rows["initial"], "checked", "unchecked: 1"), (rows["restore"]["replay"], "status", 1),
                      (rows["invalid"]["process"], "status", 0), (control["evidence"], "linked_bytes", 4),
                      (control["evidence"]["link"], "program", ""), (local, "inferences", {}),
                      (self.sample["comparison"], "same_inferences", False)])

    def test_worker_isolation(self):
        checks = self.worker["checks"]
        self.rejects([(self.worker, "rounds", 0), (self.worker, "profile", False),
                      (self.worker["proofs"]["code"], "holproof", "12" * 32),
                      (self.worker["rows"]["worker"], "body", []),
                      (self.worker["medians"]["process"]["total"], "cpu_s", 0),
                      (checks, "failed", checks["failed"][1:]), (checks, "passed", checks["passed"][1:])])

    def test_invalidation(self):
        inv = self.sample["invalidation"]
        probes = inv["checks"]
        self.rejects([(inv, "checks", {k: v for k, v in probes.items() if k != "cycle"}),
                      (probes["corrupt_body"], "accepted", True), (probes["model_same_size_time"], "accepted", True),
                      (probes["transitive_face"], "replayed", 0), (inv, "schema", "unsupported"),
                      (probes["unchanged"], "hits", 0), (probes["restored"], "evidence", "00" * 32)])
        for version in (1, 2):
            inv["schema"] = f"pel-editor-invalidation-{version}"
            for source in ("changed_code", "order", "transitive_face"):
                restored = probes[source + "_restore"]
                row = probes[source if version == 1 else "unchanged"]
                restored.update(hits=row["hits"], replayed=row["replayed"])
            with patch.dict(assess.__globals__, workload=lambda fixture, _: self.work[fixture]):
                assess(self.sample, limits)
            self.rejects([(inv, "schema", f"pel-editor-invalidation-{3-version}"),
                          (probes["transitive_face"], "hits", inv["files"] - 2),
                          (probes["changed_code"], "hits", inv["files"] - 1),
                          (probes["order"], "hits", inv["files"] - 2)])

    def test_dependencies(self):
        tests = self.sample["changes"]
        graph = tests["graph"]["rows"]
        instances = tests["instances"]["rows"]
        self.rejects([(graph["raced"], "stages", ["generated", "checked"]),
                      (graph["settings"], "reason", ""), (graph["foreign_approval"], "stages", ["checked"]),
                      (graph["same_size_and_time"], "inputs", graph["initial"]["inputs"]),
                      (graph["conditional"], "proof", "12" * 32), (graph["caller"], "calls", []),
                      (instances["word"], "code", instances["byte"]["code"]),
                      (instances["generic_call"], "calls", ["get"]), (instances["generic_interface"], "reason", "")])

    def test_fresh_names_only(self):
        identity = budget["common"]["trace_identity"]
        first = b"v t%24 2\nv t%42 3\nv t%24 2\n"
        self.assertEqual(identity(first), identity(b"v t%7 2\nv t%1 3\nv t%7 2\n"))
        for other in (b"v t%24 2\nv t%24 3\nv t%24 2\n", first.replace(b"v t", b"v y"),
                      first.replace(b" 2", b" 4"), first + b"v t%24 2\n"):
            self.assertNotEqual(identity(first), identity(other))
        self.assertNotEqual(identity(b"c t%24 2\n"), identity(b"c t%1 2\n"))


if __name__ == "__main__":
    unittest.main()
