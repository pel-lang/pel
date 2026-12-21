from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
fixtures = runpy.run_path(str(HERE / "edit_fixture.py"))
budget = runpy.run_path(str(HERE / "editbudget.py"))
assess = budget["assess"]
record = fixtures["editcheck"](budget)
limits = json.loads((HERE / "edit.json").read_bytes())
digest = fixtures["digest"]


def cost():
    return dict(status=0, user_s=.04, system_s=.01, cpu_s=.05, wall_s=.12, peak_mib=25,
                maxrss_mib=25, group_rss_mib=23, monitor_s=.01, samples=2)


def graph_cost(driver):
    inventory, projects, trials, stages = {}, {}, [], []
    for project in driver["DEFAULT"]:
        build = project + "/build/program.holproof"
        files = sorted([build, "shared/model.holproof"])
        for path in files:
            inventory[path] = dict(steps=10, bytes=32, theorems=2, lemmas=1, proof=digest(path), names=digest(path, "names"))
        inputs = driver["S"]["project_sources"](project)
        sources = {name: hashlib.sha256(raw).hexdigest() for name, raw in inputs.items()}
        projects[project] = dict(files=files, cost=cost(), sources=sources, image=digest(project), link=digest(build))
    for i in range(2):
        pair = {}
        for lane in driver["LANES"][::1 if not i else -1]:
            pair[lane] = []
            for j, group in enumerate(driver["plan"](projects, lane)):
                stages.append(f"{lane}-{i}-{j}")
                seen = {p: inventory[p] for name in group for p in projects[name]["files"]}
                outputs = {name: projects[name]["image"] for name in group}
                n = len(seen)
                text = f"{n} traces, {10 * n} inferences, {32 * n} bytes"
                pair[lane].append(dict(cases=group, cost=cost(), outputs=outputs, proofs=driver["digest"](seen),
                                       replay=f"checked: {text} by check.go; {text} by check.py; unchecked: 0"))
        trials.append(pair)
    data = dict(schema="pel-graph-cost-1", passed=True, count=len(trials), inventory=inventory, projects=projects,
                tools={k: digest(k) for k in driver["D"]["TOOLS"]}, drivers=driver["drivers"](), trials=trials,
                idle=fixtures["idle"](stages))
    return dict(data, summary=driver["summary"](data))


def samples(driver, interval):
    name = "calllib/byte_pair"
    with TemporaryDirectory() as tmp:
        project = Path(tmp) / "source"
        driver["L"]["fixture"](project, name)
        sources = driver["D"]["sources"](project)
    stages, trials = ["warm"], []
    for i in range(6):
        pair = {}
        for lane in driver["LANES"][::1 if i % 2 == 0 else -1]:
            stages.append(f"{lane}-{i}")
            pair[lane] = {}
            for stage in driver["STAGES"]:
                fresh = stage == "build"
                stats = budget["account"]["counts"]([("main", .01, "proved" if fresh else "kept")])
                pair[lane][stage] = dict(cost(), sample_interval_s=interval, methods={lane: 2}, sources=sources,
                                        code={"arm64-function": digest(name)}, proof_bytes=64, prover_processes=2 * int(fresh),
                                        proof_sha256={k: digest(k) for k in ("main", "model")},
                                        proofs=stats, auxiliary=stats.copy(), bodies=stats.copy())
        trials.append(pair)
    kit = dict(tools={k: digest(k) for k in driver["D"]["TOOLS"]}, replay_tools=record["replay_tools"])
    return dict(schema="pel-sample-cost-1", passed=True, count=len(trials), interval=interval, kit=kit, case=name,
                drivers=driver["sources"](), verification=cost(), replay=fixtures["REPLAY"], trials=trials,
                summary=driver["summary"](trials), idle=fixtures["idle"]([*stages, "replay"]))


class SearchReplacements(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.module = runpy.run_path(str(HERE.parent / "benchmarks/verification/search.py"))
        cls.spec = "grow=resizelib/adjust8/main"

    def test_body_replacement_keeps_the_link_and_accounts_for_new_work(self):
        self.assertIn("grow", self.module["exports"]([self.spec]))
        inputs = {"grow": dict(program=digest("code"), link=digest("link"))}
        a, b = digest("old"), digest("new")
        old = dict(inputs["grow"], cases=["grow"], replay=fixtures["REPLAY"], cost=cost(),
                   bodies={"grow": dict(proof=a, bytes=20, steps=10)})
        new = dict(old, bodies={"grow": dict(proof=b, bytes=28, steps=16)},
                   replay=old["replay"].replace("120 inferences, 480", "126 inferences, 488"))
        for report, proof in [(old, a), (new, b)]:
            self.module["validate_replay"](report, inputs, {"grow": proof})
        compare = self.module["compare_replays"]
        compare(old, new, {"grow": b})
        for key, wrong in [("program", digest("other")), ("link", digest("other")), ("replay", old["replay"])]:
            with self.subTest(key=key), patch.dict(new, {key: wrong}), self.assertRaises(ValueError):
                compare(old, new, {"grow": b})
        with self.assertRaises(ValueError):
            self.module["validate_replay"](new, inputs, {"grow": a})

    def test_invalid_exports(self):
        spec = self.spec
        for items in [[spec, spec], ["copy=" + spec.split("=")[1]], ["case=resizelib/../foo"],
                      ["name=folder"], ["bad=name/../../function"], ["demo=resizelib/missing/foo"]]:
            with self.subTest(items=items), self.assertRaises(ValueError):
                self.module["exports"](items)

    def test_bad_profile(self):
        for text in ("", "nothing here", " made=20 trace=1 [auto read] x1 [auto read] x2",
                     " made=10 trace=2 [key] x3\n made=10 trace=2 [key] x1"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.module["counters"](text)


class GraphCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/graphs.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = graph_cost(runpy.run_path(str(source)))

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


class SamplingCost(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/verification/sample_cost.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.cases = [samples(runpy.run_path(str(source)), interval) for interval in (.05, .005)]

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


def variations(driver, operands=False):
    varied = driver["varied"] if operands else driver
    files, _ = varied["caller"]["project"]("top")
    snap = varied["snap"]
    tree = snap["root"](files)
    cases, stages, seq = {}, [], 0
    for index, (name, kind) in enumerate(varied["KINDS"].items()):
        phases = {}
        for i, (label, changes) in enumerate(varied["plan"](files, name, 20)):
            tree, _ = snap["request"](tree, name, changes)
            key = snap["identity"](tree)
            row = phases[label] = dict(snapshot=key)
            fresh = label.startswith("edit-")
            code = digest(name, key if fresh and kind not in ("invariant", "contract") else "base")
            face = digest(name, key if fresh and kind in ("read", "branch", "loop", "contract") else "face")
            machine = digest(name, key if fresh and kind != "contract" else "machine")
            base = dict(inputs=key, claims=dict(code=code, instructions=digest(code), contract=digest(name),
                                               calls=[], axioms=[], size=16, stack=0))
            for side in varied["pairs"]["order"](index, i):
                stages.append(f"{name}/{label}/{side}")
                abstract = operands and name == "arg1" and side == "after" and fresh
                files_count = 3 + int(abstract)
                ev = dict(machine=machine, face=face, graph=digest(key, "graph", abstract), proof=digest(key, "proof", abstract),
                          inferences=digest(key, "trace", abstract), files=files_count, steps=10 * files_count)
                lane = row[side] = fixtures["lane"](dict(base, evidence=ev), seq, name, label)
                if "reused_from" in lane:
                    continue
                lane["seconds"].update(front=.005, checked=.01)
                if fresh:
                    if kind != "contract":
                        lane["searched"].append(name + "_code")
                    if kind in ("read", "branch", "loop", "contract"):
                        lane["searched"].append(name + "_face")
                if operands:
                    lane.update(general=None, attempt=None)
                    if abstract:
                        lane.update(general=dict(proof=digest("general"), statement=digest("statement"), specialized=key),
                                    attempt="proved" if label == "edit-0" else "shared")
                        if label == "edit-0":
                            lane["searched"].append(name + "_operand")
                            lane["check"]["Replayed"] += 10
                lane["proofs"] = lane["hits"] + len(lane["searched"])
            seq += 1
        cases[name] = dict(kind=kind, phases=phases, summary=varied["pairs"]["summarize"](phases))
    sessions = {s: fixtures["session"](varied["cpu_inputs"](cases, s).values()) for s in varied["sides"]}
    data = dict(schema="pel-edit-varied-1", jobs=4, count=20, passed=True, source=varied["source"](files),
                drivers=driver["drivers"](), sessions=sessions, tools={s: fixtures["tools"]() for s in varied["sides"]},
                cases=cases, summary=varied["totals"](cases), idle=fixtures["idle"](stages),
                scratch=dict(retained_bytes=1, distinct_bytes=2))
    if operands:
        data.update(schema="pel-edit-operands-1", modes=driver["modes"], partitions=driver["partitions"](cases))
    else:
        data["tools"]["before"]["pel"] = digest("other compiler")
    return json.loads(json.dumps(data))


class VariedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = runpy.run_path(str(fixtures["KIT"] / "varied.py"))
        cls.validate = staticmethod(driver["validate"])
        cls.report = variations(driver)

    def test_current_editor_inputs(self):
        self.validate(self.report, retained=True)
        self.assertEqual(self.report["summary"]["edit"]["after"]["confirmed_s"]["n"], 160)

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


class OperandEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/operands.py"
        cls.validate = staticmethod(runpy.run_path(str(driver))["validate"])
        cls.report = variations(runpy.run_path(str(driver)), operands=True)

    def test_generalization_cost_is_part_of_every_summary(self):
        self.validate(self.report, retained=True)
        self.assertEqual(self.report["tools"]["before"], self.report["tools"]["after"])
        groups = self.report["partitions"]
        total = sum(item["after"]["confirmed_s"]["n"] for item in groups.values())
        self.assertEqual(total, 160)
        self.assertEqual(groups["first"]["after"]["confirmed_s"]["n"], 1)
        self.assertEqual(groups["reuse"]["after"]["confirmed_s"]["n"], 19)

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
            (data["summary"]["edit"]["after"]["within_ms"], "500", 159),
            (data["summary"]["repeat"]["after"]["confirmed_s"], "p95", 0),
        ]:
            with self.subTest(key=key), patch.dict(target, {key: wrong}), self.assertRaises(ValueError):
                self.validate(data, retained=True)


class MixedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        driver = HERE.parent / "benchmarks/editloop/mixed.py"
        cls.suite = runpy.run_path(str(driver))
        cls.report = fixtures["paired"](cls.suite)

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
            (phases["switch"]["after"], "vocabulary_proofs", 10),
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


class CheckerSnapshot(unittest.TestCase):
    def test_checker_uses_current_sources_and_limits(self):
        target, files, phases, identity, _ = budget["workload"]("checker", limits["edits"])
        source = HERE.parent / "examples/checker"
        current = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in source.iterdir()
                   if p.name == "pel.toml" or p.suffix in (".pel", ".peli")}
        self.assertEqual(files, current)
        self.assertEqual(identity, limits["fixtures"]["checker"]["inputs"])
        self.assertEqual(phases["initial"], files[target + ".pel"])
        self.assertEqual(phases["restore"], phases["initial"])
        self.assertNotEqual(phases["invalid"], phases["initial"])

    def test_changed_sources_and_limits_are_rejected(self):
        files = record["trials"]["checker"]["files"]
        for bad in ({k: v for k, v in files.items() if k != "get.pel"},
                    dict(files, **{"get.pel": "0" * 64}), dict(files, **{"extra.pel": "0" * 64})):
            with patch.dict(files, bad, clear=True), self.assertRaises(ValueError):
                assess(record, limits)
        with patch.dict(limits["fixtures"]["checker"], inputs="0" * 64), self.assertRaises(ValueError):
            assess(record, limits)


def versions(changed):
    after = dict(tools=record["tools"], replay_tools=record["replay_tools"])
    before = deepcopy(after)
    before["tools"][changed] = digest("other", changed)
    return dict(before=before, after=after)


def editor_request(source, label):
    phase = "invalid" if label.startswith("reject-") else "initial" if label == "initial" else "warm"
    row = fixtures["request"](budget, "main", phase, hashlib.sha256(source.encode()).hexdigest())
    profile = row.pop("profile")
    row.update(body=profile["body_status"], proof=profile["proof"], target_s=.01)
    if phase == "invalid":
        row.update(reason="the ensures of main at this return", reason_in_event=True)
    return row


def rejections(driver):
    cases, stages = {}, []
    for name in driver["CASES"]:
        with TemporaryDirectory() as folder:
            project = Path(folder) / name
            source, statement = driver["project"](project, name)
            files = {p.name: driver["sha"](p) for p in project.iterdir()}
        edits = dict(initial=source, warm=source)
        for i in range(4):
            edits[f"reject-{i}"] = source.replace(statement, f"return {i};")
            edits[f"restore-{i}"] = source
        order = {k: ["before", "after"] if i % 4 < 2 else ["after", "before"] for i, k in enumerate(edits)}
        stages.extend(f"{name}/{key}/{side}" for key, sides in order.items() for side in sides)
        rows = {k: editor_request(v, k) for k, v in edits.items()}
        requests = dict(before=rows, after=deepcopy(rows))
        cases[name] = dict(files=files, order=order, requests=requests,
                           sessions={k: fixtures["session"](v.values()) for k, v in requests.items()},
                           summary={k: driver["summary"](v) for k, v in requests.items()})
    return dict(schema="pel-edit-rejections-2", passed=True, jobs=2, count=4, cases=cases,
                versions=versions("pel-prover"), idle=fixtures["idle"](stages))


def suspended(driver):
    with TemporaryDirectory() as folder:
        path = Path(folder) / "copy"
        source, _ = driver["edit"]["project"](path, "copy")
        files = {p.name: driver["sha"](p) for p in path.iterdir()}
    requests = {k: {} for k in driver["LANES"]}
    order = []
    for label, side in driver["commands"](4):
        order.append(side + "/" + label)
        row = requests[side][label] = editor_request(source, label)
        row["quiet"] = dict(cpu_s=0, wall_s=3., start_mib=80, end_mib=80) if label.startswith("resume-") else None
    return dict(schema="pel-editor-idle-1", passed=True, jobs=2, count=4, seconds=3, case="copy", sources=files,
                versions=versions("pel"), order=order, idle=fixtures["idle"](order), requests=requests,
                sessions={k: dict(fixtures["session"](v.values()), samples=8) for k, v in requests.items()},
                summary={k: driver["summarize"](v) for k, v in requests.items()})


def shared(driver):
    name = "shared-16383"
    target, _, variants, identity, shape = budget["workload"](name, limits["edits"])
    phases = {k: fixtures["request"](budget, target, k, raw) for k, raw in variants.items()}
    trial = dict(record["trials"]["checker"], fixture=name, target=target, phases=phases,
                 summary=budget["sessions"]["summarize"](phases))
    trial.pop("files")
    before = dict(trial, tools=dict(trial["tools"], pel=digest("other")))
    pair = dict(before=deepcopy(before), after=trial)
    trials = [pair, deepcopy(dict(reversed(list(pair.items()))))]
    stages = [f"{i}/{side}/{name}/{k}" for i, pair in enumerate(trials) for side in pair for k in phases]
    return dict(schema="pel-edit-comparison-2", jobs=4, edits=limits["edits"], pairs=2, trials=trials, fixture=name,
                inputs=identity, graph=shape, changed_tools=["pel"], idle=fixtures["idle"](stages),
                summary=driver["summary"](trials), passed=True)


class SnapshotEdits(unittest.TestCase):
    def test_incremental_roots_match_a_fresh_scan_and_leave_prior_snapshots_intact(self):
        suite = runpy.run_path(str(fixtures["KIT"] / "unrelated.py"))
        snap = suite["snap"]
        files, a, b, changes = suite["plan"]("checker", 3)
        for i, (label, target, identity, reused) in enumerate(suite["expected"](files, a, b, changes)):
            if label.startswith("edit-"):
                name, raw = changes[int(label.split("-")[1])]
                files[name] = raw
            self.assertEqual((target, reused), (a, 1) if i % 2 == 0 else (b, 2))
            self.assertEqual(identity, snap["identity"](snap["root"](files)))
        root = snap["root"](files)
        old = snap["identity"](root)
        tree, _ = snap["request"](root, a, {"temp.pel": b"temporary"})
        self.assertNotEqual(snap["identity"](tree), old)
        self.assertEqual(snap["identity"](root), old)
        restored, _ = snap["request"](tree, a, {"temp.pel": None})
        self.assertEqual(snap["identity"](restored), old)
        with self.assertRaises(ValueError):
            snap["request"](restored, a, {"temp.pel": None})


class SharedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/editloop/compare.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = shared(runpy.run_path(str(source)))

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
        cls.report = suspended(runpy.run_path(str(source)))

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


class RejectedEdits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = HERE.parent / "benchmarks/editloop/rejections.py"
        cls.validate = staticmethod(runpy.run_path(str(source))["validate"])
        cls.report = rejections(runpy.run_path(str(source)))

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
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        path = Path(scratch.name) / "editcheck.json"
        path.write_text(json.dumps(record))
        files = {"editcheck.json": path,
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
            self.rejects([(inv, "schema", f"pel-editor-invalidation-{3 - version}"),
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
