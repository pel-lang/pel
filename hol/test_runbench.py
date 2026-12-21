from copy import deepcopy
import json
from pathlib import Path
import re
import runpy
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
write_runtime = runpy.run_path(str(HERE / "runtime_fixture.py"))["write_runtime"]
bench = runpy.run_path(str(HERE / "runbench.py"))
metrics = runpy.run_path(str(HERE / "runbudget.py"))
control = runpy.run_path(str(HERE / "runcontrol.py"))
report = runpy.run_path(str(HERE / "runreport.py"))
suite = bench["suite"]


def setUpModule():
    global DATA, evidence, budget
    temp = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(temp.cleanup)
    DATA = Path(temp.name)
    evidence, budget, _ = write_runtime(DATA)


def embedded(html):
    tag = '<script id="evidence" type="application/json">'
    _, raw = html.split(tag)
    return json.loads(raw.split("</script>", 1)[0])


class LoadChecks(unittest.TestCase):
    def test_native_cache_separation(self):
        scratch = runpy.run_path(str(HERE / "benchwork.py"))
        check = metrics["check_scratch"]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            keep = out / "pel.kit"
            keep.mkdir()
            (keep / "contract").write_text("retained")
            result = {}
            with scratch["workspace"](out, result, True) as work:
                self.assertNotEqual(work, out)
                (work / "pel-cache").mkdir()
                (work / "pel-cache" / "object").write_bytes(b"proof")
                (work / "pel-cache" / "status.log").write_text("checked")
            self.assertEqual((keep / "contract").read_text(), "retained")
            self.assertEqual((out / "pel-cache" / "status.log").read_text(), "checked")
            self.assertFalse(work.exists())
            stats = result["scratch"]
            check(stats, out)
            for field in ("distinct_bytes", "files", "distinct_files"):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    check(stats | {field: 0}, out)
            (out / "pel-cache" / "object").write_bytes(b"stale")
            with self.assertRaises(ValueError):
                check(stats, out)

    def test_unobserved(self):
        idle = bench["Idle"](0, probe=lambda: self.fail("unexpected CPU probe"))
        idle.before("round-1")
        self.assertEqual(idle.record({}), {})
        with self.assertRaises(ValueError):
            bench["Idle"](-1)

    def test_wait_outside_rounds(self):
        sleeps = []
        samples = iter([0.60, 0.25, 0.03, 0.43, 1.05, 0.12])
        idle = bench["Idle"](3, probe=lambda: next(samples), pause=sleeps.append)
        for name in ("build-0", "replay", "round-1"):
            idle.before(name)
        r = idle.record({})
        self.assertEqual(sleeps, [1, 1, 1])
        self.assertEqual(r["idle"]["paused"], 3)
        metrics["check_idle"](r, 1, 1, True)
        with self.assertRaisesRegex(ValueError, "missing idle groups"):
            metrics["check_idle"](r, 2, 1, True)
        for bad in ([0.1, 0.7, 0.13], [0.52, 0.27, 0.4], [], [0.9, 0.5, float("nan")]):
            other = deepcopy(r)
            other["idle"]["groups"]["round-1"] = bad
            with self.assertRaisesRegex(ValueError, "invalid CPU samples"):
                metrics["check_idle"](other, 1, 1, True)
        r["idle"]["paused"] -= 1
        with self.assertRaisesRegex(ValueError, "wrong idle pause"):
            metrics["check_idle"](r, 1, 1, True)

    def test_exhaustion(self):
        sleeps = []
        idle = bench["Idle"](1, probe=lambda: 0.8, pause=sleeps.append)
        with self.assertRaisesRegex(ValueError, "idle wait exhausted"):
            idle.before("round-1")
        self.assertEqual(sleeps, [1])

    def test_partial_samples(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "partial"
            sample = dict(samples=[dict(index=0)])
            idle = bench["Idle"](1, probe=lambda: .4, pause=lambda _: None)
            with bench["partial_result"](path, sample, idle):
                pass
            self.assertFalse(path.exists())
            with self.assertRaisesRegex(ValueError, "idle wait exhausted"):
                with bench["partial_result"](path, sample, idle):
                    idle.before("round-2")
            data = json.loads(path.read_bytes())
            self.assertFalse(data["passed"])
            self.assertEqual(data["samples"], [{"index": 0}])
            self.assertEqual(data["idle"], dict(limit=1, paused=1, groups={"round-2": [.4, .4]}))
            with self.assertRaisesRegex(ValueError, "again"):
                with bench["partial_result"](path, {}, idle):
                    raise ValueError("again")
            self.assertEqual(json.loads(path.read_bytes()), data)


class PairedBuilds(unittest.TestCase):
    def test_offline_pair(self):
        pair = runpy.run_path(str(HERE / "runpair.py"))
        lane, names = "pel", []
        rows = {(s["job"], s["index"]): s["rows"][lane] for s in evidence["samples"]}
        samples = []
        for index, job, seed, order in pair["plan"](lane, names):
            key = suite["identifier"](job)
            row = rows[key, index]
            samples.append(dict(job=key, index=index, seed=seed, order=order, rows=dict(before=row, after=row)))
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        earlier = Path(temp.name)
        previous, old_budget, _ = write_runtime(earlier, compiler="prior")
        self.assertTrue(metrics["evaluate"](evidence, old_budget)["passed"])
        before = pair["origin"](earlier, previous, lane)
        after = pair["origin"](DATA, evidence, lane)
        self.assertNotEqual(before["compiler"], after["compiler"])
        self.assertEqual(before["policy"], after["policy"])
        summary = pair["compare"](previous, evidence, lane, names, samples)
        data = dict(schema="pel-native-pair-1", passed=True, lane=lane, selected=names, samples=samples,
                    programs=dict(before=before, after=after), signature=metrics["signature"](previous),
                    verifier=evidence["host"]["tools"]["pel-verify"], summary=summary)
        result = pair["audit"](earlier, DATA, data)
        self.assertEqual(result["overall"], 1.0)
        self.assertEqual(result["jobs"].keys(), evidence["summary"]["jobs"].keys())
        self.assertEqual(result["per_function"].keys(), set(suite["names"](lane)))
        with self.assertRaisesRegex(ValueError, "inconsistent paired provenance"):
            pair["audit"](DATA, earlier, data)
        path = earlier / "comparison.json"
        path.write_text(json.dumps(data))
        payload = report["payload"](DATA, earlier, path)
        self.assertEqual(payload["change"]["summary"], summary)
        self.assertEqual(embedded(report["render"](payload)), payload)
        self.assertEqual(payload["asm"]["prior"], payload["asm"]["pel"])
        self.assertEqual(len(payload["change"]["rounds"]["copy/4096/full"]), 12)
        for path, value in (("programs.after.evidence", "a" * 64), ("programs.before.program", "0" * 64),
                            ("summary.overall", 2), ("selected", ["copy", "copy"]), ("lane", "c"),
                            ("samples.1.seed", 0), ("samples.0.order", samples[0]["order"][::-1]),
                            ("samples.2.rows.after.fingerprint", "123456789abcdef0")):
            with self.subTest(field=path):
                changed = json.loads(json.dumps(data))
                *parts, last = path.split(".")
                node = changed
                for part in parts:
                    node = node[int(part) if part.isdecimal() else part]
                node[last] = value
                with self.assertRaises(ValueError):
                    pair["audit"](earlier, DATA, changed)

    def test_compare(self):
        pair = runpy.run_path(str(HERE / "runpair.py"))
        rows = {(s["job"], s["index"]): s["rows"]["pel"] for s in evidence["samples"]}
        samples = []
        names = ["madd", "sum_six"]
        for index, job, seed, order in pair["plan"]("pel", names):
            key = suite["identifier"](job)
            record = rows[key, index]
            samples.append(dict(job=key, index=index, seed=seed, order=order, rows={"before": record, "after": record}))
        result = pair["compare"](evidence, evidence, "pel", names, samples)
        self.assertEqual(result["overall"], 1.0)
        self.assertEqual(len(result["jobs"]), 4)
        for sample in samples:
            if sample["job"].startswith("madd/"):
                row = sample["rows"]["before"].copy()
                row["wall_ns"] *= 4
                row["cpu_ns"] *= 4
                sample["rows"]["before"] = row
        result = pair["compare"](evidence, evidence, "pel", names, samples)
        self.assertAlmostEqual(result["overall"], 2.0)
        self.assertEqual(result["jobs"]["madd/0/chain"]["faster"], 12)
        with self.assertRaises(ValueError):
            pair["compare"](evidence, evidence, "pel", names, samples[1:])
        samples[1]["order"].reverse()
        with self.assertRaises(ValueError):
            pair["compare"](evidence, evidence, "pel", names, samples)
        with self.assertRaises(ValueError):
            list(pair["plan"]("hand", ["sum_six"]))


class Evidence(unittest.TestCase):
    def test_regression_despite_faster_suite(self):
        trial = deepcopy(evidence)
        key = "upper/1048576/full"
        for sample in trial["samples"]:
            row = sample["rows"]["pel"]
            for metric in ("wall_ns", "cpu_ns"):
                row[metric] = row[metric] * 2 if sample["job"] == key else row[metric] * 4 // 5
        trial["summary"] = metrics["summarize"](trial)
        self.assertEqual(metrics["signature"](trial), metrics["signature"](evidence))
        verdict = metrics["evaluate"](trial, budget)
        self.assertFalse(verdict["passed"])
        self.assertLess(verdict["overall"]["pel"]["wall_ratio"], 1)
        self.assertEqual(set(verdict["failures"]), {f"pel/{key}/{metric}" for metric in ("ns", "cpu_ns", "paired")})

    def test_configured_budget(self):
        current = json.loads((HERE / "runbench.json").read_bytes())
        self.assertEqual(current["schema"], budget["schema"])
        self.assertEqual(current["limits"], metrics["DEFAULT_LIMITS"])
        self.assertTrue(metrics["digest"](current["evidence_sha256"]))
        ref = current["reference"]
        self.assertTrue(metrics["digest"](ref["signature"]))
        for category in ("jobs", "sizes", "builds"):
            expected = budget["reference"][category]
            self.assertEqual(ref[category].keys(), expected.keys())
            for key, cells in expected.items():
                self.assertEqual(ref[category][key].keys(), cells.keys())

    def test_measurement(self):
        self.assertEqual(metrics["sha"](DATA / "reference.json"), budget["evidence_sha256"])
        self.assertEqual(json.loads((DATA / "result.json").read_bytes()), evidence)
        self.assertEqual(json.loads((DATA / "budget.json").read_bytes()), budget)
        self.assertEqual(metrics["capture"](evidence), budget["reference"])
        self.assertEqual(metrics["DEFAULT_LIMITS"], budget["limits"])
        verdict = metrics["evaluate"](evidence, budget)
        self.assertTrue(verdict["passed"])
        self.assertEqual(verdict["warnings"], [])
        self.assertEqual(evidence["budget"], dict(verdict, sha256=metrics["sha"](DATA / "budget.json")))
        self.assertEqual(sum(len(x["rows"]) for x in evidence["samples"]), 1500)
        self.assertEqual(len(evidence["summary"]["jobs"]), 38)
        metrics["check_sources"](evidence)

    def test_matched_trials(self):
        tool = runpy.run_path(str(HERE.parent / "benchmarks/native/repeats.py"))
        rerun = deepcopy(evidence)
        row = rerun["samples"][0]["rows"]["pel"]
        for metric in ("wall_ns", "cpu_ns"):
            row[metric] *= 2
        rerun["summary"] = metrics["summarize"](rerun)
        samples = [(DATA / "result.json").read_bytes(), json.dumps(rerun).encode()]
        observed = tool["compare"](samples)
        self.assertEqual(observed["cases"], 1500)
        self.assertEqual(len(observed["conditions"]), 125)
        for field in ("wall_ns", "cpu_ns"):
            self.assertEqual(observed["overall"][field], dict(p50=1, p95=1, peak=2, over_25_percent=1))
            condition = "pel/" + rerun["samples"][0]["job"]
            self.assertEqual(observed["conditions"][condition][field], dict(p50=1, p95=2, peak=2, over_25_percent=1))
        with self.assertRaisesRegex(ValueError, "two distinct"):
            tool["compare"]([samples[0], samples[0]])
        record = json.loads(samples[0])
        with self.assertRaisesRegex(ValueError, "duplicate measurements"):
            tool["compare"]([samples[0], json.dumps(record, sort_keys=True).encode()])
        data = json.loads(samples[1])
        for key, text in (("host", "different host"), ("inputs", "different inputs")):
            changed = deepcopy(data)
            changed[key]["different"] = "yes"
            with self.assertRaisesRegex(ValueError, text):
                tool["compare"]([samples[0], json.dumps(changed).encode()])
        data["summary"]["jobs"]["madd/0/full"]["pel"]["ns"] *= 2
        with self.assertRaisesRegex(ValueError, "incorrect run summary"):
            tool["compare"]([samples[0], json.dumps(data).encode()])

    def test_staged_approvals(self):
        for stage, wrong in (("clean", "retained"), ("unchanged", "new")):
            with self.subTest(stage=stage):
                trial = deepcopy(evidence)
                trial["builds"]["pel"][stage][0]["staged_approvals"]["bench_copy"] = wrong
                with self.assertRaisesRegex(ValueError, "unexpected staged approval reuse"):
                    metrics["evaluate"](trial, budget)

    def test_sources(self):
        for lane in ("pel", "hand"):
            with tempfile.TemporaryDirectory() as temp:
                dest = Path(temp) / "src"
                self.assertEqual(suite["prepare"](dest, lane), evidence["inputs"]["sources"][lane])
                sources = [p.stem for p in dest.glob("*.code")]
                self.assertEqual(set(sources), set(suite["HAND"]) if lane == "hand" else set())
                self.assertEqual(set(p.stem for p in dest.glob("*.proof")), set(sources))
        self.assertEqual(bench["contracts"](), evidence["contracts"])

    def test_rotation(self):
        from collections import Counter
        order = list(suite["schedule"](suite["ROUNDS"], False))
        for job in suite["jobs"]():
            lanes = [entries for _, case, _, entries in order if case == job]
            self.assertEqual(len(lanes), suite["ROUNDS"])
            for column in zip(*lanes):
                self.assertEqual(set(column), set(lanes[0]))
                self.assertEqual(set(Counter(column).values()), {suite["ROUNDS"] // len(lanes[0])})

    def test_input_integrity(self):
        r = deepcopy(evidence)
        r["inputs"]["sources"]["pel"]["copy.pel"] = "a" * 64
        with self.assertRaises(ValueError):
            metrics["check_sources"](r)
        with self.assertRaises(ValueError):
            metrics["evaluate"](r, budget)
        r = deepcopy(evidence)
        r["receipts"]["pel"]["exports"]["bench_sum_six"]["checked_theorems"].pop()
        with self.assertRaises(ValueError):
            metrics["check_sources"](r)

    def test_simd_operand_forms(self):
        ops = [("add.16b", "v0, v0, v1"), ("add", "v0.16b, v0.16b, v1.16b"),
               ("stp", "q0, q1, [x8]"), ("addp.2d", "d0, v0"), ("add", "x0, x2, #0xb0")]
        table = {4 * i: (bytes(4), op, arg) for i, (op, arg) in enumerate(ops)}
        result, _ = bench["machine"]["analyze"](table, {}, 0, len(ops) * 4)
        self.assertEqual(result["fp_simd"], 4)
        self.assertEqual(result["stores"], 1)

    def test_machine_code(self):
        for lane, image in evidence["images"].items():
            path = DATA / ("bin-" + lane + ".asm")
            listing = metrics["check_listing"](path, image)
            self.assertEqual(listing.keys(), image["functions"].keys())
            with tempfile.TemporaryDirectory() as temp:
                bad = Path(temp) / path.name
                bad.write_text(path.read_text().replace("d65f03c0", "d65f03c1", 1))
                with self.assertRaises(ValueError):
                    metrics["check_listing"](bad, image)
                adjusted = dict(image, listing_sha256=metrics["sha"](bad))
                with self.assertRaises(ValueError):
                    metrics["check_listing"](bad, adjusted)

    def test_control_flow_from_words(self):
        for word, expected in ((0x14000003, ("b", 12)), (0x97ffffff, ("bl", -4)),
                               (0x54ffff41, ("b.ne", -24)), (0x54000062, ("b.hs", 12)),
                               (0xb4000129, ("cbz", 36)), (0x35ffffe0, ("cbnz", -4)),
                               (0x36000083, ("tbz", 16)), (0xb707ffc0, ("tbnz", -8)),
                               (0xd63f03a0, ("blr", None)), (0xd61f0020, ("br", None)),
                               (0xd65f03c0, (None, None))):
            self.assertEqual(metrics["transfer"](word), expected)
        link = metrics["check_transfer"]
        for word, op, args in ((0x14000003, "b", "+0x8"), (0x14000003, "bl", "+0xc"),
                               (0x14000003, "b", "external"), (0xd65f03c0, "br", "x1"),
                               (0xb4000129, "cbz", "x9, +0x24")):
            with self.assertRaises(ValueError):
                link(word, op, args, 0, 24, set(), [])
        for func, key in (("sum_bytes", "back_edges"), ("copy", "external")):
            image = deepcopy(evidence["images"]["c"])
            self.assertTrue(image["functions"][func][key])
            image["functions"][func][key] = []
            with self.assertRaises(ValueError):
                metrics["check_listing"](DATA / "bin-c.asm", image)
        path = DATA / "bin-pel.asm"
        text = path.read_text()
        bad_text = re.sub(r"\+0x[0-9a-f]+", "+0x100000", text, count=1)
        self.assertNotEqual(text, bad_text)
        with tempfile.TemporaryDirectory() as temp:
            bad = Path(temp) / path.name
            bad.write_text(bad_text)
            adjusted = dict(evidence["images"]["pel"], listing_sha256=metrics["sha"](bad))
            with self.assertRaisesRegex(ValueError, "branch target"):
                metrics["check_listing"](bad, adjusted)

    def test_malformed_trials(self):
        tests = (
            ("config.rounds", 1), ("config.builds", 1), ("config.quick", True), ("config.target_ms", 0),
            ("host.cflags", ["-O0"]), ("host.rustflags", []), ("host.cpu", "Other"),
            ("host.tools.clang", "7" * 64), ("harness.driver", "d" * 64),
            ("crosscheck.replay", evidence["crosscheck"]["replay"].replace("unchecked: 0", "unchecked: 1")),
            ("crosscheck.replay", "checked: 1 traces, 2 inferences, 3 bytes by check.go; "
             "1 traces, 2 inferences, 3 bytes by check.py; unchecked: 0"),
            ("images.c.functions.floor.instructions", 10), ("images.hand.checks.lengths", 513),
            ("images.pel.functions.copy.bytes", 16), ("images.rust.dispatcher_bytes", 0),
            ("origins.hand.copy.given", []), ("origins.pel.madd.given", ["main"]),
            ("receipts.pel.exports.bench_copy.checked_theorems", []),
            ("receipts.hand.exports.bench_copy.stack_bytes", 96),
            ("receipts.hand.exports.bench_smax.function_sha256", "1" * 64),
            ("receipts.hand.exports.bench_madd.policy_sha256", "1" * 64),
            ("receipts.pel.body_sha256.bench_copy", "4" * 64), ("receipts.hand.linked", []),
            ("builds.hand.first.project_proofs.reused", 3), ("builds.pel.unchanged.1.project_proofs.reused", 0),
            ("builds.c.first.user_s", 4), ("builds.c.clean.2.object_bytes", 0), ("builds.pel.link", []),
            ("samples.0.seed", 0), ("samples.0.order", []), ("samples.0.job", "sum_six/0/chain"),
            ("samples.0.rows.c.calls", 0), ("samples.0.rows.pel.fingerprint", "0" * 16),
            ("samples.0.rows.rust.wall_ns", 2), ("samples.0.rows.pel.rss_peak", 1),
            ("samples.0.rows.c.logical_bytes", -1), ("samples.0.rows.c.cpu_ns", True),
            ("summary.jobs.copy/4096/full.pel.ns", 1), ("summary.builds.pel.first.wall_s", 0.001),
        )
        for path, value in tests:
            with self.subTest(path=path), self.assertRaises(ValueError):
                r = deepcopy(evidence)
                node = r
                *parts, last = path.split(".")
                for part in parts:
                    node = node[int(part) if part.isdecimal() else part]
                node[last] = value
                metrics["evaluate"](r, budget)

    def test_preserved_driver(self):
        trial = deepcopy(evidence["supplied"])
        r = dict(evidence, supplied=trial)
        metrics["check_supplied"](r)
        trial["wrong_stack_refused"] = False
        with self.assertRaises(ValueError):
            metrics["check_supplied"](r)
        trial["wrong_stack_refused"] = True
        trial["reports"]["madd"]["stack"] = 96
        with self.assertRaises(ValueError):
            metrics["check_supplied"](r)

    def test_reference_stability(self):
        r = deepcopy(evidence)
        for sample in r["samples"]:
            if sample["index"] % 2 and sample["job"] == "fill/4096/full":
                row = sample["rows"]["c"]
                for field in ("wall_ns", "cpu_ns"):
                    row[field] *= 3
        r["summary"] = metrics["summarize"](r)
        self.assertIn("c/fill/4096/full/noise", metrics["evaluate"](r, budget)["warnings"])
        with self.assertRaisesRegex(ValueError, "unstable reference"):
            metrics["capture"](r)
        for load in [[], [[0, 0, -1]] * 12, [[float("nan"), 0, 0]] * 12]:
            with self.assertRaisesRegex(ValueError, "round load"):
                metrics["check_config"](dict(evidence, round_load=load))

    def test_timing_regression(self):
        for multiplier, labels in ((1.28, {"paired"}), (1.8, {"paired", "ns", "cpu_ns"})):
            key = "sum_bytes/4096/full"
            r = deepcopy(evidence)
            for rec in r["samples"]:
                if rec["job"] == key:
                    sample = rec["rows"]["pel"]
                    for field in ("cpu_ns", "wall_ns"):
                        sample[field] = round(sample[field] * multiplier)
            r["summary"] = metrics["summarize"](r)
            verdict = metrics["evaluate"](r, budget)
            self.assertFalse(verdict["passed"])
            self.assertEqual(set(verdict["failures"]), {"pel/" + key + "/" + k for k in labels})

    def test_aggregate_regression(self):
        r = deepcopy(evidence)
        for rec in r["samples"]:
            sample = rec["rows"]["pel"]
            for field in ("cpu_ns", "wall_ns"):
                sample[field] = round(sample[field] * 1.14)
        r["summary"] = metrics["summarize"](r)
        self.assertEqual(metrics["evaluate"](r, budget)["failures"], ["pel/suite"])

    def test_memory_regression(self):
        r = deepcopy(evidence)
        key = "copy/4096/full"
        rec = next(row for row in r["samples"] if row["job"] == key)
        rec["rows"]["hand"]["rss_peak"] += 32 << 20
        original = r["builds"]["pel"]["first"]
        original["peak_mib"] = original["maxrss_mib"] = 1024
        original["wall_s"] *= 4
        original["cpu_s"] += 100
        original["user_s"] += 100
        r["summary"] = metrics["summarize"](r)
        self.assertEqual(set(metrics["evaluate"](r, budget)["failures"]),
                         {"hand/" + key + "/rss", "pel/first/peak_mib", "pel/first/cpu_s", "pel/first/wall_s"})

    def test_code_and_stack_regression(self):
        limit = deepcopy(budget)
        smaller = limit["reference"]["sizes"]["pel"]["sum_six"]
        smaller.update(stack=96, bytes=4)
        self.assertEqual(set(metrics["evaluate"](evidence, limit)["failures"]),
                         {"pel/total_bytes", "pel/sum_six/bytes", "pel/sum_six/stack"})

    def test_short_and_incomplete(self):
        for data in (dict(evidence, samples=evidence["samples"][:-1]), dict(evidence, passed=False),
                     dict(evidence, config=dict(evidence["config"], quick=True))):
            with self.assertRaises(ValueError):
                metrics["capture"](data)

    def test_control(self):
        root = DATA / "controls"
        data = json.loads((root / "result.json").read_bytes())
        ratios = control["validate"](DATA, root, data)
        self.assertEqual(len(ratios), 11)
        self.assertEqual(set(ratios.values()), {2})
        for key, target in (("order", []), ("time_ratio", 0.25)):
            r = deepcopy(data)
            r["jobs"]["sum_six/0/full"]["pairs"][0][key] = target
            with self.assertRaises(ValueError):
                control["validate"](DATA, root, r)
        data["images"]["vectors"]["flags"] = []
        with self.assertRaises(ValueError):
            control["validate"](DATA, root, data)

    def test_offline_report(self):
        payload = report["payload"](DATA)
        self.assertEqual(payload["n"], 1500)
        self.assertEqual(payload["sha256"], metrics["sha"](DATA / "result.json"))
        self.assertEqual(payload["jobs"], evidence["summary"]["jobs"])
        self.assertEqual(len(payload["controls"]), 11)
        self.assertEqual(set(payload["asm"]), {*suite["LANES"], *control["OPTIONS"]})
        self.assertIsNone(payload["change"])
        rows = [s["rows"]["pel"] for s in evidence["samples"] if s["job"] == "copy/4096/full"]
        self.assertEqual(payload["timings"]["copy/4096/full"]["pel"], [r["wall_ns"] / r["calls"] for r in rows])
        self.assertEqual(embedded(report["render"](payload)), payload)
        text = "</script><script>document.write(42)</script>"
        payload["host"]["cpu"] = text
        html = report["render"](payload)
        self.assertNotIn(text, html)
        self.assertEqual(embedded(html)["host"]["cpu"], text)
        self.assertIn("madd", payload["asm"]["hand"])


if __name__ == "__main__":
    unittest.main()
