from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
subject = runpy.run_path(str(HERE / "candidate.py"))
release = HERE.parent / "experiments/release"


def read(name):
    return json.loads((release / (name + ".json")).read_bytes())


def retained(pair):
    trial, drill = (read(key + "-" + pair) for key in subject["ROUTES"])
    sources = {}
    for role, raw in trial["releases"].items():
        facts = {k: v for k, v in raw.items() if k not in ("tools", "linux_verifier")}
        checks = subject["withdrawal"]["CHECKERS"]
        hashes = {checks["macos"]: raw["tools"]["pel-verify"], checks["linux"]: raw["linux_verifier"]}
        sources[role] = ({}, hashes, facts)
    report = read("candidate-" + pair.split("-")[1])
    return report, [sources, report["policy_sha256"], trial, drill, report["candidate"]]


class DevelopmentCosts(unittest.TestCase):
    def test_trial_evidence(self):
        raw = json.loads((HERE.parent / "experiments/devloop/feature-ownership.json").read_bytes())
        raw["replay_tools"] = {"check.py": "1" * 64}
        limits = json.loads((HERE / "features.json").read_bytes())
        first = dict(raw, trials=raw["trials"][:1])
        extra = dict(raw, strict=True, quick=False, trials=raw["trials"][1:3])
        checks = subject["loops"]
        validate = subject["feature_costs"]
        validate(checks, limits, first, first, None)
        with self.assertRaisesRegex(ValueError, "unexpected feature confirmation"):
            validate(checks, limits, first, first, extra)
        slow = deepcopy(first)
        slow["trials"][0]["joined"]["cpu_s"] *= 3
        failures = subject["checked_series"](checks, slow, limits)["failures"]
        self.assertTrue(failures)
        measured = dict(slow, trials=slow["trials"] + extra["trials"],
                        confirmation=dict(first=failures, additional=2))
        validate(checks, limits, slow, measured, extra)
        for record, repeat in [
            (slow, None),
            (measured, None),
            (measured, dict(extra, jobs=99)),
            (measured, dict(extra, strict=False)),
            (measured, dict(extra, trials=extra["trials"][:1])),
            (measured, dict(extra, replay_tools={})),
            (dict(measured, trials=extra["trials"]), extra),
            (dict(measured, confirmation=dict(first=[], additional=2)), extra),
            (dict(measured, trials=measured["trials"][::-1]), extra),
        ]:
            with self.assertRaises(ValueError):
                validate(checks, limits, slow, record, repeat)

    def test_missing_or_unknown_costs(self):
        for data in (dict(passed=False), dict(passed=True, schema="unrecognised")):
            with self.assertRaises(ValueError):
                subject["checked_series"](subject["loops"], data, {})


class NativeCosts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.work.cleanup)
        where = HERE.parent / "experiments/runtime/m84"
        driver = runpy.run_path(str(HERE / "runcontrol.py"))
        budget = driver["budget"]
        data = cls.run_data = json.loads((where / "result.json").read_bytes())
        ref = where / "budget.json"
        limits = json.loads(ref.read_bytes())
        data["budget"] = dict(budget["evaluate"](data, limits), sha256=budget["sha"](ref))
        cls.controls = json.loads((where / "controls/result.json").read_bytes())
        ratios = driver["validate"](where, where / "controls", cls.controls)
        cls.summary = dict(controls=ratios, idle_seconds=sum(r["idle"]["paused"] for r in (data, cls.controls)))
        prefix = "pel-tools/share/pel/"
        cls.files = {"runtime/result.json": where / "result.json", prefix + "hol/runbench.json": ref}
        cls.files.update({"runtime/" + p.relative_to(where).as_posix(): p
                          for p in (*where.glob("*.asm"), *(where / "controls").glob("*.asm"))})
        for lane in ("pel", "hand"):
            name = "benchmarks/native/" + lane + ".policy"
            cls.files[prefix + name] = HERE.parent / name
        cls.source = {"benchmarks/native/" + name: digest for name, digest in data["inputs"]["files"].items()}
        cls.source["hol/runbench.json"] = budget["sha"](ref)
        cls.log = Path(cls.work.name) / "samples.jsonl"
        cls.log.write_text("".join(json.dumps(x) + "\n" for x in data["samples"]))
        cls.files["runtime/samples.jsonl"] = cls.log
        cls.hashes = {name: budget["sha"](path) for name, path in cls.files.items()}
        cls.hashes.update({prefix + name: digest for name, digest in cls.source.items()})
        cls.hashes.update({"runtime/" + name + ".o": digest for name, digest in data["harness"].items()})
        for name in ("c", "rust"):
            cls.hashes["runtime/" + name + ".o"] = data["builds"][name]["first"]["object_sha256"]

    def check(self, **updates):
        args = dict(files=self.files, hashes=self.hashes, source=self.source, run=self.run_data,
                    controls=self.controls, summary=self.summary)
        subject["native_costs"](**(args | updates))

    def test_full_measurements(self):
        self.check()

    def test_reject_changed_evidence(self):
        for name in ("runtime/c.o", "runtime/driver.o", "runtime/bin-hand.asm", "runtime/controls/reference.asm",
                     "pel-tools/share/pel/hol/runbench.json", "pel-tools/share/pel/benchmarks/native/driver.c"):
            with self.subTest(file=name), self.assertRaises(ValueError):
                self.check(hashes=self.hashes | {name: "1" * 64})
        for key, change in (("controls", {}), ("idle_seconds", -1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(summary=self.summary | {key: change})
        wrong = self.log.with_name("short.jsonl")
        wrong.write_bytes(self.log.read_bytes().splitlines()[0])
        with self.assertRaisesRegex(ValueError, "sample log"):
            self.check(files=self.files | {"runtime/samples.jsonl": wrong})
        for field, value in (("stack_bytes", 1 << 20), ("checked_theorems", []), ("verified", False)):
            run = deepcopy(self.run_data)
            run["receipts"]["hand"]["exports"]["bench_madd"][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "retained function"):
                self.check(run=run)
        with self.assertRaisesRegex(ValueError, "runtime decision"):
            self.check(run=self.run_data | {"budget": self.run_data["budget"] | {"passed": False}})


class Candidates(unittest.TestCase):
    def test_retained(self):
        pairs = sorted(p.stem.removeprefix("upgrade-") for p in release.glob("upgrade-*.json"))
        self.assertLessEqual({"m76-m83", "m83-m84", "m84-m85", "m85-m86", "m86-m87"}, set(pairs))
        versions = [pair.split("-")[1] for pair in pairs]
        self.assertEqual(len(versions), len(set(versions)))
        for prefix, expected in (("withdrawal", pairs), ("audit", pairs), ("candidate", versions), ("rebuild", versions)):
            self.assertEqual(sorted(p.stem.removeprefix(prefix + "-") for p in release.glob(prefix + "-*.json")),
                             sorted(expected))
        for pair in pairs:
            with self.subTest(pair=pair):
                report, args = retained(pair)
                subject["align"](*args)
                self.assertEqual(report["schema"], "pel-candidate-evidence-3")
                inputs = report["inputs"]
                for role in subject["roles"]:
                    row = inputs[role]
                    self.assertEqual(row["source_sha256"], args[0][role][2]["sources"])
                    self.assertEqual(row["linux"]["pel-verify"], args[2]["releases"][role]["linux_verifier"])
                    self.assertEqual(row["macos"]["pel-verify"], args[2]["releases"][role]["tools"]["pel-verify"])
                self.assertEqual(inputs["candidate"]["source_files"], report["rebuild"]["sources"])
                self.assertEqual(inputs["candidate"]["shared_files"] + 5, report["rebuild"]["kits"]["linux"]["files"])
                self.assertEqual(inputs["candidate"]["shared_files"] + 7, report["rebuild"]["kits"]["macos"]["files"])
                delta = shared = 0
                self.assertTrue(inputs["changes"])
                for group, rows in inputs["changes"].items():
                    for name, change in rows.items():
                        self.assertEqual(group, subject["boundary"]["group"](name))
                        first, last = change["previous"], change["candidate"]
                        old, new = change["installed_before"], change["installed_after"]
                        self.assertNotEqual((first, old), (last, new))
                        for key, installed in ((first, old), (last, new)):
                            self.assertIs(type(installed), bool)
                            if key is None:
                                self.assertIs(installed, False)
                            else:
                                self.assertRegex(key, r"^[0-9a-f]{64}$")
                        delta += (last is not None) - (first is not None)
                        shared += new - old
                for field, expected in (("source_files", delta), ("shared_files", shared)):
                    self.assertEqual(inputs["candidate"][field] - inputs["previous"][field], expected)
                path = release / ("rebuild-" + pair.split("-")[1] + ".json")
                pin = hashlib.sha256(path.read_bytes()).hexdigest()
                rebuilt = subject["rebuild_record"](path, pin)
                kits = {k: dict(files=v["files"], bytes=v["bytes"], sha256=v["rebuilt"])
                        for k, v in rebuilt["kits"].items()}
                self.assertEqual(report["rebuild"], dict(sha256=pin, kits=kits, sources=rebuilt["sources"],
                                                         source_sha256=report["candidate"]["sources"]))
                self.assertEqual(report["scope"], "internal-linux-arm64-batch")
                self.assertIs(report["publication_authorized"], False)
                self.assertEqual(report["withdrawal"], subject["withdrawal"]["validate"](args[3]))
                audit = read("audit-" + pair)
                self.assertEqual(audit["manifest_sha256"], report["manifests"]["upgrade"])
                for key, pin in audit["releases"].items():
                    self.assertEqual(pin, report["manifests"][key])
                for name, data in report["upgrade"].items():
                    if name in ("previous_steps", "proposed_steps"):
                        self.assertEqual(data, {k: item["changes"] for k, item in audit.get(name, {}).items()})
                    else:
                        self.assertEqual(data, audit[name])
                checks = report["candidate"]["development"]
                self.assertEqual(set(checks), {"scale", "cachecheck", "devloop", "toolbench"})
                self.assertTrue(all(n > 0 for n in checks.values()))
                run = report["candidate"]["runtime"]
                self.assertEqual(set(run["code_bytes"]), subject["RUNTIME"])
                self.assertGreater(run["replay"]["traces"], 0)

    def test_consecutive_rehearsals(self):
        def versions(path):
            fields = path.stem.split("-")[1:]
            self.assertEqual(len(fields), 2)
            for field in fields:
                self.assertRegex(field, r"^m[1-9][0-9]*$")
            return tuple(int(field[1:]) for field in fields)

        prior = None
        for path in sorted(release.glob("upgrade-*.json"), key=versions):
            start, end = versions(path)
            self.assertLess(start, end)
            trial = subject["decode"](path.read_bytes())
            report = subject["decode"]((release / f"candidate-m{end}.json").read_bytes())
            if prior is not None:
                last, before, previous = prior
                self.assertEqual(last, start)
                self.compare_rehearsals(previous, before, report, trial)
            prior = end, trial, report

    def compare_rehearsals(self, previous, before, report, trial):
        equal = subject["equal"]
        for key in ("manifests", "inputs"):
            equal(previous[key]["candidate"], report[key]["previous"], key)
        equal(previous["policy_sha256"], report["policy_sha256"], "policy")
        for key in ("inputs", "kernel_sha256"):
            equal(before[key], trial[key], key)
        for key in ("releases", "projects", "deliveries", "replay"):
            equal(before[key]["candidate"], trial[key]["previous"], key)
        equal(previous["upgrade"]["proposed_steps"], report["upgrade"]["previous_steps"], "bounds")
        equal(before.get("proposed_steps", {}), trial.get("previous_steps", {}), "proposals")
        if before.get("proposed_steps"):
            old = before["step_evidence"]["candidate"]["projects"]
            equal(old, trial.get("step_evidence", {}).get("previous", {}).get("projects"), "bound evidence")

    def test_changed_intermediate_release(self):
        previous, before = retained("m83-m84")
        report, current = retained("m84-m85")
        trial = current[2]
        for target, path, replacement in (
            (report, "manifests/previous", "a" * 64),
            (report, "inputs/previous/macos/pel-check", "b" * 64),
            (report, "policy_sha256", "c" * 64),
            (report, "upgrade/previous_steps", {}),
            (trial, "previous_steps", {}),
            (trial, "inputs/count/main.pel", "d" * 64),
            (trial, "projects/previous/count/artifacts", {}),
            (trial, "deliveries/previous/verified", False),
            (trial, "replay/previous/traces", 1),
            (trial, "step_evidence/previous/projects", {}),
        ):
            with self.subTest(path=path):
                row = target
                *keys, field = path.split("/")
                for key in keys:
                    row = row[key]
                self.assertIn(field, row)
                with patch.dict(row, {field: replacement}), self.assertRaises(ValueError):
                    self.compare_rehearsals(previous, before[2], report, trial)

    def test_matching_proposals_and_different_cache_requests(self):
        name = "m84-m85"
        trial = read("upgrade-" + name)
        report, _ = retained(name)
        upgrade = report["upgrade"]
        self.assertEqual(upgrade["changed_programs"], [])
        self.assertIs(upgrade["review_required"], True)
        self.assertEqual(upgrade["previous_steps"], upgrade["proposed_steps"])
        self.assertEqual(upgrade["proposed_steps"], {
            "count": {"main.proved.steps": {"previous": 27, "candidate": 15}},
            "reads": {"half.proved.steps": {"previous": 5, "candidate": 3}},
        })
        for role, total in (("previous", 59), ("candidate", 53), ("rollback", 59)):
            phase = "return" if role == "rollback" else "repeat"
            rows = [row[phase] for row in trial["projects"][role].values()]
            self.assertEqual(sum(r["hits"] for r in rows), total)
            self.assertEqual(sum(r["requests"] for r in rows), total)

    def test_rebuild_pair(self):
        for item in (dict(rebuild=Path("unused")), dict(rebuild_pin="0" * 64)):
            with self.subTest(item=item), self.assertRaisesRegex(ValueError, "supply both"):
                subject["review"]({}, {}, "", **item)

    def test_rebuild_record(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "record.json"
            path.write_bytes(b'{"passed":true}')
            read_record = subject["rebuild_record"]
            for pin in ("0" * 64, "wrong"):
                with self.subTest(pin=pin), self.assertRaises(ValueError):
                    read_record(path, pin)
            for bad in (b'{"passed":false,"passed":true}', b'{"k":{"n":1,"n":2}}', b'{"n":NaN}',
                        b'{"n":Infinity}', b'[{}]', b'null', b'{} {}', b'{"n":'):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    path.write_bytes(bad)
                    read_record(path, hashlib.sha256(bad).hexdigest())

    def test_reject_unrelated_drill(self):
        _, before = retained("m76-m83")
        _, after = retained("m83-m84")
        after[3] = before[3]
        with self.assertRaises(ValueError):
            subject["align"](*after)

    def test_require_same_inputs(self):
        _, args = retained("m83-m84")
        for path in ("1", "4.sources", "4.kernel_sha256", "2.kernel_sha256", "3.kernel_sha256",
                     "3.deliveries.previous.elf_sha256", "2.deliveries.candidate.pack_sha256",
                     "3.releases.previous.manifest_sha256", "3.releases.candidate.archive_sha256",
                     "3.checkers.candidate.linux", "3.checkers.previous.macos", "3.drill", "3.requested"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                trial = deepcopy(args)
                place = trial
                keys = path.split(".")
                for k in keys[:-1]:
                    place = place[int(k) if k.isdigit() else k]
                k = keys[-1]
                place[int(k) if k.isdigit() else k] = "0" * 64
                subject["align"](*trial)


if __name__ == "__main__":
    unittest.main()
