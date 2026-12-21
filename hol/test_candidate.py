from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
subject = runpy.run_path(str(HERE / "candidate.py"))
rehearsal = runpy.run_path(str(HERE / "test_revalidate.py"))["rehearsal"]


def delivery(*shared):
    drill = rehearsal(*shared)
    sources = {}
    for role in subject["roles"]:
        checks = subject["withdrawal"]["CHECKERS"]
        hashes = {path: drill["checkers"][role][name] for name, path in checks.items()}
        sources[role] = ({}, hashes, deepcopy(drill["releases"][role]))
    policy = drill["deliveries"]["candidate"]["policy_sha256"]
    trial = dict(kernel_sha256=drill["kernel_sha256"], deliveries=deepcopy(drill["deliveries"]))
    review = dict(sources=sources["candidate"][2]["sources"], kernel_sha256=trial["kernel_sha256"])
    return [sources, policy, trial, drill, review]


class DevelopmentCosts(unittest.TestCase):
    def test_trial_evidence(self):
        raw = runpy.run_path(str(HERE / "devloop_fixture.py"))["feature"]("ownership")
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
        where = Path(cls.work.name)
        driver = runpy.run_path(str(HERE / "runcontrol.py"))
        budget = driver["budget"]
        data, _, cls.controls = runpy.run_path(str(HERE / "runtime_fixture.py"))["write_runtime"](where)
        cls.run_data = data
        ref = where / "budget.json"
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
    def test_compatible_receivers(self):
        for shared in ((), ("macos", "linux"), ("elf_sha256", "pack_sha256"),
                       ("macos", "linux", "elf_sha256", "pack_sha256")):
            with self.subTest(shared=shared):
                subject["align"](*delivery(*shared))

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
        before = delivery("elf_sha256")
        after = delivery("macos", "linux")
        after[3] = before[3]
        with self.assertRaises(ValueError):
            subject["align"](*after)

    def test_require_same_inputs(self):
        args = delivery("macos", "linux")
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
