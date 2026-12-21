from copy import deepcopy
import hashlib
import itertools
from pathlib import Path
import runpy
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
subject = runpy.run_path(str(HERE / "revalidate.py"))
roles, select, validate = (subject[name] for name in ("ROLES", "routes", "validate"))


def digest(label):
    return hashlib.sha256(label.encode()).hexdigest()


def fixtures(shared):
    tools = {role: {k: digest(k if k in shared else role + k) for k in ("macos", "linux")} for role in roles}
    receipts = {role: {k: digest(k if k in shared else role + k) for k in subject["ARTIFACTS"]} for role in roles}
    return tools, receipts


class Selection(unittest.TestCase):
    def test_all_withdrawal_combinations(self):
        for flags in itertools.product([False, True], repeat=4):
            shared = {"model_sha256", "policy_sha256"}
            shared.update(k for k, use in zip(("macos", "linux", "pack_sha256", "elf_sha256"), flags) if use)
            tools, receipts = fixtures(shared)
            keys = sorted({v for pair in (*tools.values(), *receipts.values()) for v in pair.values()})
            for mask in range(1 << len(keys)):
                denied = {h for i, h in enumerate(keys) if mask & (1 << i)}
                result = select(tools, receipts, denied)
                for label, row in result.items():
                    possible = [k for k in roles if denied.isdisjoint(tools[k].values())
                                and denied.isdisjoint(receipts[label].values())]
                    self.assertEqual(row["verifier"], possible[-1] if possible else None)
                    self.assertEqual(bool(row["blocked"]), not possible)

    def test_never_stage_a_withdrawn_binary_or_delivery(self):
        tools, receipts = fixtures({"model_sha256", "policy_sha256"})
        record = dict(checkers=tools, deliveries=receipts)
        for field in (*tools["previous"].values(), *receipts["candidate"].values()):
            with self.assertRaisesRegex(ValueError, "cannot run"):
                subject["execute"](None, None, None, record, {field}, "previous", "candidate")

    def test_guest_must_confirm_same_executable_and_count(self):
        sha = digest("image")
        evidence = f"PEL LINUX VERIFIED 145 {sha}\r\nPEL LINUX PASS 8\n"
        receipt = dict(elf_sha256=sha, inference_steps=145)
        self.assertEqual(subject["guest"](evidence, receipt)["cases"], 8)
        for invalid in ("", evidence + evidence, evidence.replace("145", "144"), evidence.replace(sha, digest("other")),
                        evidence.replace("PASS 8", "PASS 80"), evidence.replace("VERIFIED ", "REJECTED ")):
            with self.assertRaises(ValueError):
                subject["guest"](invalid, receipt)

    def test_stage_uses_expected_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "source"
            source.write_bytes(b"first")
            with self.assertRaisesRegex(ValueError, "unexpected contents"):
                subject["stage"](source, root / "wrong", digest("later"), True)
            dest = subject["stage"](source, root / "fresh", digest("first"))
            source.write_bytes(b"later")
            self.assertEqual(dest.read_bytes(), b"first")
            with self.assertRaises(ValueError):
                subject["stage"](source, dest, digest("later"))


def rehearsal(*shared):
    checkers, deliveries = fixtures({"model_sha256", "policy_sha256", *shared})
    releases = {role: dict(manifest_sha256=digest(role), sources=digest(role + " tree"),
                           archive_sha256=digest(role + " bundle")) for role in roles}
    for row in deliveries.values():
        row.update(verified=True, inference_steps=17)
    cases = {}
    for name, denied in subject["scenarios"](checkers, deliveries).items():
        decisions = select(checkers, deliveries, denied)
        cases[name] = dict(withdrawn=sorted(denied), deliveries=decisions)
        for role, decision in decisions.items():
            if decision["blocked"]:
                continue
            receipt = deliveries[role]
            log = f'PEL LINUX VERIFIED 17 {receipt["elf_sha256"]}\nPEL LINUX PASS 8\n'
            costs = {key: dict(status=0, wall_s=1, cpu_s=1, peak_mib=1, log_sha256=digest(key))
                     for key in subject["CHECKERS"]}
            decision["rechecked"] = dict(macos=deepcopy(receipt), linux=subject["guest"](log, receipt),
                                         measurements=costs)
    result = dict(schema="pel-revalidation-1", passed=True, drill=True, requested=[],
                  releases=releases, deliveries=deliveries, checkers=checkers, kernel_sha256=digest("kernel"),
                  cases=cases)
    result["summary"] = validate(result)
    return result


class Rehearsals(unittest.TestCase):
    def test_distinct_receivers(self):
        data = rehearsal("elf_sha256")
        self.assertEqual(data["summary"], dict(scenarios=10, rechecked=11, blocked=9, linux_cases=88))
        for case in ("previous_host", "previous_guest"):
            for decision in data["cases"][case]["deliveries"].values():
                self.assertEqual(decision["verifier"], "candidate")
        for decision in data["cases"]["executable"]["deliveries"].values():
            self.assertEqual(decision["blocked"], ["elf_sha256"])

    def test_identical_receivers(self):
        data = rehearsal("macos", "linux")
        self.assertEqual(data["summary"], dict(scenarios=10, rechecked=4, blocked=16, linux_cases=32))
        for case in ("previous_host", "previous_guest", "candidate_host", "candidate_guest"):
            for decision in data["cases"][case]["deliveries"].values():
                self.assertEqual(decision, dict(blocked=["verifier"], verifier=None))
        self.assertEqual(data["cases"]["executable"]["deliveries"]["candidate"]["blocked"], [])

    def test_shared_artifacts(self):
        data = rehearsal("macos", "linux", "elf_sha256", "pack_sha256")
        self.assertEqual(data["summary"], dict(scenarios=10, rechecked=2, blocked=18, linux_cases=16))
        self.assertEqual(data["deliveries"]["previous"], data["deliveries"]["candidate"])
        self.assertEqual(data["checkers"]["previous"], data["checkers"]["candidate"])
        for case, row in data["cases"].items():
            for entry in row["deliveries"].values():
                self.assertEqual(entry["verifier"] is None, case != "control")
                self.assertEqual(bool(entry["blocked"]), case != "control")

    def test_deliberate_changes(self):
        original = rehearsal("elf_sha256")
        for path, value in (
            ("passed", False),
            ("cases model withdrawn", []),
            ("cases all_receivers deliveries previous blocked", []),
            ("cases policy deliveries candidate verifier", "previous"),
            ("cases candidate_guest deliveries candidate verifier", "candidate"),
            ("cases previous_host deliveries previous rechecked macos verified", False),
            ("cases control deliveries previous rechecked linux steps", 1),
            ("cases control deliveries candidate rechecked linux cases", 7),
            ("cases control deliveries previous rechecked measurements linux status", 1),
            ("cases control deliveries previous rechecked measurements linux peak_mib", -1),
            ("cases control deliveries previous rechecked measurements macos log_sha256", ""),
            ("cases bundle deliveries previous rechecked", {}),
        ):
            with self.subTest(path=path):
                data = deepcopy(original)
                row = data
                parts = path.split()
                for key in parts[:-1]:
                    row = row[key]
                row[parts[-1]] = value
                with self.assertRaises(ValueError):
                    validate(data)


if __name__ == "__main__":
    unittest.main()
