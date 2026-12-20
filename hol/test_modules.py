import copy
import hashlib
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "hol/modulecheck.py"))
budget = runpy.run_path(str(ROOT / "benchmarks/modules/budget.py"))
WRONG = "0" * 64


class ProofModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / "experiments/devloop/partition-packages-m108.json").read_bytes())
        cls.parallel = budget["stored"]("parallel")

    def verify(self, record):
        return check["release_partitions"](ROOT, record, "\n".join(record["receiver_log"]))

    def errors(self, data, cases, verify):
        for path, value in cases.items():
            with self.subTest(path=path):
                record = copy.deepcopy(data)
                node = record
                keys = [int(k) if k.isdigit() else k for k in path.split()]
                for key in keys[:-1]:
                    node = node[key]
                self.assertNotEqual(node[keys[-1]], value)
                node[keys[-1]] = value
                with self.assertRaises(ValueError):
                    verify(record)

    def test_delivery(self):
        verdict = self.verify(self.record)
        self.assertEqual(verdict["replacements"], 4)
        self.assertEqual(verdict["callers_reproved"], 0)
        self.assertEqual(verdict["translations"], 1148)
        self.assertEqual(verdict["rejections"], 6)
        self.assertEqual(verdict["reversals"], 2)
        self.assertEqual(set(verdict["shared"]), {"vocab_parts", "vocab_split", "vocab_sequence",
                                                "spec_tail_part_def", "lemma_rejoin", "lemma_after_cut"})

    def test_wrong_evidence(self):
        stack = "partitions libraries stackread "
        ring = "partitions libraries ringread "
        self.errors(self.record, {
            stack + "approvals stackread_top8": "new",
            stack + "changes stackread_top64 reused": [],
            stack + "changes stackread_top8 regenerated": ["main_body", "program"],
            stack + "before functions stackread_top8 proofs vocab_sequence": WRONG,
            stack + "after functions stackread_top64 proofs main_facts": WRONG,
            stack + "after functions stackread_top8 reads main_body sha256": WRONG,
            stack + "after exports stackread_top8 policy_sha256": WRONG,
            stack + "after exports stackread_top64 verified": False,
            stack + "before exports stackread_top8 checked_theorems": ["program_machine_code"],
            stack + "before translations": 0,
            ring + "after independent": "",
            ring + "after proof_sets py": WRONG,
            ring + "before policy_sha256": WRONG,
            ring + "before code ringread_slot8": WRONG,
            ring + "before functions ringread_slot64 reads vocab_split name": "lemma_rejoin",
            ring + "after linked 1 platform": "linux-arm64",
            ring + "after linked 0 sha256": WRONG,
            ring + "rust_cases": 0,
            "partitions changes rejected bad_definition": "invalid",
            "partitions changes proof proof_sha256 main_body": WRONG,
            "partitions changes premise proof_sha256 get__pel_u8_body": WRONG,
            "partitions changes premise code arm64-function": WRONG,
            "partitions reverse 0 proof_sets go": WRONG,
            "partitions reverse 1 proof_sha256 vocab_second": WRONG,
            "partitions reverse 2 bytes": 0,
            "linux": self.record["linux"][:-1],
            "linux_receivers 2 images 0": WRONG,
            "commands": [r for r in self.record["commands"] if r["name"] != "module bad_step"],
            "commands 0 status": 1,
            "receiver_log 1": "",
        }, self.verify)

    def test_reuse(self):
        serial = budget["stored"]("serial")
        self.assertEqual(budget["inspect"](serial, True), 351)
        self.assertEqual(budget["assess"](self.parallel)["edges"], 231)
        self.assertEqual(serial["replay_tools"], self.parallel["replay_tools"])
        for key in serial["tools"]:
            self.assertEqual(key == "pel", serial["tools"][key] != self.parallel["tools"][key])
        self.assertEqual(serial["trials"][0]["rows"]["cold"]["code"],
                         self.parallel["trials"][0]["rows"]["cold"]["code"])

    def test_whole_checker(self):
        data = budget["stored"]("scale")
        config = ROOT / "experiments/devloop/modules-m108-budget.json"
        historical = json.loads(config.read_bytes())
        current = json.loads((ROOT / "hol/scale.json").read_bytes())
        sources = {p.name: check["sha"](p) for p in (ROOT / "examples/checker").iterdir()
                   if p.suffix in (".pel", ".peli") or p.name == "pel.toml"}
        self.assertEqual(current["inputs"], budget["budget"]["scale_signature"](sources))
        self.assertEqual(current, {**historical, "inputs": current["inputs"]})
        with self.assertRaisesRegex(ValueError, "scale inputs changed"):
            budget["budget"]["assess_scale"](data, current)
        verdict = budget["budget"]["assess_scale"](data, historical)
        verdict["sha256"] = check["sha"](config)
        self.assertTrue(data["passed"] and data["strict"] and verdict["passed"])
        self.assertEqual(data["budget"], verdict)
        self.assertEqual(data["functions"], 205)
        self.assertEqual(data["tools"], {k: v for k, v in self.parallel["tools"].items() if k != "pel-verify"})
        self.assertEqual(data["replay_tools"], self.parallel["replay_tools"])

    def test_current_checker_after_conditional_proofs(self):
        data = json.loads((ROOT / "experiments/devloop/scale-systems-m113.json").read_bytes())
        config = ROOT / "hol/scale.json"
        verdict = budget["budget"]["assess_scale"](data, json.loads(config.read_bytes()))
        self.assertTrue(data["passed"] and data["strict"] and verdict["passed"])
        self.assertEqual(data["budget"], {**verdict, "sha256": check["sha"](config)})
        self.assertFalse(data["profiles"]["cold"]["failed_attempts"])
        for name in ("warm", "restore"):
            row = data["profiles"][name]
            self.assertEqual(row["proof_hits"], row["proof_requests"])
            self.assertEqual(row["auxiliary_hits"], row["auxiliary_requests"])
            self.assertEqual(row["prover_processes"], 0)
        data["sources"]["mk_app.pel"] = WRONG
        with self.assertRaisesRegex(ValueError, "scale inputs changed"):
            budget["budget"]["assess_scale"](data, json.loads(config.read_bytes()))

    def test_restored_replay(self):
        data = budget["stored"]("replay")
        scale = budget["stored"]("scale")
        self.assertEqual(data["schema"], "pel-checker-replay-1")
        self.assertEqual(data["scale_sha256"], check["sha"](ROOT / "experiments/devloop/modules-m108-scale.json"))
        entries = data["files"]
        self.assertEqual(entries["checker/build/program.holproof"][0], scale["restored"]["program.holproof"])
        digest = hashlib.sha256(json.dumps(entries, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        count = len(entries)
        steps = sum(v[1] for v in entries.values())
        size = sum(v[2] for v in entries.values())
        self.assertEqual((count, steps, size), (1033, 48496775, 1592467993))
        check["check_replay"]("restored", data["summary"], "all")
        self.assertIn(f"{count} traces, {steps} inferences, {size} bytes", data["summary"])
        self.assertEqual(set(data["checkers"]), {"go", "py"})
        for record in data["checkers"].values():
            self.assertEqual(record["files_sha256"], digest)
            self.assertEqual(record["bytes"], size)
            self.assertEqual(record["image"], dict(name="program_machine", bytes=scale["images"]["original"]["bytes"],
                                                  sha256=scale["restored"]["program.bin"]))

    def test_invalid_measurements(self):
        self.errors(self.parallel, {
            "trials 0 graph vocab_lex": ["vocab_lex"],
            "trials 0 rows replay replay": "unchecked: 1",
            "trials 1 rows cold sources header.pel": WRONG,
            "trials 2 rows warm code arm64-function": WRONG,
            "trials 2 rows unrelated rebindings kept": ["x"] * 10,
            "trials 1 rows unrelated proof_sha256 main_body": WRONG,
            "trials 2 rows cold modules hits": 0,
            "trials 2 rows restore proofs hits": 35,
            "trials 1 rows cold group_rss_mib": 0,
            "trials 0 rows unrelated cpu_s": -1,
            "script": WRONG,
            "rounds": 1,
            "replay": "go",
        }, budget["assess"])
        for metric in budget["LIMITS"]:
            report = copy.deepcopy(self.parallel)
            for trial in report["trials"][:2]:
                trial["rows"]["unrelated"][metric] *= 3
            with self.subTest(metric=metric):
                with self.assertRaisesRegex(ValueError, "module performance regression"):
                    budget["assess"](report)


if __name__ == "__main__":
    unittest.main()
