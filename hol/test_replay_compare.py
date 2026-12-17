from copy import deepcopy
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = runpy.run_path(str(Path(__file__).with_name("edithistory.py")))["replay_root"]()
bench = runpy.run_path(str(ROOT / "benchmarks/replay/compare.py"))
validate, checksum = (bench[k] for k in ("validate", "checksum"))


class Order(unittest.TestCase):
    def test_pairs_switch_order_and_rotate_the_first_case(self):
        cases = ["d", "a", "c", "b"]
        plan = list(bench["schedule"](cases, 8))
        self.assertEqual([p[1] for p in plan[::8]], list("aabbccdd"))
        self.assertEqual(len({label for label, _, _ in plan}), 64)
        for name in cases:
            self.assertEqual([tool for _, n, tool in plan if n == name][0::2].count("before"), 4)
        for left, right in zip(plan[::2], plan[1::2], strict=True):
            self.assertEqual(left[1], right[1])
            self.assertEqual({left[2], right[2]}, set(bench["TOOLS"]))


class Comparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = json.loads((ROOT / "experiments/devloop/replay-m88/result.json").read_bytes())

    def test_comparison(self):
        r = self.report
        validate(r, retained=True)
        self.assertEqual(set(r["cases"]), {"nested", "vectors", "compiled", "hand"})
        self.assertNotEqual(r["cases"]["compiled"]["receipt"], r["cases"]["hand"]["receipt"])
        self.assertNotEqual(r["cases"]["compiled"]["policy"], r["cases"]["hand"]["policy"])
        self.assertEqual(r["cases"]["vectors"]["result"]["abi"], "arm64-records-1")
        self.assertEqual(r["cases"]["nested"]["accepted"]["name"], "nested")
        self.assertEqual(len(r["runs"]), r["rounds"] * 8)

    def test_archived_comparison_matches_reproduction_inputs(self):
        prepare = runpy.run_path(str(ROOT / "benchmarks/replay/prepare.py"))
        r = self.report
        with tempfile.TemporaryDirectory() as scratch:
            old = prepare["baseline"](Path(scratch))
            self.assertEqual(r["source"]["before"], bench["verifier"](old))
        self.assertEqual(r["source"]["after"], bench["verifier"](ROOT))
        self.assertEqual(set(r["cases"]), set(prepare["CASES"]))
        for name, (policy, _) in prepare["CASES"].items():
            self.assertEqual(r["cases"][name]["policy"], bench["digest"](policy))
            self.assertEqual(r["cases"][name]["accepted"], json.loads(policy.read_bytes()))

    def test_editor_uses_the_same_compiler_and_prover_in_both_orders(self):
        folder = ROOT / "experiments/devloop/replay-m88"
        check = runpy.run_path(str(ROOT / "benchmarks/editloop/defaults.py"))["validate"]
        a, b = (json.loads((folder / f"edit-{k}.json").read_bytes()) for k in ("a", "br"))
        for report in (a, b):
            check(report, retained=True)
            self.assertEqual(report["settings"], {})
            pair = report["tools"]
            changed = {tool for tool in pair["before"] if pair["before"][tool] != pair["after"][tool]}
            self.assertEqual(changed, {"pel-check"})
            for stage in ("edit", "repeat"):
                self.assertEqual(report["summary"]["total"][stage]["after"]["confirmed_s"]["n"], 49)
        self.assertEqual(a["tools"]["before"], b["tools"]["after"])
        self.assertEqual(a["tools"]["after"], b["tools"]["before"])

    def test_incomplete_or_mismatched_pairs(self):
        for what in ("cost", "summary", "tool", "receipt", "round", "order", "source", "idle"):
            with self.subTest(what):
                r = deepcopy(self.report)
                row = r["runs"][0]
                if what == "cost":
                    row["cost"]["cpu_s"] += 0.4
                elif what == "summary":
                    r["summary"]["ratio"]["wall_s"] *= 0.9
                elif what == "tool":
                    row["verifier"] = "b" * 64
                elif what == "receipt":
                    row["receipt"] = "0" * 64
                elif what == "round":
                    r["runs"].pop()
                elif what == "order":
                    r["runs"][:2] = r["runs"][1::-1]
                elif what == "source":
                    r["source"]["before"]["policy.go"] = "e" * 64
                elif what == "idle":
                    r.pop("idle")
                with self.assertRaises(ValueError):
                    validate(r, retained=True)

    def test_rejects_wrong_verified_input_even_with_recomputed_receipt(self):
        for what in ("shared", "proof", "inventory", "policy", "steps", "claim", "stack", "body", "axiom", "verified"):
            with self.subTest(what):
                case = deepcopy(self.report["cases"]["nested"])
                receipt = case["result"]
                name, entry = next(iter(receipt["exports"].items()))
                policy = case["accepted"]["exports"][name]
                if what == "shared":
                    entry["shared_model_proofs"] = 1
                elif what == "proof":
                    case["files"].pop("proofs/" + name + ".pack")
                elif what == "inventory":
                    case["files"]["extra"] = "1" * 64
                elif what == "policy":
                    policy["theorem_sha256"].pop("program_read_window")
                elif what == "steps":
                    entry["inference_steps"] = entry["proofs"] - 1
                elif what == "claim":
                    entry["checked_theorems"].append("program_machine_code")
                elif what == "stack":
                    entry["stack_bytes"] += 16
                elif what == "body":
                    receipt["body_sha256"][name] = "f" * 64
                elif what == "axiom":
                    policy["axioms"].append("fresh")
                else:
                    entry["verified"] = False
                entry["policy_sha256"] = checksum(policy)
                receipt["policy_sha256"] = case["policy"] = checksum(case["accepted"])
                case["receipt"] = checksum(receipt)
                with self.assertRaises(ValueError):
                    bench["check_receipt"](case)


if __name__ == "__main__":
    unittest.main()
