from copy import deepcopy
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
fixtures = runpy.run_path(str(ROOT / "hol/edit_fixture.py"))
bench = runpy.run_path(str(ROOT / "benchmarks/replay/compare.py"))
validate, checksum = (bench[k] for k in ("validate", "checksum"))
prepare = runpy.run_path(str(ROOT / "benchmarks/replay/prepare.py"))


def receipt(directory, path):
    policy = json.loads(path.read_bytes())
    name = policy["name"]
    files = [name + ".h", name + ".rs", "linux-arm64/lib" + name + ".a", "macos-arm64/lib" + name + ".a"]
    exports, bodies = {}, {}
    for i, (symbol, approved) in enumerate(policy["exports"].items()):
        bodies[symbol] = checksum([symbol, approved["theorem_sha256"]])
        exports[symbol] = dict(verified=True, target=approved["format"], policy_sha256=checksum(approved),
                               stack_bytes=approved["stack_bytes"], proofs=7, inference_steps=120,
                               shared_model_proofs=2 if i else 0, checked_theorems=list(approved["theorem_sha256"]),
                               function_sha256=bodies[symbol])
    for relative in [*files, "proofs/shared.model", *("proofs/" + s + ".pack" for s in exports)]:
        entry = directory / relative
        entry.parent.mkdir(parents=True, exist_ok=True)
        entry.write_bytes(relative.encode())
    case = bench["inventory"](directory, path)
    result = dict(name=name, abi=policy["abi"], format=policy["format"], verified=True, exports=exports,
                  policy_sha256=case["policy"], body_sha256=bodies, files_sha256={k: case["files"][k] for k in files})
    return dict(case, result=result, receipt=checksum(result))


def comparison():
    with tempfile.TemporaryDirectory() as scratch:
        cases = {k: receipt(Path(scratch) / k, policy) for k, (policy, _) in prepare["CASES"].items()}
    current = bench["verifier"](ROOT)
    source = dict(before=dict(current, **{"check.go": checksum("other checker")}), after=current)
    tools = {k: checksum(k) for k in bench["TOOLS"]}
    runs = []
    for key, case, side in bench["schedule"](cases, 6):
        wall = .1 if side == "before" else .2
        cost = dict(status=0, samples=5, sample_interval_s=.02, cpu_s=.06, user_s=.05, system_s=.01,
                    wall_s=wall, group_rss_mib=20, maxrss_mib=22, peak_mib=22)
        runs.append(dict(label=key, case=case, tool=side, verifier=tools[side], cost=cost, receipt=cases[case]["receipt"]))
    data = dict(schema=bench["SCHEMA"], passed=True, cases=cases, rounds=6, runs=runs, source=source,
                inputs=bench["inputs"](), gomaxprocs=4, host=dict(cpu="test", go="go version test"),
                idle=fixtures["idle"](r["label"] for r in runs), tools=tools)
    return dict(data, summary=bench["summarize"](data))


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
        cls.report = comparison()

    def test_comparison(self):
        r = self.report
        validate(r, retained=True)
        self.assertEqual(set(r["cases"]), {"nested", "vectors", "compiled", "hand"})
        self.assertNotEqual(r["cases"]["compiled"]["receipt"], r["cases"]["hand"]["receipt"])
        self.assertNotEqual(r["cases"]["compiled"]["policy"], r["cases"]["hand"]["policy"])
        self.assertEqual(r["cases"]["vectors"]["result"]["abi"], "arm64-records-1")
        self.assertEqual(r["cases"]["nested"]["accepted"]["name"], "nested")
        self.assertEqual(len(r["runs"]), r["rounds"] * 8)
        self.assertEqual(r["summary"]["ratio"]["wall_s"], 2.)

    def test_current_verifier_and_receiver_policies(self):
        r = self.report
        self.assertEqual(r["source"]["after"], bench["verifier"](ROOT))
        self.assertEqual(set(r["cases"]), set(prepare["CASES"]))
        for name, (policy, _) in prepare["CASES"].items():
            self.assertEqual(r["cases"][name]["policy"], bench["digest"](policy))
            self.assertEqual(r["cases"][name]["accepted"], json.loads(policy.read_bytes()))

    def test_editor_uses_the_same_compiler_and_prover_in_both_orders(self):
        suite = runpy.run_path(str(ROOT / "benchmarks/editloop/defaults.py"))["suite"]
        a = fixtures["paired"](vars(suite), change="pel-check")
        b = fixtures["reverse"](a, suite)
        for report in (a, b):
            suite.validate(report, retained=True)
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
