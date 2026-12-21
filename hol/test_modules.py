import copy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "hol/modulecheck.py"))
budget = runpy.run_path(str(ROOT / "benchmarks/modules/budget.py"))
WRONG = "0" * 64


fixture = runpy.run_path(str(ROOT / "hol/devloop_fixture.py"))


def measurements(serial=False):
    spec = budget["baseline"]()
    inputs = budget["fixtures"]()
    digest, counts = fixture["digest"], fixture["counts"]
    graph = spec["graph"]
    names = sorted(graph)
    if serial:
        graph = {name: names[:i] for i, name in enumerate(names)}
    proofs = names + ["program"] + [f"{fn}_{kind}" for fn in ("main", "header")
                                    for kind in ("body", "code", "face", "facts", "shape")]
    tools = {key: digest(key) for key in budget["loop"]["TOOLS"]}
    receivers = {key: digest(key) for key in ("check.py", "checkall.py", "guard.py")}
    rows = {}
    for phase, sources in inputs.items():
        costs = spec["reference"]["cold" if phase == "bootstrap" else phase]
        changed = {"vocab_lex"} if phase == "unrelated" else set()
        modules = set(names) - (set() if serial else {"vocab_digits", "vocab_lex"}) if phase == "cold" else changed
        missing = modules | set(proofs[27:36]) if phase == "cold" else changed
        rows[phase] = dict(**costs, group_rss_mib=1, status=0, sources=sources, code={"arm64-function": digest("main")},
                           proofs=counts(missing, 36), modules=counts(modules, 27),
                           bodies=counts([], 2), auxiliary=counts([], 2),
                           proof_sha256={k: digest(k, "changed") if k in changed else digest(k) for k in proofs},
                           rebindings={"kept": proofs[:35 if serial else 9], "changed": []})
    trials = [copy.deepcopy(dict(graph=graph, rows=rows)) for _ in range(3)]
    trials[0]["rows"]["replay"] = dict(**spec["reference"]["warm"], group_rss_mib=1, status=0,
                                      replay=fixture["replay"]("all"))
    return dict(schema="pel-modules-1", jobs=4, rounds=3, script=spec["script"], tools=tools,
                replay_tools=receivers, replay="all", trials=trials)


class ProofModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / "hol/fixtures/partition-packages.json").read_bytes())
        cls.parallel = measurements()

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
        serial = measurements(serial=True)
        self.assertEqual(budget["inspect"](serial, True), 351)
        self.assertEqual(budget["assess"](self.parallel)["edges"], 231)
        with self.assertRaisesRegex(ValueError, "excessive proof imports"):
            budget["assess"](serial)
        with self.assertRaisesRegex(ValueError, "excessive proof imports"):
            budget["inspect"](self.parallel, True)

    def test_whole_checker(self):
        current = json.loads((ROOT / "hol/scale.json").read_bytes())
        sources = {p.name: check["sha"](p) for p in (ROOT / "examples/checker").iterdir()
                   if p.suffix in (".pel", ".peli") or p.name == "pel.toml"}
        self.assertEqual(current["inputs"], budget["budget"]["scale_signature"](sources))
        sources["mk_app.pel"] = WRONG
        data = dict(schema="pel-scale-3", jobs=current["jobs"], strict=True, sources=sources)
        with self.assertRaisesRegex(ValueError, "scale inputs changed"):
            budget["budget"]["assess_scale"](data, current)

    def test_checker_reuse(self):
        data = json.loads((ROOT / "hol/baselines/scale.json").read_bytes())
        self.assertEqual(data["schema"], "pel-scale-3")
        self.assertEqual(data["stages"]["cold"]["caches"]["bodies"], [0, 205])
        for name in ("warm", "restore"):
            for hits, count in data["stages"][name]["caches"].values():
                self.assertGreater(count, 0)
                self.assertEqual(hits, count)

    def test_restored_replay(self):
        summary = self.parallel["trials"][0]["rows"]["replay"]["replay"]
        check["check_replay"]("restored", summary, "all")
        for key in ("traces", "inferences", "bytes"):
            changed = summary.replace(" " + key, "0 " + key, 1)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "replay coverage differs"):
                check["check_replay"]("restored", changed, "all")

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
