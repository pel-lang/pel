import json
from itertools import product
import platform
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "hol/transfercheck.py"))
RECORD = ROOT / "hol/fixtures/transfers.json"
replacements = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]
BAD = "e" * 64


class Transfers(unittest.TestCase):
    def setUp(self):
        self.data = json.loads(RECORD.read_bytes())

    def validate(self):
        return CHECK["release_transfers"](ROOT, self.data, self.data["receiver_log"])

    def test_coverage(self):
        summary = self.validate()
        self.assertEqual(summary["rows"]["bytes"], [1696, 144])
        self.assertEqual(summary["entries"]["bytes"], [1828, 388])
        self.assertEqual(summary["rows"]["hits"], [96, 132, 96])
        self.assertEqual(summary["entries"]["hits"], [120, 156, 120])
        self.assertEqual(summary["rows"]["total"], [132, 132, 102])
        self.assertEqual(summary["entries"]["total"], [156, 156, 126])
        self.assertEqual(sum("rejection" in c for c in self.data["commands"]), 30)

    def test_proofs(self):
        replacements(self, self.data["transfers"], {
            "entries verified functions entries_getwire proofs program": BAD,
            "entries verified functions entries_setitem proofs main_body": BAD,
            "rows verified functions rows_push16 proofs slot_push__pel_u16_body": BAD,
            "rows verified functions rows_get16 proofs combined_entry_body": BAD,
            "rows verified functions rows_get32 proofs copy_from__pel_u8_body": BAD,
            "entries verified exports entries_getitem verified": False,
            "entries verified exports entries_pushitem stack_bytes": 0,
            "rows verified proof_sets go": BAD,
            "rows verified proof_sets py": BAD,
            "entries verified translations": 0,
        }, self.validate)

    def test_switches(self):
        replacements(self, self.data["transfers"], {
            "rows switches 1 mode": "exports",
            "rows switches 1 work rows_push16 regenerated": ["program"],
            "rows switches 2 work rows_set32 reused": ["program"],
            "rows switches 0 inventory rows_get32 entry 1": 192,
            "rows switches 0 inventory rows_set16 entry 0": "main",
            "rows switches 0 work rows_set32 regenerated": ["program"],
            "entries switches 0 work entries_keywire regenerated": ["program"],
            "entries switches 2 inventory entries_getitem code": BAD,
            "entries control entries_setitem proofs main_body": BAD,
            "entries control entries_getitem entry": ["combined_entry", 0],
        }, self.validate)

    def test_replay(self):
        replacements(self, self.data, {
            "linux_receivers 0 phase": "slots",
            "linux_receivers 1 policy_sha256": BAD,
            "linux_receivers 1 images 0": BAD,
            "receiver_log": "",
            "linux": [],
            "commands 0 status": 1,
            "commands": [c for c in self.data["commands"] if "rejection" not in c],
        }, self.validate)
        receivers = self.data["linux_receivers"]
        receivers.append(dict(receivers[0], phase="forwarding"))
        self.validate()
        receivers.append(dict(receivers[0]))
        with self.assertRaises(ValueError):
            self.validate()


class ProofCost(unittest.TestCase):
    def setUp(self):
        self.bench = runpy.run_path(str(ROOT / "benchmarks/editloop/transfer_proof.py"))
        self.baseline = "a" * 64
        evidence = json.loads(RECORD.read_bytes())["transfers"]["entries"]["verified"]
        tools = dict.fromkeys(("pel", "pel-prover", "pel-check"), "b" * 64)
        modes = {}
        for mode, cost in zip(self.bench["MODES"], (3, 2, 1), strict=True):
            bodies = {}
            for name in self.bench["functions"](False):
                symbol = "entries_" + name
                record = evidence["functions"][symbol]
                proofs = record["proofs"]
                bodies[name] = dict(code="c" * 64, machine=evidence["code"][symbol], link=proofs["program"],
                                    face="d" * 64, linked_bytes=record["bytes"], body=("1" if cost == 1 else "2") * 64,
                                    proof=proofs["combined_entry_body"] if cost == 1 else str(cost) * 64,
                                    proof_bytes=record["bodies"]["combined_entry_body"] * cost,
                                    cost=dict(cpu_s=cost, wall_s=cost, maxrss_mib=cost, status=0))
            replay = "6 traces, 32 inferences, 256 bytes"
            rules = self.baseline if mode == "initial" else self.bench["sha"](self.bench["STEPS"])
            modes[mode] = dict(rules=rules, bodies=bodies, totals=self.bench["summary"](bodies),
                               independent=f"checked: {replay} by check.go; {replay} by check.py; unchecked: 0")
        self.data = dict(schema=self.bench["SCHEMA"], quick=False, modes=modes,
                         tools=tools, inputs=self.bench["inputs"]())

    def validate(self):
        return self.bench["validate"](self.data, self.baseline, retained=True)

    def test_body_cost(self):
        cost = self.validate()
        self.assertEqual(cost["points"]["proofs"], 6)
        self.assertEqual(cost["points"]["peak_mib"], 1)
        self.assertEqual([cost[name]["cpu_s"] for name in self.bench["MODES"]], [18, 12, 6])
        with self.assertRaisesRegex(ValueError, "wrong proof controls"):
            self.bench["validate"](self.data, "4" * 64)

    def test_controls(self):
        replacements(self, self.data, {
            "quick": True,
            "modes initial rules": BAD,
            "modes initial bodies setitem face": BAD,
            "modes initial bodies pushwire body": BAD,
            "modes bytes bodies getwire code": BAD,
            "modes bytes bodies setwire machine": BAD,
            "modes bytes bodies pushitem cost cpu_s": -1,
            "modes points totals proofs": 5,
            "modes points bodies getitem proof": BAD,
            "modes points bodies pushitem link": BAD,
            "modes points bodies setwire cost status": 1,
            "modes points independent": "",
        }, self.validate)


class Encoding(unittest.TestCase):
    @unittest.skipUnless(platform.system() == "Darwin" and platform.machine() == "arm64", "requires macOS ARM64")
    def test_addressing(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "memory.s"
            obj = source.with_suffix(".o")
            words = []
            with source.open("w") as out:
                print(".text", file=out)
                for sz, kd in product((1, 2, 3), (0, 1)):
                    op = ("ldr" if kd else "str") + ("h" if sz == 1 else "")
                    reg = "x" if sz == 3 else "w"
                    common = (sz << 30) + (kd << 22)
                    for t, b in product(range(31), repeat=2):
                        base = common + 32 * b + t
                        for m in range(31):
                            print(f"    {op} {reg}{t}, [x{b}, x{m}, lsl #{sz}]", file=out)
                            words.append(941623296 + base + (m << 16) + 8192 * 3 + 4096)
                        for k in (0, 1, 7, 255, 256, 2047, 2048, 4095):
                            print(f"    {op} {reg}{t}, [x{b}, #{k << sz}]", file=out)
                            words.append(956301312 + base + (k << 10))
            subprocess.run(["cc", "-arch", "arm64", "-c", source, "-o", obj], check=True)
            raw = subprocess.check_output(["otool", "-t", obj], text=True).splitlines()
            actual = [int(x, 16) for line in raw if line.startswith("0000") for x in line.split()[1:]]
            self.assertEqual(len(set(words)), 6 * 31 * 31 * 39)
            self.assertEqual(actual, words)


if __name__ == "__main__":
    unittest.main()
