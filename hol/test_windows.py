import copy
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
checks = runpy.run_path(str(ROOT / "hol/readcheck.py"))
compare = runpy.run_path(str(ROOT / "benchmarks/windows/compare.py"))
library = checks["library"]
evidence = ROOT / "hol/fixtures"


class Windows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((evidence / "window-checks.json").read_bytes())

    def verify(self, data):
        return checks["release_windows"](ROOT, data, data["receiver_log"])

    def test_coverage(self):
        info = self.verify(self.record)
        self.assertEqual(info["programs"], 10)
        self.assertEqual(info["packages"], 5)
        self.assertEqual(info["exports"], 2)
        self.assertEqual(info["linked"], 4)
        self.assertGreaterEqual(info["traces"], 100)
        self.assertGreaterEqual(info["rejected"], 16)

    def test_required_inputs(self):
        changes = {
            "programs reserve64 window": checks["expected"]("insert8"),
            "programs exchange8 receipt verified": False,
            "programs insert8 pinned program_read_window": "0"*64,
            "programs permitted64 claim": "program_machine_code",
            "programs write8 size": 48,
            "programs permitted8 image": "0"*64,
            "programs permitted64 receipt shared_model_proofs": 1,
            "programs push64 receipt checked_theorems": ["program_read_code"],
            "library proof_sets go": "1"*64,
            "library exports windows_write checked_theorems": ["buffer_machine_code"],
            "library exports windows_read function_sha256": "2"*64,
            "rejected narrow": "",
        }
        for path, value in changes.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.record)
                item = data["windows"]
                *parents, key = path.split()
                for k in parents:
                    item = item[k]
                self.assertNotEqual(item[key], value)
                item[key] = value
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_incomplete_replay(self):
        for key in ("commands", "receiver_log", "linux", "independent"):
            with self.subTest(key=key):
                data = copy.deepcopy(self.record)
                if key == "commands":
                    data["commands"] = [c for c in data[key] if c["name"] != "reject window caller"]
                elif key == "receiver_log":
                    data[key] = ""
                elif key == "linux":
                    data[key].remove("windows-host-rust")
                else:
                    data["windows"][key] = data["windows"][key].replace("unchecked: 0", "unchecked: 1")
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_library_entry(self):
        _, exports, files, _, _, rules, values = library["library_inputs"](ROOT / "examples/windows")
        self.assertIsNone(values)
        for name in exports:
            staged = library["project_files"](files, name, rules)["pel.toml"]
            self.assertIn(b'"main.v.items[', staged)
            self.assertNotIn(b'"' + name.encode() + b".", staged)
            self.assertIn(b'"vec_', staged)
        base = dict(name="test", exports=["get", "set"])
        with tempfile.TemporaryDirectory() as folder:
            manifest = Path(folder) / "pel.lib.json"
            for bad in (None, [], {}, {"get": []}, {"get": [], "set": "hello"}, {"get": [], "set": [42]},
                        {"get": ["main.v[0..0]"], "set": []}, {"get": ["get.v[0..0]\n"], "set": []}):
                manifest.write_text(json.dumps(dict(base, read_windows=bad)))
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    library["manifest"](Path(folder), True)

    def test_measurements(self):
        programs = {name: rules for name, _, rules in checks["programs"]()}
        self.assertEqual(len(programs), 26)
        self.assertTrue(set(checks["ENTRY"]) <= programs.keys())
        rows = {}
        for i, name in enumerate(programs, 1):
            for mode in compare["MODES"]:
                for warm in ("", "-warm"):
                    rows[f"{name}-{mode}{warm}"] = dict(
                        wall_s=i, cpu_s=2 * i, group_rss_mib=100 + i, code=8, proof_bytes=16,
                        proofs=dict(hits=i if warm else i - 1, count=i))
        stats = compare["summarize"](rows, programs)
        for mode in compare["MODES"]:
            self.assertEqual(stats[mode], dict(wall_s=351, median_s=13.5, cpu_s=702, peak_mib=126,
                                              hits=325, requests=351, rate=325 / 351, bytes=208,
                                              project_proof_bytes=416))
            self.assertEqual(stats[mode + "-warm"], dict(stats[mode], hits=351, rate=1))


if __name__ == "__main__":
    unittest.main()
