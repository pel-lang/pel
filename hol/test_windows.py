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
evidence = ROOT / "experiments/devloop"


class Windows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((evidence / "window-checks-m107.json").read_bytes())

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
        data = json.loads((evidence / "read-windows-m107.json").read_bytes())
        self.assertEqual(data["schema"], "pel-window-comparison-1")
        self.assertEqual(data["benchmark"], compare["sha"](ROOT / "benchmarks/windows/compare.py"))
        runs = data["runs"]
        self.assertEqual([r["reverse"] for r in runs], [False, True])
        self.assertEqual(runs[0]["programs"], runs[1]["programs"])
        self.assertEqual(runs[0]["tools"], runs[1]["tools"])
        expected = {name: rules for name, _, rules in checks["programs"]()}
        for r in runs:
            self.assertEqual(r["schema"], "pel-read-windows-1")
            rows, projects = r["rows"], r["programs"]
            self.assertEqual(len(projects), 26)
            self.assertEqual({k: p["windows"] for k, p in projects.items()}, expected)
            self.assertEqual(compare["summarize"](rows, projects), r["summary"])
            for mode in compare["MODES"]:
                checks["budget"]["check_replay"](mode, rows["replay-" + mode]["replay"], "all")
            for name, p in projects.items():
                if name in checks["ENTRY"]:
                    self.assertEqual(p["sha256"], self.record["windows"]["programs"][name]["image"])
                for mode in compare["MODES"]:
                    key = name + "-" + mode
                    row, repeat = rows[key], rows[key + "-warm"]
                    self.assertEqual(row["proof"], repeat["proof"])
                    self.assertEqual(row["image"], p["sha256"])
                    self.assertEqual(repeat["image"], row["image"])
                    self.assertEqual(row["stack"], p["stack"])
                    self.assertGreater(row["proof_bytes"], 0)
                    self.assertGreater(repeat["bodies"]["count"], 0)
                    self.assertEqual(repeat["bodies"]["hits"], repeat["bodies"]["count"])
                    self.assertEqual(repeat["proofs"]["hits"], repeat["proofs"]["count"])
                    for part in (row, repeat):
                        self.assertTrue(all(part[k] > 0 for k in ("wall_s", "cpu_s", "group_rss_mib")))


if __name__ == "__main__":
    unittest.main()
