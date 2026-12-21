import copy
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(ROOT / "hol/unitcheck.py"))
linker = runpy.run_path(str(ROOT / "hol/units.py"))
WRONG = "0" * 64


class Units(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT / "hol/fixtures/units.json").read_bytes())

    def verify(self, data):
        return check["release_units"](ROOT, data, data["receiver_log"])

    def test_replay(self):
        result = self.verify(self.record)
        self.assertEqual(result["compiled"], 8)
        self.assertEqual(result["unchanged"], ["get__pel_u8", "main", "top8"])
        self.assertGreaterEqual(result["traces"], 120)
        self.assertGreaterEqual(result["rejected"], 24)

    def test_changed_record(self):
        cases = {
            "read receipt function_sha256": WRONG,
            "view policy": WRONG,
            "read bytes": 0,
            "read linked": False,
            "read receipt verified": False,
            "read receipt stack_bytes": 368,
            "read receipt symbol": "pel_packet_get",
            "view receipt shared_model_proofs": 1,
            "view receipt checked_theorems": ["program_machine_code"],
            "packet independent unchecked": 1,
            "read replay_metrics main seconds": 0,
            "view replay_metrics top8 replayed": 0,
            "packet independent traces": 0,
            "view independent steps": 0,
            "view units main proof": "a"*64,
            "view units top8 code": "b"*64,
            "view units get__pel_u8 unit": "c"*64,
            "packet units main calls": ["read_stamp"],
            "packet assumptions": ["read_count"],
            "packet linked_hosts 1 sha256": "d"*64,
            "packet linked_hosts 2 platform": "macos-arm64",
            "packet layout layouts 1 align": 8,
            "packet layout layouts 0 fields 1 offset": 0,
            "packet layout layouts 1 fields 3 order": "big",
            "read units peek__pel_u8 proof": self.record["units"]["links"]["view"]["units"]["peek__pel_u8"]["proof"],
        }
        for path, value in cases.items():
            with self.subTest(path=path):
                data = copy.deepcopy(self.record)
                node = data["units"]["links"]
                keys = [int(k) if k.isdigit() else k for k in path.split()]
                for key in keys[:-1]:
                    node = node[key]
                self.assertNotEqual(node[keys[-1]], value)
                node[keys[-1]] = value
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_required_checks(self):
        for key in ("rejections", "summary", "linux", "receiver", "commands"):
            with self.subTest(key=key):
                data = copy.deepcopy(self.record)
                if key == "rejections":
                    data["units"]["rejected"].pop("trace")
                elif key == "linux":
                    data["linux"].remove("units-rust")
                elif key == "receiver":
                    data["receiver_log"] = ""
                elif key == "summary":
                    data["units"]["c_calls"] -= 1
                else:
                    data["commands"] = [v for v in data["commands"] if v["name"] != "linked units view"]
                with self.assertRaises(ValueError):
                    self.verify(data)

    def test_model_cache(self):
        bench = runpy.run_path(str(ROOT / "benchmarks/units/compare.py"))
        with tempfile.TemporaryDirectory() as temp:
            cache = Path(temp)
            model = cache / "model-a" / "model.holproof"
            project = cache / "proofs-v1" / "body.holproof"
            for proof in (model, project):
                proof.parent.mkdir()
                proof.write_bytes(b"abc")
            inventory = bench["inventory"](cache)
            state = bench["proof_state"](cache)
            self.assertEqual(set(inventory), {model.relative_to(cache)})
            self.assertEqual(set(state), {project.relative_to(cache)})
            model.write_bytes(b"xyz")
            self.assertNotEqual(inventory, bench["inventory"](cache))
            self.assertEqual(state, bench["proof_state"](cache))
            project.write_bytes(b"new proof")
            self.assertNotEqual(state, bench["proof_state"](cache))

    def test_reuse_accounting(self):
        verify = runpy.run_path(str(ROOT / "benchmarks/units/compare.py"))["check_reuse"]
        parts = {k: {"hits": int(k != "get__pel_u8")} for k in check["STACK"]}
        for tag in ("read", "view"):
            rows = {tag + "-" + mode: dict(model_files=3, model_unchanged=n, components=copy.deepcopy(parts))
                    for mode, n in (("isolated", 0), ("shared", 3))}
            verify(rows, tag)
            for mode in ("shared", "isolated"):
                row = rows[tag + "-" + mode]
                with self.subTest(mode=mode), patch.dict(row, model_unchanged=1), self.assertRaises(ValueError):
                    verify(rows, tag)
                for key in parts:
                    with self.subTest(mode=mode, key=key), patch.dict(row["components"][key], hits=1 - parts[key]["hits"]):
                        with self.assertRaises(ValueError):
                            verify(rows, tag)

    def test_refuse_mixed_sources(self):
        with tempfile.TemporaryDirectory() as temp:
            folder = Path(temp)
            (folder / "f.peli").write_text("x")
            (folder / "pel.toml").write_text("")
            (folder / "f.pel").write_text("y")
            with self.assertRaisesRegex(ValueError, "only interfaces"):
                linker["interfaces"](folder)
            (folder / "approved.lock").write_text("")
            with self.assertRaisesRegex(ValueError, "project approval"):
                linker["snapshot"](folder, None)

    def test_publication(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp) / "stage"
            source.mkdir()
            (source / "a.lib").write_text("data")
            (source / "unit.json").write_text("done")
            dest = Path(temp) / "result"
            link = linker["os"].link

            def collide(src, target):
                if target.suffix == ".json":
                    target.write_text("another writer")
                link(src, target)

            with patch.object(linker["os"], "link", collide), self.assertRaises(FileExistsError):
                linker["publish"](source, dest)
            self.assertEqual((dest / "unit.json").read_text(), "another writer")
            self.assertFalse((dest / "a.lib").exists())
            with self.assertRaises(FileExistsError):
                linker["publish"](source, dest)

    def test_closure(self):
        graph = {name: dict(calls=calls) for name, calls in check["STACK"].items()}
        self.assertEqual(linker["graph"](graph), list(reversed(check["STACK"])))
        graph["get__pel_u8"]["calls"] = ["top8"]
        with self.assertRaisesRegex(ValueError, "recursive unit"):
            linker["graph"](graph)


if __name__ == "__main__":
    unittest.main()
