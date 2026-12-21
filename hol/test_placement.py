import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
P = runpy.run_path(str(ROOT / "hol/placementcheck.py"))
LIB = P["LIB"]
APP = runpy.run_path(str(ROOT / "hol/application.py"))
replace = runpy.run_path(str(ROOT / "hol/test_guidance.py"))["replacements"]


class Providers(unittest.TestCase):
    def test_local_resolution(self):
        folder = ROOT / "examples/growing"
        spec, src = P["selection"](folder)
        _, first, before = LIB["collect"](folder)
        _, last, after = LIB["collect"](folder, (spec, src))
        self.assertEqual({k for k in before if before[k] != after[k]}, {"placement", "blocks", "growth"})
        self.assertEqual({k for k in first if first[k] != last[k]}, {"find_run.pel", "scan.peli"})
        self.assertEqual(before["growth"]["files"], after["growth"]["files"])
        self.assertNotEqual(before["growth"]["sha256"], after["growth"]["sha256"])
        provider = P["CHOICE"]
        for choice, reason in [
            ([], "nonempty"),
            ([provider, provider], "duplicate provider"),
            ([dict(provider, name="unused")], "unused package provider"),
            ([dict(provider, version="1.0.1")], "provider version mismatch"),
            ([dict(provider, path="../blocks")], "cycle"),
            ([dict(provider, path="../growing")], "package provider"),
            ([dict(provider, path="../growth")], "cycle"),
            ([dict(provider, path="../utf8")], "package name or version"),
            ([dict(provider, path="/absolute")], "relative path"),
        ]:
            with self.subTest(choice=choice):
                with self.assertRaisesRegex(ValueError, reason):
                    LIB["collect"](folder, (dict(spec, providers=choice), src))

    def test_provider_without_default(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in ("freearea", "blocks", "lastfit", "mapped"):
                shutil.copytree(ROOT / "examples" / name, root / name, ignore=shutil.ignore_patterns("build"))
            manifest = root / "mapped/pel.app.json"
            spec = json.loads(manifest.read_bytes())
            manifest.write_bytes(LIB["json_bytes"](dict(spec, providers=[P["CHOICE"]])))
            _, files, _, _, graph = APP["read_app"](root / "mapped")
            self.assertEqual(files["find_run.pel"], (root / "lastfit/find_run.pel").read_bytes())
            self.assertIn("placement", graph)
            self.assertNotIn("firstfit", graph)
            before = graph["blocks"]["sha256"]
            with (root / "lastfit/scan.peli").open("ab") as source:
                source.write(b"\n")
            self.assertNotEqual(before, APP["read_app"](root / "mapped")[-1]["blocks"]["sha256"])
            manifest.write_bytes(LIB["json_bytes"](spec))
            with self.assertRaises(FileNotFoundError):
                APP["read_app"](root / "mapped")

    def test_policy_coverage(self):
        for name, project in P["PROJECTS"].items():
            selected = P["inputs"](ROOT, name, project)
            self.assertIn("placement", selected["graph"])
            changed = P["compare_policies"](ROOT, name, P["SUITES"][name])
            self.assertEqual(len(changed), {"heap": 5, "gvec": 7, "collections": 5, "utext": 3}[name])


class Placement(unittest.TestCase):
    def verify(self):
        return P["release_placement"](ROOT, self.data, self.data["receiver_log"])

    def test_replay(self):
        self.data = json.loads((ROOT / "experiments/devloop/placement-m113.json").read_bytes())
        report = self.verify()
        self.assertEqual(sum(r["exports"] for r in report["consumers"].values()), 49)
        self.assertEqual(report["rejections"], 6)
        bad = "0" * 64
        replace(self, self.data, {
            "placement heap verified functions heap_allocate proofs find_run_body": bad,
            "placement gvec verified functions gvec_push8 proofs vocab_scan": bad,
            "placement utext graph placement sha256": bad,
            "placement heap sources find_run.pel": bad,
            "placement gvec graph growth files vec_insert.pel": bad,
            "placement collections verified linked 2 sha256": bad,
            "placement collections clients rs": bad,
            "linux_receivers 1 linked": 3,
        }, self.verify)
        self.data["commands"] = [x for x in self.data["commands"] if x["name"] != "lastfit-gvec reject order"]
        with self.assertRaises(ValueError):
            self.verify()


if __name__ == "__main__":
    unittest.main()
