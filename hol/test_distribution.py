import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class Distribution(unittest.TestCase):
    def test_reference_snippets(self):
        checks = runpy.run_path(str(ROOT / "hol/ga.py"))
        checks["reference_snippets"](ROOT)

    def test_program_references(self):
        trial = runpy.run_path(str(ROOT / "hol/trial.py"))
        spec, vectors = trial["inputs"]()
        trial["model_reviews"](vectors)
        original = trial["TRIAL"]
        edits = trial["REVISIONS"]
        self.assertEqual(trial["sha"](edits / "changes.lock"), trial["CHANGES"])
        changes = json.loads((edits / "changes.lock").read_bytes())
        self.assertEqual(trial["sha"](edits / "requirements.py"), changes["requirements"])
        requirements = runpy.run_path(str(edits / "requirements.py"))
        update = runpy.run_path(str(edits / "update.py"))["update"]
        base = json.loads((original / "reference.json").read_bytes())
        revised = json.loads((edits / "reference.json").read_bytes())
        self.assertEqual(base.keys(), spec["cases"].keys())
        self.assertEqual(revised.keys(), {f"{version}/{name}" for version in ("alternate", "changed") for name in base})
        for name, pairs in vectors.items():
            with self.subTest(name=name):
                body = original / name / "main.pel"
                self.assertEqual(trial["sha"](body), base[name]["source"])
                self.assertEqual(trial["sha"](edits / name / "main.pel"), revised["alternate/" + name]["source"])
                changed = update(name, body.read_text())
                self.assertEqual(hashlib.sha256(changed.encode()).hexdigest(), revised["changed/" + name]["source"])
                expected = [(s, requirements["oracle"](name, s)) for s, _ in pairs]
                self.assertEqual(trial["oracle_hash"](expected), changes["cases"][name]["oracle"])

    def test_standalone_system_checks_and_transitive_packages(self):
        with tempfile.TemporaryDirectory(prefix="pel-share-") as work:
            dest = Path(work) / "share" / "pel"
            subprocess.run(["sh", "hol/share.sh", dest], cwd=ROOT, check=True)
            self.assertFalse((dest / "hol/fixtures").exists())
            self.assertEqual(list(dest.rglob("*.html")), [dest / "hol/runreport.html"])
            self.assertIn('<html lang="en">', (dest / "hol/runreport.html").read_text())
            for path in ("benchmarks/trial", "benchmarks/revisions", "hol/baselines"):
                for source in (ROOT / path).rglob("*"):
                    if source.is_file() and source.suffix in {".lock", ".pel", ".peli", ".py", ".json"}:
                        self.assertEqual(source.read_bytes(), (dest / source.relative_to(ROOT)).read_bytes())
            for name in ("build.py", "library.py", "diagnostics.py"):
                self.assertEqual((ROOT / "hol" / name).read_bytes(), (dest / "hol" / name).read_bytes())
            subprocess.run([sys.executable, "-IB", dest / "hol/systems.py", "--help"], cwd=work,
                           stdout=subprocess.DEVNULL, check=True)
            examples = dest / "examples"
            for name in ("filecmp", "filecopy", "bytecount"):
                for file in (ROOT / "examples" / name).iterdir():
                    if file.suffix in {".pel", ".peli", ".toml"}:
                        self.assertEqual(file.read_bytes(), (examples / name / file.name).read_bytes())
            for guide in [dest / "README.md", dest / "CONTRIBUTING.md", examples / "README.md", *dest.glob("docs/*.md")]:
                for link in re.findall(r"\]\(([^)#]+)(?:#[^)]*)?\)", guide.read_text()):
                    if "://" not in link:
                        target = (guide.parent / link).resolve()
                        self.assertIn(dest.resolve(), target.parents)
                        if guide.name == "storage.md" or target.suffix:
                            self.assertTrue(target.is_file(), f"{guide.name}: {link}")
                        else:
                            self.assertTrue(target.exists(), f"{guide.name}: {link}")
            for path in ROOT.glob("examples/*/pel.lib.json"):
                name = json.loads(path.read_bytes())["name"]
                if (dest / "hol/clients" / (name + ".policy")).is_file():
                    self.assertEqual(path.read_bytes(), (examples / path.parent.name / path.name).read_bytes())
            for spec in examples.rglob("pel.*.json"):
                d = json.loads(spec.read_bytes())
                for base in d.get("dependencies", []):
                    folder = (spec.parent / base["path"]).resolve()
                    self.assertIn(examples.resolve(), folder.parents)
                    sources = [folder / name for name in ("pel.lib.json", "pel.pkg.json") if (folder / name).is_file()]
                    self.assertEqual(len(sources), 1, base)
                    settings = json.loads(sources[0].read_bytes())
                    for key in ("name", "version"):
                        self.assertEqual(settings[key], base[key])
                for name in d.get("files", []):
                    self.assertEqual((spec.parent / name).read_bytes(),
                                     (ROOT / spec.parent.relative_to(dest) / name).read_bytes())


if __name__ == "__main__":
    unittest.main()
