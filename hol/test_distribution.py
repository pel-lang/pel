import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class Distribution(unittest.TestCase):
    def test_standalone_system_checks_and_transitive_packages(self):
        with tempfile.TemporaryDirectory(prefix="pel-share-") as work:
            dest = Path(work) / "share" / "pel"
            subprocess.run(["sh", "hol/share.sh", dest], cwd=ROOT, check=True)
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
