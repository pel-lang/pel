import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/dircmp"


def expected(old, new, *, fold=False, all_names=False, zero=False):
    groups = {}
    for side, path in enumerate((old, new)):
        for name in os.listdir(os.fsencode(path)):
            key = name.lower() if fold else name
            groups.setdefault(key, ([], []))[side].append(name)

    def quoted(name):
        return b"".join(bytes([c]) if 32 <= c <= 126 and c != 37 else b"%%%02X" % c for c in name)

    def row(kind, before, after):
        if zero:
            return b"\0".join((kind, before, after, b""))
        return b"\t".join((kind, quoted(before), quoted(after))) + b"\n"

    rows = []
    for key in sorted(groups):
        before, after = groups[key]
        if len(before) > 1 or len(after) > 1:
            rows.extend(row(b"conflict", name, b"") for name in sorted(before))
            rows.extend(row(b"conflict", b"", name) for name in sorted(after))
        elif not before:
            rows.append(row(b"added", b"", after[0]))
        elif not after:
            rows.append(row(b"removed", before[0], b""))
        elif before != after:
            rows.append(row(b"case", before[0], after[0]))
        elif all_names:
            rows.append(row(b"common", before[0], after[0]))
    return b"".join(rows)


class Dircmp(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.tools = (cls.work / "dircmp", cls.work / "plain")
        for tool, flags in zip(cls.tools, ((), ("--without-search",)), strict=True):
            subprocess.run([PEL, "build", PROJECT, *flags, "-o", tool],
                           cwd=cls.work, check=True, timeout=60)

    def setUp(self):
        directory = tempfile.TemporaryDirectory(dir=self.work)
        self.addCleanup(directory.cleanup)
        self.old = Path(directory.name) / "old files"
        self.new = Path(directory.name) / "new files"
        self.old.mkdir()
        self.new.mkdir()

    def compare(self, *args, output=b"", error=b""):
        for tool in self.tools:
            with self.subTest(build=tool.name, args=args):
                proc = subprocess.run([tool, *args], cwd=self.work, capture_output=True, timeout=10)
                self.assertEqual(proc.returncode, int(bool(error)), proc.stderr)
                self.assertEqual(proc.stdout, output)
                self.assertEqual(proc.stderr, error)

    def test_spelling_and_output(self):
        self.compare(self.old, self.new)
        (self.old / "ReadMe").touch()
        (self.new / "README").touch()
        (self.old / ".cache").mkdir()
        (self.new / "a%\tb\n").touch()
        (self.old / "same").write_bytes(b"old")
        (self.new / "same").mkdir()
        self.compare("--fold", "--all", self.old, self.new,
                     output=b"removed\t.cache\t\nadded\t\ta%25%09b%0A\ncase\tReadMe\tREADME\ncommon\tsame\tsame\n")
        self.compare("--zero", "--fold", self.old, self.new,
                     output=b"removed\0.cache\0\0added\0\0a%\tb\n\0case\0ReadMe\0README\0")

    def test_special_entries(self):
        (self.old / "loop").symlink_to(self.old, target_is_directory=True)
        (self.new / "missing").symlink_to("absent")
        os.mkfifo(self.new / "pipe")
        (self.new / "café").touch()
        name = bytes(c for c in range(1, 128) if c != 47)
        if sys.platform == "linux":
            name += bytes(range(128, 256))
        with open(os.fsencode(self.old) + b"/" + name, "wb"):
            pass
        for zero in (False, True):
            flags = ("--zero",) if zero else ()
            self.compare(*flags, self.old, self.new, output=expected(self.old, self.new, zero=zero))

    def test_many_batches(self):
        for i in range(420):
            name = f"item {i:04d} " + "x" * 170
            if i % 3 != 1:
                (self.old / name).touch()
            if i % 3 != 2:
                (self.new / name).touch()
        self.compare("--all", self.old, self.new, output=expected(self.old, self.new, all_names=True))
        self.compare("--zero", "--all", self.new, self.old,
                     output=expected(self.new, self.old, all_names=True, zero=True))

    def test_collision_on_case_sensitive_storage(self):
        (self.old / "Foo").touch()
        if (self.old / "foo").exists():
            self.skipTest("case-insensitive volume")
        (self.old / "foo").touch()
        (self.new / "FOO").touch()
        self.compare("--fold", self.old, self.new,
                     output=b"conflict\tFoo\t\nconflict\tfoo\t\nconflict\t\tFOO\n")

    def test_source_folder_and_end_of_options(self):
        old = self.work / "--old"
        old.mkdir()
        for source in PROJECT.glob("*.pel"):
            (old / source.name.upper()).touch()
        self.compare("--all", "--fold", "--", "--old", PROJECT,
                     output=expected(old, PROJECT, all_names=True, fold=True))

    def test_errors(self):
        file = self.new / "regular"
        file.touch()
        loop = self.old / "loop"
        loop.symlink_to("loop")
        os.mkfifo(self.old / "pipe")
        for path in (self.old / "missing", loop, self.old / "pipe"):
            self.compare(path, self.new, error=b"dircmp: cannot scan OLD directory\n")
        self.compare(self.new, file, error=b"dircmp: cannot scan NEW directory\n")
        usage = b"usage: dircmp [--all] [--fold] [--zero] [--] OLD NEW\n"
        self.compare("--help", output=usage)
        for args in [(), (self.old,), ("--other", self.old, self.new), (self.old, self.new, self.old)]:
            self.compare(*args, error=usage)

    def test_linked_escape_decisions(self):
        def pel(*args, status=0):
            proc = subprocess.run([PEL, *args, "--json"], cwd=self.work, capture_output=True, timeout=240)
            self.assertEqual(proc.returncode, status, (proc.stderr[-500:], proc.stdout[-500:]))
            return json.loads(proc.stdout)

        claim = PROJECT / "quote.peli"
        binary = self.tools[0]
        selection = self.work / "sites.json"
        bundle = self.work / "proof"
        options = ("--program", binary, "--site-list", selection)
        pel("sites", claim, "--expressions", "--within", "pel_local_field", *options)
        sites = json.loads(selection.read_text())
        self.assertTrue(sites)
        report = pel("check", claim, *options, "--out", bundle)
        self.assertTrue(report["component"]["accepted"])
        verified = pel("verify", bundle, claim, *options, "--python")
        self.assertTrue(verified["accepted"])
        self.assertEqual(verified["program_status"], "open")
        self.assertEqual(verified["entry_status"], "assumed")
        self.assertEqual(verified.get("sites", [verified.get("site")]), sites)
        for site, proof in zip(sites, verified.get("ranges", [verified]), strict=True):
            self.assertEqual(site["symbol"], "pel_local_field")
            self.assertTrue(proof["accepted"])
            self.assertTrue(proof["python"])
            self.assertEqual(proof["interface"], hashlib.sha256(claim.read_bytes()).hexdigest())
            self.assertEqual(proof["receipt"]["Linked"], hashlib.sha256(binary.read_bytes()).hexdigest())

        wrong = self.work / "allow-percent.peli"
        wrong.write_text(claim.read_text().replace("byte == 37 || ", ""))
        self.assertNotEqual(wrong.read_bytes(), claim.read_bytes())
        refused = pel("verify", bundle, wrong, *options, status=1)
        self.assertFalse(refused["accepted"])
        self.assertNotIn("receipt", refused)


if __name__ == "__main__":
    unittest.main()
