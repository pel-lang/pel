import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOOLS = ("pel", "pel-prover", "pel-cpu", "pel-check", "pel-verify", "linux-arm64/pel-verify")


class Install(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        (self.root / "hol").mkdir()
        shutil.copy(HERE / "install.sh", self.root / "hol")
        (self.root / "hol/tools.sh").write_text("echo run >> built\n")
        (self.root / "hol/share.sh").write_text('mkdir -p "$1"\necho shared > "$1/file"\n')
        for name in TOOLS:
            path = self.root / "target/release" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)

    def install(self, name, **extra):
        env = {k: v for k, v in os.environ.items() if k != "PEL_NOBUILD"}
        return subprocess.run(["sh", self.root / "hol/install.sh", self.root / name],
                              env=dict(env, **extra), capture_output=True, text=True)

    def states(self):
        rows = [(self.root / "target/release" / name).stat() for name in TOOLS]
        return [(s.st_ino, s.st_mtime_ns, s.st_ctime_ns) for s in rows]

    def test_existing_tools_stay_untouched(self):
        before = self.states()
        done = self.install("kit", PEL_NOBUILD="1")
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertFalse((self.root / "built").exists())
        self.assertEqual(self.states(), before)
        for name in TOOLS[:-1]:
            self.assertEqual((self.root / "kit/bin" / name).read_text(), name)

    def test_default_builds_once(self):
        self.assertEqual(self.install("kit").returncode, 0)
        self.assertEqual((self.root / "built").read_text(), "run\n")

    def test_missing_tool_leaves_no_installation(self):
        (self.root / "target/release/pel-prover").unlink()
        self.assertNotEqual(self.install("kit", PEL_NOBUILD="1").returncode, 0)
        self.assertFalse((self.root / "kit").exists())


if __name__ == "__main__":
    unittest.main()
