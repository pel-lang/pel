import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
EXAMPLE = ROOT / "examples/squeeze"


def pel(*args, refused=False):
    p = subprocess.run([PEL, *args], capture_output=True, timeout=240)
    if (p.returncode == 0) == refused or p.returncode not in (0, 1, 2) or b"Traceback" in p.stderr:
        raise AssertionError((args, p.returncode, p.stdout, p.stderr))
    return p


class LinuxPrograms(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.image = self.base / "linux program"
        self.events = self.base / "calls.pel"

    def build(self, source, *options, refused=False):
        return pel("build", source, "--static-linux", self.events, "-o", self.image, *options, refused=refused)

    def run_examples(self, source, cases):
        self.build(source)
        binaries = []
        for name, flags in [("default", []), ("ordinary", ["--without-search"])]:
            host = self.base / name
            pel("build", source, "-o", host, *flags)
            binaries.append(host)
        if sys.platform == "linux":
            binaries.append(self.image)
        for binary in binaries:
            for data, status, expected in cases:
                with self.subTest(name=binary.name, size=len(data)):
                    p = subprocess.run([binary], input=data, capture_output=True, timeout=5)
                    self.assertEqual((p.returncode, p.stdout, p.stderr), (status, expected, b""))
            with open(os.devnull, "wb") as unreadable:
                p = subprocess.run([binary], stdin=unreadable, capture_output=True, timeout=5)
                self.assertEqual((p.returncode, p.stdout), (1, b""))
            with open(os.devnull, "rb") as unwritable:
                p = subprocess.run([binary], input=b"abc", stdout=unwritable, timeout=5)
                self.assertEqual(p.returncode, 1)

    def test_stream(self):
        edge = b"a" * 2047
        rows = [
            (b"", 0, b""),
            (b"\n" * 5000, 0, b"\n"),
            (b"\n\n123\n\n\n45\n\n6", 0, b"\n123\n\n45\n\n6"),
            (b"\x00\xff\r\n\n\nx", 0, b"\x00\xff\r\n\nx"),
            (edge + b"\n\n\nb\n", 0, edge + b"\n\nb\n"),
            (bytes(range(256)) * 41, 0, bytes(range(256)) * 41),
        ]
        self.run_examples(EXAMPLE, rows)

    def test_value_and_error_paths(self):
        src = self.base / "main.pel"
        src.write_text("""fn adjust(data: &mut [u8], n: usize) -> (usize, error) {
    for i in 0..n {
        if data[i] == 0 { return (i, 0); }
        data[i] = data[i] + 1;
    }
    return (n, 0);
}

fn main() -> error with io {
    let mut data = local_array[u8](128);
    let n = read(0, data)?;
    if n == 0 || data[n - 1] == 33 { return 0; }
    let end = adjust(data, n)?;
    let sent = write(1, data[..end])?;
    return end - sent;
}
""")
        self.run_examples(src, [(b"", 0, b""), (b"abc", 0, b"bcd"), (b"skip!", 0, b""),
                                (b"x\0\xff", 0, b"y"), (b"x\xff", 1, b"")])

    def test_explicit_entry_and_model(self):
        app = self.base / "input"
        shutil.copytree(EXAMPLE, app)
        self.build(app)
        bundle = self.base / "proof"
        request = (self.events, "start", "--process", "--prefixes", "--program", self.image, "--json")
        made = json.loads(pel("check", *request, "--out", bundle).stdout)
        shutil.rmtree(app)
        original = self.image.read_bytes()
        model = self.events.read_bytes()
        verified = json.loads(pel("verify", bundle, *request, "--python").stdout)
        self.assertTrue(verified["receipt"]["Python"])
        for result in (made, verified):
            self.assertTrue(result["accepted"])
            self.assertEqual(result["scope"], "process-prefixes")
            self.assertEqual(result["program_status"], "entry-request-prefixes")
            self.assertEqual(result["system"]["progress"], "next-request-or-return")
            self.assertEqual(result["entry"]["size"], 2048)
            self.assertEqual(result["receipt"]["Linked"], hashlib.sha256(original).hexdigest())
        self.assertEqual(made["reference"], verified["reference"])
        for at in (4096, 4116, 4120, 4096 + verified["entry"]["bytes"] - 4):
            changed = bytearray(original)
            changed[at] ^= 1
            self.image.write_bytes(changed)
            denied = pel("verify", bundle, *request, refused=True)
            self.assertFalse(json.loads(denied.stdout)["accepted"])
        self.image.write_bytes(original)
        wrong = model.replace(b" == 10;", b" == 11;", 1)
        self.assertNotEqual(wrong, model)
        self.events.write_bytes(wrong)
        denied = pel("verify", bundle, *request, refused=True)
        self.assertFalse(json.loads(denied.stdout)["accepted"])
        self.events.write_bytes(model)
        denied = pel("verify", bundle, *(x for x in request if x != "--prefixes"), refused=True)
        self.assertFalse(json.loads(denied.stdout)["accepted"])

    def test_outputs_and_unsupported_work(self):
        self.events.write_bytes(b"keep")
        self.build(EXAMPLE, refused=True)
        self.assertEqual(self.events.read_bytes(), b"keep")
        self.assertFalse(self.image.exists())
        self.events.unlink()
        self.image.write_bytes(b"keep")
        self.build(EXAMPLE, refused=True)
        self.assertEqual(self.image.read_bytes(), b"keep")
        self.assertFalse(self.events.exists())
        self.image.unlink()
        self.build(EXAMPLE, "--watch", refused=True)
        self.build(EXAMPLE, "--system", "macos", refused=True)
        self.build(EXAMPLE, "--host", self.base / "host.o", refused=True)
        src = self.base / "main.pel"
        src.write_text("""fn main() -> error with alloc {
    let buf = allocate[u8](10)?;
    return buf[1];
}
""")
        refuse = self.build(src, refused=True)
        self.assertIn(b"local_array", refuse.stderr)
        self.assertFalse(self.image.exists())
        self.assertFalse(self.events.exists())
        pel("run", src)


if __name__ == "__main__":
    unittest.main()
