import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import component
from author.invoke import Adapter
from check.submission import request
from verify import HERE, ROOT

BIN = ROOT / "target/release"
PYTHON = (sys.executable, "-IB")
TOOL = (*PYTHON, HERE / "author/invoke.py")
SOURCE = """pub fn choose(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize,
        g: usize, h: usize, value: usize) -> usize
    ensures a < value ==> result == a,
            value <= a ==> result == value
{
    if a < value { return a; }
    return value;
}
pub fn run(args: &[u8]) -> usize with io stack 64 {
    if args.len() < 2 { return 1; }
    if args[args.len() - 2] == 65 { return choose(23, 2, 3, 4, 5, 6, 7, 8, 11); }
    return choose(7, 2, 3, 4, 5, 6, 7, 8, 19);
}
"""


class Invocations(unittest.TestCase):
    def setUp(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            self.skipTest("native AArch64 required")
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = Path(folder.name)
        self.program = self.work / "app"
        self.source = self.work / "caller.pel"

    def command(self, *cmd):
        result = subprocess.run(cmd, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout

    def compile(self, text, count):
        self.source.write_text(text)
        report = self.work / "obligations.json"
        self.command(
            ROOT / "bin/pel",
            "build",
            self.source,
            "run",
            "--isolate",
            "choose",
            "--obligations",
            report,
            "-o",
            self.program,
        )
        data = self.program.read_bytes()
        start = json.loads(report.read_bytes())["payload"]["offset"]
        entry, body = component.extract(data, "choose", True)
        front = entry - Adapter(count, False).length
        sites = [
            i
            for i in range(start, front, 4)
            if int.from_bytes(data[i : i + 4], "little") == 0x94000000 + (front - i) // 4
        ]
        self.assertTrue(sites)
        shape = ("choose", *map(str, sites), "--program", self.program, "--stack-words", str(count))
        self.selection = (self.source, "run", *shape, "--bin", BIN)
        self.image = self.work / "image.bin"
        self.command(*TOOL, "extract", *shape, "--out", self.image)
        self.assertEqual(self.image.read_bytes(), data[sites[0] : entry] + body)
        return sites, entry

    def test_direct(self):
        sites, _ = self.compile(
            """pub fn choose(n: usize) -> usize {
    if n == 0 { return 0; }
    if 256 < n { return 0; }
    return n * 7 + 7;
}
pub fn run(args: &[u8]) -> usize with io { return choose(3); }
""",
            0,
        )
        self.assertEqual(len(sites), 1)
        self.assertEqual(subprocess.run([self.program], timeout=10).returncode, 28)
        self.command(*TOOL, "submit", *self.selection, "--out", self.work / "package")

    def test_ninth_word(self):
        sites, entry = self.compile(SOURCE, 1)
        self.assertEqual(len(sites), 2)
        for arg, expected in (("A", 11), ("B", 7)):
            self.assertEqual(subprocess.run([self.program, arg], timeout=10).returncode, expected)
        claim, package = self.work / "claim", self.work / "package"
        self.command(*TOOL, "claim", *self.selection, "--out", claim)
        self.command(*TOOL, "submit", *self.selection, "--out", package)
        image = self.image.read_bytes()
        self.assertEqual((package / "body.bin").read_bytes(), image)
        go = BIN / "pel-accept"
        pin = json.loads(self.command(go, "--identify", claim))["Claim"]
        receipts = []
        for reader in ((go,), (*PYTHON, HERE / "check/submission.py")):
            with subprocess.Popen(
                [*reader, "--serve", claim, pin], stdin=subprocess.PIPE, stdout=subprocess.PIPE
            ) as worker:
                self.assertEqual(json.loads(worker.stdout.readline())["Claim"], pin)

                def offer(data):
                    (package / "body.bin").write_bytes(data)
                    worker.stdin.write(json.dumps(request(package)).encode() + b"\n")
                    worker.stdin.flush()
                    return json.loads(worker.stdout.readline())

                accepted = offer(image)
                self.assertTrue(accepted["Result"]["Accepted"], accepted["Error"])
                self.assertEqual(accepted["Result"]["Predicate"], "invoked")
                self.assertEqual(accepted["Result"]["Bytes"], len(image))
                receipts.append(accepted["Result"])
                for at in (*sites, entry - 4, entry):
                    changed = bytearray(image)
                    changed[at - sites[0]] ^= 1
                    refused = offer(changed)
                    self.assertFalse(refused["Result"]["Accepted"])
                    self.assertIn("image", refused["Error"])
                self.assertEqual(offer(image)["Result"], accepted["Result"])
                worker.stdin.close()
                self.assertEqual(worker.wait(timeout=15), 0)
        self.assertEqual(*receipts)
        for clause in ("result <= a", "result == value"):
            with self.subTest(clause=clause):
                self.source.write_text(SOURCE.replace("result == a", clause))
                out = self.work / "refused"
                result = subprocess.run(
                    [*TOOL, "submit", *self.selection, "--out", out], capture_output=True, timeout=180
                )
                self.assertNotEqual(result.returncode, 0)
                if clause == "result <= a":
                    self.assertIn(b"one scalar result", result.stderr)
                self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
