import contextlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.transfer import Calls, Frame
from check.submission import request
from verify import HERE, ROOT, Prover, Rejected, Worker, basis


PYTHON = (sys.executable, "-IB")
AUTHOR = (*PYTHON, HERE / "author/transfer.py")
READERS = ((ROOT / "target/release/pel-accept",), (*PYTHON, HERE / "check/submission.py"))
PEL = ROOT / "bin/pel"


class Transfers(unittest.TestCase):
    def test_selection(self):
        for count, keep, entry, sites in (
            (0, True, 128, []),
            (0, False, 128, [4]),
            (5, False, 128, [4]),
            (13, True, 256, [4]),
            (0, True, 128, [-4]),
            (1, True, 128, [4, 4]),
            (1, True, 128, [12, 8]),
            (1, True, 128, [8, 14]),
            (1, True, 128, [92]),
            (1, True, 1 << 20, [0]),
        ):
            with (
                self.subTest(count=count, keep=keep, entry=entry, sites=sites),
                self.assertRaises(Rejected),
            ):
                Calls(Frame(count, keep), entry, sites).check()

    def test_frame_proofs(self):
        with (
            tempfile.TemporaryDirectory() as folder,
            contextlib.closing(Worker(ROOT / "target/release/pel-prover", "--worker")) as worker,
        ):
            prover = Prover(worker, Path(folder))
            model = basis(prover, ROOT / "prover/theories")
            rules, _ = prover.build("transfer", model, [(HERE / "proof/transfer.thy").read_bytes()])
            layouts = [Frame(n, True) for n in range(13)] + [Frame(n, False) for n in range(1, 5)]
            for frame in layouts:
                with self.subTest(frame=frame):
                    calls = Calls(frame, 256, [4, 32])
                    calls.check()
                    self.assertEqual(frame.room % 16, 0)
                    self.assertEqual(calls.entry - calls.resume, 16 if frame.keep else 12)
                    self.assertEqual(calls.front + frame.resume, calls.resume)
                    prover.build("frame", [*model, rules], [frame.proof().encode()], "through_frame")

    def command(self, *cmd, failure=False):
        result = subprocess.run(cmd, capture_output=True, timeout=180)
        self.assertEqual(result.returncode == 0, not failure, result.stderr)
        return result.stdout

    def check_bytes(self, reader, claim, pin, package, image, frame):
        with subprocess.Popen(
            [*reader, "--serve", claim, pin], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        ) as worker:
            self.assertEqual(json.loads(worker.stdout.readline())["Claim"], pin)

            def offer(raw):
                (package / "body.bin").write_bytes(raw)
                worker.stdin.write(json.dumps(request(package)).encode() + b"\n")
                worker.stdin.flush()
                return json.loads(worker.stdout.readline())

            try:
                accepted = offer(image)
                self.assertTrue(accepted["Result"]["Accepted"], accepted["Error"])
                for offset, mask in ((0, 1), (-frame.length, 0x4000), (-frame.length + 8, 1), (-16, 1)):
                    modified = bytearray(image)
                    at = offset % len(image)
                    word = int.from_bytes(image[at : at + 4], "little")
                    modified[at : at + 4] = (word ^ mask).to_bytes(4, "little")
                    result = offer(modified)
                    self.assertFalse(result["Result"]["Accepted"])
                    self.assertIn("image", result["Error"])
                self.assertEqual(offer(image)["Result"], accepted["Result"])
            finally:
                worker.stdin.close()
                (package / "body.bin").write_bytes(image)
            self.assertEqual(worker.wait(timeout=15), 0)
            return accepted["Result"]

    def test_ninth_word(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            self.skipTest("native AArch64 required")
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        work = Path(folder.name)
        source = work / "caller.pel"
        source.write_text(
            """pub fn last(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize,
        g: usize, h: usize, value: usize) -> usize ensures result == value { return value; }
pub fn run(args: &[u8]) -> usize with io stack 16 { return last(1, 2, 3, 4, 5, 6, 7, 8, 9); }
"""
        )
        program, proof, report = work / "app", work / "proof", work / "open.json"
        self.command(
            PEL, "build", source, "run", "--isolate", "last", "--obligations", report, "-o", program
        )
        self.assertEqual(subprocess.run([program], timeout=10).returncode, 9)
        self.command(PEL, "check", source, "last", "--out", proof)
        prior = json.loads(
            self.command(PEL, "verify", proof, source, "last", "--program", program, "--json")
        )
        self.assertTrue(prior["accepted"])
        entry = prior["program"]["at"]
        frame = Frame(1, False)
        front = entry - frame.length
        start = json.loads(report.read_bytes())["payload"]["offset"]
        data = program.read_bytes()
        sites = [
            i
            for i in range(start, front, 4)
            if int.from_bytes(data[i : i + 4], "little") == 0x94000000 + (front - i) // 4
        ]
        self.assertEqual(len(sites), 1)
        shape = ("--entry", str(entry), "--stack-words", "1", str(sites[0]))
        image = work / "image"
        select = ("--program", program, "--symbol", "last", "--body", proof / "body.bin")
        shifted = ("--entry", str(entry + 4), *shape[2:])
        self.command(*AUTHOR, "extract", *shifted, *select, "--out", image, failure=True)
        self.assertFalse(image.exists())
        self.command(*AUTHOR, "extract", *shape, *select, "--out", image)
        self.assertEqual(image.read_bytes(), data[sites[0] : entry])
        claim, package = work / "claim", work / "package"
        signature = (*shape, "--reference", proof / "reference.thy")
        self.command(*AUTHOR, "claim", *signature, "--reference-id", "0" * 64, "--out", claim, failure=True)
        self.assertFalse(claim.exists())
        self.command(
            *AUTHOR, "claim", *signature, "--reference-id", prior["receipt"]["Reference"], "--out", claim
        )
        pin = json.loads(self.command(*READERS[0], "--identify", claim))["Claim"]
        stale = work / "stale"
        old = image.read_bytes()
        stale.write_bytes(bytes([old[0] ^ 1]) + old[1:])
        bad = subprocess.run(
            [*AUTHOR, "submit", *shape, "--image", stale, "--out", package],
            capture_output=True,
            text=True,
            timeout=180,
        )
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn(f"a direct BL at byte {sites[0]} to byte {front}", bad.stderr)
        self.assertFalse(package.exists())
        self.command(*AUTHOR, "submit", *signature, "--image", image, "--out", package)
        self.assertEqual((package / "body.bin").read_bytes(), image.read_bytes())
        receipts = [
            self.check_bytes(reader, claim, pin, package, image.read_bytes(), frame) for reader in READERS
        ]
        self.assertEqual(*receipts)


if __name__ == "__main__":
    unittest.main()
