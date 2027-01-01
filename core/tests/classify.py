import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import linked
from verify import ROOT


EXAMPLE = ROOT / "examples/mailidx"
CLAIM = EXAMPLE / "classify.peli"


def records():
    names = b"MAIL RCPT DATA EHLO HELO QUIT RSET NOOP AUTH STARTTLS BDAT VRFY EXPN HELP ETRN ATRN BURL XCLIENT XFORWARD".split()
    for index, name in enumerate(names, 1):
        for variant in range(1 << len(name)):
            yield bytes(b + ((variant >> i) & 1) * 32 for i, b in enumerate(name)), index
    for v in range(256):
        word = bytes([v]) + b"aIl"
        yield word, int(v in b"Mm")
    for word in (b"", b"\0\0\0\0", b"\xff" * 4, b"a" * 255):
        yield word, 0


class Classification(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.work = Path(self.temp.name)
        self.exe = self.work / "mail"
        self.sites = self.work / "sites"
        self.pel("build", EXAMPLE, "-o", self.exe)

    def pel(self, *args, status=0):
        run = subprocess.run([ROOT / "bin/pel", *args], cwd=self.work, capture_output=True, timeout=240)
        self.assertEqual(run.returncode, status, (run.stderr[-1200:], run.stdout[-1200:]))
        return json.loads(run.stdout) if "--json" in args else run.stdout

    def test_order_and_unknown_keys(self):
        data, expected = bytearray(), bytearray()
        for i, (word, result) in enumerate(records()):
            reply = (199, 200, 299, 300, 400, 599, 600, 65535)[i % 8]
            data += bytes([len(word)]) + reply.to_bytes(2, "big") + word
            expected.append(result + (reply // 100 * 32 if 200 <= reply <= 599 else 0))
        other = self.work / "plain"
        self.pel("build", EXAMPLE, "--without-search", "-o", other)
        for program in (self.exe, other):
            for suffix in (b"", b"\x04\x00\xfaMai"):
                run = subprocess.run([program], input=data + suffix, capture_output=True, timeout=30)
                self.assertEqual(run.returncode != 0, bool(suffix))
                self.assertEqual(run.stdout, expected)
                if suffix:
                    self.assertIn(b"incomplete record", run.stderr)

    def test_strict_word_bound(self):
        spec = CLAIM.read_text().split("fn classify(")[0]
        word = self.work / "word.peli"
        word.write_text(spec + """fn classify(key: usize) -> usize
    stack 0
    requires key < 0x100000000
    ensures result == command(key);
""")
        self.pel("sites", word, "--program", self.exe, "--expressions", "--out", self.sites)
        mapping, = self.sites.glob("*.json")
        self.assertEqual(len(json.loads(mapping.read_bytes())["inputs"]), 1)
        proof = self.pel("check", word, "--program", self.exe, "--site", mapping, "--json")
        self.assertEqual(proof["component"]["receipt"]["Predicate"], "classified")

    def test_bind_lookup_to_code_and_data(self):
        self.pel("sites", CLAIM, "--program", self.exe, "--expressions", "--out", self.sites)
        mapping, = self.sites.glob("*.json")
        site = json.loads(mapping.read_bytes())
        table = site["lookup"]
        self.assertEqual(set(table), {"symbol", "bytes"})
        bundle = self.work / "bundle"
        flags = ("--program", self.exe, "--site", mapping, "--json")
        report = self.pel("check", CLAIM, *flags, "--out", bundle)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        receipt = report["component"]["receipt"]
        self.assertEqual(receipt["Predicate"], "classified")
        self.assertEqual(receipt["Regions"][1]["Symbol"], "@" + table["symbol"])
        self.assertEqual(self.pel("verify", bundle, CLAIM, *flags, "--python")["receipt"], receipt)
        wrong = self.work / "other.peli"
        wrong.write_text(CLAIM.read_text().replace('b"MAIL" { 1 }', 'b"MAIL" { 7 }'))
        self.assertFalse(self.pel("verify", bundle, wrong, *flags, status=1)["accepted"])
        binary = bytearray(self.exe.read_bytes())
        _, _, start = linked.data_location(bytes(binary), table["symbol"], table["bytes"])
        row = binary.index(b"MAIL\x01\0\0\0", start, start + table["bytes"])
        binary[row + 4] = 7
        self.exe.unlink()
        self.exe.write_bytes(binary)
        site["program"] = hashlib.sha256(binary).hexdigest()
        mapping.write_text(json.dumps(site))
        refusal = self.pel("verify", bundle, CLAIM, *flags, status=1)
        self.assertIn("image differs", refusal["reason"])
        attempt = self.work / "invalid"
        check = self.pel("check", CLAIM, *flags, "--out", attempt, status=1)
        reason = check["component"]["reason"]
        self.assertIn("table disagrees", reason)
        self.assertIn("MAIL", reason)
        self.assertIn("expected 1, got 7", reason)
        self.assertFalse(attempt.exists())


if __name__ == "__main__":
    unittest.main()
