import json
from pathlib import Path
from struct import pack
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linked_names import elf
from author.entered import prefix
from verify import Rejected


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
TAG = """spec fn accepted(x: usize) -> bool { x == 7 }
fn eligible(c: usize) -> bool stack 0 ensures result == accepted(c);
"""
DECISION = [0xF1001C3F, 0x54000040, 0xD65F03C0, 0xD65F03C0, 0xD65F03C0]


class GuardedEntry(unittest.TestCase):
    def invoke(self, *args, status=0):
        result = subprocess.run([PEL, *args, "--json"], capture_output=True, timeout=60)
        self.assertEqual(result.returncode, status, (args, result.stderr[-700:], result.stdout[-700:]))
        return json.loads(result.stdout)

    def decision(self, words, declaration, offset, entry, wrong):
        with tempfile.TemporaryDirectory() as work:
            base = Path(work)
            contract, program = base / "decision.peli", base / "program"
            site, proof = base / "at.json", base / "proof"
            contract.write_text(declaration)
            program.write_bytes(elf([("parse", pack(f"<{len(words)}I", *words))]))
            args = (contract, "--program", program, "--from-entry")
            row, = self.invoke("sites", *args, "--expressions")["proposals"]
            self.assertEqual(row["offset"], offset)
            self.assertEqual(row["entry"], entry)
            site.write_text(json.dumps(row))
            checked = self.invoke("check", *args, "--site", site, "--out", proof)
            replay = self.invoke("verify", proof, *args, "--site", site)
            self.assertEqual(replay["entry_status"], "proved")
            self.assertEqual(replay["receipt"], checked["component"]["receipt"])
            self.assertEqual(replay["receipt"]["Predicate"], "entered")
            self.assertEqual(replay["receipt"]["Linked"], row["program"])
            site.write_text(json.dumps(dict(row, entry=entry | wrong)))
            rejected = self.invoke("verify", proof, *args, "--site", site, status=1)
            self.assertFalse(rejected["accepted"])
            self.assertEqual(rejected["entry_status"], "open")

    def test_checked_read_after_frame_allocation(self):
        body = [
            0xD10043FF, 0xA9007BFD, 0x910003FD, 0xEB01005F, 0x540000A3, 0xD2800040,
            0xA9407BFD, 0x910043FF, 0xD65F03C0, 0x38626801, 0xF100243F, 0x540000E1,
            0xAA0003E1, 0xD2800020, 0x97FFFFB9, 0xA9407BFD, 0x910043FF, 0xD65F03C0,
            0xF100B03F, 0x54FFFF20, 0xF100EC3F, 0x54FFFEE0, 0xD2800060, 0xA9407BFD,
            0x910043FF, 0xD65F03C0,
        ]
        declaration = """spec fn accepts(x: usize) -> bool { x == 44 || x == 59 || x == 9 }
fn delimiter(c: usize) -> bool stack 0 ensures result == accepts(c);
"""
        read = {"read": "u8", "base": 0, "length": 1, "index": 2}
        entry = {"inputs": [read], "frame": 16, "check": 12, "outside": 20}
        self.decision(body, declaration, 40, entry, {"frame": 0})

    def test_checked_read_falls_through_after_register_move(self):
        setup = [0xAA0503E3, 0xEB01009F, 0x540000C2, 0x38646861]
        read = {"read": "u8", "base": 5, "length": 1, "index": 4}
        entry = {"inputs": [read], "frame": 0, "check": 4, "outside": 32}
        self.decision(setup + DECISION, TAG, 16, entry, {"inputs": [read | {"base": 3}]})

    def test_indexed_read_conditions_use_element_width(self):
        with tempfile.TemporaryDirectory() as work:
            contract, program = Path(work) / "decision.peli", Path(work) / "program"
            contract.write_text(TAG)
            for width, load in ((1, 0x38646861), (2, 0x78647861), (4, 0xB8647861), (8, 0xF8647861)):
                with self.subTest(width=width):
                    words = [0xAA0503E3, 0xEB01009F, 0x540000C2, load] + DECISION
                    program.write_bytes(elf([("parse", pack(f"<{len(words)}I", *words))]))
                    text = subprocess.check_output(
                        [PEL, "sites", contract, "--program", program, "--from-entry", "--expressions"],
                        text=True, timeout=60)
                    scale = "" if width == 1 else f" * {width}"
                    kind = "u8" if width == 1 else f"little-endian u{width * 8}"
                    self.assertIn(f"{kind} at x5 + x4{scale} when x4 < x1", text)
                    self.assertIn(f"x1{scale} bytes of ordinary readable memory at x5", text)

    def test_argument_guard_at_entry(self):
        entry = {"inputs": [1], "frame": 0, "equals": {"x2": 5}}
        guard = [0xF100145F, 0x540000A1]
        self.decision(guard + DECISION, TAG, 8, entry, {"equals": {"x2": 6}})

    def test_frameless_setup_needs_a_guard_and_cannot_spill_or_change_the_link(self):
        guard = [0xF100145F, 0x540000A1]
        for setup in ([0xAA0303E4], [0xA9007BFD] + guard, [0xAA0503FE] + guard, [0xD10003FF] + guard):
            with self.subTest(setup=setup), self.assertRaises(Rejected):
                data = pack(f"<{len(setup)}I", *setup)
                prefix(SimpleNamespace(image=data, offset=len(data)))


if __name__ == "__main__":
    unittest.main()
