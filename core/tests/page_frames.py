from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"

SOURCE = """fn ticket(mark: usize, n: usize) -> (usize, error) with io {
    let mut records: [u32] = pages(n)?;
    let mut table: [u16] = pages(65539)?;
    if records.len() != n || table.len() <= mark { return (0, 51); }
    return (17, 0);
}

pub fn dispatch(args: &[u8]) -> usize with io
    stack 16384
{
    let (value, code) = ticket(5, args.len());
    if code != 0 { return code; }
    return value;
}
"""


class PageFrames(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.source = self.work / "ticket.pel"
        self.proof = self.work / "proof"

    def build(self, name, source):
        self.source.write_text(source)
        program = self.work / name
        result = subprocess.run(
            [
                PEL,
                "build",
                self.source,
                "dispatch",
                "--system",
                "linux",
                "--locate",
                "ticket",
                "-o",
                program,
            ],
            text=True,
            capture_output=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return program

    def pages(self, program, action, *options, error=None):
        args = [action, self.proof] if action == "verify" else [action]
        result = subprocess.run(
            [
                PEL,
                *args,
                self.source,
                "dispatch",
                "--pages",
                "ticket",
                "--program",
                program,
                "--json",
                *options,
            ],
            text=True,
            capture_output=True,
        )
        self.assertEqual(result.returncode, 1 if error else 0, result.stdout + result.stderr)
        report = json.loads(result.stdout)
        self.assertEqual(report["scope"], "page-sites")
        self.assertIs(report["accepted"], error is None)
        if error:
            self.assertIn(error, report["reason"])
            return
        self.assertEqual(report["program_status"], "open")
        receipt = report["receipt"]
        self.assertIs(receipt["Accepted"], True)
        self.assertEqual(receipt["Predicate"], "mapped_sites")
        self.assertEqual(receipt["Symbol"], "ticket")
        self.assertEqual(receipt["Platform"], "linux-arm64")
        data = program.read_bytes()
        start = report["program"]["at"]
        image = data[start : start + receipt["Bytes"]]
        self.assertEqual(receipt["Linked"], sha256(data).hexdigest())
        self.assertEqual(receipt["Image"], sha256(image).hexdigest())
        return report, image

    def test_page_definition_covers_the_body(self):
        source = """fn ticket(n: usize, limit: usize) -> error with io stack 256 {
    let mut row: [u32] = pages(n)?;
    let mut text: [u8] = pages(limit)?;
    if row.len() < text.len() { return n; }
    return limit;
}

pub fn dispatch(args: &[u8]) -> usize with io stack 1024 {
    return ticket(args.len(), 9);
}
"""
        program = self.build("first", source)
        checked, body = self.pages(program, "check", "--definition", "--out", self.proof)
        replay, _ = self.pages(program, "verify", "--definition", "--python")
        self.assertEqual(checked["receipt"], replay["receipt"])
        self.assertEqual(replay["body_status"], "proved")
        self.assertEqual(replay["wrapper"], "proved")
        self.assertEqual(len(replay["layout"]["mappings"]), 2)
        end = checked["layout"]["wrapper"]
        self.assertLess(end, len(body))
        self.pages(program, "verify", error="rejected")

        changed = source.replace("return limit;", "return 17;")
        self.source.write_text(changed)
        self.pages(program, "verify", "--definition", error="rejected")
        other = self.build("second", changed)
        self.pages(other, "verify", "--definition", error="rejected")
        fresh, rebuilt = self.pages(other, "check", "--definition")
        self.assertEqual(body[:end], rebuilt[:end])
        self.assertNotEqual(body[end:], rebuilt[end:])
        self.assertNotEqual(checked["receipt"]["Claim"], fresh["receipt"]["Claim"])

        self.source.write_text(source)
        data = bytearray(program.read_bytes())
        data[checked["program"]["at"] + end] ^= 1
        edited = self.work / "edited"
        edited.write_bytes(data)
        self.pages(edited, "verify", "--definition", error="linked bytes differ")

    def test_page_body_uses_the_granted_range(self):
        source = """fn ticket(i: usize, n: usize) -> error with io stack 256 {
    let mut row: [u8] = pages(n)?;
    if i >= n { return 65; }
    let before = row[i];
    row[i] = 61;
    return before + 3;
}

pub fn dispatch(args: &[u8]) -> usize with io stack 1024 {
    return ticket(1, args.len());
}
"""
        program = self.build("indexed", source)
        checked, image = self.pages(program, "check", "--definition", "--out", self.proof)
        replay, _ = self.pages(program, "verify", "--definition", "--python")
        self.assertEqual(checked["receipt"], replay["receipt"])
        self.assertEqual(replay["wrapper"], "proved")
        self.assertEqual(replay["body_status"], "proved")
        self.assertEqual(replay["body_model"], "memory")
        self.assertEqual(
            replay["error_at"], [{"name": "row", "register": 1, "threshold": 1 << 63}]
        )
        wrapper = replay["layout"]["wrapper"]
        (row,) = replay["layout"]["mappings"]
        slot = row["slot"]
        saved = [
            offset
            for offset in range(wrapper, len(image), 4)
            if unpack_from("<I", image, offset)[0] & 0xFFFFFFE0
            == 0xF94003E0 | (slot // 8) << 10
        ]
        self.assertTrue(saved)
        for old, new in (("61", "62"), ("before + 3", "before + 4")):
            with self.subTest(source=new):
                self.source.write_text(source.replace(old, new))
                self.pages(program, "verify", "--definition", error="rejected")

        self.source.write_text(source)
        data = bytearray(program.read_bytes())
        data[checked["program"]["at"] + saved[0] + 1] ^= 4
        edited = self.work / "edited"
        edited.write_bytes(data)
        self.pages(edited, "verify", "--definition", error="linked bytes differ")
        self.pages(edited, "check", "--definition", error="saved page pointer")

    def test_fixed_page_write_and_read(self):
        source = """fn ticket(n: usize) -> error with io stack 256 {
    let mut row: [u8] = pages(1)?;
    if n >= 256 { return 9; }
    row[0] = n;
    return row[0];
}

pub fn dispatch(args: &[u8]) -> usize with io stack 1024 {
    return ticket(args.len());
}
"""
        program = self.build("fixed", source)
        checked, _ = self.pages(program, "check", "--definition")
        self.assertEqual(checked["body_model"], "memory")
        self.assertEqual(checked["error_at"], [])
        self.assertEqual(checked["layout"]["mappings"][0]["operand"], "literal")
        invalid = self.build("invalid", source.replace("row[0] = n", "row[1] = n"))
        self.pages(invalid, "check", "--definition", error="checked_")

    def test_zero_count_requires_a_guard(self):
        source = """fn ticket(n: usize) -> error with io stack 256 {
    let mut row: [u8] = pages(n)?;
    return row[0];
}

pub fn dispatch(args: &[u8]) -> usize with io stack 1024 {
    return ticket(0);
}
"""
        program = self.build("unguarded", source)
        self.pages(program, "check", "--definition", error="0 < r 0")

    def test_open_body_does_not_satisfy_a_definition(self):
        source = SOURCE.replace("-> (usize, error)", "-> error").replace(
            "return (0, 51)", "return 51"
        ).replace("return (17, 0)", "return table[0]").replace(
            "let (value, code) = ticket", "let code = ticket"
        ).replace("return value;", "return 0;")
        program = self.build("memory", source)
        checked, _ = self.pages(program, "check", "--out", self.proof)
        self.assertEqual(checked["body_status"], "open")
        self.pages(program, "verify", "--definition", error="needs a memory proof")
        self.pages(program, "check", "--definition", error="needs a memory proof")

    def test_linked_page_pairs(self):
        program = self.build("first", SOURCE)
        checked, body = self.pages(program, "check", "--out", self.proof)
        self.assertEqual(body, (self.proof / "body.bin").read_bytes())
        replay, _ = self.pages(program, "verify", "--python")
        self.assertIs(replay["python"], True)
        self.assertEqual(checked["receipt"], replay["receipt"])
        self.assertEqual(checked["wrapper"], "conditional")
        self.assertEqual(checked["body_status"], "open")
        self.assertEqual(checked["error_at"], [{"name": "records", "register": 1, "threshold": 1 << 61}])
        self.assertEqual(replay["error_at"], checked["error_at"])
        layout = checked["layout"]
        first, second = layout["mappings"]
        self.assertTrue(layout["value"])
        self.assertEqual((first["width"], first["operand"], first["count"]), (4, "stack", 32))
        self.assertEqual(
            (second["width"], second["operand"], second["count"]), (2, "literal", 65539)
        )
        self.assertEqual(second["failure"] + 8, first["cleanup"])

        def word(pc):
            return unpack_from("<I", body, pc)[0]

        for row in (first, second):
            self.assertEqual(body[row["load"] : row["start"]], body[row["cleanup"] : row["empty"]])
            self.assertEqual(unpack_from("<II", body, row["failure"]), (0xF90007E7, 0xF9000BFF))
            for pc in (row["start"] + 12, row["store"] - 4):
                self.assertEqual(pc + 4 * ((word(pc) >> 5) & 0x7FFFF), row["failure"])
        end = layout["wrapper"]
        (call,) = [pc for pc in range(0, end, 4) if word(pc) & 0xFC000000 == 0x94000000]
        self.assertEqual(call + 4 * (word(call) & 0x3FFFFFF), end)
        self.assertLess(end, len(body))

        for old, new in (("pages(n)", "pages(mark)"), ("65539", "65538"), ("u16", "u32")):
            with self.subTest(source=new):
                self.source.write_text(SOURCE.replace(old, new))
                self.pages(program, "verify", error="differs from this source")
        self.source.write_text(SOURCE)
        edited = self.work / "edited"
        for pc in (first["store"], second["cleanup"], second["failure"], call, end - 4):
            with self.subTest(offset=pc):
                data = bytearray(program.read_bytes())
                data[checked["program"]["at"] + pc] ^= 1
                edited.write_bytes(data)
                self.pages(edited, "verify", error="differs from this source")

        other = self.build("second", SOURCE.replace("17, 0", "19, 0"))
        self.pages(other, "verify", error="linked bytes differ")
        fresh, changed = self.pages(other, "check")
        self.assertEqual(body[:end], changed[:end])
        self.assertNotEqual(body[end:], changed[end:])
        self.assertEqual(checked["receipt"]["Claim"], fresh["receipt"]["Claim"])
        self.assertNotEqual(checked["receipt"]["Image"], fresh["receipt"]["Image"])


if __name__ == "__main__":
    unittest.main()
