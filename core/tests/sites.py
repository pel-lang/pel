import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover import FIRST, LEAF
from linked_names import DOTTED, TEXT, elf
import component
from author.window import Site
from pel import declaration_hint, linked_site, parser, site_mappings
from verify import ROOT, Rejected


POP = bytes.fromhex("2300c0da6310c0dac300038b280400d12100088a63040091")
BITS = """fn pop(marks: usize, start: usize) -> (usize, usize)
    stack 0
    requires marks != 0, start <= 18446744073709551551
    ensures result.0 == start + marks.trailing_zeros() + 1,
            result.1 == (marks & (marks - 1));
"""
STEP = bytes.fromhex("820000cb42fc41d30200028b657862f8bf000aeb8490829a0084829a")
UPPER = """fn upper(data: &[u64], lo: usize, hi: usize, key: usize) -> (usize, usize)
    stack 0
    requires lo < hi, hi <= data.len()
    ensures data[lo + (hi - lo) / 2] <= key ==> result.0 == lo + (hi - lo) / 2 + 1 && result.1 == hi,
            data[lo + (hi - lo) / 2] > key ==> result.0 == lo && result.1 == lo + (hi - lo) / 2;
"""
REFERENCE = """fn distance(a: usize, b: usize) -> usize
    stack 0
    ensures a >= b ==> result == a - b, a < b ==> result == b - a;
"""
NOP = bytes.fromhex("1f2003d5")
RET = bytes.fromhex("c0035fd6")


def pin(program):
    return hashlib.sha256(program).hexdigest()


class InstructionRange(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.claim = self.work / "upper.peli"
        self.claim.write_text(UPPER)
        self.program = self.work / "sample program"
        self.site = self.work / "input.json"
        self.package = self.work / "certificate"
        self.prefix = NOP * 140
        self.blob = elf([(DOTTED, self.prefix + STEP + RET)])
        self.program.write_bytes(self.blob)
        self.entry = dict(program=pin(self.blob), symbol=DOTTED, bytes=len(STEP),
                          offset=len(self.prefix), inputs=[3, 6, 0, 4, 10], output=[0, 4])
        self.select()

    def select(self, **changes):
        self.site.write_text(json.dumps(self.entry | changes))

    def pel(self, *args, status=0):
        run = subprocess.run([ROOT / "bin/pel", *args, "--program", self.program, "--json"],
                             cwd=self.work, capture_output=True, timeout=240)
        self.assertEqual(run.returncode, status, (run.stderr[-1000:], run.stdout[-1000:]))
        if status == 2:
            return run.stderr.decode()
        return json.loads(run.stdout)

    def test_untrusted_declaration_only_supplies_a_location(self):
        self.package.mkdir()
        path = self.package / "contract.peli"
        local = UPPER.encode()
        self.assertEqual(declaration_hint(self.package, local), "")
        changed = UPPER.replace("== hi,", "== private_text,")
        path.write_text(changed)
        hint = declaration_hint(self.package, local)
        self.assertIn("untrusted contract.peli near line 4", hint)
        self.assertIn("ensures", hint)
        self.assertNotIn("private_text", hint)
        self.assertIn("lines 4 to 5", declaration_hint(self.package, local.replace(b"== lo", b"== (lo)")))
        path.write_bytes(b"pub " + local)
        self.assertIn("line 1, column 1", declaration_hint(self.package, local))
        for contents in [b"", b"\xff", b"fn \x1b[31m;", b"fn " + b"x" * 20000 + b";",
                         local.replace(b"== ", b"==    ")]:
            path.write_bytes(contents)
            self.assertEqual(declaration_hint(self.package, local), "")
        path.unlink()
        other = self.work / "other"
        other.write_text(changed)
        path.symlink_to(other)
        self.assertEqual(declaration_hint(self.package, local), "")
        path.unlink()
        os.mkfifo(path)
        self.assertEqual(declaration_hint(self.package, local), "")
        path.unlink()
        path.write_text(changed)
        (self.package / "0").symlink_to(self.package)
        self.assertEqual(declaration_hint(self.package, local, 0), "")

    def test_reject_ambiguous_or_invalid_site(self):
        claim = component.declared(UPPER.encode())
        for changes in [dict(output=[0, False]), dict(output=[0, 16]), dict(output=[0, 0]), dict(output=4), dict(inputs=[0, 1, 2, 3, 3]),
                        dict(inputs=[3, 6, 0, 4]), dict(inputs=[0, 1, 2, 3, 31]),
                        dict(bytes=0), dict(bytes=7), dict(offset=1), dict(offset=-4),
                        dict(offset=8192), dict(program=pin(STEP)), dict(symbol="lower"),
                        dict(extra=False)]:
            with self.subTest(changes=changes), self.assertRaises(Rejected):
                Site.select(self.blob, claim, json.dumps(self.entry | changes).encode())
        duplicate = json.dumps(self.entry).replace("{", '{"output": [0, 4],')
        with self.assertRaises(Rejected):
            Site.select(self.blob, claim, duplicate.encode())

    def test_site_list_requires_one_unambiguous_selection(self):
        file = self.work / "chosen sites.json"
        flags = ("--site-list", file)
        row = json.dumps(self.entry)
        for text in ("", row, "[]", "[[]]", "[null]", "[" + row.replace("{", '{"offset": 4,') + "]",
                     json.dumps([self.entry] * 33), "[" * 2000 + "]" * 2000):
            with self.subTest(text=text[:60]), self.assertRaises(Rejected):
                site_mappings(text.encode())
        check = ("check", self.claim, *flags, "--out", self.package)
        file.write_bytes(b" " * (128 * 1024 + 1))
        self.assertIn("at most", self.pel(*check, status=1)["component"]["reason"])
        self.assertIn("--site-list", self.pel(*check, "--site", self.site, status=2))
        self.assertIn("single", self.pel(*check, *flags, status=2))
        file.write_text(json.dumps([self.entry, self.entry]))
        self.assertIn("distinct", self.pel(*check, status=1)["component"]["reason"])
        file.write_text(json.dumps([self.entry | dict(program=pin(STEP))]))
        self.assertIn("different executable", self.pel(*check, status=1)["component"]["reason"])
        self.assertFalse(self.package.exists())

    def test_check_source_equations_at_their_linked_ranges(self):
        (self.work / "main.pel").write_text("""use io: read_all, write_all;
use frames: batches;

fn main() -> error with io {
    let data = read_all(0)?;
    if data.len() > 500000 { return 22; }
    let mut n = local_array[u8](8);
    n[0: le u64] = batches(data.len());
    write_all(1, n)?;
    return 0;
}
""")
        source = self.work / "frames.pel"
        source.write_text("""fn batches(size: usize) -> usize
    requires size <= 500000
{
    return (size + 127) / 128;
}
""")
        subprocess.run([ROOT / "bin/pel", "build", self.work, "-o", self.program], check=True, timeout=30)
        for n in (0, 1, 128, 129, 500000):
            run = subprocess.run([self.program], input=b"a" * n, capture_output=True, check=True, timeout=5)
            self.assertEqual(int.from_bytes(run.stdout, "little"), (n + 127) // 128)
        command = ("check", self.work, "frames.batches", "--expressions")
        report = self.pel(*command, "--out", self.package)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["scope"], "linked-site")
        self.assertEqual(report["function_status"], "open")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["site"]["program"], pin(self.program.read_bytes()))
        self.assertLess(report["site"]["bytes"], report["component"]["receipt"]["Bytes"])
        self.claim.write_text("""fn pel_local_batches(size: usize) -> usize
    stack 0
    requires size <= 500000
    ensures size + 127 <= 18446744073709551615,
        result == (size + 127) / 128;
""")
        self.site.write_text(json.dumps(report["site"]))
        replay = ("verify", self.package, self.claim, "--site", self.site)
        self.assertTrue(self.pel(*replay, "--python")["accepted"])
        self.claim.write_text(self.claim.read_text().replace("18446744073709551615", "500000"))
        self.assertFalse(self.pel(*replay, status=1)["accepted"])
        wrong = self.work / "other"
        source.write_text(source.read_text().replace(" + 127", " + 64"))
        denied = self.pel(*command, "--out", wrong, status=1)
        self.assertIn("different executable", denied["component"]["reason"])
        self.assertFalse(wrong.exists())
        source.write_text(source.read_text().replace(" + 64", " + 127"))
        args = parser().parse_args([*map(str, command), "--out", str(wrong), "--json"])

        def edit(*args):
            source.write_text(source.read_text().replace(" + 127", " + 31"))
            return dict(accepted=True)

        with patch("author.linked.check", side_effect=edit), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(linked_site(args), 1)
        refused = json.loads(out.getvalue())["component"]
        self.assertIn("inputs changed", refused["reason"])
        self.assertFalse(refused["accepted"])
        self.assertFalse(wrong.exists())

    def test_matching_an_equation_keeps_every_other_obligation(self):
        self.program.write_bytes(elf([(DOTTED, POP + RET)]))
        self.claim.write_text(BITS.replace("ensures", "ensures start == 0,"))
        out = self.work / "proposed"
        result = self.pel("sites", self.claim, "--expressions", "--out", out)
        self.assertTrue(result["proposals"])
        denied = self.pel("check", self.claim, "--site", out / "0.json", "--out", self.package, status=1)
        self.assertFalse(denied["component"]["accepted"])
        self.assertNotIn("receipt", denied["component"])
        self.assertFalse(self.package.exists())

    def test_changed_list_cancels_publication(self):
        file = self.work / "sites.json"
        file.write_text(json.dumps([self.entry]))
        args = parser().parse_args(["check", str(self.claim), "--site-list", str(file), "--program",
                                    str(self.program), "--out", str(self.package), "--json"])

        def edit(*args):
            file.write_text(file.read_text() + "\n")
            return dict(accepted=True)

        with patch("author.linked.check", side_effect=edit), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(linked_site(args), 1)
        self.assertIn("inputs changed", json.loads(out.getvalue())["component"]["reason"])
        self.assertFalse(self.package.exists())

    def test_bind_selected_instructions_to_the_local_contract(self):
        flags = ("--site", self.site)
        report = self.pel("check", self.claim, *flags, "--out", self.package)
        r = report["component"]["receipt"]
        self.assertEqual(report["scope"], "linked-site")
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["site"], self.entry)
        self.assertEqual(r["Symbol"], DOTTED)
        self.assertEqual(r["Image"], pin(self.prefix + STEP + RET))
        self.assertEqual(r["Linked"], pin(self.blob))
        self.assertEqual(r["Predicate"], "sliced")
        self.assertEqual((self.package / "site.json").read_bytes(), self.site.read_bytes())
        verify = ("verify", self.package, self.claim, *flags)
        for name in ("policy.thy", "contract.peli", "site.json", "program"):
            (self.package / name).unlink()
        answer = self.pel(*verify, "--python")
        self.assertEqual(answer["receipt"], r)
        self.assertTrue(answer["python"])
        for change in [dict(output=[4, 0]), dict(offset=len(self.prefix) - 4), dict(inputs=[3, 6, 4, 0, 10])]:
            self.select(**change)
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
        self.select()
        self.claim.write_text(UPPER.replace("== hi,", "== lo,"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        self.claim.write_text(UPPER)
        for offset in (TEXT, TEXT + len(self.prefix)):
            changed = bytearray(self.blob)
            changed[offset] ^= 1
            self.program.write_bytes(changed)
            self.select(program=pin(changed))
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
        self.program.write_bytes(self.blob)
        self.select()
        package = self.package / "submission"
        part = sorted(package.glob("*.holproof"))[-1]
        part.write_bytes(part.read_bytes()[:-1])
        self.assertFalse(self.pel(*verify, status=1)["accepted"])

    def test_prove_a_mask_update_with_an_overwritten_input(self):
        code = elf([(DOTTED, NOP + POP + RET)])
        self.program.write_bytes(code)
        self.claim.write_text(BITS)
        self.select(program=pin(code), bytes=len(POP), offset=4, inputs=[1, 6], output=[3, 1])
        result = self.pel("sites", self.claim, "--expressions")
        self.assertEqual(result["proposals"], [json.loads(self.site.read_bytes())])
        self.assertNotIn("receipt", result)
        flags = ("--site", self.site)
        report = self.pel("check", self.claim, *flags, "--out", self.package)
        receipt = report["component"]["receipt"]
        self.assertEqual(receipt["Linked"], pin(code))
        verify = ("verify", self.package, self.claim, *flags)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], receipt)
        for changed in [BITS.replace("trailing_zeros", "leading_zeros"),
                        BITS.replace("marks != 0, ", ""),
                        BITS.replace("51551", "51552")]:
            self.claim.write_text(changed)
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
            failed = self.work / "unexpected"
            report = self.pel("check", self.claim, *flags, "--out", failed, status=1)
            self.assertFalse(report["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_checked_range_excludes_a_conditional_exit(self):
        claim = """fn first(data: &[u8]) -> usize
    stack 0
    requires data.len() >= 8
    ensures result == data.read_u32_le(0);
"""
        def program(branch):
            part = bytes.fromhex("3f2000f1" + branch + "000040b9")
            image = elf([(DOTTED, NOP + part + RET + RET)])
            self.program.write_bytes(image)
            self.select(program=pin(image), bytes=len(part), offset=4, inputs=[0, 1], output=0)

        self.claim.write_text(claim)
        flags = ("--site", self.site)
        for branch in ("63000054", "c3ffff54"):
            program(branch)
            package = self.work / branch
            checked = self.pel("check", self.claim, *flags, "--out", package)
            self.assertEqual(checked["entry_status"], "assumed")
            self.assertEqual(checked["program_status"], "open")
            verify = ("verify", package, self.claim, *flags)
            self.assertEqual(self.pel(*verify, "--python")["receipt"], checked["component"]["receipt"])
            self.claim.write_text(claim.replace(">= 8", ">= 4"))
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
            failed = self.pel("check", self.claim, *flags, "--out", self.package, status=1)
            self.assertIn("branch at byte 4", failed["component"]["reason"])
            self.assertFalse(self.package.exists())
            self.claim.write_text(claim)
            program("62000054")
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
        for branch in ("62000054", "03000014", "6e000054", "43000054"):
            program(branch)
            failed = self.pel("check", self.claim, *flags, "--out", self.package, status=1)
            self.assertFalse(failed["component"]["accepted"])
            self.assertFalse(self.package.exists())

    def test_decision_records_the_successor_instruction(self):
        claim = """fn small(n: usize) -> bool
    stack 0
    ensures result == (n < 7);
"""
        self.claim.write_text(claim)
        program = elf([(DOTTED, NOP + bytes.fromhex("7f1c00f1 43000054") + RET + RET)])
        self.program.write_bytes(program)
        fields = dict(program=pin(program), offset=4, bytes=8, inputs=[3])
        self.select(**fields, output={"true": 16, "false": 12})
        flags = ("--site", self.site)
        report = self.pel("check", self.claim, *flags, "--out", self.package)
        self.assertEqual((report["entry_status"], report["program_status"]), ("assumed", "open"))
        verify = ("verify", self.package, self.claim, *flags)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], report["component"]["receipt"])
        self.select(**fields, output={"true": 12, "false": 16})
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        failed = self.work / "inverted"
        report = self.pel("check", self.claim, *flags, "--out", failed, status=1)
        self.assertFalse(report["component"]["accepted"])
        self.assertFalse(failed.exists())
        self.select(**fields, output={"true": 16, "false": 12})
        self.claim.write_text(claim.replace("< 7", "< 8"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        self.claim.write_text(claim)
        for jump in ("04000014", "0e000054", "ffffff17"):
            image = elf([(DOTTED, NOP + bytes.fromhex("7f1c00f1" + jump) + RET + RET)])
            self.program.write_bytes(image)
            self.select(program=pin(image), offset=4, bytes=8, inputs=[3], output={"true": 16, "false": 12})
            report = self.pel("check", self.claim, *flags, "--out", failed, status=1)
            self.assertFalse(report["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_decision_stops_before_an_interior_exit(self):
        self.claim.write_text("""spec fn reserved(w: usize) -> bool { w == 32 || w == 11 || w == 12 }

fn selected(word: usize) -> bool
    stack 0
    ensures result == reserved(word);
""")
        block = bytes.fromhex("012c00d1 3f0400f1 68000054 f35341a9 ffffffff 1f8000f1 a0ffff54")

        def select(code=block, target=16):
            program = elf([(DOTTED, NOP + code + RET)])
            self.program.write_bytes(program)
            self.select(program=pin(program), offset=4, bytes=len(code), inputs=[0], output={"true": target, "false": 32})

        select()
        flags = ("--site", self.site)
        report = self.pel("check", self.claim, *flags, "--out", self.package)
        policy = (self.package / "policy.thy").read_text()
        self.assertIn("reaches (cut_fetch (p + 4 + 12)", policy)
        self.assertIn("runs R W (Mach", policy)
        verify = ("verify", self.package, self.claim, *flags)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], report["component"]["receipt"])
        select(target=20)
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        for target in (4, 5, 36):
            select(target=target)
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
        for changed in (block[:8] + bytes.fromhex("48000054") + block[12:],
                        block[:-4] + bytes.fromhex("a1ffff54")):
            select(changed)
            failed = self.work / "invalid"
            report = self.pel("check", self.claim, *flags, "--out", failed, status=1)
            self.assertFalse(report["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_count_from_a_typed_register(self):
        block = bytes.fromhex("6002c03d bc0c014e 9c8f206e 9cbb206e 9cbb314e 853f010e")
        program = elf([(DOTTED, NOP + block + RET)])
        self.program.write_bytes(program)
        self.select(program=pin(program), offset=4, bytes=len(block), inputs=[5, 19, None], output=5)
        text = """spec fn hits(s: &[u8], x: u8, n: usize) -> usize {
    if n == 0 { 0 } else { hits(s, x, n - 1) + if s[n - 1] == x { 1 } else { 0 } }
}
fn count(key: u8, data: &[u8]) -> usize
    stack 0
    requires data.len() >= 16
    ensures result == hits(data, key, 16);
"""
        self.claim.write_text(text)
        chosen = self.pel("sites", self.claim, "--expressions")
        self.assertEqual(chosen["proposals"], [json.loads(self.site.read_bytes())])
        at = ("--site", self.site)
        report = self.pel("check", self.claim, *at, "--out", self.package)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        receipt = report["component"]["receipt"]
        self.assertEqual(receipt["Linked"], pin(program))
        verify = ("verify", self.package, self.claim, *at)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], receipt)
        for changed in (text.replace("== x", "> x"), text.replace(">= 16", ">= 15")):
            self.claim.write_text(changed)
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
            failed = self.work / "unexpected"
            report = self.pel("check", self.claim, *at, "--out", failed, status=1)
            self.assertFalse(report["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_packed_positions_in_the_record_reader(self):
        source = ROOT / "examples/records"
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", source, "-o", self.program],
                       cwd=self.work, check=True, timeout=120)
        sample = self.work / "records"
        for bit in (0, 1, 7, 8, 15, 16, 31, 32, 47, 48, 62, 63):
            sample.write_bytes(b"a" * bit + b"\n" + b"z" * (63 - bit))
            actual = subprocess.check_output([self.program, sample, "32"], cwd=self.work, timeout=10)
            sizes = [bit + 1] + ([63 - bit] if bit < 63 else [])
            expected = [len(sizes), sum(n > 32 for n in sizes), max(sizes), 0 if max(sizes) == sizes[0] else sizes[0]]
            self.assertEqual(actual.split(), [str(n).encode() for n in expected])
        text = (source / "marks.peli").read_text()
        self.claim.write_text(text)
        found = self.pel("sites", self.claim, "--expressions", "--out", self.work / "ranges")
        selected, = found["proposals"]
        self.assertIsNone(selected["inputs"][1])
        at = ("--site", self.work / "ranges/0.json")
        result = self.pel("check", self.claim, *at, "--out", self.package)
        self.assertEqual(result["entry_status"], "assumed")
        self.assertEqual(result["program_status"], "open")
        receipt = result["component"]["receipt"]
        self.assertEqual(receipt["Linked"], pin(self.program.read_bytes()))
        replay = ("verify", self.package, self.claim, *at)
        self.assertEqual(self.pel(*replay, "--python")["receipt"], receipt)
        self.claim.write_text(text.replace("== 10", "== 44"))
        self.assertFalse(self.pel(*replay, status=1)["accepted"])
        self.claim.write_text(text.replace(">= 64", ">= 63"))
        out = self.work / "short"
        refused = self.pel("check", self.claim, *at, "--out", out, status=1)
        self.assertFalse(refused["component"]["accepted"])
        self.assertFalse(out.exists())

    def test_check_a_complete_vector_loop(self):
        source = ROOT / "examples/location"
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", source, "-o", self.program],
                       cwd=self.work, check=True, timeout=120)
        sample = self.work / "text"
        for size in (0, 1, 63, 64, 65, 127, 128, 1025):
            data = (b"\n\r\x00ab\n" * 171)[:size]
            sample.write_bytes(data)
            actual = subprocess.check_output([self.program, "--index", sample], cwd=self.work, timeout=10)
            starts = [0, *(i + 1 for i, b in enumerate(data) if b == 10)]
            expected = b"LIX1\0\0\0\0" + b"".join(n.to_bytes(8, "little") for n in [size, *starts])
            self.assertEqual(actual, expected)
        text = (source / "reference/count.peli").read_text()
        self.claim.write_text(text)
        dest = self.work / "ranges"
        chosen = self.pel("sites", self.claim, "--expressions", "--out", dest)
        mapping, = chosen["proposals"]
        program = self.program.read_bytes()
        helper = "pel_local_make_index"
        owner = helper if helper in component.retained_names(program) else "pel_local_main"
        self.assertEqual(mapping["symbol"], owner)
        start, body = component.extract(program, owner, True)
        self.assertLessEqual(mapping["offset"] + mapping["bytes"], len(body))
        site = dest / "0.json"
        self.assertEqual(json.loads(site.read_bytes()), mapping)
        at = ("--site", site)
        report = self.pel("check", self.claim, *at, "--out", self.package)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        receipt = report["component"]["receipt"]
        self.assertEqual(receipt["Linked"], pin(program))
        self.assertEqual(receipt["Symbol"], owner)
        self.assertEqual(receipt["Image"], pin(body))
        self.assertEqual(report["component"]["program"]["at"], start)
        verify = ("verify", self.package, self.claim, *at)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], receipt)
        outputs = mapping["output"]
        site.write_text(json.dumps(mapping | dict(output=outputs[::-1])))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        site.write_text(json.dumps(mapping))
        for changed in (text.replace("1 + matches", "2 + matches"), text.replace("63 <=", "62 <=")):
            self.assertNotEqual(changed, text)
            self.claim.write_text(changed)
            self.assertFalse(self.pel(*verify, status=1)["accepted"])
            failed = self.work / "unexpected"
            report = self.pel("check", self.claim, *at, "--out", failed, status=1)
            self.assertFalse(report["component"]["accepted"])
            self.assertFalse(failed.exists())

    def test_vector_loop_in_a_retained_helper(self):
        source = ROOT / "examples/location"
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", source, "--keep-call", "main.make_index", "-o", self.program],
                       cwd=self.work, check=True, timeout=120)
        claim = source / "reference/count.peli"
        chosen = self.pel("sites", claim, "--expressions", "--out", self.work / "retained")
        mapping, = chosen["proposals"]
        self.assertEqual(mapping["symbol"], "pel_local_make_index")
        self.assertEqual(mapping["program"], pin(self.program.read_bytes()))

    def test_one_statement_covers_every_selected_copy(self):
        self.claim.write_text(BITS)
        image = elf([(DOTTED, POP + POP + NOP * 180 + POP + RET)])
        self.program.write_bytes(image)
        chosen = self.work / "copies.json"
        flags = ("--site-list", chosen)
        found = self.pel("sites", self.claim, "--expressions", *flags)
        entry, = json.loads(chosen.read_bytes())
        offsets = entry["offsets"]
        self.assertEqual(offsets, [0, 24, 768])
        self.assertNotIn("offset", entry)
        self.assertEqual(found["selected"], [0, 1, 2])
        checked = self.pel("check", self.claim, *flags, "--out", self.package)
        policy = (self.package / "policy.thy").read_text()
        self.assertEqual(policy.count("copy_at image "), len(offsets) + 1)
        for offset in offsets:
            self.assertIn(f"copy_at image {offset}", policy)
        verify = ("verify", self.package, self.claim)
        report = self.pel(*verify, *flags, "--python")
        self.assertEqual(report["receipt"], checked["component"]["receipt"])
        self.assertTrue(report["accepted"] and report["python"])
        self.assertEqual(report["site"], entry)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        self.site.write_text(json.dumps(entry | dict(offsets=offsets[:2])))
        self.assertFalse(self.pel(*verify, "--site", self.site, status=1)["accepted"])
        chosen.write_text(json.dumps([entry, found["proposals"][-1]]))
        self.assertIn("distinct", self.pel(*verify, *flags, status=1)["reason"])
        altered = elf([(DOTTED, POP + POP + NOP * 180 + NOP + POP[4:] + RET)])
        self.program.write_bytes(altered)
        self.site.write_text(json.dumps(entry | dict(program=pin(altered))))
        self.assertIn("identical", self.pel(*verify, "--site", self.site, status=1)["reason"])

    def test_repeated_positions_are_explicit_and_bounded(self):
        image = elf([(DOTTED, STEP * 33 + RET)])
        claim = component.declared(self.claim.read_bytes())
        step = len(STEP)
        valid = list(range(0, 32 * step, step))
        row = self.entry | dict(program=pin(image), offsets=valid)
        del row["offset"]

        def parse(**change):
            return Site.select(image, claim, json.dumps(row | change).encode())

        self.assertEqual(parse().offsets, tuple(valid))
        with self.assertRaises(Rejected):
            parse(offset=0)
        for offsets in (None, {}, 0, [1], [0, False], [0, step + 1], [step, 0], [0, 4],
                        [0, 0], [0, 33 * step], [*valid, 32 * step]):
            with self.subTest(offsets=offsets), self.assertRaises(Rejected):
                parse(offsets=offsets)
        extra = row | dict(offset=32 * step)
        del extra["offsets"]
        self.site.write_text(json.dumps([row, extra]))
        self.program.write_bytes(image)
        report = self.pel("check", self.claim, "--site-list", self.site, status=1)
        self.assertIn("at most 32", report["component"]["reason"])

    def test_second_read_uses_the_first_result(self):
        body = bytes.fromhex("bb7873f87c02028b7f031aeb9393939abb786bf87c01028b7f0319eb8b938b9a"
                             "9b7873f87c02018b7f031aeb9393939a9a786bf87b01018b5f0319eb6b938b9a")
        self.program.write_bytes(elf([(DOTTED, body + RET)]))
        example = ROOT / "examples/location"
        manual = self.pel("sites", example / "refine.peli", "--expressions")
        run = subprocess.run([ROOT / "bin/pel", "define", example / "reference/steps.pel", "--equations"],
                             cwd=self.work, capture_output=True, timeout=30)
        self.assertEqual(run.returncode, 0, run.stderr)
        declaration = run.stdout.decode()
        self.assertIn("left[a] > x ==> a < right.len()", declaration)
        self.assertIn("left[a] <= x && right[a + d] <= x ==> result.0", declaration)
        self.claim.write_text(declaration)
        sites = self.pel("sites", self.claim, "--expressions", "--out", self.work / "sites")
        self.assertEqual(sites["proposals"], manual["proposals"])
        direct, swapped = sites["proposals"]
        self.assertEqual(direct["inputs"], [5, None, 4, None, 19, 11, 26, 25, 2, 1])
        self.assertEqual(direct["output"], [19, 11])
        self.assertEqual(swapped["output"], [11, 19])
        self.assertEqual(direct["bytes"], len(body))
        flags = ("--site", self.work / "sites/0.json")
        receipt = self.pel("check", self.claim, *flags, "--out", self.package)["component"]["receipt"]
        verify = ("verify", self.package, self.claim, *flags)
        report = self.pel(*verify, "--python")
        self.assertTrue(report["python"])
        self.assertEqual(report["receipt"], receipt)
        self.assertEqual(report["entry_status"], "assumed")
        self.assertEqual(report["program_status"], "open")
        mapping = direct | dict(inputs=direct["inputs"][:-2] + [1, 2])
        self.site.write_text(json.dumps(mapping))
        self.assertFalse(self.pel("verify", self.package, self.claim, "--site", self.site, status=1)["accepted"])
        self.claim.write_text(declaration.replace("right[a + d] <= x", "right[a] <= x"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])

    def test_twelve_inputs_only_for_an_instruction_range(self):
        arguments = ", ".join(f"a{i}: usize" for i in range(12))
        rule = f"""fn add({arguments}) -> usize
    stack 0
    requires a10 <= 18446744073709551615 - a11
    ensures result == a10 + a11;
"""
        self.claim.write_text(rule)
        image = elf([(DOTTED, bytes.fromhex("93010f8b") + RET)])
        self.program.write_bytes(image)
        self.select(program=pin(image), offset=0, bytes=4, inputs=[*range(10), 12, 15], output=19, clobbers=[19])
        flags = ("--site", self.site)
        result = self.pel("check", self.claim, *flags, "--out", self.package)
        report = self.pel("verify", self.package, self.claim, *flags, "--python")
        self.assertTrue(report["python"])
        self.assertEqual(report["receipt"], result["component"]["receipt"])
        self.claim.write_text(rule.replace("a0: usize", "more: usize, a0: usize"))
        self.assertIn("twelve", self.pel("verify", self.package, self.claim, *flags, status=1)["reason"])

    def test_indexed_steps_prove_the_input_arithmetic(self):
        code = bytes.fromhex("bb7873f87c02028b7f031aeb9393939abb786bf87c01028b7f0319eb8b938b9a")
        self.program.write_bytes(elf([(DOTTED, code + RET)]))
        rule = """fn advance(keys: &[u64], a: usize, b: usize, x: usize, y: usize, delta: usize) -> (usize, usize)
    stack 0
    requires a < keys.len(), b < keys.len(),
             a <= 18446744073709551615 - delta,
             b <= 18446744073709551615 - delta
    ensures keys[a] <= x ==> result.0 == a + delta,
            keys[a] > x ==> result.0 == a,
            keys[b] <= y ==> result.1 == b + delta,
            keys[b] > y ==> result.1 == b;
"""
        self.claim.write_text(rule)
        out = self.work / "proposals"
        found = self.pel("sites", self.claim, "--expressions", "--out", out)
        direct, symmetric = found["proposals"]
        self.assertEqual(direct["inputs"], [5, None, 19, 11, 26, 25, 2])
        self.assertEqual(direct["output"], [19, 11])
        self.assertEqual(direct["clobbers"], [19, 27, 28])
        self.assertEqual(symmetric["output"], [11, 19])
        selection = self.work / "one.json"
        propose = ("sites", self.claim, "--expressions", "--site-list", selection)
        listed = self.pel(*propose)
        self.assertEqual(listed, found | dict(selected=[0]))
        self.assertEqual(json.loads(selection.read_bytes()), [direct])
        self.assertIn("one.json", self.pel(*propose, status=2))
        self.assertEqual(json.loads(selection.read_bytes()), [direct])
        flags = ("--site", out / "0.json")
        built = self.pel("check", self.claim, "--site-list", selection, "--out", self.package)
        self.assertEqual(built["site"], direct)
        self.assertEqual(built["scope"], "linked-site")
        text = (self.package / "policy.thy").read_text()
        self.assertIn(r"define callable = available /\ obligation_input_0 /\ obligation_input_1;", text)
        self.assertIn("define sliced image =\n  callable /\\ viable", text)
        verify = ("verify", self.package, self.claim, *flags)
        checked = self.pel(*verify, "--python")
        self.assertTrue(checked["accepted"] and checked["python"])
        self.assertEqual(built["component"]["receipt"], checked["receipt"])
        changed = rule.replace(str(2**64 - 1), str(2**64 - 2), 1)
        self.assertNotEqual(changed, rule)
        self.claim.write_text(changed)
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        rejected = self.work / "bad"
        refused = self.pel("check", self.claim, *flags, "--out", rejected, status=1)
        self.assertFalse(refused["component"]["accepted"])
        self.assertFalse(rejected.exists())

    def test_two_independent_lengths_and_register_effects(self):
        loads = bytes.fromhex("747865f893786bf8")
        code = elf([(DOTTED, loads + RET)])
        self.program.write_bytes(code)
        self.claim.write_text("""fn gather(a: &[u64], b: &[u64], i: usize, j: usize) -> (u64, u64)
    stack 0
    requires i < a.len(), j < b.len()
    ensures result.0 == a[i], result.1 == b[j];
""")
        self.entry = dict(program=pin(code), symbol=DOTTED, offset=0, bytes=len(loads),
                          inputs=[3, None, 4, None, 5, 11], output=[20, 19], clobbers=[19, 20])
        self.select()
        use = ("--site", self.site)
        check = self.pel("check", self.claim, *use, "--out", self.package)
        receipt = check["component"]["receipt"]
        self.assertEqual(receipt["Linked"], pin(code))
        self.assertEqual(check["entry_status"], "assumed")
        self.assertEqual(check["program_status"], "open")
        verify = ("verify", self.package, self.claim, *use)
        for name in ("policy.thy", "contract.peli", "site.json", "program"):
            (self.package / name).unlink()
        replay = self.pel(*verify, "--python")
        self.assertEqual(replay["receipt"], receipt)
        self.assertTrue(replay["python"])
        for changes in (dict(inputs=[3, 6, 4, None, 5, 11]), dict(inputs=[3, None, 4, 7, 5, 11]),
                        dict(output=[19, 20]), dict(clobbers=[19, 20, 21])):
            self.select(**changes)
            result = self.pel(*verify, status=1)
            self.assertFalse(result["accepted"])
            self.assertNotIn("receipt", result)
        page = component.declared(self.claim.read_bytes())
        for changes in (dict(inputs=[3, None, None, 4, 5, 11]), dict(inputs=[3, None, 4, None, 5, None]),
                        dict(inputs=[3, 7, 4, 7, 5, 11]), dict(clobbers=[19]), dict(clobbers=[20, 19]),
                        dict(clobbers=[18, 19, 20]), dict(clobbers=[19, 20, 29]), dict(clobbers=[19, 19, 20]),
                        dict(clobbers=[19, 20, True]), dict(clobbers=[]), dict(clobbers=None)):
            with self.assertRaises(Rejected):
                Site.select(code, page, json.dumps(self.entry | changes).encode())

    def test_full_search_against_the_original_scan_contract(self):
        project = ROOT / "examples/location"
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", project, "-o", self.program],
                       cwd=self.work, check=True, timeout=90)
        output = self.work / "ordered loop"
        proposed = self.pel("sites", project, "after", "--out", output)
        self.assertNotIn("receipt", proposed)
        self.claim.write_text("""fn after(starts: &[u64], pos: usize) -> usize
    stack 0
    requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
    ensures result <= starts.len(),
        result < starts.len() ==> starts[result] > pos,
        forall j in 0..result: starts[j] <= pos;
""")
        generated = output / "guide.pel"
        self.assertEqual((output / "guide.peli").read_text().strip(), self.claim.read_text().strip())
        self.assertEqual(proposed["guide"], generated.read_text())
        independent = self.pel("sites", self.claim, "--loops")
        self.assertEqual(independent["proposals"], proposed["proposals"])
        choice, = proposed["proposals"]
        self.assertEqual(choice["program"], pin(self.program.read_bytes()))
        site = output / "0.json"
        self.assertEqual(json.loads(site.read_text()), choice)
        flags = ("--site", site)
        use = ("--guide", generated)
        checked = self.pel("check", self.claim, *flags, *use, "--out", self.package)
        receipt = checked["component"]["receipt"]
        self.assertEqual(checked["program_status"], "open")
        self.assertEqual(checked["entry_status"], "assumed")
        self.assertEqual(receipt["Linked"], choice["program"])
        saved = self.claim.read_text()
        self.claim.write_text(saved.replace("starts[j] <= pos", "starts[j] < pos"))
        wrong = self.pel("check", self.claim, *flags, *use, status=1)
        self.assertFalse(wrong["component"]["accepted"])
        generated.unlink()
        (output / "guide.peli").unlink()
        verify = ("verify", self.package, self.claim, *flags)
        refused = self.pel(*verify, status=1)
        self.assertFalse(refused["accepted"])
        self.assertIn("untrusted contract.peli near line 6", refused["reason"])
        self.claim.write_text(saved)
        self.assertEqual(self.pel(*verify, "--python")["receipt"], receipt)

    def test_inlined_search_delivers_its_result(self):
        project = ROOT / "examples/location"
        claim = project / "after.peli"
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", project, "-o", self.program],
                       cwd=self.work, check=True, timeout=90)
        original = self.program.read_bytes()
        proposed = self.work / "search"
        self.pel("sites", project, "after", "--handoff", "--out", proposed)
        self.assertEqual((proposed / "guide.peli").read_bytes(), claim.read_bytes())
        guide = proposed / "guide.pel"
        produce = ("check", claim, "--site", proposed / "0.json", "--guide", guide, "--out", self.package)
        checked = self.pel(*produce)
        self.assertTrue(checked["component"]["accepted"])

        selected = self.work / "selected"
        choice, = self.pel("sites", claim, "--loops", "--handoff", "--out", selected)["proposals"]
        self.assertEqual(choice["program"], pin(original))
        self.assertEqual(choice["symbol"], "pel_local_resolve")
        handoff = choice["handoff"]
        self.assertLess(handoff["offset"], choice["offset"])
        site = selected / "0.json"
        verify = ("verify", self.package, claim, "--site", site)
        report = self.pel(*verify, "--python")
        self.assertTrue(report["accepted"] and report["python"])
        for row in checked, report:
            self.assertEqual(row["site"], choice)
            self.assertEqual(row["entry_status"], "assumed")
            self.assertEqual(row["program_status"], "open")
        receipt = report["receipt"]
        self.assertEqual(receipt, checked["component"]["receipt"])
        self.assertEqual(receipt["Predicate"], "delivered_site")
        self.assertEqual(receipt["Linked"], pin(original))
        start = report["program"]["at"]
        self.assertEqual(receipt["Image"], pin(original[start:start + receipt["Bytes"]]))
        self.assertEqual(self.program.read_bytes(), original)

        changed = bytearray(original)
        move = start + handoff["offset"]
        self.assertEqual(changed[move] & 31, handoff["register"])
        changed[move] ^= 1
        self.program.write_bytes(changed)
        site.write_text(json.dumps(choice | dict(program=pin(changed))))
        refused = self.pel(*verify, status=1)
        self.assertFalse(refused["accepted"])
        self.assertIn("submitted image", refused["reason"])
        failed = self.work / "failed"
        wrong = self.pel("check", claim, "--site", site, "--guide", guide, "--out", failed, "--verbose", status=1)
        self.assertFalse(wrong["component"]["accepted"])
        self.assertIn("result_move_decoded", wrong["component"]["reason"])
        self.assertFalse(failed.exists())

    def test_local_ordered_scan_uses_the_same_entry_as_define(self):
        project = self.work / "line starts"
        project.mkdir()
        source = (ROOT / "examples/location/main.pel").read_text()
        (project / "main.pel").write_text(source.replace("pub fn after(", "fn after("))
        self.program.unlink()
        subprocess.run([ROOT / "bin/pel", "build", project, "-o", self.program], check=True, timeout=90)
        name = "main.after"
        missing = self.pel("check", project, name, "--expressions", status=1)
        self.assertIn("main.after --program PATH --out DIR", missing["component"]["reason"])
        definition = subprocess.run([ROOT / "bin/pel", "define", project, name, "--exact-result"],
                                    capture_output=True, check=True, timeout=30)
        self.claim.write_bytes(definition.stdout)
        out = self.work / "ordered"
        report = self.pel("sites", project, name, "--out", out)
        self.assertEqual(report["reference"], "pel_local_after")
        self.assertEqual(report["declaration"], self.claim.read_text())
        self.assertEqual((out / "guide.peli").read_bytes(), definition.stdout)
        self.assertIn("fn pel_local_after(", report["guide"])
        self.assertTrue(report["proposals"])
        self.assertEqual(report["proposals"], self.pel("sites", self.claim, "--loops")["proposals"])
        self.assertNotIn("receipt", report)
        self.assertIn("module.name", self.pel("sites", project, "main..after", status=2))

    def test_ordered_tail_needs_a_skipped_element(self):
        project = self.work / "times"
        project.mkdir()
        (project / "main.pel").write_text("""pub fn cut(times: &[u32], key: usize) -> usize
    requires forall k in 1..times.len(): times[k - 1] <= times[k]
{
    for j in 0..times.len() {
        if times[j] >= key { return j; }
    }
    return times.len();
}

fn main() -> error {
    let mut times = local_array[u32](3);
    if cut(times, 1) == 3 { return 0; }
    return 1;
}
""")
        body = bytes.fromhex("200080d2e30314aa1f0003eb22010054610000cb21fc41d30100018b647a61b8"
                             "9f0002eb6330819a0024819af7ffff17")
        self.program.write_bytes(elf([(DOTTED, NOP + body + bytes.fromhex("1f0014eb") + RET)]))
        out = self.work / "ranges"
        report = self.pel("sites", project, "cut", "--out", out)
        match, = report["proposals"]
        self.assertEqual(match, dict(program=pin(self.program.read_bytes()), symbol=DOTTED, bytes=48,
                                     offset=4, inputs=[19, 20, 2], output=0))
        self.assertEqual(report["after_probe"]["indices"], [0])
        file = self.work / "loops.json"
        self.assertIn("separate entry condition", self.pel("sites", project, "cut", "--site-list", file, status=2))
        self.assertFalse(file.exists())
        self.assertEqual(report["after_probe"]["guide"], (out / "tail.pel").read_text())
        self.claim.write_text("""fn cut(times: &[u32], key: usize) -> usize
    stack 0
    requires 1 <= times.len(), forall i in 0..1: times[i] < key, forall k in 1..times.len(): times[k - 1] <= times[k]
    ensures result <= times.len(),
        result < times.len() ==> times[result] >= key,
        forall j in 0..result: times[j] < key;
""")
        self.assertEqual(self.claim.read_text(), report["after_probe"]["declaration"])
        self.assertEqual(self.claim.read_bytes(), (out / "tail.peli").read_bytes())
        flags = ("--site", out / "0.json")
        checked = self.pel("check", self.claim, *flags, "--guide", out / "tail.pel", "--out", self.package)
        (out / "tail.pel").unlink()
        (out / "tail.peli").unlink()
        full = out / "guide.peli"
        self.assertNotIn("1 <= times.len()", full.read_text())
        self.assertFalse(self.pel("verify", self.package, full, *flags, status=1)["accepted"])
        verified = self.pel("verify", self.package, self.claim, *flags, "--python")
        self.assertEqual(checked["component"]["receipt"], verified["receipt"])
        self.assertEqual(verified["entry_status"], "assumed")
        self.assertEqual(verified["program_status"], "open")

    def test_proposals_are_separate_from_acceptance(self):
        folder = self.work / "possible matches"
        self.program.write_bytes(elf([("distance", LEAF), (DOTTED, NOP + FIRST + RET)]))
        self.claim.write_text(REFERENCE)
        result = self.pel("sites", self.claim, "--out", folder, "--within", DOTTED)
        self.assertEqual(result["reference"], "distance")
        file = folder / "0.json"
        self.assertEqual(result["proposals"], [json.loads(file.read_bytes())])
        self.assertNotIn("receipt", result)
        self.assertFalse((folder / "submission").exists())
        self.program.write_bytes(elf([("distance", NOP + LEAF[4:]), (DOTTED, NOP + FIRST + RET)]))
        report = self.pel("check", self.claim, "--site", file, status=1)
        self.assertIn("different executable", report["component"]["reason"])

    def test_check_several_sites_in_one_executable(self):
        code = elf([(DOTTED, STEP + NOP + STEP + RET)])
        self.program.write_bytes(code)
        files = [self.site, self.work / "second.json"]
        mappings = [self.entry | dict(offset=n, program=pin(code)) for n in (0, len(STEP) + 4)]
        for path, mapping in zip(files, mappings, strict=True):
            path.write_text(json.dumps(mapping))
        flags = ("--site", files[0], "--site", files[1])
        file = self.work / "list.json"
        file.write_text(json.dumps(mappings))
        listed = ("--site-list", file)
        produce = ("check", self.claim, "--out", self.package)
        duplicate = self.pel(*produce, "--site", files[0], "--site", files[0], status=1)
        self.assertIn("distinct", duplicate["component"]["reason"])
        self.assertFalse(self.package.exists())
        made = self.pel(*produce, *flags)
        verify = ("verify", self.package, self.claim)
        self.claim.write_text(UPPER.replace("== hi,", "== lo,"))
        refused = self.pel(*verify, *listed, status=1)
        self.assertNotIn("ranges", refused)
        self.assertIn("site 0", refused["reason"])
        self.assertIn("untrusted contract.peli near line 4", refused["reason"])
        self.claim.write_text(UPPER)
        for i, path in enumerate(files):
            part = self.package / str(i)
            self.assertEqual((part / "site.json").read_bytes(), path.read_bytes())
            for name in ("contract.peli", "policy.thy", "program", "site.json"):
                (part / name).unlink()
        verified = self.pel(*verify, *listed, "--python")
        for report in (made, verified):
            self.assertEqual(report["scope"], "linked-sites")
            self.assertEqual(report["program_status"], "open")
            self.assertEqual(report["entry_status"], "assumed")
            self.assertEqual(report["sites"], mappings)
        first, second = verified["ranges"]
        self.assertNotEqual(first["receipt"]["Claim"], second["receipt"]["Claim"])
        for i, row in enumerate(verified["ranges"]):
            self.assertTrue(row["accepted"] and row["python"])
            self.assertEqual(row["receipt"], made["component"]["ranges"][i]["receipt"])
            self.assertEqual(row["receipt"]["Linked"], pin(code))
            for reader in ("go", "python"):
                self.assertEqual(row["reused"][reader]["steps"] > 0, i > 0)
        one = self.pel("verify", self.package / "1", self.claim, "--site", files[1])
        self.assertEqual(one["receipt"], second["receipt"])
        file.write_text(json.dumps(mappings[::-1]))
        self.assertIn("site 0", self.pel(*verify, *listed, status=1)["reason"])
        extra = self.package / "2"
        extra.mkdir()
        self.assertIn("numbered", self.pel(*verify, *flags, status=1)["reason"])
        extra.rmdir()
        files[1].write_text(json.dumps(mappings[1] | dict(output=[4, 0])))
        rejected = self.pel(*verify, *flags, status=1)
        self.assertIn("site 1", rejected["reason"])
        self.assertNotIn("ranges", rejected)
        bad = self.work / "bad"
        self.assertFalse(self.pel("check", self.claim, "--out", bad, *flags, status=1)["component"]["accepted"])
        self.assertFalse(bad.exists())
        files[1].write_text(json.dumps(mappings[1]))
        proof = sorted((self.package / "1/submission").glob("*.holproof"))[-1]
        proof.write_bytes(proof.read_bytes()[:-1])
        rejected = self.pel(*verify, *flags, status=1)
        self.assertIn("site 1", rejected["reason"])
        self.assertNotIn("ranges", rejected)

    def test_ret_is_outside_the_range(self):
        self.select(bytes=len(STEP)+4)
        report = self.pel("check", self.claim, "--site", self.site, "--out", self.package, status=1)
        self.assertFalse(report["component"]["accepted"])
        self.assertFalse(self.package.exists())


if __name__ == "__main__":
    unittest.main()
