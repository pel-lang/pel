import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discover import FIRST, LEAF
from linked_names import DOTTED, TEXT, elf
import component
from author.window import Site
from pel import declaration_hint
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
        produce = ("check", self.claim, "--out", self.package)
        duplicate = self.pel(*produce, "--site", files[0], "--site", files[0], status=1)
        self.assertIn("distinct", duplicate["component"]["reason"])
        self.assertFalse(self.package.exists())
        made = self.pel(*produce, *flags)
        verify = ("verify", self.package, self.claim)
        self.claim.write_text(UPPER.replace("== hi,", "== lo,"))
        refused = self.pel(*verify, *flags, status=1)
        self.assertNotIn("ranges", refused)
        self.assertIn("site 0", refused["reason"])
        self.assertIn("untrusted contract.peli near line 4", refused["reason"])
        self.claim.write_text(UPPER)
        for i, path in enumerate(files):
            part = self.package / str(i)
            self.assertEqual((part / "site.json").read_bytes(), path.read_bytes())
            for name in ("contract.peli", "policy.thy", "program", "site.json"):
                (part / name).unlink()
        verified = self.pel(*verify, *flags, "--python")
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
