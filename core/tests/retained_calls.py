import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
PROJECT = ROOT / "examples/phnum"
CLAIM = PROJECT / "phnum.peli"


RIFF = """pub fn byte_order(tag: usize) -> usize {
    if tag == 0x52494646 { return 1; }
    if tag == 0x52494658 { return 2; }
    return 0;
}

pub fn chunk_size(header: &[u8]) -> (usize, error) {
    if header.len() < 8 { fail 34; }
    let order = byte_order(header[0: be u32]);
    if order == 1 { return (header[4: le u32], 0); }
    if order == 2 { return (header[4: be u32], 0); }
    fail 22;
}

fn main() -> error {
    let small = chunk_size("RIFFabcd")?;
    let big = chunk_size("RIFXabcd")?;
    if small != 0x64636261 { return 1; }
    if big != 0x61626364 { return 2; }
    return 0;
}
"""


class RetainedCall(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.app = cls.work / "read count"
        cls.plain = cls.work / "ordinary"
        for target, flags in [(cls.app, []), (cls.plain, ["--without-search"])]:
            subprocess.run([PEL, "build", PROJECT, *flags, "-o", target], cwd=cls.work, check=True, timeout=90)

    def test_little_endian_class_selects_the_field(self):
        path = self.work / "sample.elf"
        failure = b"phnum: unreadable or unsupported ELF header\n"
        for app in (self.app, self.plain):
            def run(data, output=b"", code=0):
                path.write_bytes(data)
                result = subprocess.run([app, path], capture_output=True, timeout=20)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (1 if code else 0, output, failure if code else b""))

            for kind, length, index in [(1, 52, 44), (2, 64, 56)]:
                data = bytearray(b"\x7fELF" + bytes([kind, 1]) + b"\xaf" * 66)
                for n in (0, 1, 512, 30001, 65535):
                    data[index:index+2] = n.to_bytes(2, "little")
                    run(data[:length], f"{n}\n".encode())
                    run(data, f"{n}\n".encode())
                for end in (0, 2, 4, 5, 6, index + 2, length - 1):
                    run(data[:end], code=1)
                for where, value in [(4, 0), (4, 3), (5, 2), (0, 255)]:
                    damaged = data[:]
                    damaged[where] = value
                    run(damaged, code=1)

    def pel(self, *args, status=0):
        result = subprocess.run([PEL, *args, "--json"], cwd=self.work, capture_output=True, timeout=240)
        self.assertEqual(result.returncode, status, (result.stderr[-1000:], result.stdout[-1000:]))
        return json.loads(result.stdout)

    def test_caller_and_helper_are_checked_in_one_executable(self):
        proof = self.work / "checked call"
        flags = ("--through", "count_offset")
        report = self.pel("check", PROJECT, "phnum", *flags, "--contract", CLAIM, "--out", proof)
        self.assertEqual(report["scope"], "linked-call")
        self.assertGreater(report["direct_branches"], 0)
        self.assertEqual(report["program_status"], "open")
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual((proof / "contract.peli").read_bytes(), CLAIM.read_bytes())
        binary = self.app.read_bytes()
        self.assertEqual((proof / "program").read_bytes(), binary)
        verify = ("verify", proof, CLAIM, *flags, "--program", self.app)
        answer = self.pel(*verify, "--python")
        self.assertTrue(answer["accepted"] and answer["python"])
        self.assertEqual(answer["program_status"], "open")
        receipt = answer["receipt"]
        self.assertEqual(receipt, report["component"]["receipt"])
        self.assertEqual((answer["caller"], answer["helper"]), ("phnum", "count_offset"))
        self.assertEqual({receipt["FirstSymbol"], receipt["SecondSymbol"]}, {"phnum", "count_offset"})
        self.assertFalse({"Symbol", "Entry", "Helper", "Callee"}.intersection(receipt))
        self.assertEqual(receipt["FirstSymbol"], answer["caller"] if not answer["entry"] else answer["helper"])
        self.assertEqual({answer["entry"], answer["callee"]}, {0, receipt["Split"]})
        self.assertEqual(receipt["Linked"], hashlib.sha256(binary).hexdigest())
        interval = answer["program"]["interval"]
        self.assertEqual(interval["bytes"], receipt["Bytes"])
        start = interval["at"]
        self.assertEqual(start + answer["entry"], answer["program"]["at"])
        self.assertEqual(start + answer["callee"], answer["program"]["helper"]["at"])
        submission = proof / "submission"
        image = (submission / "body.bin").read_bytes()
        self.assertEqual(image, binary[start:start + receipt["Bytes"]])
        self.assertEqual(receipt["Image"], hashlib.sha256(image).hexdigest())

        def local_policy(claim, offset):
            subprocess.run([sys.executable, "-IB", ROOT / "core/offer.py", "claim", CLAIM, claim,
                            "--interval-entry", str(offset)], check=True, timeout=60)
            reader = ROOT / "target/release/pel-accept"
            identity = json.loads(subprocess.check_output([reader, "--identify", claim], timeout=60))
            self.assertFalse(identity["Accepted"])
            return identity["Claim"]

        entry = answer["program"]["at"] - start
        local = self.work / "recipient"
        self.assertEqual(local_policy(local, entry), receipt["Claim"])
        self.assertNotEqual(local_policy(self.work / "other entry", answer["callee"]), receipt["Claim"])

        def refused(*args):
            result = self.pel(*args, status=1)
            self.assertFalse(result["accepted"])
            self.assertNotIn("receipt", result)

        changed = self.work / "other.peli"
        changed.write_text(CLAIM.read_text().replace("56: le u16", "54: le u16"))
        self.assertNotEqual(changed.read_bytes(), CLAIM.read_bytes())
        refused("verify", proof, changed, *flags, "--program", self.app)
        refused("verify", proof, CLAIM, "--through", "phnum", "--program", self.app)
        for pos in [answer["callee"], answer["entry"]]:
            alternate = self.work / "changed program"
            data = bytearray(binary)
            data[start + pos] ^= 1
            alternate.write_bytes(data)
            refused("verify", proof, CLAIM, *flags, "--program", alternate)
        (submission / "000.holproof").write_bytes(b"truncated")
        refused(*verify)

    def run_fixture(self, project, *flags):
        executable = project.with_suffix(".bin")
        subprocess.run([PEL, "build", project, *flags, "-o", executable], cwd=self.work, check=True,
                       capture_output=True, timeout=90)
        subprocess.run([executable], check=True, timeout=10)
        return executable

    def test_chunk_size_uses_the_byte_order_selected_by_the_helper(self):
        project = self.work / "chunks"
        project.mkdir()
        (project / "main.pel").write_text(RIFF)
        proof = self.work / "chunk proof"
        flags = ("--through", "byte_order")
        report = self.pel("check", project, "chunk_size", *flags, "--out", proof)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["program_status"], "open")
        executable = self.run_fixture(project)
        expected = self.work / "size.peli"
        text = report["declaration"]
        self.assertIn("header[4: le u32]", text)
        self.assertIn("header[4: be u32]", text)
        expected.write_text(text)
        verify = ("verify", proof, expected, *flags, "--program", executable)
        accepted = self.pel(*verify, "--python")
        self.assertTrue(accepted["accepted"] and accepted["python"])
        self.assertEqual(accepted["receipt"], report["component"]["receipt"])
        expected.write_text(text.replace("4: be u32", "4: le u32"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])

    def test_result_survives_a_nonzero_status(self):
        project = self.work / "partial"
        project.mkdir()
        (project / "main.pel").write_text("""pub fn portion(n: usize) -> (usize, error) {
    if n > 7 { return (7, 28); }
    return (n, 0);
}

pub fn progress(n: usize) -> usize {
    match try portion(n) {
        ok(count) { return count; }
        error(done, _) { return done; }
    }
}

fn main() -> error {
    if progress(7) != 7 || progress(8) != 7 { return 1; }
    return 0;
}
""")
        proof = self.work / "partial proof"
        flags = ("--through", "portion")
        expected = self.work / "progress.peli"
        statement = """fn progress(n: usize) -> usize
    stack 16
    ensures n > 7 ==> result == 7, n <= 7 ==> result == n;
"""
        expected.write_text(statement)
        report = self.pel("check", project, "progress", *flags, "--contract", expected, "--out", proof)
        self.assertTrue(report["component"]["accepted"])
        verify = ("verify", proof, expected, *flags, "--program", self.run_fixture(project))
        reply = self.pel(*verify)
        self.assertTrue(reply["accepted"])
        self.assertEqual(reply["receipt"], report["component"]["receipt"])
        expected.write_text(statement.replace("result == 7", "result == 0"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])

    def test_port_rejection_keeps_the_value_only_after_a_successful_narrowing(self):
        project = self.work / "ports"
        project.mkdir()
        (project / "main.pel").write_text("""pub fn reserve(port: u16) -> (u16, error) {
    if port < 1024 { return (port, 13); }
    return (port, 0);
}

pub fn listen_port(number: usize) -> (usize, error) {
    match try reserve(number) {
        ok(value) { return (value, 0); }
        error(value, code) { return (value, code); }
    }
}

fn main() -> error {
    for n in 0..65540 {
        match try listen_port(n) {
            ok(value) {
                if n < 1024 || n > 65535 || value != n { return 1; }
            }
            error(value, code) {
                if n < 1024 {
                    if code != 13 || value != n { return 2; }
                } else if n <= 65535 || code != 34 || value != 0 { return 3; }
            }
        }
    }
    return 0;
}
""")
        expected = self.work / "ports.peli"
        statement = """fn listen_port(number: usize) -> (usize, error)
    stack 16
    ensures number > 65535 ==> result.0 == 0 && result.1 == 34,
        number <= 65535 && number < 1024 ==> result.0 == number && result.1 == 13,
        number <= 65535 && number >= 1024 ==> result.0 == number && result.1 == 0;
"""
        expected.write_text(statement)
        proof = self.work / "port proof"
        flags = ("--through", "reserve")
        report = self.pel("check", project, "listen_port", *flags, "--out", proof)
        self.assertTrue(report["exact_result"] and report["component"]["accepted"])
        self.assertEqual(report["program_status"], "open")
        verify = ("verify", proof, expected, *flags, "--program", self.run_fixture(project))
        reply = self.pel(*verify, "--python")
        self.assertTrue(reply["accepted"] and reply["python"])
        self.assertEqual(reply["receipt"], report["component"]["receipt"])
        plain = self.pel("check", project, "listen_port", *flags, "--without-search", "--contract", expected)
        self.assertTrue(plain["component"]["accepted"])
        expected.write_text(statement.replace("result.0 == number && result.1 == 13", "result.0 == 0 && result.1 == 13"))
        self.assertFalse(self.pel(*verify, status=1)["accepted"])
        refused = self.pel("check", project, "listen_port", *flags, "--contract", expected, status=1)
        self.assertFalse(refused["component"]["accepted"])

    def test_short_circuit_guards_a_helper_with_multiple_returns(self):
        project = self.work / "spacing"
        project.mkdir()
        (project / "main.pel").write_text("""pub fn gap(parts: usize) -> usize
    requires parts != 0
{
    if parts == 1 { return 0; }
    return 96 / parts;
}

pub fn fits(parts: usize, limit: usize) -> bool {
    return parts != 0 && (limit == 0 || gap(parts) < limit);
}

fn main() -> error {
    if fits(0, 1) { return 1; }
    if !fits(1, 1) { return 2; }
    if !fits(2, 0) { return 3; }
    if fits(3, 32) { return 4; }
    if !fits(3, 33) { return 5; }
    return 0;
}
""")
        native = self.run_fixture(project)
        through = ("--through", "gap")
        claim = project.with_suffix(".peli")
        proposed = self.pel("define", project, "fits", *through)
        self.assertFalse(proposed["verified"])
        self.assertIn("96 /", proposed["declaration"])
        claim.write_text(proposed["declaration"])
        proof = self.work / "spacing proof"
        made = self.pel("check", project, "fits", *through, "--out", proof)
        self.assertTrue(made["exact_result"] and made["component"]["accepted"])
        replay = ("verify", proof, claim, *through, "--program", native)
        result = self.pel(*replay, "--python")
        self.assertTrue(result["accepted"] and result["python"])
        self.assertEqual(result["receipt"], made["component"]["receipt"])
        claim.write_text(proposed["declaration"].replace("96 /", "93 /"))
        self.assertFalse(self.pel(*replay, status=1)["accepted"])

    def test_public_slice_with_an_early_exit_and_a_read_after_the_call(self):
        project = self.work / "inventory"
        project.mkdir()
        (project / "main.pel").write_text("""pub fn quota(kind: usize) -> usize {
    if kind == 1 { return 32; }
    if kind == 2 { return 128; }
    return 0;
}

pub fn ready(row: &[u64]) -> bool {
    if row.len() != 3 { return false; }
    if row[0] == 0 { return false; }
    let limit = quota(row[1]);
    return row[0] <= limit && row[2] == 1;
}

fn main() -> error with alloc {
    let mut line = allocate[u64](3)?;
    line[0] = 128;
    line[1] = 2;
    line[2] = 1;
    if !ready(line[0..3]) { return 1; }
    if ready(line[0..2]) { return 2; }
    line[0] = 129;
    if ready(line[0..3]) { return 3; }
    return 0;
}
""")
        claim = project.with_suffix(".peli")
        claim.write_text("""spec fn admitted(n: usize, kind: usize, valid: usize) -> bool {
    n > 0 && valid == 1 && ((kind == 1 && n <= 32) || (kind == 2 && n <= 128))
}

fn ready(row: &[u64]) -> bool
    stack 32
    ensures row.len() != 3 ==> result == false,
            row.len() == 3 ==> result == admitted(row[0], row[1], row[2]);
""")
        native = self.run_fixture(project)
        args = (project, "ready", "--through", "quota")
        proposal = self.pel("define", *args)
        self.assertFalse(proposal["verified"])
        exact = proposal["declaration"]
        self.assertIn("fn ready(row: &[u64]) -> bool", exact)
        self.assertIn("stack 32", exact)
        self.assertLess(exact.index(".len() != 3"), exact.index("[0]"))
        self.assertNotIn("requires", exact)
        proof = self.work / "inventory proof"
        report = self.pel("check", *args, "--contract", claim, "--out", proof)
        self.assertTrue(report["component"]["accepted"])
        replay = ("verify", proof, claim, "--through", "quota", "--program", native)
        answer = self.pel(*replay, "--python")
        self.assertTrue(answer["accepted"] and answer["python"])
        self.assertEqual(answer["receipt"], report["component"]["receipt"])
        self.assertEqual(answer["program_status"], "open")
        claim.write_text(claim.read_text().replace("result == false", "result == true"))
        self.assertFalse(self.pel(*replay, status=1)["accepted"])

    def test_guarded_call_reads_fields_and_checks_the_helper_domain(self):
        project = self.work / "bundles"
        project.mkdir()
        source = """struct Region { tag: usize, start: usize, stop: usize, bytes: usize }

fn packets(bytes: usize) -> usize
    requires bytes <= 65535
{
    return (bytes + 23) / 24;
}

fn fits(r: Region) -> bool {
    return r.tag == 1 && r.start < r.stop && r.bytes > 0 && r.bytes <= 65535 &&
        packets(r.bytes) <= r.stop - r.start;
}

fn main() -> error {
    if !fits(Region { tag: 1, start: 6, stop: 8, bytes: 48 }) { return 1; }
    if fits(Region { tag: 1, start: 6, stop: 8, bytes: 49 }) { return 2; }
    if fits(Region { tag: 1, start: 9, stop: 8, bytes: 48 }) { return 3; }
    if fits(Region { tag: 1, start: 0, stop: 9000, bytes: 65536 }) { return 4; }
    return 0;
}
"""
        claim = project.with_suffix(".peli")
        claim.write_text("""spec fn accepts_record(tag: usize, start: usize, end: usize, count: usize) -> bool {
    tag == 1 && start < end && count > 0 && count <= 65535 &&
    (count + 23) / 24 <= end - start
}

fn pel_local_fits(r: &[u64; 4]) -> bool
    stack 32
    ensures result == accepts_record(r[0], r[1], r[2], r[3]);
""")
        entry = project / "main.pel"
        entry.write_text(source)
        keep = ("--keep-call", "main.fits", "--keep-call", "main.packets")
        native = self.run_fixture(project, *keep)
        args = ("check", project, "main.fits", "--through", "main.packets", *keep)
        proof = self.work / "packet proof"
        report = self.pel(*args, "--out", proof)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual((proof / "program").read_bytes(), native.read_bytes())
        answer = self.pel("verify", proof, claim, "--through", "pel_local_packets",
                          "--program", native, "--python")
        self.assertTrue(answer["accepted"] and answer["python"])
        self.assertEqual(answer["receipt"], report["component"]["receipt"])
        self.assertEqual(answer["program_status"], "open")

        for before, after in [("requires bytes <= 65535", "requires bytes <= 65534"),
                              ("bytes + 23", "bytes + 22")]:
            with self.subTest(change=after):
                entry.write_text(source.replace(before, after))
                refused = self.work / "invalid packets"
                failed = self.pel(*args, "--contract", claim, "--out", refused, status=1)
                self.assertFalse(failed["component"]["accepted"] or refused.exists())

    def test_record_predicate_and_nonadjacent_scalar_calls(self):
        project = self.work / "pages"
        project.mkdir()
        source = """fn storage(size: usize, extra: usize) -> usize
    requires size <= 65535, extra >= 8, extra <= 4096
{
    return extra + 512 * blocks(size);
}

fn prefix(tag: usize) -> usize {
    if tag == 0 { return 12; }
    return 20;
}

struct Packet { bytes: usize, path: usize, height: usize, quota: usize }
fn fits(packet: Packet) -> bool {
    return packet.bytes <= 65535 && blocks(packet.bytes) <= packet.quota;
}

fn blocks(size: usize) -> usize
    requires size <= 65535
{
    return (size + 511) / 512;
}

fn main() -> error {
    if storage(4097, prefix(0)) != 4620 { return 1; }
    if storage(0, prefix(1)) != 20 { return 2; }
    if !fits(Packet { path: 0, height: 2, bytes: 513, quota: 2 }) { return 3; }
    if fits(Packet { path: 1, height: 5, bytes: 65536, quota: 200 }) { return 4; }
    return 0;
}
"""
        entry = project / "main.pel"
        entry.write_text(source)
        retained = ("main.blocks", "main.storage", "main.prefix", "main.fits")
        keep = [arg for name in retained for arg in ("--keep-call", name)]

        def build(name):
            exe = self.work / name
            subprocess.run([PEL, "build", project, *keep, "-o", exe], check=True, timeout=90)
            return exe

        native = build("account")
        subprocess.run([native], check=True, timeout=10)
        for name in ("storage", "fits"):
            args = (project, "main." + name, *keep, "--through", "main.blocks")
            proof = self.work / (name + "-proof")
            draft = self.pel("define", *args)
            goals = self.pel("goals", *args, status=1)
            self.assertFalse(draft["verified"] or goals["verified"])
            self.assertEqual(draft["declaration"], goals["declaration"])
            report = self.pel("check", *args, "--out", proof)
            self.assertEqual(report["program_status"], "open")
            self.assertEqual(report["declaration"], draft["declaration"])
            self.assertEqual((proof / "program").read_bytes(), native.read_bytes())
            result = report["component"]
            self.assertTrue(result["accepted"])
            caller, helper = result["caller"], result["helper"]
            self.assertEqual((caller, helper), ("pel_local_" + name, "pel_local_blocks"))
            receipt = result["receipt"]
            self.assertEqual(receipt["Predicate"], "routed")
            self.assertEqual({r["Symbol"] for r in receipt["Regions"]}, {caller, helper})
            claim = self.work / (name + ".peli")
            claim.write_text(report["declaration"])
            replay = ("verify", proof, claim, "--through", helper, "--program")
            answer = self.pel(*replay, native, "--python")
            self.assertTrue(answer["accepted"] and answer["python"])
            self.assertEqual(answer["receipt"], receipt)
            if name == "fits":
                self.assertIn("packet[0]", report["declaration"])
                self.assertIn("packet[3]", report["declaration"])
                entry.write_text(source.replace("packet.quota", "packet.height"))
                other = build("other-field")
                self.assertFalse(self.pel(*replay, other, status=1)["accepted"])
                entry.write_text(source)
                claim.write_text(report["declaration"].replace("packet[3]", "packet[1]"))
                self.assertFalse(self.pel(*replay, native, status=1)["accepted"])
                continue
            first, second = receipt["Regions"]
            self.assertLess(first["Bytes"], second["Offset"])
            profile = self.work / "regions"
            subprocess.run([sys.executable, "-IB", ROOT / "core/offer.py", "claim", claim, profile,
                            "--routed", helper, "--program", native], check=True, timeout=60)
            reader = ROOT / "target/release/pel-accept"
            chosen = json.loads(subprocess.check_output([reader, "--identify", profile], timeout=60))
            self.assertEqual(chosen["Claim"], receipt["Claim"])
            self.assertFalse(chosen["Accepted"])
            entry.write_text(source.replace("return 20;", "return 24;").replace("!= 20", "!= 24"))
            edited = build("new-header")
            subprocess.run([edited], check=True, timeout=10)
            updated = self.pel(*replay, edited)
            self.assertTrue(updated["accepted"])
            self.assertNotEqual(updated["receipt"]["Linked"], receipt["Linked"])
            self.assertEqual(updated["receipt"]["Image"], receipt["Image"])
            for old, new in [("511", "510"), ("extra + 512", "extra + 256")]:
                entry.write_text(source.replace(old, new))
                other = build("new-body")
                self.assertFalse(self.pel(*replay, other, status=1)["accepted"])
            entry.write_text(source)
            changed = report["declaration"].replace("511", "500")
            self.assertNotEqual(changed, report["declaration"])
            claim.write_text(changed)
            self.assertFalse(self.pel(*replay, native, status=1)["accepted"])
            refused = self.work / "refused"
            failure = self.pel("check", *args, "--contract", claim, "--out", refused, status=1)
            self.assertFalse(failure["component"]["accepted"] or refused.exists())
            bad = self.pel("check", project, "main.storage", *keep, "--through", "main.prefix", status=1)
            self.assertFalse(bad["component"]["accepted"])
            bad = self.pel("check", project, "main.storage", *keep, "--through", "wrong.blocks", status=1)
            self.assertFalse(bad["component"]["accepted"])

    def test_proposed_stack_and_failed_selection(self):
        suggestion = self.pel("define", PROJECT, "phnum", "--exact-result")
        self.assertIn("--through count_offset", suggestion["object_issue"])
        declared = self.pel("define", PROJECT, "phnum", "--through", "count_offset")
        self.assertFalse(declared["verified"])
        self.assertNotIn("object_issue", declared)
        goals = self.pel("goals", PROJECT, "phnum", "--through", "count_offset", status=1)
        self.assertEqual(goals["scope"], "linked-call")
        self.assertEqual(goals["declaration"], declared["declaration"])
        self.assertEqual(goals["program"]["sha256"], hashlib.sha256(self.app.read_bytes()).hexdigest())
        proof = self.work / "inferred"
        report = self.pel("check", PROJECT, "phnum", "--through", "count_offset", "--out", proof)
        self.assertTrue(report["exact_result"])
        self.assertEqual(declared["declaration"], report["declaration"])
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual((proof / "contract.peli").read_text(), report["declaration"])
        self.assertRegex(report["declaration"], r"stack [1-9][0-9]*")
        missing = subprocess.run([PEL, "verify", proof, CLAIM, "--program", self.app],
                                 cwd=self.work, capture_output=True, timeout=20)
        self.assertEqual(missing.returncode, 2)
        self.assertIn(b"--through HELPER", missing.stderr)
        refused = self.work / "incomplete"
        result = self.pel("check", PROJECT, "phnum", "--through", "missing", "--out", refused, status=1)
        self.assertFalse(result["component"]["accepted"])
        self.assertEqual(result["program_status"], "open")
        self.assertFalse(refused.exists())


if __name__ == "__main__":
    unittest.main()
