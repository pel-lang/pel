import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn size(data: &[u8]) -> usize {
    if data.len() < 2 { return 0; }
    return (data[0] << 8) | data[1];
}

pub fn tag(data: &[u8], at: usize) -> usize
    ensures result <= 255
{
    if at < data.len() && data[at] != 0 { return data[at] - 1; }
    return 0;
}

fn main() -> error {
    if size("") != 0 { return 1; }
    if size("ac") != 24931 { return 2; }
    if tag("pel", 1) != 100 { return 3; }
    if tag("pel", 3) != 0 { return 4; }
    return 0;
}
"""


class ReadResult(unittest.TestCase):
    def invoke(self, *command, status=0):
        result = subprocess.run(command, capture_output=True, timeout=90)
        self.assertEqual(result.returncode, status, (result.stdout[-700:], result.stderr[-700:]))
        return json.loads(result.stdout)

    def test_standalone_recipient_checks_the_linked_search(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            tree = PEL.parents[1]
            offer = [sys.executable, "-IB", tree / "core/offer.py"]
            receiver = root / "receiver"
            receiver.mkdir()
            empty = receiver / "empty"
            empty.mkdir()
            shutil.copy(tree / "target/release/pel-accept", receiver)
            declaration = root / "after.peli"
            declaration.write_text("""fn after(starts: &[u64], pos: usize) -> usize
  stack 0
  requires forall k in 1..starts.len(): starts[k - 1] <= starts[k]
  ensures result <= starts.len(),
          result < starts.len() ==> starts[result] > pos,
          forall j in 0..result: starts[j] <= pos;
""")
            subprocess.run([*offer, "claim", declaration, root / "approved"], check=True, timeout=90)
            shutil.move(root / "approved", receiver / "approved")

            def standalone(*args, refusal=None):
                run = subprocess.run(["./pel-accept", *args], cwd=receiver, capture_output=True, timeout=90,
                                     env={"PATH": str(empty), "HOME": str(empty), "XDG_CACHE_HOME": str(empty)})
                self.assertEqual(run.returncode, 1 if refusal else 0, (run.stdout[-400:], run.stderr[-400:]))
                if refusal is None:
                    return json.loads(run.stdout)
                self.assertIn(refusal, run.stdout + run.stderr)

            profile = standalone("--identify", "approved")
            self.assertFalse(profile["Accepted"])
            proof = root / "proof"
            report = self.invoke(PEL, "check", tree / "examples/location", "after",
                                 "--exact-result", "--out", proof, "--json")
            self.assertEqual(report["program_status"], "open")
            subprocess.run([*offer, "pack", proof, root / "package", "--compact"], check=True, timeout=90)
            shutil.move(root / "package", receiver / "package")
            app = receiver / "location"
            shutil.copyfile(proof / "program", app)
            app.chmod(0o600)
            verify = ["--still", "--verify", "approved", profile["Claim"], "package", "--linked", "location", "after"]
            receipt = standalone(*verify)
            self.assertTrue(receipt["Accepted"])
            self.assertEqual(receipt["Claim"], profile["Claim"])
            self.assertEqual(receipt["Symbol"], "after")
            self.assertEqual(receipt["Linked"], hashlib.sha256(app.read_bytes()).hexdigest())
            self.assertEqual(receipt["Image"], report["component"]["receipt"]["Image"])
            standalone(*verify[:3], "0" * 64, *verify[4:], refusal=b"differs from the selected claim")
            changed = bytearray(app.read_bytes())
            changed[report["component"]["program"]["at"]] ^= 1
            app.write_bytes(changed)
            standalone(*verify, refusal=b"linked bytes differ")
            self.assertEqual(list(empty.iterdir()), [])

    def test_equality_accounts_for_each_byte_and_both_lengths(self):
        examples = PEL.parents[1] / "examples"
        for project, label, symbol, mask in (
            ("indexed_file", "slice.equal[u8]", "pel_instance_18_local5_slice_equal_8", ""),
            ("kv", "resp.verb", "pel_local_verb", " | 32"),
        ):
            with self.subTest(project=project), tempfile.TemporaryDirectory() as home:
                root = Path(home)
                image = root / "objects" / "pel.program.o"
                program, proof = root / "app", root / "proof"
                app = examples / project
                keep = ("--keep-call", label)
                subprocess.run([PEL, "build", app, *keep, "--objects", image.parent, "-o", program],
                               check=True, timeout=60)
                result = self.invoke(PEL, "check", app, label, *keep, "--exact-result", "--out", proof, "--json")
                self.assertEqual(result["program_status"], "open")
                self.assertGreater(result["direct_branches"], 0)
                self.assertTrue(result["component"]["accepted"])
                self.assertEqual(result["symbol"], symbol)
                page = root / "compare.peli"
                declaration = f"""spec fn agrees(x: &[u8], y: &[u8], k: usize) -> bool {{
    if k == 0 {{ true }} else {{
        agrees(x, y, k - 1) && (x[k - 1]{mask}) == y[k - 1]
    }}
}}

fn {symbol}(a: &[u8], b: &[u8]) -> bool
    stack 0
    ensures a.len() != b.len() ==> result == false,
        a.len() == b.len() ==> result == agrees(a, b, b.len());
"""
                page.write_text(declaration)
                checked = self.invoke(PEL, "check", page, "--object", image, "--json", "--out", root / "chosen")
                self.assertTrue(checked[0]["proved"])
                replay = self.invoke(PEL, "verify", root / "chosen", page, "--object", image, "--program", program, "--json")
                self.assertTrue(replay["accepted"])
                self.assertEqual(replay["receipt"]["Image"], result["component"]["receipt"]["Image"])
                if project == "indexed_file":
                    expected = examples.parent / "lib/contracts/slice_equal_u8.peli"
                    second = examples / "schedule"
                    for mode in ([], ["--without-search"]):
                        target = root / ("ordinary" if mode else "scheduler")
                        parts = target.with_suffix(".objects")
                        subprocess.run([PEL, "build", second, *keep, *mode, "--objects", parts, "-o", target],
                                       check=True, timeout=60)
                        received = self.invoke(PEL, "verify", proof, expected, "--object", parts / "pel.program.o",
                                               "--program", target, "--json", status=int(bool(mode)))
                        if mode:
                            self.assertFalse(received["accepted"])
                            self.assertNotIn("receipt", received)
                        else:
                            self.assertTrue(received["accepted"])
                            self.assertEqual(received["receipt"]["Image"], replay["receipt"]["Image"])
                            self.assertNotEqual(received["receipt"]["Linked"], replay["receipt"]["Linked"])
                for bad in (
                    declaration.replace("{ true }", "{ false }"),
                    declaration.replace("== false", "== true"),
                    declaration.replace(f"x[k - 1]{mask}", "x[k - 1] | 1"),
                ):
                    page.write_text(bad)
                    refusal, = self.invoke(PEL, "check", page, "--object", image, "--json", status=1)
                    self.assertFalse(refusal["proved"])
                    self.assertNotIn("receipt", refusal)

    def test_result_depends_on_the_selected_function(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            source = root / "score.pel"
            source.write_text("""fn same(n: usize) -> usize { return n; }
fn bonus(n: usize) -> usize { return n + 1; }

pub fn points(n: usize, kind: usize) -> usize
    requires n < 100000
    ensures result == n + (kind & 1)
{
    let mut op = fn same;
    if (kind & 1) != 0 { op = fn bonus; }
    return op(n);
}

fn main() -> error {
    if points(99, 0) != 99 || points(99, 3) != 100 { return 1; }
    return 0;
}
""")
            law = root / "points.peli"
            law.write_text("""fn points(n: usize, kind: usize) -> usize
    stack 0
    requires n < 100000
    ensures result == n + (kind & 1);
""")
            app, objects, proof = (root / name for name in ("app", "objects", "proof"))
            keep = ("--keep-call", "points")
            subprocess.run([PEL, "build", source, *keep, "-o", app, "--objects", objects], check=True, timeout=30)
            subprocess.run([app], check=True, timeout=5)
            check = (PEL, "check", source, "points", *keep, "--json", "--out")
            report = self.invoke(*check, proof)
            self.assertTrue(report["component"]["accepted"])
            self.assertEqual(report["program_status"], "open")
            replay = (PEL, "verify", proof, law, "--program", app, "--object", objects / "pel.program.o", "--json")
            received = self.invoke(*replay, "--python")
            self.assertTrue(received["receipt"]["Python"])
            self.assertEqual(received["receipt"]["Linked"], hashlib.sha256(app.read_bytes()).hexdigest())
            source.write_text(source.read_text().replace("op = fn bonus", "op = fn same"))
            bad = self.invoke(*check, root / "bad", status=1)
            self.assertFalse(bad["component"]["accepted"])
            self.assertIn("postcondition", bad["component"]["reason"])
            self.assertFalse((root / "bad").exists())

    def test_signed_inputs_in_the_application_and_its_contract(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""use io: read_all, write_all;

pub fn change(from: i32, to: i32) -> i64 {
    return to - from;
}

pub fn distance(raw: i32) -> i64 {
    if raw < 0 { return -raw; }
    return raw;
}

fn main() -> error with io {
    let bytes = read_all(0)?;
    let mut out = local_array[u8](16);
    let a = bytes[0: le i32];
    let b = bytes[4: le i32];
    out[0: le i64] = change(a, b);
    out[8: le i64] = distance(b);
    write_all(1, out)?;
    return 0;
}
""")
            change, distance = root / "change.peli", root / "distance.peli"
            change.write_text("""fn change(from: u32, to: u32) -> i64
    stack 0
    ensures result == (to as i32) - (from as i32);
""")
            distance.write_text("""fn distance(raw: u32) -> i64
    stack 0
    ensures (raw as i32) < 0 ==> result == -((raw as i32)),
        !((raw as i32) < 0) ==> result == (raw as i32);
""")
            app, objects, proof = (root / name for name in ("app", "objects", "proof"))
            subprocess.run([PEL, "build", root, "-o", app, "--objects", objects], check=True, timeout=30)
            for x, y in ((2**31 - 1, -2**31), (-2**31, 2**31 - 1), (-1, 0), (0, -1)):
                inputs = x.to_bytes(4, "little", signed=True) + y.to_bytes(4, "little", signed=True)
                output = subprocess.run([app], input=inputs, capture_output=True, check=True, timeout=5).stdout
                self.assertEqual(output, (y - x).to_bytes(8, "little", signed=True) + abs(y).to_bytes(8, "little"))
            result = self.invoke(PEL, "check", root, "change", "distance", "--exact-result", "--out", proof, "--json")
            self.assertEqual(result["program_status"], "open")
            image = objects / "pel.program.o"
            replay = (PEL, "verify", proof, change, distance, "--program", app, "--object", image, "--json")
            received = self.invoke(*replay, "--python")
            self.assertTrue(received["accepted"])
            self.assertEqual([item["component"]["receipt"]["Linked"] for item in received["components"]],
                             [hashlib.sha256(app.read_bytes()).hexdigest()] * 2)
            change.write_text(change.read_text().replace(" - ", " + "))
            refused = self.invoke(*replay, status=1)
            self.assertFalse(refused["accepted"])
            self.assertEqual([item["component"]["accepted"] for item in refused["components"]], [False, True])

    def test_unsigned_and_signed_comparisons_can_share_flags(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""use io: read_all, write_all;

pub fn ordered_bits(x: usize, y: usize) -> usize {
    if x < y {
        if (x as i64) < (y as i64) { return 1; }
        return 2;
    }
    return 3;
}

pub fn threshold(x: usize) -> usize {
    if x >= 15 {
        if (x as i64) < 15 { return 5; }
        return 7;
    }
    return 11;
}

fn main() -> error with io {
    let data = read_all(0)?;
    let x = data[0: le u64];
    let y = data[8: le u64];
    let mut out = local_array[u8](16);
    out[0: le u64] = ordered_bits(x, y);
    out[8: le u64] = threshold(x);
    return write_all(1, out);
}
""")
            bits, threshold = (root / name for name in ("ordered_bits.peli", "threshold.peli"))
            bits.write_text("""fn ordered_bits(x: usize, y: usize) -> usize
    stack 0
    ensures x < y && (x as i64) < (y as i64) ==> result == 1,
        x < y && !((x as i64) < (y as i64)) ==> result == 2,
        x >= y ==> result == 3;
""")
            threshold.write_text("""fn threshold(x: usize) -> usize
    stack 0
    ensures x >= 15 && (x as i64) < 15 ==> result == 5,
        x >= 15 && !((x as i64) < 15) ==> result == 7,
        x < 15 ==> result == 11;
""")
            app, objects, proof = (root / name for name in ("app", "objects", "proof"))
            subprocess.run([PEL, "build", root, "-o", app, "--objects", objects], check=True, timeout=30)
            high = 1 << 63
            for x, y, first, second in ((0, high, 2, 11), (high, high + 1, 1, 5), (15, 15, 3, 7)):
                data = x.to_bytes(8, "little") + y.to_bytes(8, "little")
                reply = subprocess.run([app], input=data, capture_output=True, check=True, timeout=5)
                self.assertEqual(reply.stdout, first.to_bytes(8, "little") + second.to_bytes(8, "little"))
            result = self.invoke(PEL, "check", root, "ordered_bits", "threshold", "--exact-result", "--out", proof, "--json")
            self.assertEqual(result["program_status"], "open")
            replay = (PEL, "verify", proof, bits, threshold, "--object", objects / "pel.program.o", "--program", app, "--json")
            received = self.invoke(*replay)
            linked = hashlib.sha256(app.read_bytes()).hexdigest()
            self.assertTrue(received["accepted"])
            self.assertEqual([item["component"]["receipt"]["Linked"] for item in received["components"]], [linked] * 2)
            bits.write_text(bits.read_text().replace("result == 2", "result == 1"))
            refused = self.invoke(*replay, status=1)
            self.assertEqual([item["component"]["accepted"] for item in refused["components"]], [False, True])

    def test_short_packed_read_keeps_the_error_path(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            path = root / "main.pel"
            path.write_text("""pub fn field(a: &[u8], i: usize) -> usize {
    match try a[i: le u16] {
        ok(v) { return v; }
        error(code) { return code; }
    }
}

fn main() -> error {
    if field("ABC", 1) != 17218 { return 1; }
    if field("ABC", 2) != 34 { return 2; }
    if field("ABC", 18446744073709551615) != 34 { return 3; }
    return 0;
}
""")
            page = root / "field.peli"
            page.write_text("""fn field(a: &[u8], i: usize) -> usize
    stack 0
    ensures i > a.len() ==> result == 34,
        i <= a.len() && a.len() - i < 2 ==> result == 34,
        i <= a.len() && a.len() - i >= 2 ==> result == a[i: le u16];
""")
            app, objects, proof = (root / name for name in ("app", "objects", "proof"))
            subprocess.run([PEL, "build", root, "-o", app, "--objects", objects], check=True, timeout=30)
            subprocess.run([app], check=True, timeout=5)
            check = self.invoke(PEL, "check", root, "field", "--exact-result", "--out", proof, "--json")
            self.assertEqual(check["program_status"], "open")
            self.assertEqual((proof / "program").read_bytes(), app.read_bytes())
            image = objects / "pel.program.o"
            self.assertEqual((proof / "component.o").read_bytes(), image.read_bytes())
            replay = (PEL, "verify", proof, page, "--program", app, "--object", image, "--json")
            received = self.invoke(*replay)
            self.assertTrue(received["accepted"])
            self.assertEqual(received["receipt"]["Linked"], check["component"]["receipt"]["Linked"])
            law = page.read_text()
            page.write_text(law.replace("le u16", "be u16"))
            self.assertFalse(self.invoke(*replay, status=1)["accepted"])
            page.write_text(law.replace("result == 34", "result == 0", 1))
            self.assertFalse(self.invoke(*replay, status=1)["accepted"])

    def test_packet_fields_and_ordered_checks(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            path = root / "main.pel"
            path.write_text(SOURCE)
            bundle = root / "proof"
            check = [PEL, "check", root, "size", "tag", "--exact-result", "--json"]
            size, tag = self.invoke(*check, "--out", bundle)["components"]
            self.assertIn("data.len() >= 2 ==> result == data[0] << 8 | data[1]", size["declaration"])
            self.assertIn("ensures result <= 255,", tag["declaration"])
            self.assertIn("at < data.len() && data[at] != 0 ==> 1 <= data[at]", tag["declaration"])
            self.assertIn("at >= data.len() ==> result == 0", tag["declaration"])
            program = bundle / "program"
            image = bundle / "component.o"
            pages = [bundle / "symbols" / name / "contract.peli" for name in ("size", "tag")]
            verify = [PEL, "verify", bundle, *pages, "--object", image, "--program", program, "--json"]
            replay = self.invoke(*verify, "--python")
            self.assertTrue(replay["accepted"])
            for original, received in zip((size, tag), replay["components"], strict=True):
                self.assertEqual(original["program_status"], "open")
                self.assertNotIn("requires", original["declaration"])
                saved = original["component"]["receipt"]
                seen = received["component"]["receipt"]
                self.assertTrue(seen["Python"])
                for name in ("Image", "Linked", "Interface", "Steps"):
                    self.assertEqual(saved[name], seen[name])
            other = root / "changed.peli"
            other.write_text(size["declaration"].replace("| data[1]", "| data[0]"))
            verify[3] = other
            rejected = self.invoke(*verify, status=1)["components"]
            self.assertFalse(rejected[0]["component"]["accepted"])
            self.assertTrue(rejected[1]["component"]["accepted"])
            unsafe = SOURCE.replace("if data.len() < 2", "let unused = data[2]; if data.len() < 2")
            path.write_text(unsafe.replace("at < data.len() && data[at] != 0",
                                           "data[at] != 0 && at < data.len()"))
            size, tag = self.invoke(*check, status=1)["components"]
            for report, bound in ((size, "2 < data.len()"), (tag, "at < data.len()")):
                self.assertIn(bound + ",", report["declaration"])
                self.assertNotIn("requires", report["declaration"])
                self.assertFalse(report["component"]["accepted"])
                self.assertNotIn("receipt", report["component"])


if __name__ == "__main__":
    unittest.main()
