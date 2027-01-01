import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
SOURCE = """pub fn encode(src: &[u64], key: usize, dst: &mut [u64]) -> usize
    requires src.len() <= dst.len()
    ensures result <= dst.len()
{
    for i in 0..src.len() {
        let item = src[i];
        dst[i] = item ^ key;
    }
    return src.len();
}

pub fn flip(dst: &mut [u64], key: usize, n: usize) -> usize
    requires n <= dst.len()
{
    for i in 0..n { dst[i] = dst[i] ^ key; }
    return n;
}

fn main() -> error {
    let mut src = local_array[u64](4);
    let mut dst = local_array[u64](6);
    for i in 0..4 { src[i] = 11 * i; }
    dst[4] = 42;
    dst[5] = 17;
    if encode(src[..0], 5, dst) != 0 || dst[0] != 0 { return 1; }
    if encode(src, 5, dst) != 4 { return 2; }
    for i in 0..4 { if dst[i] != (src[i] ^ 5) { return 3; } }
    if dst[4] != 42 || dst[5] != 17 { return 4; }
    if flip(dst, 5, 0) != 0 || dst[0] != 5 { return 5; }
    if flip(dst, 5, 4) != 4 { return 6; }
    for j in 0..4 { if dst[j] != ((src[j] ^ 5) ^ 5) { return 7; } }
    if dst[4] != 42 || dst[5] != 17 { return 8; }
    return 0;
}
"""


class UpdateResult(unittest.TestCase):
    def invoke(self, *command, status=0):
        result = subprocess.run(command, capture_output=True, timeout=120)
        self.assertEqual(result.returncode, status, (result.stdout[-700:], result.stderr[-700:]))
        if "--json" in command:
            return json.loads(result.stdout)

    def test_filtered_bytes_follow_the_original_prefix_count(self):
        app = PEL.parents[1] / "examples/denul"
        expected = app / "compact.peli"
        data = bytes([0, 0, 255, 0, 42, 0, 0, 88, 0]) * 8193
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            for mode, flags in (("default", ()), ("ordinary", ("--without-search",))):
                with self.subTest(mode=mode):
                    program = root / mode
                    obj = root / (mode + "-obj")
                    proof = root / (mode + "-proof")
                    self.invoke(PEL, "build", app, *flags, "--objects", obj, "-o", program)
                    run = subprocess.run([program], input=data, capture_output=True, check=True, timeout=15)
                    self.assertEqual(run.stdout, data.replace(b"\0", b""))
                    self.assertFalse(run.stderr)
                    result = self.invoke(PEL, "check", app, "compact", *flags, "--exact-result",
                                         "--out", proof, "--json")
                    self.assertEqual(result["declaration"], expected.read_text())
                    self.assertGreater(result["direct_branches"], 0)
                    self.assertEqual(result["program_status"], "open")
                    options = ["--program", program, "--object", obj / "pel.program.o", "--json"]
                    checked = self.invoke(PEL, "verify", proof, expected, *options)
                    self.assertTrue(checked["accepted"])
                    receipt = checked["receipt"]
                    self.assertEqual(receipt["Linked"], hashlib.sha256(program.read_bytes()).hexdigest())
                    for key in ("Image", "Linked", "Interface", "Steps"):
                        self.assertEqual(receipt[key], result["component"]["receipt"][key])
                    for before, after in (
                        ("!= 0", "!= 42"),
                        ("kept(data, i)", "i"),
                        ("== old(data[j])", "== 0"),
                    ):
                        text = expected.read_text()
                        self.assertIn(before, text)
                        wrong = root / "wrong.peli"
                        wrong.write_text(text.replace(before, after))
                        refused = self.invoke(PEL, "verify", proof, wrong, *options, status=1)
                        self.assertFalse(refused["accepted"])

    def test_compaction_preserves_the_remainder_of_the_slice(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            source = root / "main.pel"
            source.write_text("""pub fn compact(bytes: &mut [u8], start: usize, count: usize) -> usize
    requires start <= bytes.len(), count <= bytes.len() - start
{
    for i in 0..count { bytes[i] = bytes[start + i]; }
    return count;
}

fn main() -> error {
    let mut data = local_array[u8](67);
    for start in 0..68 {
        for count in 0..68 - start {
            for i in 0..67 { data[i] = i; }
            if compact(data, start, count) != count { return 1; }
            for j in 0..count { if data[j] != start + j { return 2; } }
            for j in count..67 { if data[j] != j { return 3; } }
        }
    }
    return 0;
}
""")
            page = root / "expected.peli"
            wanted = """fn compact(bytes: &mut [u8], start: usize, count: usize) -> usize
    stack 0
    requires start <= bytes.len(), count <= bytes.len() - start
    ensures result == count,
        forall j in 0..count: bytes[j] == old(bytes[start + j]),
        forall j in count..bytes.len(): bytes[j] == old(bytes[j]);
"""
            for mode, flags in (("default", ()), ("ordinary", ("--without-search",))):
                with self.subTest(mode=mode):
                    program = root / mode
                    obj = root / (mode + "-obj")
                    proof = root / (mode + "-proof")
                    self.invoke(PEL, "build", root, *flags, "--objects", obj, "-o", program)
                    self.invoke(program)
                    result = self.invoke(PEL, "check", root, "compact", *flags, "--exact-result",
                                         "--out", proof, "--json")
                    self.assertEqual(result["program_status"], "open")
                    self.assertEqual(result["direct_branches"], 1)
                    self.assertEqual(result["declaration"], wanted)
                    page.write_text(wanted)
                    verify = [PEL, "verify", proof, page, "--program", program,
                              "--object", obj / "pel.program.o", "--json"]
                    receipt = self.invoke(*verify)["receipt"]
                    for key in ("Image", "Linked", "Steps", "Interface"):
                        self.assertEqual(receipt[key], result["component"]["receipt"][key])
                    page.write_text(wanted.replace("old(bytes[start + j])", "old(bytes[j])"))
                    refused = self.invoke(*verify, status=1)
                    self.assertFalse(refused["accepted"])
                    self.assertNotIn("receipt", refused)

    def test_masked_byte_stores_cover_the_tail_and_preserve_the_suffix(self):
        for change, expected, wrong in (("& 63", "i % 64", "& 31"), ("^ 178", "(i ^ 50)", "^ 179")):
            with self.subTest(change=change):
                self.check_mask(change, expected, wrong)

    def check_mask(self, change, expected_value, wrong):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            source = root / "main.pel"
            program = root / "transform"
            image = root / "objects" / "pel.program.o"
            proof = root / "proof"
            source.write_text("""pub fn strip(data: &mut [u8], n: usize) -> usize
    requires n <= data.len()
{
    for i in 0..n { data[i] = data[i] CHANGE; }
    return n;
}

fn main() -> error {
    let mut data = local_array[u8](70);
    for n in 0..71 {
        for i in 0..70 { data[i] = i + 128; }
        if strip(data, n) != n { return 1; }
        for i in 0..n { if data[i] != EXPECTED { return 2; } }
        for i in n..70 { if data[i] != i + 128 { return 3; } }
    }
    return 0;
}
""".replace("CHANGE", change).replace("EXPECTED", expected_value))
            flags = ("--keep-call", "strip")
            self.invoke(PEL, "build", root, *flags, "--objects", image.parent, "-o", program)
            self.invoke(program)
            checked = self.invoke(PEL, "check", root, "strip", *flags, "--exact-result", "--json", "--out", proof)
            self.assertGreater(checked["direct_branches"], 0)
            self.assertEqual(checked["program_status"], "open")
            expected = root / "expected.peli"
            expected.write_text(f"""fn strip(data: &mut [u8], n: usize) -> usize
    stack 0
    requires n <= data.len()
    ensures result == n,
        forall j in 0..n: data[j] == (old(data[j]) {change}),
        forall j in n..data.len(): data[j] == old(data[j]);
""")
            verify = (PEL, "verify", proof, expected, "--object", image, "--program", program, "--json")
            result = self.invoke(*verify)
            self.assertTrue(result["accepted"])
            self.assertEqual(result["receipt"]["Interface"], hashlib.sha256(expected.read_bytes()).hexdigest())
            self.assertEqual(checked["component"]["receipt"]["Interface"],
                             hashlib.sha256(checked["declaration"].encode()).hexdigest())
            for key in ("Linked", "Image", "Model", "Steps"):
                self.assertEqual(result["receipt"][key], checked["component"]["receipt"][key])
            expected.write_text(expected.read_text().replace(change, wrong))
            self.assertFalse(self.invoke(*verify, status=1)["accepted"])

    def test_grouped_stores_and_scalar_tails(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""pub fn transfer(src: &[u64], dst: &mut [u64]) -> usize
    requires src.len() <= dst.len()
{
    for i in 0..src.len() { dst[i] = src[i]; }
    return src.len();
}

pub fn fill(dst: &mut [u64], n: usize, value: usize) -> usize
    requires n <= dst.len()
{
    for i in 0..n { dst[i] = value; }
    return n;
}

fn main() -> error {
    let mut src = local_array[u64](19);
    let mut dst = local_array[u64](24);
    for k in 0..19 { src[k] = k ^ 19; }
    if fill(dst, 24, 113) != 24 { return 1; }
    for n in 0..20 {
        if transfer(src[..n], dst) != n { return 2; }
        for i in 0..n { if dst[i] != src[i] { return 3; } }
        for i in n..24 { if dst[i] != 113 { return 4; } }
        if fill(dst, n, 113) != n { return 5; }
        for i in 0..24 { if dst[i] != 113 { return 6; } }
    }
    return 0;
}
""")
            for mode, flags in (("default", ()), ("ordinary", ("--without-search",))):
                with self.subTest(mode=mode):
                    proof = root / (mode + "-proof")
                    program = root / mode
                    self.invoke(PEL, "build", root, *flags, "-o", program)
                    self.invoke(program)
                    report = self.invoke(PEL, "check", root, "transfer", "fill", "--exact-result",
                                         *flags, "--json", "--out", proof)
                    self.assertEqual((proof / "program").read_bytes(), program.read_bytes())
                    copy, fill = report["components"]
                    self.assertIn("dst[j] == src[j]", copy["declaration"])
                    self.assertIn("dst[j] == value", fill["declaration"])
                    for item in (copy, fill):
                        self.assertIn("dst[j] == old(dst[j])", item["declaration"])
                        self.assertTrue(item["component"]["accepted"])

    def test_receive_the_program_and_refuse_a_different_map(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            source = root / "main.pel"
            source.write_text(SOURCE)
            proof = root / "proof"
            image = root / "objects" / "pel.program.o"
            program = root / "program"
            self.invoke(PEL, "build", root, "--objects", image.parent, "-o", program)
            self.invoke(program)
            check = [PEL, "check", root, "encode", "flip", "--exact-result", "--json"]
            encode, flip = self.invoke(*check, "--out", proof)["components"]
            self.assertEqual(image.read_bytes(), (proof / "component.o").read_bytes())
            self.assertEqual(program.read_bytes(), (proof / "program").read_bytes())
            self.assertIn("ensures result <= dst.len(), result == src.len()", encode["declaration"])
            self.assertIn("dst[j] == src[j] ^ key", encode["declaration"])
            self.assertIn("dst[j] == old(dst[j]) ^ key", flip["declaration"])
            self.assertIn("forall j in n..dst.len(): dst[j] == old(dst[j])", flip["declaration"])
            pages = [proof / "symbols" / name / "contract.peli" for name in ("encode", "flip")]
            verify = [PEL, "verify", proof, *pages, "--object", image, "--program", program, "--json"]
            replay = self.invoke(*verify, "--python")
            for before, after in zip((encode, flip), replay["components"], strict=True):
                self.assertEqual(before["program_status"], "open")
                receipt = after["component"]["receipt"]
                self.assertTrue(receipt["Python"])
                for field in ("Image", "Linked", "Interface", "Steps"):
                    self.assertEqual(receipt[field], before["component"]["receipt"][field])

            source.write_text(SOURCE.replace(" ^ key", " | key", 1).replace("] ^ 5", "] | 5"))
            other = root / "different"
            self.invoke(PEL, "build", root, "--objects", other, "-o", root / "altered")
            self.invoke(root / "altered")
            result = self.invoke(PEL, "check", pages[0], "--object", other / image.name, "--json", status=1)
            self.assertFalse(result[0]["proved"])
            changed = self.invoke(*check)["components"]
            self.assertIn("dst[j] == src[j] | key", changed[0]["declaration"])
            self.assertNotEqual(encode["component"]["receipt"]["Image"], changed[0]["component"]["receipt"]["Image"])

            source.write_text(SOURCE.replace("ensures result <= dst.len()", "ensures result == 0"))
            report = self.invoke(PEL, "check", root, "encode", "--exact-result", "--json", status=1)
            self.assertIn("ensures result == 0,", report["declaration"])
            self.assertFalse(report["component"]["accepted"])


if __name__ == "__main__":
    unittest.main()
