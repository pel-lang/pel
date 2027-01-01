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

    def test_offset_uses_the_bound_at_every_index(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""pub fn offset(readings: &mut [u8], floor: usize) -> usize
    requires forall k in 0..readings.len(): readings[k] >= floor
{
    for i in 0..readings.len() { readings[i] = readings[i] - floor; }
    return readings.len();
}

fn main() -> error {
    let mut data = local_array[u8](256);
    for n in 0..257 {
        for i in 0..256 { data[i] = i; }
        if offset(data[n..], n) != 256 - n { return 1; }
        for i in 0..n { if data[i] != i { return 2; } }
        for i in n..256 { if data[i] != i - n { return 3; } }
    }
    return 0;
}
""")
            page = root / "offset.peli"
            declaration = """fn offset(readings: &mut [u8], floor: usize) -> usize
    stack 0
    requires forall k in 0..readings.len(): readings[k] >= floor
    ensures result == readings.len(),
        forall i in 0..readings.len(): readings[i] == old(readings[i]) - floor;
"""
            page.write_text(declaration)
            image = root / "objects" / "pel.program.o"
            program = root / "run"
            proof = root / "proof"
            calls = root / "calls.json"
            self.invoke(PEL, "build", root, "--without-search", "--objects", image.parent,
                        "--obligations", calls, "-o", program)
            self.assertGreater(json.loads(calls.read_bytes())["functions"]["offset"]["direct_branches"], 0)
            self.invoke(program)
            check = [PEL, "check", page, "--object", image, "--json"]
            report, = self.invoke(*check, "--out", proof)
            self.assertTrue(report["proved"])
            verify = [PEL, "verify", proof, page, "--object", image, "--program", program, "--json"]
            received = self.invoke(*verify)
            self.assertTrue(received["accepted"])
            receipt = received["receipt"]
            self.assertEqual(receipt["Image"], report["receipt"]["Image"])
            self.assertEqual(receipt["Linked"], hashlib.sha256(program.read_bytes()).hexdigest())
            self.assertEqual(receipt["Interface"], hashlib.sha256(page.read_bytes()).hexdigest())
            for wrong, reason in (
                (declaration.replace("0..readings.len()", "1..readings.len()", 1), "cannot exclude a trap"),
                (declaration.replace(" - floor", ""), "cannot prove"),
            ):
                page.write_text(wrong)
                report, = self.invoke(*check, status=1)
                self.assertFalse(report["proved"])
                self.assertIn(reason, report["reason"])
                self.assertFalse(self.invoke(*verify, status=1)["accepted"])

    def test_filtered_bytes_follow_the_original_prefix_count(self):
        app = PEL.parents[1] / "examples/denul"
        expected = app / "compact.peli"
        data = bytes([0, 0, 255, 0, 42, 0, 0, 88, 0]) * 8193
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            images = set()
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
                    images.add(receipt["Image"])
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

            self.assertEqual(len(images), 2)

    def test_filter_bounds_come_from_the_input_byte_type(self):
        example = PEL.parents[1] / "examples/denul"
        source = (example / "main.pel").read_text()
        original = (example / "compact.peli").read_text()
        data = bytes(range(256)) * 3
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            for condition, output in (("< 256", data), (">= 256", b"")):
                with self.subTest(condition=condition):
                    work = root / ("keep" if output else "discard")
                    app = work / "src"
                    app.mkdir(parents=True)
                    (app / "main.pel").write_text(source.replace("!= 0", condition))
                    policy = work / "expected.peli"
                    policy.write_text(original.replace("!= 0", condition))
                    obj, program = work / "obj", work / "filter"
                    self.invoke(PEL, "build", app, "--objects", obj, "-o", program)
                    result = subprocess.run([program], input=data, capture_output=True, check=True, timeout=15)
                    self.assertEqual(result.stdout, output)
                    proof = work / "proof"
                    report = self.invoke(PEL, "check", app, "compact", "--exact-result",
                                         "--out", proof, "--json")
                    self.assertEqual(report["declaration"], policy.read_text())
                    self.assertGreater(report["direct_branches"], 0)
                    image = obj / "pel.program.o"
                    verified = self.invoke(PEL, "verify", proof, policy, "--object", image,
                                           "--program", program, "--json")
                    self.assertTrue(verified["accepted"])
                    self.assertEqual(report["component"]["receipt"]["Image"],
                                     verified["receipt"]["Image"])
                    policy.write_text(original)
                    wrong = self.invoke(PEL, "check", policy, "--object", image, "--json", status=1)
                    self.assertFalse(wrong[0]["proved"])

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

    def test_wide_constant_stores_preserve_the_suffix(self):
        for kind, value, flags in (("u8", 0, ()), ("u16", 49734, ("--without-search",))):
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as home:
                root = Path(home)
                (root / "main.pel").write_text(f"""pub fn mark(data: &mut [{kind}], span: &[u8]) -> usize
    requires span.len() <= data.len()
{{
    for i in 0..span.len() {{ data[i] = {value}; }}
    return span.len();
}}

fn main() -> error {{
    let mut data = local_array[{kind}](67);
    let mut span = local_array[u8](67);
    for i in 0..67 {{ span[i] = 123; }}
    for n in 0..68 {{
        for i in 0..67 {{ data[i] = i + 1; }}
        if mark(data, span[..n]) != n {{ return 1; }}
        for i in 0..n {{ if data[i] != {value} {{ return 2; }} }}
        for i in n..67 {{ if data[i] != i + 1 {{ return 3; }} }}
    }}
    return 0;
}}
""")
                program, image, proof = root / "run", root / "objects" / "pel.program.o", root / "proof"
                self.invoke(PEL, "build", root, *flags, "--objects", image.parent, "-o", program)
                self.invoke(program)
                report = self.invoke(PEL, "check", root, "mark", *flags, "--exact-result", "--json", "--out", proof)
                page = root / "expected.peli"
                policy = f"""fn mark(data: &mut [{kind}], span: &[u8]) -> usize
    stack 0
    requires span.len() <= data.len()
    ensures result == span.len(),
        forall j in 0..span.len(): data[j] == {value},
        forall j in span.len()..data.len(): data[j] == old(data[j]);
"""
                self.assertEqual(report["declaration"], policy)
                page.write_text(policy)
                verify = (PEL, "verify", proof, page, "--object", image, "--program", program, "--json")
                result = self.invoke(*verify)
                self.assertTrue(result["accepted"])
                self.assertEqual(result["receipt"]["Image"], report["component"]["receipt"]["Image"])
                page.write_text(policy.replace(f"== {value},", "== 7,"))
                self.assertFalse(self.invoke(*verify, status=1)["accepted"])

    def test_runtime_fills_cover_blocks_and_tails(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""pub fn paint(data: &mut [u8], n: usize, tone: u8) -> usize
    requires n <= data.len()
{
    for i in 0..n { data[i] = tone; }
    return n;
}

pub fn reset(level: u16, pixels: &mut [u16]) -> usize {
    for i in 0..pixels.len() { pixels[i] = level; }
    return pixels.len();
}

fn main() -> error {
    let mut data = local_array[u8](67);
    let mut pixels = local_array[u16](67);
    for n in 0..68 {
        for i in 0..67 { data[i] = i; pixels[i] = i; }
        let tone = 255 - n;
        let level = 65535 - 257 * n;
        if paint(data, n, tone) != n { return 1; }
        if reset(level, pixels[..n]) != n { return 2; }
        for i in 0..n { if data[i] != tone || pixels[i] != level { return 3; } }
        for i in n..67 { if data[i] != i || pixels[i] != i { return 4; } }
    }
    return 0;
}
""")
            for mode, flags in (("default", ()), ("ordinary", ("--without-search",))):
                with self.subTest(mode=mode):
                    program = root / mode
                    image = root / (mode + "-objects") / "pel.program.o"
                    proof = root / (mode + "-proof")
                    self.invoke(PEL, "build", root, *flags, "--objects", image.parent, "-o", program)
                    self.invoke(program)
                    report = self.invoke(PEL, "check", root, "paint", "reset", *flags,
                                         "--exact-result", "--json", "--out", proof)
                    paint, reset = report["components"]
                    self.assertIn("ensures result == n,", paint["declaration"])
                    self.assertIn("forall j in 0..n: data[j] == tone,", paint["declaration"])
                    self.assertIn("forall j in n..data.len(): data[j] == old(data[j])", paint["declaration"])
                    self.assertIn("ensures result == pixels.len(),", reset["declaration"])
                    self.assertIn("forall j in 0..pixels.len(): pixels[j] == level,", reset["declaration"])
                    first, second = [proof / "symbols" / name / "contract.peli" for name in ("paint", "reset")]
                    files = ["--object", image, "--program", program, "--json"]
                    self.assertTrue(self.invoke(PEL, "verify", proof, first, second, *files)["accepted"])
                    wrong = root / "wrong.peli"
                    wrong.write_text(paint["declaration"].replace("== tone,", "== 0,"))
                    refused = self.invoke(PEL, "verify", proof, wrong, second, *files, status=1)
                    self.assertFalse(refused["components"][0]["component"]["accepted"])
                    self.assertTrue(refused["components"][1]["component"]["accepted"])

    def test_range_writes_keep_status_and_both_untouched_regions(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            (root / "main.pel").write_text("""fn mark(flags: &mut [u8], low: usize, high: usize) -> error
    requires low <= high, high <= flags.len()
{
    for k in low..high { flags[k] = 250; }
    return 19;
}

pub fn tint(samples: &mut [u16], low: usize, high: usize, level: u16) -> error
    requires low <= high, high <= samples.len()
{
    for k in low..high { samples[k] = level; }
    return 0;
}

fn main() -> error {
    let mut flags = local_array[u8](37);
    let mut samples = local_array[u16](37);
    for high in 0..38 {
        for low in 0..high + 1 {
            for k in 0..37 { flags[k] = k; samples[k] = k; }
            match try mark(flags, low, high) {
                ok { return 1; }
                error(code) { if code != 19 { return 2; } }
            }
            let level = 65535 - high;
            tint(samples, low, high, level)?;
            for k in 0..37 {
                if low <= k && k < high {
                    if flags[k] != 250 || samples[k] != level { return 3; }
                } else if flags[k] != k || samples[k] != k { return 4; }
            }
        }
    }
    return 0;
}
""")
            program, image, proof = root / "run", root / "obj/pel.program.o", root / "proof"
            keep = ("--keep-call", "main.mark")
            self.invoke(PEL, "build", root, *keep, "-o", program, "--objects", image.parent)
            self.invoke(program)
            report = self.invoke(PEL, "check", root, "main.mark", "tint", *keep,
                                 "--exact-result", "--json", "--out", proof)
            self.assertEqual(report["program_status"], "open")
            pages = []
            for item, data, value, result in zip(report["components"], ("flags", "samples"),
                                                 ("250", "level"), ("19", "0"), strict=True):
                self.assertTrue(item["component"]["accepted"])
                text = item["declaration"]
                self.assertIn("-> error", text)
                self.assertIn(f"ensures result == {result},", text)
                self.assertIn(f"forall j in 0..low: {data}[j] == old({data}[j])", text)
                self.assertIn(f"forall j in low..high: {data}[j] == {value}", text)
                self.assertIn(f"forall j in high..{data}.len(): {data}[j] == old({data}[j])", text)
                pages.append(root / (item["symbol"] + ".peli"))
                pages[-1].write_text(text)
            receive = [PEL, "verify", proof, *pages, "--object", image, "--program", program, "--json"]
            self.assertTrue(self.invoke(*receive)["accepted"])
            pages[0].write_text(pages[0].read_text().replace("result == 19", "result == 0"))
            pages[1].write_text(pages[1].read_text().replace("0..low", "0..high"))
            rejected = self.invoke(*receive, status=1)
            for item in rejected["components"]:
                self.assertFalse(item["component"]["accepted"])
                self.assertNotIn("receipt", item["component"])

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
