from bisect import bisect_right
import json
import struct
from pathlib import Path
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
COMPILER = ROOT / "target/release/pel-compiler"
SOURCE = """pub fn finish(start: usize, end: usize) -> usize
    requires start <= end
    ensures result == end
{
    return start + (end - start);
}

fn main() -> error {
    if finish(3, 9) != 9 { return 1; }
    if finish(5, 5) != 5 { return 2; }
    if finish(0, 18446744073709551615) != 18446744073709551615 { return 3; }
    return 0;
}
"""


class WithoutSearch(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source = self.root / "main.pel"
        self.source.write_text(SOURCE)

    def invoke(self, *command, status=0):
        result = subprocess.run(command, capture_output=True, cwd=self.root, timeout=90)
        self.assertEqual(result.returncode, status, (result.stdout[-700:], result.stderr[-700:]))
        return result

    def test_location_preserves_duplicate_starts_request_order_and_failures(self):
        source = self.root / "text"
        index = self.root / "index"
        offsets = self.root / "offsets"
        text = (b"alpha\nbeta\n" * 1400) + b"end"
        source.write_bytes(text)
        starts = [0] + [i + 1 for i, c in enumerate(text) if c == 10]

        def words(*values):
            return struct.pack(f"<{len(values)}Q", *values)

        def encode(starts):
            return words(0x3158494c, len(text), *starts)

        keys = [len(text), 0, 5, 6, 6, 11, 10, 1] * 517 + [2]
        repeated = sorted(starts + [6] * 37 + [11])
        expected = bytearray()
        for k in keys:
            line = bisect_right(repeated, k)
            expected.extend(words(line, k - repeated[line - 1] + 1))
        bad = repeated.copy()
        bad[-2] = 0
        modes = (("default", []), ("ordinary", ["--without-search"]), ("direct", ["--keep-call", "after"]))
        for name, flags in modes:
            with self.subTest(mode=name):
                app = self.root / name
                inventory = self.root / (name + ".json")
                self.invoke(PEL, "build", ROOT / "examples/location", *flags, "-o", app, "--obligations", inventory)
                symbol = json.loads(inventory.read_text())["functions"]["after"]
                self.assertEqual(symbol.get("symbol", "after"), "pel_body_after" if name == "direct" else "after")
                self.assertEqual(symbol["status"], "open")
                self.assertEqual(symbol.get("inlined", False), name == "default")
                self.assertEqual(symbol["direct_branches"], int(name != "default"))
                self.assertEqual(self.invoke(app, "--index", source).stdout, encode(starts))
                index.write_bytes(encode(repeated))
                offsets.write_bytes(words(*keys))
                self.assertEqual(self.invoke(app, index, offsets).stdout, expected)
                for data, request, reason in (
                    (encode(bad), b"\x01", b"invalid index\n"),
                    (encode(repeated), words(*keys) + b"\x01", b"incomplete offset\n"),
                    (encode(repeated), words(*keys, len(text) + 1), b"offset outside source\n"),
                ):
                    index.write_bytes(data)
                    offsets.write_bytes(request)
                    result = self.invoke(app, index, offsets, status=1)
                    self.assertEqual((result.stdout, result.stderr), (b"", reason))

    def test_records_keep_the_first_longest_across_blocks(self):
        path = self.root / "records"
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            with self.subTest(mode=name):
                app = self.root / name
                inventory = self.root / (name + ".json")
                self.invoke(PEL, "build", ROOT / "examples/records", *flags, "-o", app,
                            "--obligations", inventory)
                symbol = json.loads(inventory.read_text())["functions"]["delimiter"]
                self.assertEqual(symbol["status"], "open")
                self.assertEqual(symbol.get("inlined", False), name == "default")
                self.assertEqual(symbol["direct_branches"], int(name == "ordinary"))
                for data, width, stats in (
                    (b"", 0, b"0 0 0 0\n"),
                    (b"one\nthree\nseven\nend", 4, b"4 2 6 4\n"),
                    (b"\n" * 65537, 1, b"65537 0 1 0\n"),
                    (b"\0\n" + (b"x" * 65536 + b"\n") * 2 + b"y", 2, b"4 2 65537 2\n"),
                    (b"\n" + b"\xff" * 131075, 1, b"2 1 131075 1\n"),
                ):
                    path.write_bytes(data)
                    self.assertEqual(self.invoke(app, path, str(width)).stdout, stats)
                self.invoke(app, path, "NaN", status=1)

    def test_count_bytes_in_the_linked_stream_reader(self):
        project = ROOT / "examples/count"
        declaration = self.root / "expected.peli"
        declaration.write_text("""spec fn counting(s: &[u8], x: u8, n: usize) -> usize {
    if n == 0 { 0 } else { counting(s, x, n - 1) + if s[n - 1] == x { 1 } else { 0 } }
}
fn occurrences(data: &[u8], byte: u8) -> usize
    stack 0
    ensures result == counting(data, byte, data.len());
""")
        claims = []
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            base = self.root / name
            base.mkdir()
            app, obj, proof = base / "count", base / "objects", base / "proof"
            self.invoke(PEL, "build", project, *flags, "--objects", obj, "-o", app)
            for args, token, data in (
                ([], 10, b""),
                ([], 10, b"\n" * 65 + b"last"),
                (["0"], 0, bytes(range(256)) * 256 + b"\0\0"),
                (["255"], 255, b"\xff" * 65535),
            ):
                answer = subprocess.check_output([app, *args], input=data, timeout=10)
                self.assertEqual(answer, f"{data.count(bytes([token]))}\n".encode())
            self.invoke(app, "256", status=1)
            result = self.invoke(PEL, "check", project, "occurrences", *flags, "--exact-result",
                                 "--out", proof, "--json")
            report = json.loads(result.stdout)
            self.assertEqual(report["program_status"], "open")
            self.assertGreater(report["direct_branches"], 0)
            self.assertTrue(report["component"]["accepted"])
            receipt = report["component"]["receipt"]
            self.assertEqual(report["declaration"], declaration.read_text())
            verified = self.invoke(PEL, "verify", proof, declaration, "--object", obj / "pel.program.o",
                                   "--program", app, "--json")
            self.assertEqual(json.loads(verified.stdout)["receipt"]["Image"], receipt["Image"])
            claims.append(receipt)
        a, b = claims
        self.assertEqual(a["Interface"], b["Interface"])
        self.assertNotEqual(a["Image"], b["Image"])
        declaration.write_text(declaration.read_text().replace("== x", "!= x"))
        rejected = self.invoke(PEL, "verify", proof, declaration, "--object", obj / "pel.program.o",
                               "--program", app, "--json", status=1)
        self.assertFalse(json.loads(rejected.stdout)["accepted"])

    def test_compound_byte_count_in_the_linked_function(self):
        self.source.write_text("""pub fn whitespace(data: &[u8]) -> usize {
    let mut n = 0;
    for i in 0..data.len() {
        let b = data[i];
        if (9 <= b && b < 14) || b == 32 { n = n + 1; }
    }
    return n;
}

fn main() -> error with alloc {
    let mut data = allocate[u8](256 + 17)?;
    for i in 0..256 { data[i] = i; }
    for i in 256..data.len() { data[i] = 32; }
    if whitespace("") != 0 { return 1; }
    if whitespace(data) != 6 + 17 { return 2; }
    return 0;
}
""")
        declaration = self.root / "expected.peli"
        declaration.write_text("""spec fn counting(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        counting(s, n - 1) + if ((s[n - 1] >= 9 && s[n - 1] <= 13) || s[n - 1] == 32) { 1 } else { 0 }
    }
}
fn whitespace(data: &[u8]) -> usize
    stack 0
    ensures result == counting(data, data.len());
""")
        for name, flags in (("ordinary", ["--without-search"]), ("simd", [])):
            base = self.root / name
            base.mkdir()
            app, obj, proof = base / "app", base / "objects", base / "proof"
            options = ("--keep-call", "whitespace", *flags)
            self.invoke(PEL, "build", self.root, *options, "--objects", obj, "-o", app)
            self.invoke(app)
            result = self.invoke(PEL, "check", self.root, "whitespace", *options, "--exact-result",
                                 "--out", proof, "--json")
            report = json.loads(result.stdout)
            self.assertEqual(report["program_status"], "open")
            self.assertGreater(report["direct_branches"], 0)
            self.assertTrue(report["component"]["accepted"])
            words = struct.iter_unpack("<I", (proof / "body.bin").read_bytes())
            opcodes = {word & 0xffe0fc00 for word, in words}
            for opcode in (0x4e201c00, 0x4ea01c00):
                self.assertEqual(opcode in opcodes, name == "simd")
            verify = (PEL, "verify", proof, declaration, "--object", obj / "pel.program.o",
                      "--program", app, "--json")
            replay = json.loads(self.invoke(*verify, "--python").stdout)
            self.assertTrue(replay["accepted"])
            receipt = replay["receipt"]
            self.assertTrue(receipt["Python"])
            self.assertEqual(receipt["Replayed"], receipt["Steps"])
            self.assertEqual(receipt["Linked"], report["component"]["receipt"]["Linked"])
        declaration.write_text(declaration.read_text().replace("<= 13", "<= 12"))
        rejected = json.loads(self.invoke(*verify, status=1).stdout)
        self.assertFalse(rejected["accepted"])
        self.assertIn("does not prove this contract", rejected["reason"])

    def test_weighted_count_in_a_linked_program(self):
        self.source.write_text("""pub fn escaped_len(data: &[u8]) -> usize
    requires data.len() <= 65536
{
    let mut size = data.len();
    for i in 0..data.len() {
        let b = data[i];
        if b == 34 || b == 39 { size = size + 5; }
        else if b == 38 { size = size + 4; }
        else if b == 60 || b == 62 { size = size + 3; }
    }
    return size;
}

fn main() -> error with alloc {
    if escaped_len("x < y & z > w") != 23 { return 1; }
    if escaped_len("'abc'") != 15 { return 2; }
    let mut data = allocate[u8](256 + 17)?;
    for i in 0..256 { data[i] = i; }
    for i in 256..data.len() { data[i] = 34; }
    if escaped_len(data) != 378 { return 3; }
    return 0;
}
""")
        policy = self.root / "expected.peli"
        policy.write_text("""spec fn counting(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        counting(s, n - 1) +
            if s[n - 1] == 34 { 5 }
            else if s[n - 1] == 38 { 4 }
            else if s[n - 1] == 39 { 5 }
            else if s[n - 1] == 60 { 3 }
            else if s[n - 1] == 62 { 3 }
            else { 0 }
    }
}
fn escaped_len(data: &[u8]) -> usize
    stack 0
    requires data.len() <= 65536
    ensures data.len() + counting(data, data.len()) <= 18446744073709551615,
        result == data.len() + counting(data, data.len());
""")
        for kind, flags in (("fast", []), ("plain", ["--without-search"])):
            app = self.root / kind
            obj = self.root / (kind + ".objects")
            proof = self.root / (kind + ".proof")
            args = ["--keep-call", "escaped_len", *flags]
            self.invoke(PEL, "build", self.root, *args, "--objects", obj, "-o", app)
            self.invoke(app)
            check = self.invoke(PEL, "check", self.root, "escaped_len", "--exact-result",
                                *args, "--out", proof, "--json")
            report = json.loads(check.stdout)
            self.assertGreater(report["direct_branches"], 0)
            self.assertEqual(report["program_status"], "open")
            self.assertEqual(report["declaration"], policy.read_text())
            self.assertEqual(app.read_bytes(), (proof / "program").read_bytes())
            words = struct.iter_unpack("<I", (proof / "body.bin").read_bytes())
            lookup = any(word & 0xffe09c00 == 0x4e000000 for word, in words)
            self.assertEqual(lookup, kind == "fast")
            verify = [PEL, "verify", proof, policy, "--object", obj / "pel.program.o",
                      "--program", app, "--json"]
            answer = json.loads(self.invoke(*verify).stdout)
            self.assertTrue(answer["accepted"])
            self.assertEqual(answer["receipt"]["Linked"], report["component"]["receipt"]["Linked"])

        source = self.source.read_text()
        self.source.write_text(source.replace("    requires data.len() <= 65536\n", ""))
        claim = self.invoke(PEL, "check", self.root, "escaped_len", "--exact-result",
                            "--keep-call", "escaped_len", "--json", status=1)
        self.assertIn(b"cannot exclude a trap", claim.stdout)

    def test_complement_count_is_checked_through_the_tail(self):
        self.source.write_text("""pub fn count(data: &[u8]) -> usize {
    let mut n = 7;
    for i in 0..data.len() {
        if data[i] != 1 { n = n + 1; }
    }
    return n;
}

fn main() -> error {
    if count("") != 7 { return 1; }
    if count("ab") != 9 { return 2; }
    return 0;
}
""")
        result = self.invoke(PEL, "check", self.root, "count", "--exact-result", "--json")
        report = json.loads(result.stdout)
        self.assertTrue(report["component"]["accepted"])
        self.assertIn("!= x", report["declaration"])
        self.assertIn("7 + counting", report["declaration"])

    def test_large_initial_count_needs_room_for_every_hit(self):
        source = """pub fn count(data: &[u8]) -> usize {
    let mut n = 9223372036854775845;
    for i in 0..data.len() {
        if data[i] > 255 {
            let previous = n;
            n = 1 + previous;
        }
    }
    return n;
}

fn main() -> error {
    if count("abc") != 9223372036854775845 { return 1; }
    return 0;
}
"""
        for limit, status in ((255, 0), (254, 1)):
            self.source.write_text(source.replace("> 255", f"> {limit}"))
            result = self.invoke(PEL, "check", self.root, "count", "--exact-result", "--json", status=status)
            report = json.loads(result.stdout)
            self.assertIn(f"counting(data, {limit}, data.len()) <=", report["declaration"])
            self.assertEqual(report["component"]["accepted"], not status)
            if status:
                self.assertIn("cannot exclude a trap", report["component"]["reason"])

    def test_ordinary_and_checked_images_follow_the_selected_mode(self):
        results = []
        for name, flags in (("default", []), ("ordinary", ["--without-search"])):
            folder = self.root / name
            folder.mkdir()
            out = folder / "app"
            objects = folder / "objects"
            proof = folder / "proof"
            self.invoke(PEL, "build", self.root, *flags, "--objects", objects, "-o", out)
            self.invoke(out)
            self.invoke(PEL, "run", self.source, *flags)
            expected = folder / "expected.o"
            self.invoke(COMPILER, "object", "--entry", "main", "--abi", "mixed", "--ranges",
                        *flags, self.source, "-o", expected)
            image = (objects / "pel.program.o").read_bytes()
            self.assertEqual(image, expected.read_bytes())
            result = self.invoke(PEL, "check", self.root, "finish", "--exact-result", *flags,
                                 "--out", proof, "--json")
            report = json.loads(result.stdout)
            self.assertTrue(report["component"]["accepted"])
            self.assertEqual((proof / "component.o").read_bytes(), image)
            self.assertEqual((proof / "program").read_bytes(), out.read_bytes())
            results.append(report["component"]["receipt"])
        searched, ordinary = results
        self.assertEqual(searched["Interface"], ordinary["Interface"])
        self.assertNotEqual(searched["Image"], ordinary["Image"])
        self.assertLess(searched["Bytes"], ordinary["Bytes"])
        proof = self.root / "default/proof"
        other = self.root / "ordinary"
        rejected = self.invoke(PEL, "verify", proof, proof / "contract.peli",
                               "--object", other / "objects/pel.program.o", "--program", other / "app",
                               "--json", status=1)
        self.assertFalse(json.loads(rejected.stdout)["accepted"])

    def test_read_only_early_exits(self):
        self.source.write_text("""pub fn first_byte(a: &[u8], start: usize, x: usize) -> usize
    ensures result <= a.len(), result < a.len() ==> a[result] == x,
            start <= a.len() ==> start <= result, a.len() <= start ==> result == a.len(),
            forall j in start..result: a[j] != x
{
    for i in start..a.len() {
        if a[i] == x { return i; }
    }
    return a.len();
}

pub fn first_data(body: &[u8], begin: usize) -> usize
    ensures result <= body.len(), result < body.len() ==> body[result] != 32,
            begin < body.len() ==> begin <= result, body.len() <= begin ==> result == body.len(),
            forall j in begin..result: body[j] == 32
{
    for i in begin..body.len() {
        if body[i] != 32 { return i; }
    }
    return body.len();
}

pub fn first_word(a: &[usize], n: usize) -> usize
    requires n <= a.len()
    ensures result <= n, result < n ==> a[result] != 0, forall j in 0..result: a[j] == 0
{
    for i in 0..n {
        if a[i] != 0 { return i; }
    }
    return n;
}

pub fn first_expired(rows: &[u32], limit: usize) -> usize
    ensures result <= rows.len(), result < rows.len() ==> rows[result] < limit,
            forall j in 0..result: rows[j] >= limit
{
    for i in 0..rows.len() {
        if rows[i] < limit { return i; }
    }
    return rows.len();
}

fn main() -> error with alloc {
    if first_byte("abc", 1, 97) != 3 { fail 1; }
    if first_data("                   x    ", 1) != 19 { fail 4; }
    let mut a = allocate[usize](0)?;
    if first_word(a, 0) != 0 { fail 2; }
    let mut rows = allocate[u32](0)?;
    if first_expired(rows, 5) != 0 { fail 3; }
    return 0;
}
""")
        names = ("first_byte", "first_data", "first_word", "first_expired")
        for mode, flags in (("optimized", []), ("ordinary", ["--without-search"])):
            proof = self.root / mode
            result = self.invoke(PEL, "check", self.root, *names, *flags, "--out", proof, "--json")
            reports = json.loads(result.stdout)["components"]
            self.assertEqual([r["symbol"] for r in reports], list(names))
            for report in reports:
                if report["symbol"] == "first_byte":
                    self.assertEqual(report.get("inlined", False), mode == "optimized")
                    self.assertEqual(report["direct_branches"], int(mode == "ordinary"))
                self.assertTrue(report["component"]["accepted"])
                body = (proof / "symbols" / report["symbol"] / "body.bin").read_bytes()
                words = [int.from_bytes(body[i:i + 4], "little") for i in range(0, len(body), 4)]
                opcodes = {w & ~1023 for w in words}
                packed = report["symbol"] in ("first_byte", "first_data")
                self.assertEqual(0x6e30a800 in opcodes, mode == "optimized" and not packed)
                self.assertEqual(0x0f0c8400 in opcodes, mode == "optimized" and packed)
                self.assertEqual(0xd342fc00 in opcodes, mode == "optimized" and packed)
                if mode == "optimized" and report["symbol"] == "first_data":
                    mvn, = (i for i, w in enumerate(words) if w & ~0x1f001f == 0xaa2003e0)
                    at = report["component"]["object"]["at"] + 4 * mvn
                    image = bytearray((proof / "component.o").read_bytes())
                    image[at:at + 4] = (words[mvn] ^ 0x200000).to_bytes(4, "little")
                    altered = self.root / "without-inversion.o"
                    altered.write_bytes(image)
                    law = proof / "symbols" / "first_data" / "contract.peli"
                    rejected = self.invoke(PEL, "check", law, "--object", altered, "--json", status=1)
                    refusal, = json.loads(rejected.stdout)
                    self.assertFalse(refusal["proved"])
                    self.assertIn("cannot prove invariant", refusal["reason"])
            laws = [proof / "symbols" / name / "contract.peli" for name in names]
            result = self.invoke(PEL, "verify", proof, *laws, "--object", proof / "component.o",
                                 "--program", proof / "program", "--json")
            self.assertTrue(all(r["component"]["accepted"] for r in json.loads(result.stdout)["components"]))
        other = self.root / "other.peli"
        other.write_text(laws[0].read_text().replace("result <= a.len()", "result < a.len()"))
        rejected = self.invoke(PEL, "check", other, "--code", proof / "component.o", "--json", status=1)
        report, = json.loads(rejected.stdout)
        self.assertFalse(report["proved"])
        self.assertIn("cannot prove postcondition", report["reason"])
        other.write_text(laws[0].read_text().replace("a[j] != x", "a[j] == x"))
        rejected = self.invoke(PEL, "check", other, "--code", proof / "component.o", "--json", status=1)
        report, = json.loads(rejected.stdout)
        self.assertFalse(report["proved"])
        self.assertIn("cannot prove invariant", report["reason"])
        self.assertIn("index_at_byte_", report["reason"])
        self.assertNotIn("returned on line", report["reason"])

    def test_combined_range_guard_bounds_the_original_input(self):
        self.source.write_text("""pub fn slot(origin: usize, port: usize) -> usize
    requires origin <= 4096
    ensures port < 400 ==> result == 65535, port > 430 ==> result == 65535,
        port >= 400 && port <= 430 ==> result == origin + port - 400
{
    if port < 400 || port > 430 { return 65535; }
    return origin + port - 400;
}

fn main() -> error {
    if slot(0, 0) != 65535 || slot(0, 399) != 65535 { return 1; }
    if slot(0, 400) != 0 || slot(4096, 430) != 4126 { return 2; }
    if slot(5, 412) != 17 || slot(5, 431) != 65535 { return 3; }
    if slot(1, 18446744073709551615) != 65535 { return 4; }
    return 0;
}
""")
        proof = self.root / "proof"
        app = self.root / "app"
        flags = ("--keep-call", "slot")
        self.invoke(PEL, "build", self.root, *flags, "-o", app)
        self.invoke(app)
        result = self.invoke(PEL, "check", self.root, "slot", *flags, "--out", proof, "--json")
        report = json.loads(result.stdout)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual((proof / "program").read_bytes(), app.read_bytes())
        contract = proof / "contract.peli"
        obj = proof / "component.o"
        checked = self.invoke(PEL, "verify", proof, contract, "--object", obj, "--program", app,
                              "--python", "--json")
        self.assertTrue(json.loads(checked.stdout)["receipt"]["Python"])
        body = (proof / "body.bin").read_bytes()
        compare_width = 0xf100001f | ((430 - 400) << 10)
        words = struct.iter_unpack("<I", body)
        offset, = (4 * i for i, (word,) in enumerate(words) if word & ~0x3e0 == compare_width)
        image = bytearray(obj.read_bytes())
        at = report["component"]["object"]["at"] + offset
        word, = struct.unpack_from("<I", image, at)
        struct.pack_into("<I", image, at, word + (1 << 10))
        wider = self.root / "admits-431.o"
        wider.write_bytes(image)
        rejected = self.invoke(PEL, "check", contract, "--code", wider, "--json", status=1)
        refusal, = json.loads(rejected.stdout)
        self.assertFalse(refusal["proved"])
        self.assertIn("cannot prove postcondition", refusal["reason"])

    def test_wrapped_interval_includes_zero(self):
        source = """pub fn shift(n: usize) -> usize
    ensures result <= n
{
    if n.wrapping_sub(400) >= 0.wrapping_sub(400) { return 0; }
    return n - 400;
}

fn main() -> error {
    if shift(0) != 0 || shift(399) != 0 || shift(400) != 0 { return 1; }
    if shift(18446744073709551615) != 18446744073709551615 - 400 { return 2; }
    return 0;
}
"""
        self.source.write_text(source)
        flags = ("--keep-call", "shift")
        command = (PEL, "check", self.root, "shift", *flags, "--json")
        self.invoke(PEL, "run", self.root, *flags)
        self.assertTrue(json.loads(self.invoke(*command).stdout)["component"]["accepted"])
        self.source.write_text(source.replace(">=", ">"))
        result = self.invoke(*command, status=1)
        component = json.loads(result.stdout)["component"]
        self.assertFalse(component["accepted"])
        self.assertIn("cannot exclude a trap", component["reason"])

    def test_paired_slice_and_packed_bounds(self):
        self.source.write_text("""pub fn window(a: &[u8], lo: usize, hi: usize) -> usize
    ensures lo > hi ==> result == 34, hi > a.len() ==> result == 34,
        lo == hi && hi <= a.len() ==> result == 0,
        lo < hi && hi <= a.len() ==> result == a[lo]
{
    match try a[lo..hi] {
        ok(v) { if v.len() == 0 { return 0; } return v[0]; }
        error(code) { return code; }
    }
}

pub fn unpack(a: &[u8], i: usize) -> usize
    ensures i > a.len() ==> result == 34,
        i <= a.len() && a.len() - i < 8 ==> result == 34,
        i <= a.len() && a.len() - i >= 8 ==> result ==
            a[i] + a[i + 1] * 256 + a[i + 2] * 65536 + a[i + 3] * 16777216 +
            a[i + 4] * 4294967296 + a[i + 5] * 1099511627776 +
            a[i + 6] * 281474976710656 + a[i + 7] * 72057594037927936
{
    match try a[i: le u64] {
        ok(v) { return v; }
        error(code) { return code; }
    }
}

fn main() -> error {
    let a = "abcdefgh";
    if window(a, 2, 1) != 34 || window(a, 1, 8) != 98 { return 1; }
    if unpack(a, 0) != 0x6867666564636261 { return 2; }
    if unpack(a, 1) != 34 || unpack(a, 18446744073709551615) != 34 { return 3; }
    return 0;
}
""")
        proof = self.root / "bounds"
        names = ("window", "unpack")
        result = self.invoke(PEL, "check", self.root, *names, "--out", proof, "--json")
        reports = json.loads(result.stdout)["components"]
        self.assertEqual([r["symbol"] for r in reports], list(names))
        self.assertTrue(all(r["component"]["accepted"] for r in reports))
        program = self.root / "app"
        self.invoke(PEL, "build", self.root, "-o", program)
        self.invoke(program)
        self.assertEqual(program.read_bytes(), (proof / "program").read_bytes())
        contracts = [proof / "symbols" / name / "contract.peli" for name in names]
        obj = proof / "component.o"
        for flags in ([], ["--python"]):
            got = self.invoke(PEL, "verify", proof, *contracts, "--object", obj,
                              "--program", program, "--json", *flags)
            self.assertTrue(all(r["component"]["accepted"] for r in json.loads(got.stdout)["components"]))
        body = (proof / "symbols" / "unpack" / "body.bin").read_bytes()
        offset, = (i for i in range(0, len(body), 4)
                   if struct.unpack_from("<I", body, i)[0] & 0xffe00c10 == 0xfa400800)
        damaged = bytearray(obj.read_bytes())
        damaged[reports[1]["component"]["object"]["at"] + offset] ^= 2
        altered = self.root / "wrong-carry.o"
        altered.write_bytes(damaged)
        rejected = self.invoke(PEL, "check", contracts[1], "--code", altered, "--json", status=1)
        refusal, = json.loads(rejected.stdout)
        self.assertFalse(refusal["proved"])

    def test_exact_result_distinguishes_two_legal_partition_points(self):
        text = """pub fn split(a: &[usize], k: usize) -> usize
    requires forall j in 1..a.len(): a[j - 1] <= a[j]
    ensures result <= a.len()
{
    for i in 0..a.len() {
        if a[i] >= k { return i; }
    }
    return a.len();
}

fn main() -> error with alloc {
    let mut a = allocate[usize](67)?;
    for i in 0..a.len() { a[i] = i / 3; }
    if split(a, 12) != 36 { fail 1; }
    return 0;
}
"""
        self.source.write_text(text)
        command = [PEL, "check", self.root, "split", "--json"]
        original = self.root / "first"
        report = json.loads(self.invoke(*command, "--exact-result", "--out", original).stdout)
        self.assertTrue(report["component"]["accepted"])
        self.assertEqual(report["program_status"], "open")
        self.assertIn("result < a.len() ==> a[result] >= k", report["declaration"])
        self.assertIn("forall j in 0..result: a[j] < k", report["declaration"])
        app = self.root / "app"
        self.invoke(PEL, "build", self.root, "-o", app)
        self.assertEqual(app.read_bytes(), (original / "program").read_bytes())
        self.invoke(app)
        self.source.write_text(text.replace(">= k", "> k").replace("!= 36", "!= 39"))
        changed = self.root / "last"
        other = json.loads(self.invoke(*command, "--out", changed).stdout)
        self.assertTrue(other["component"]["accepted"])
        self.invoke(PEL, "build", self.root, "-o", app)
        self.assertEqual(app.read_bytes(), (changed / "program").read_bytes())
        self.invoke(app)
        attempt = self.invoke(PEL, "check", original / "contract.peli", "--code",
                              changed / "component.o", "--json", status=1)
        verdict, = json.loads(attempt.stdout)
        self.assertFalse(verdict["proved"])
        self.assertIn("cannot prove", verdict["reason"])

    def test_ordered_call_uses_the_proved_worker_only_after_validation(self):
        self.source.write_text("""pub fn below(keys: &[u32], bound: usize) -> usize
    requires forall k in 1..keys.len(): keys[k - 1] >= keys[k]
{
    for i in 0..keys.len() {
        if keys[i] < bound { return i; }
    }
    return keys.len();
}

fn main() -> error with alloc {
    let mut values = allocate[u32](71)?;
    for i in 0..values.len() { values[i] = (71 - i) / 3; }
    let keys = values[..];
    for j in 1..keys.len() {
        if keys[j - 1] < keys[j] { return 1; }
    }
    if below(keys, 17) != 21 { return 2; }
    if below(keys, 24) != 0 { return 3; }
    if below(keys, 0) != keys.len() { return 4; }
    return 0;
}
""")
        app, proof = self.root / "run", self.root / "proof"
        options = ["--keep-call", "below"]
        self.invoke(PEL, "build", self.root, *options, "-o", app)
        self.invoke(app)
        report = json.loads(self.invoke(PEL, "check", self.root, "below", *options,
                                        "--exact-result", "--out", proof, "--json").stdout)
        self.assertEqual(report["symbol"], "pel_body_below")
        self.assertGreater(report["direct_branches"], 0)
        self.assertEqual((proof / "program").read_bytes(), app.read_bytes())
        policy = self.root / "worker.peli"
        text = """fn pel_body_below(keys: &[u32], bound: usize) -> usize
    stack 0
    requires forall k in 1..keys.len(): keys[k - 1] >= keys[k]
    ensures result <= keys.len(),
        result < keys.len() ==> keys[result] < bound,
        forall j in 0..result: keys[j] >= bound;
"""
        policy.write_text(text)
        verify = [PEL, "verify", proof, policy, "--object", proof / "component.o",
                  "--program", app, "--json"]
        receipt = json.loads(self.invoke(*verify, "--python").stdout)["receipt"]
        self.assertTrue(receipt["Python"])
        self.assertEqual(receipt["Linked"], report["component"]["receipt"]["Linked"])
        for other in (text.replace("pel_body_", ""), text.replace("keys[j] >= bound", "keys[j] > bound")):
            policy.write_text(other)
            rejected = json.loads(self.invoke(*verify, status=1).stdout)
            self.assertFalse(rejected["accepted"])
            self.assertNotIn("receipt", rejected)

    def test_quantified_check_precedes_the_result_scan(self):
        self.source.write_text("""pub fn earliest(tags: &[usize], target: usize) -> usize
    requires forall k in 1..tags.len(): tags[k-1] <= tags[k]
    ensures result <= tags.len(), result < tags.len() ==> tags[result] == target,
            forall k in 0..result: tags[k] != target
{
    for i in 0..tags.len() {
        if tags[i] == target { return i; }
    }
    return tags.len();
}

fn main() -> error with alloc {
    let mut data = allocate[usize](39)?;
    for i in 0..data.len() { data[i] = i / 3; }
    if earliest(data, 1) != 3 || earliest(data, 13) != 39 { fail 1; }
    return 0;
}
""")
        proof = self.root / "proof"
        result = self.invoke(PEL, "check", self.root, "earliest", "--without-search",
                             "--out", proof, "--json")
        self.assertTrue(json.loads(result.stdout)["component"]["accepted"])
        app = self.root / "app"
        self.invoke(PEL, "build", self.root, "--without-search", "-o", app)
        self.invoke(app)
        self.assertEqual((proof / "program").read_bytes(), app.read_bytes())
        contract = proof / "contract.peli"
        obj = proof / "component.o"
        self.invoke(PEL, "verify", proof, contract, "--object", obj, "--program", app)
        interval = self.root / "optimized"
        self.invoke(PEL, "check", self.root, "earliest", "--out", interval)
        self.invoke(PEL, "verify", interval, contract, "--object", interval / "component.o",
                    "--program", interval / "program")
        weaker = self.root / "weaker.peli"
        weaker.write_text(contract.read_text().replace("1..tags.len()", "2..tags.len()"))
        for image in (obj, interval / "component.o"):
            rejected = self.invoke(PEL, "check", weaker, "--code", image, "--json", status=1)
            report, = json.loads(rejected.stdout)
            self.assertFalse(report["proved"])
            self.assertIn("cannot exclude a trap", report["reason"])

    def test_order_guard_requires_a_complete_window_of_bytes(self):
        self.source.write_text("""pub fn marked(levels: &[u8]) -> usize
    requires forall j in 1..levels.len(): levels[j - 1] <= levels[j]
    ensures result <= levels.len(), result < levels.len() ==> levels[result] >= 14,
            forall k in 0..result: levels[k] < 14
{
    for i in 0..levels.len() {
        if levels[i] >= 14 { return i; }
    }
    return levels.len();
}

fn main() -> error with alloc {
    let mut data = allocate[u8](129)?;
    for i in 67..data.len() { data[i] = 14; }
    if marked(data) != 67 { fail 1; }
    return 0;
}
""")
        proof = self.root / "proof"
        result = self.invoke(PEL, "check", self.root, "marked", "--out", proof, "--json")
        body = (proof / "body.bin").read_bytes()
        words = [int.from_bytes(body[i:i + 4], "little") for i in range(0, len(body), 4)]
        last = max(i for i, word in enumerate(words) if word & 0xffc00000 == 0x3dc00000)
        at = json.loads(result.stdout)["component"]["object"]["at"] + 4 * last
        image = bytearray((proof / "component.o").read_bytes())
        image[at:at + 4] = (words[last] + (1 << 10)).to_bytes(4, "little")
        other = self.root / "overrun.o"
        other.write_bytes(image)
        rejected = self.invoke(PEL, "check", proof / "contract.peli", "--code", other,
                               "--json", status=1)
        report, = json.loads(rejected.stdout)
        self.assertFalse(report["proved"])

    def test_interval_must_shrink_even_where_only_bounds_are_promised(self):
        self.source.write_text("""pub fn cut(data: &[usize], target: usize) -> usize
    requires forall i in 1..data.len(): data[i-1] <= data[i]
    ensures result <= data.len()
{
    for i in 0..data.len() {
        if data[i] >= target { return i; }
    }
    return data.len();
}

fn main() -> error with alloc {
    let mut data = allocate[usize](37)?;
    for i in 0..data.len() { data[i] = i / 3; }
    if cut(data, 8) != 24 || cut(data, 15) != 37 { fail 1; }
    return 0;
}
""")
        proof = self.root / "proof"
        self.invoke(PEL, "check", self.root, "cut", "--out", proof)
        page = proof / "contract.peli"
        obj = proof / "component.o"
        self.invoke(PEL, "verify", proof, page, "--object", obj, "--program", proof / "program")
        image = (proof / "body.bin").read_bytes()
        changed = bytearray(image)
        words = (int.from_bytes(image[i:i + 4], "little") for i in range(0, len(image), 4))
        at, = (4 * i for i, word in enumerate(words) if word & 0xffe0fc00 == 0x9a802400)
        changed[at + 1] ^= 4
        other = self.root / "unchanged_index.o"
        other.write_bytes(obj.read_bytes().replace(image, changed))
        result = self.invoke(PEL, "check", page, "--code", other, "--json", status=1)
        report, = json.loads(result.stdout)
        self.assertFalse(report["proved"])
        self.assertIn("cannot prove progress", report["reason"])

    def test_selected_calls_leave_other_searches_enabled(self):
        first = """pub fn locate(a: &[u8], start: usize, x: usize) -> usize {
    for i in start..a.len() {
        if a[i] == x { return i; }
    }
    return a.len();
}
"""
        self.source.write_text(first + first.replace("locate", "find") + """
fn main() -> error {
    if locate("abca", 1, 97) != 3 { fail 1; }
    if find("abca", 0, 97) != 0 { fail 2; }
    return 0;
}
""")
        for keep in (["find"], ["locate"], ["find", "locate"]):
            app = self.root / "-".join(keep)
            inventory = app.with_suffix(".json")
            flags = [item for name in keep for item in ("--keep-call", name)]
            self.invoke(PEL, "build", self.root, *flags, "-o", app, "--obligations", inventory)
            self.invoke(app)
            rows = json.loads(inventory.read_text())["functions"]
            for symbol in ("locate", "find"):
                self.assertEqual(rows[symbol]["direct_branches"], int(symbol in keep))
                self.assertEqual(rows[symbol].get("inlined", False), symbol not in keep)
            report = self.invoke(PEL, "goals", self.root, keep[0], "--json", "--exact-result", *flags, status=1)
            row = json.loads(report.stdout)
            self.assertEqual(row["direct_branches"], 1)
            self.assertEqual(row["check"][-len(flags):], flags)
        app = self.root / "invalid"
        for name in ("missing", "main"):
            failure = self.invoke(PEL, "build", self.root, "--keep-call", name, "-o", app, status=1)
            self.assertIn(b"--keep-call needs a public function", failure.stderr)
            self.assertFalse(app.exists())
        self.source.write_text(first + "fn main() -> error { return 0; }")
        failure = self.invoke(PEL, "build", self.root, "--keep-call", "locate", "-o", app, status=1)
        self.assertIn(b"--keep-call needs a public function", failure.stderr)
        self.assertFalse(app.exists())

    def test_only_available_when_compiling_the_program(self):
        helper = self.root / "standalone.pel"
        helper.write_text("pub fn word(x: usize) -> usize {return x;}")
        for args in [
            ("check", self.root),
            ("check", self.root, "--types"),
            ("check", self.root, "--watch", "--types"),
            ("check", helper, "word", "--execution"),
            ("build", helper, "--watch"),
            ("build", helper, "--library"),
            ("run", helper),
        ]:
            with self.subTest(args=args):
                result = self.invoke(PEL, *args, "--without-search", status=2)
                self.assertIn(b"--without-search", result.stderr)
                result = self.invoke(PEL, *args, "--keep-call", "word", status=2)
                self.assertIn(b"--keep-call", result.stderr)


if __name__ == "__main__":
    unittest.main()
