import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile
import unittest
from errno import EBADF

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import linked
from check.submission import request
import component
import objects
from offer import pack
import program
from verify import HERE as CORE, OUTPUT, Rejected, SYSTEM, Session, digest, imports


BIN = CORE.parent / "target/release"
PEL = CORE.parent / "bin/pel"
THEORIES = CORE.parent / "prover/theories"


class ReturnWords:
    def test_return_registers(self):
        with Session(BIN, THEORIES) as session:
            for count in range(3, 9):
                with self.subTest(count=count):
                    inputs = "x: u8" if count == 3 else "x: usize"
                    if count == 4:
                        inputs = "".join(f"p{i}: usize, " for i in range(8)) + inputs
                    stack = " stack 32" if count <= 6 else ""
                    types = ", ".join(["usize"] * count)
                    values = [f"x + {i}" for i in range(count)]
                    promises = ", ".join(f"result.{i} == {v}" for i, v in enumerate(values))
                    if count in (6, 7):
                        inputs += ", ghost k: usize"
                        promises += ", k == x ==> result.0 == k"
                    source = f"""fn split({inputs}) -> ({types}){stack}
    requires x < 128
    ensures {promises}
{{
    return ({', '.join(values)});
}}
""".encode()
                    reference, = session.compiler.render(("reference.thy",), "reference", source, OUTPUT)
                    names = " ".join(f"also{i}" for i in range(1, count))
                    for i in range(1, count):
                        self.assertIn(f"r {i} = also{i}".encode(), reference)
                    self.assertIn(f"second t {names} /\\ ".encode(), reference)
                    self.assertIn(f"r h v {names} m".encode(), reference)
                    proof = self.work / "proof" if count == 8 else None
                    self.assertTrue(session.check(source, output=proof)["OK"])
                    if proof:
                        self.check_eighth_word(session, source, proof)
            with self.assertRaisesRegex(Rejected, "one to eight values"):
                session.check(b"fn nine() -> [usize; 9] { return [1,2,3,4,5,6,7,8,9]; }")
            with self.assertRaisesRegex(Rejected, "cleared function returns at most two"):
                session.check(b"fn three() -> (usize, usize, usize) stack 64 cleared { return (1,2,3); }")

    def check_eighth_word(self, session, source, proof):
        image = (proof / "body.bin").read_bytes()
        changed = source.replace(b"result.7 == x + 7", b"result.7 == x + 8")
        same, = session.compiler.render(("body.bin",), "compile", changed, OUTPUT)
        self.assertEqual(image, same)
        with self.assertRaisesRegex(Rejected, "does not prove this contract"):
            session.receive(changed, proof)
        altered = source.replace(b"x + 7);", b"x + 8);")
        other, = session.compiler.render(("body.bin",), "compile", altered, OUTPUT)
        self.assertNotEqual(image, other)
        with self.assertRaisesRegex(Rejected, "submitted bytes differ"):
            session.receive(source, proof, image=other)
        self.assertTrue(session.receive(source, proof)["OK"])

    def test_return_words_after_write(self):
        self.systems()
        path = self.work / "write.pel"
        path.write_text("""use system;
pub fn emit(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize,
            data: &mut [u8], file: usize) -> (usize, usize, usize, usize, usize, usize, usize, error)
    with io stack 1024
    requires file < 4294967296, data.len() == 1
    ensures result.0 == f, result.1 == e, result.2 == d,
        result.3 == c, result.4 == b, result.5 == a,
        result.6 <= 1, result.7 != 0 ==> result.6 == 0,
        file == OUTPUT && result.7 == 0 ==> io.sent == old(io.sent) + result.6
{
    let mut scratch: [u64; 4];
    scratch[0] = a;
    let (n, err) = write(file, data);
    data[0] = 0;
    return (f, e, d, c, b, scratch[0], n, err);
}

pub fn run(args: &[u8], room: &mut [u8]) -> usize with io stack 8192
    requires room.len() == 65
{
    if args.len() < 2 { return 1; }
    let x = args[args.len() - 2];
    room[0] = x;
    let held = room[0];
    let mut file = OUTPUT;
    if x == 88 { file = 2147483647; }
    let (a, b, c, d, e, f, n, err) = emit(x, x + 1, x + 2, x + 3, x + 4, x + 5, room[0..1], file);
    if room[0] != 0 { return 2; }
    room.write_u64_le(0, a);
    room.write_u64_le(8, b);
    room.write_u64_le(16, c);
    room.write_u64_le(24, d);
    room.write_u64_le(32, e);
    room.write_u64_le(40, f);
    room.write_u64_le(48, n);
    room.write_u64_le(56, err);
    room[64] = held;
    let (size, code) = write(OUTPUT, room);
    if size != 65 || code != 0 { return 3; }
    return 0;
}
""")
        isolated = self.work / "isolated"
        for exe, flags in ((self.work / "ordinary", []), (isolated, ["--isolate", "emit"])):
            subprocess.check_output([CORE.parent / "bin/pel", "build", path, "run", *flags, "-o", exe])
            for arg in (b"A", b"X"):
                with self.subTest(flags=flags, arg=arg):
                    prefix, reply = (arg, [1, 0]) if arg == b"A" else (b"", [0, EBADF])
                    words = [arg[0] + i for i in reversed(range(6))] + reply
                    expected = prefix + b"".join(x.to_bytes(8, "little") for x in words) + arg
                    self.assertEqual(subprocess.check_output([exe, arg], timeout=10), expected)
        proof = self.work / "proof"
        with Session(BIN, THEORIES) as session:
            source = session.choose(path.read_bytes(), "emit", imports(path))
            session.check(source, output=proof)
            report = session.receive(source, proof, linked=(isolated, "emit"))
            self.assertEqual(report["Linked"], digest(isolated.read_bytes()))
            self.assertEqual(report["Symbol"], "emit")
            ref = (proof / "reference.thy").read_text()
            self.assertIn(r"u 6 = also6 /\ u 7 = also7 /\ u 41 = also41", ref)
            changed = source.replace(b"result.7 != 0", b"result.7 == 0")
            with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                session.receive(changed, proof, linked=(isolated, "emit"))

    def test_result_header(self):
        path, obj = self.work / "split.pel", self.work / "pair.o"
        header = obj.with_suffix(".h")
        build = [CORE.parent / "bin/pel", "build", path, "split", "--library", "-o"]
        path.write_text("pub fn split(x: usize) -> (usize, usize) { return (x, 2); }")
        subprocess.check_output([*build, obj])
        before = obj.read_bytes(), header.read_bytes()
        path.write_text("pub fn split(x: usize) -> (usize, usize, usize) { return (x, 2, 3); }")
        result = subprocess.run([*build, obj], capture_output=True, text=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertIn("existing C header", result.stderr)
        self.assertEqual(before, (obj.read_bytes(), header.read_bytes()))
        fresh = self.work / "triple.o"
        self.assertIn(b"wrote no C header", subprocess.check_output([*build, fresh]))
        self.assertFalse(fresh.with_suffix(".h").exists())
        self.assertNotEqual(objects.whole(obj, "split")[0], objects.whole(fresh, "split")[0])


class ProgramSymbols(ReturnWords, unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)

    def systems(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            self.skipTest("native AArch64 required")
        return ("macos", "linux") if SYSTEM == "macos" else ("linux", "hosted")

    def build(self, system, body, symbols, rooms=()):
        exe = self.work / system
        if system == "linux":
            exe.write_bytes(program.linux(body, rooms, self.work, symbols=symbols))
            exe.chmod(0o755)
        else:
            program.hosted(body, rooms, self.work, exe, system, local_name=True, symbols=symbols)
        return exe

    def executable(self, source, *names, flags=(), failure=None):
        self.systems()
        folder = Path(tempfile.mkdtemp(dir=self.work))
        path, exe = folder / "app.pel", folder / "app"
        path.write_text(source)
        isolate = [item for name in names for item in ("--isolate", name)]
        cmd = [PEL, "build", path, "run", *isolate, *flags, "-o", exe]
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 2 if failure else 0, result.stderr)
        if failure:
            self.assertIn(failure, result.stderr)
            self.assertFalse(exe.exists())
        elif names:
            self.assertIn("no proof checked", result.stdout)
            for name in names:
                self.assertTrue(objects.whole(exe, name)[0])
        return exe

    def test_isolated_live_arguments(self):
        names = [f"v{i}" for i in range(18)]
        params = [f"{name}: usize" for name in names]
        params.insert(11, "out: &mut [u8]")
        arguments = names.copy()
        arguments.insert(11, "out")
        total = " + ".join(f"{name} * {i + 1}" for i, name in enumerate(names))
        save = "\n".join(f"    let {name} = out[{i}];" for i, name in enumerate(names))
        restore = "\n".join(f"    out[{i}] = {name};" for i, name in enumerate(names))
        source = f"""use system;
fn collect({', '.join(params)}) -> (usize, usize)
    requires out.len() >= 18
{{
    for i in 0..18 {{ out[i] = 0; }}
    return ({total}, out.len());
}}

fn emit(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize,
        out: &mut [u8], sum: usize, size: usize, file: usize) -> (usize, error) with io stack 4096
    requires out.len() == 42, file < 4294967296
{{
    out.write_u64_le(18, a + b * 2 + c * 3 + d * 4 + e * 5 + f * 6 + g * 7);
    out.write_u64_le(26, sum);
    out.write_u64_le(34, size);
    let (n, err) = write(file, out);
    return (n, err);
}}

pub fn run(args: &[u8], a: &mut [u64], b: &mut [u16], c: &mut [u8],
           d: &mut [u32], out: &mut [u8]) -> usize with io stack 16384
    requires a.len() == 19, b.len() == 23, c.len() == 29, d.len() == 31, out.len() == 42
{{
    if args.len() < 19 {{ return 1; }}
    for i in 0..18 {{ out[i] = args[args.len() - 19 + i]; }}
{save}
    let (sum, size) = collect({', '.join(arguments)});
{restore}
    let mut file = OUTPUT;
    if v0 == 33 {{ file = 2147483647; }}
    let (n, err) = emit(a.len(), b.len(), c.len(), d.len(), v0, v8, v17, out, sum, size, file);
    if err != 0 {{ return 77; }}
    return n;
}}
"""
        for selected in ((), ("emit", "collect")):
            exe = self.executable(source, *selected)
            for data in (b"abcdefghijklmnopqr", b"987654321ZXWVUTSRQ", b"!bcdefghijklmnopqr"):
                with self.subTest(selected=selected, data=data):
                    words = [19, 23, 29, 31, data[0], data[8], data[17]]
                    first = sum(i * x for i, x in enumerate(words, 1))
                    second = sum(i * x for i, x in enumerate(data, 1))
                    trace = data + struct.pack("<3Q", first, second, 42)
                    result = subprocess.run([exe, data], capture_output=True, timeout=10)
                    expected = (77, b"") if data.startswith(b"!") else (42, trace)
                    self.assertEqual((result.returncode, result.stdout), expected, result.stderr)
        effect = source.replace("-> (usize, usize)", "-> (usize, usize) with io")
        self.executable(effect)
        self.executable(effect, "collect", failure="too many input words")

    def test_isolated_ninth_word(self):
        source = """fn last(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize,
        g: usize, h: usize, value: usize) -> usize { return value; }
pub fn run(args: &[u8]) -> usize with io { return last(1, 2, 3, 4, 5, 6, 7, 8, 9); }
"""
        bounded = source.replace("with io", "with io stack 16")
        for exe in (self.executable(source), self.executable(bounded, "last")):
            self.assertEqual(subprocess.run([exe], timeout=10).returncode, 9)
        self.executable(source, "last", failure="needs a stack bound")
        self.executable(bounded.replace("value: usize", "value: u8"), "last", failure="argument word 9")

    def test_observed_mapping(self):
        source = """fn room(n: usize) -> error with io {
    let mut bytes: [u8] = pages(n)?;
    if n != 0 {
        if bytes[0] != 0 { return 40; }
        bytes[0] = 73;
    }
    return 0;
}

pub fn run(args: &[u8]) -> usize with io stack 16384 {
    let code = room(args.len());
    return code;
}
"""
        exe = self.executable(source, flags=["--locate", "room"])
        raw, _ = objects.whole(exe, "room")
        trap = 0xd4000001 if SYSTEM == "linux" else 0xd4001001
        self.assertEqual(raw.count(struct.pack("<I", trap)), 2)
        for args in ([], ["data"]):
            self.assertEqual(subprocess.run([exe, *args], timeout=10).returncode, 0)
        self.executable(source, flags=["--locate", "absent"], failure="not a callee")
        self.executable(source, flags=["--locate", "room", "--checks"], failure="ordinary executable")

    def test_isolated_selection(self):
        source = """fn inner(x: usize) -> usize { return x + 1; }
fn middle(x: usize) -> usize { return inner(x) * 2; }
fn outer(x: usize) -> usize { return middle(x) + 3; }
pub fn run(args: &[u8]) -> usize with io stack 512 { return outer(11); }
"""
        for name in ("inner", "outer"):
            exe = self.executable(source, name)
            self.assertEqual(subprocess.run([exe], timeout=10).returncode, 27)
        self.executable(source, "outer", "inner", failure="calls another selected function")
        self.executable(source, "outer", "outer", failure="selected more than once")
        self.executable(source, "run", failure="not a callee")
        self.executable(source, "missing", failure="not a callee")
        self.executable("inline " + source, "inner", failure="non-inline body")
        for flag in ("--checks", "--library"):
            self.executable(source, "outer", flags=[flag], failure="ordinary executable")

    def test_isolated_linked_proof(self):
        source = """pub fn successor(x: u8) -> usize
    ensures result == x + 1
{
    return x + 1;
}

pub fn run(args: &[u8]) -> usize with io stack 512
{
    if args.len() < 2 { return 0; }
    return successor(args[args.len() - 2]) % 251;
}
"""
        name = "successor"
        exe = self.executable(source, name)
        self.assertEqual(subprocess.run([exe, "A"], timeout=10).returncode, 66)
        path, proof = exe.with_suffix(".pel"), self.work / "proof"
        subprocess.check_output([PEL, "check", path, name, "--out", proof], timeout=90)
        image = (proof / "body.bin").read_bytes()
        self.assertEqual(objects.whole(exe, name), (image, []))

        def verified(binary):
            verify = [PEL, "verify", proof, path, name, "--program", binary, "--json"]
            answer = json.loads(subprocess.check_output(verify, timeout=90))
            self.assertTrue(answer["accepted"])
            return answer["program"]

        region = verified(exe)
        self.assertEqual(region["name"], name)
        self.assertNotIn("behind", region)
        renamed = self.work / "renamed"
        renamed.write_bytes(exe.read_bytes().replace(b"successor\0", b"alternate\0"))
        self.assertEqual(objects.whole(renamed, "alternate"), (image, []))
        occurrence = verified(renamed)
        self.assertIsNone(occurrence["name"])
        self.assertEqual(occurrence["coverage"], "occurrence")
        self.assertEqual(occurrence["bytes"], len(image))
        self.assertEqual(occurrence["sha256"], digest(renamed.read_bytes()))
        spelling = self.work / "spelling"
        spelling.write_bytes(renamed.read_bytes() + b"\0successor\0")
        self.assertEqual(verified(spelling)["coverage"], "occurrence")
        changed = self.work / "changed"
        wrong = bytearray(exe.read_bytes())
        wrong[region["at"]] ^= 1
        changed.write_bytes(wrong)

        claim, package = self.work / "claim", self.work / "package"
        python = [sys.executable, "-IB"]
        issue = [*python, CORE / "offer.py", "claim", path, claim, "--reference", "--function", name]
        subprocess.run(issue, check=True, timeout=90)
        package.mkdir()
        pack(proof, package)
        accept = BIN / "pel-accept"
        pin = json.loads(subprocess.check_output([accept, "--identify", claim], timeout=90))["Claim"]
        cases = [request(package, (binary, name), (claim, pin)) for binary in (exe, renamed, changed)]
        checks = "".join(json.dumps(case) + "\n" for case in cases)
        for tool in ([accept], [*python, CORE / "check/submission.py"]):
            with self.subTest(tool=tool[-1]):
                replies = subprocess.check_output([*tool, "--batch"], input=checks, text=True, timeout=180)
                good, absent, altered = map(json.loads, replies.splitlines())
                receipt = good["Result"]
                self.assertTrue(receipt["Accepted"], good["Error"])
                self.assertEqual(receipt["Claim"], pin)
                self.assertEqual(receipt["Image"], digest(image))
                self.assertEqual(receipt["Linked"], digest(exe.read_bytes()))
                self.assertEqual(receipt["Symbol"], name)
                self.assertFalse(absent["Result"]["Accepted"])
                self.assertIn("missing or ambiguous linked symbol", absent["Error"])
                self.assertFalse(altered["Result"]["Accepted"])
                self.assertIn("linked bytes differ", altered["Error"])

    def test_threaded_application_labels(self):
        def text(data):
            if data.startswith(objects.ELF):
                return data[program.HEAD:int.from_bytes(data[96:104], "little")]
            sections, _, _ = objects.apple_symbols(data)
            size, at = next(s[3:5] for s in sections if objects.word(s[0]) == "__text")
            return data[at:at + size]

        apps = (("column_tool", "column", "finish", "round8"), ("team", "team", "sum_parts", "sum"))
        for system in self.systems():
            if system == "hosted":
                continue
            for file, entry, outer, inner in apps:
                with self.subTest(system=system, entry=entry):
                    source = CORE / "examples" / f"{file}.pel"
                    exe = self.work / entry
                    build = [PEL, "build", source, entry, "--system", system, "-o", exe]
                    subprocess.run(build, capture_output=True, check=True, timeout=60)
                    before = text(exe.read_bytes())
                    subprocess.run([*build, "--locate-all"], capture_output=True, check=True, timeout=60)
                    data = exe.read_bytes()
                    self.assertEqual(text(data), before)
                    self.assertFalse(any("#" in name for name in component.retained_names(data)))
                    start, body = component.extract(data, outer, True, retained=True)
                    at, part = component.extract(data, inner, True, retained=True)
                    self.assertGreater(at, start)
                    self.assertEqual(body[at - start:at - start + len(part)], part)
                    self.assertEqual(linked.check(data, outer, body), f"{system}-arm64")

    def test_explicit_startup_labels(self):
        for system, names in (("linux", ("_start",)), ("macos", ("main", "_mh_execute_header", "pthread_join"))):
            for name in names:
                with self.subTest(system=system, name=name):
                    source = f"""fn {name}(x: usize) -> usize {{ return x / 2; }}
pub fn run(args: &[u8], threads: &mut Threads) -> usize with io {{
    return {name}(args.len());
}}
"""
                    self.executable(source, flags=["--system", system, "--locate", name], failure="reserves function name")

    def test_invalid_symbols(self):
        cases = [
            [("bad", 4)],
            [("repeat", 4, 4), ("repeat", 8, 4)],
            [("late", 4, 8), ("early", 0, 8)],
            [("first", 8, 4), ("other", 8, 4)],
        ]
        cases.extend([(name, 0, 4)] for name in ("", "0", "mañana", "x\nret", "x.y", "x#worker", "a" * 256, None))
        invalid = ((-4, 4), (0, 0), (2, 4), (0, 6), (8, 8), (0, -4), (False, 4), (0, 4.0))
        cases.extend([("bad", at, size)] for at, size in invalid)
        for system, entry in (("linux", "_start"), ("macos", "main"), ("hosted", "main")):
            for symbols in [*cases, [(entry, 0, 4)]]:
                with self.subTest(system=system, symbols=symbols), self.assertRaises(ValueError):
                    self.build(system, bytes(12), symbols)
        for system in ("macos", "hosted"):
            for name in ("pthread_create", "pthread_join"):
                with self.subTest(system=system, name=name), self.assertRaises(ValueError):
                    self.build(system, bytes(8), [(name, 0, 8)], [("crew", program.REGION, 8, True)])
        self.assertFalse((self.work / "start.s").exists())

    def test_fixed_start_label_offsets(self):
        body = bytes.fromhex("400580d2 c0035fd6 600580d2 c0035fd6 800580d2 c0035fd6")
        symbols = [("left", 0, 16), ("right", 8, 16)]

        def build(symbols, spans=()):
            return program.linux(body, [], self.work, symbols=symbols, spans=spans,
                                 fixed_entry="run", fixed_start=True)

        plain = build([])
        labeled = build(symbols, ("left", "right"))
        end = 4208 + len(body)
        self.assertEqual(plain[:end], labeled[:end])
        self.assertEqual(component.extract(labeled, "run", True), (4120, plain[4120:end]))
        for name, at, width in symbols:
            self.assertEqual(component.extract(labeled, name, True, retained=True),
                             (4208 + at, body[at:at + width]))
        for labels in ([("before", -4, 8)], [("after", 24, 4)], [("run", 4, 8)],
                       [("left", 8, 4), ("left", 16, 4)], symbols):
            with self.subTest(labels=labels), self.assertRaises(ValueError):
                build(labels)

    def test_explicit_retained_extents(self):
        body = bytes.fromhex("400580d2 c0035fd6 600580d2 c0035fd6 800580d2 c0035fd6")
        symbols = [("outer", 0, 24), ("inner", 8, 16), ("leaf", 16, 8)]
        for system in self.systems():
            if system == "hosted":
                continue
            with self.subTest(system=system):
                for spans in ((), ("outer",), ("inner",)):
                    with self.assertRaises(ValueError):
                        program.code_ranges(body, symbols, system, (), spans)
                with self.assertRaises(ValueError):
                    program.code_ranges(body, [("outer", 0, 24), ("alias", 0, 8)], system, (), ("outer", "alias"))
                exe = self.work / system
                program.link(body, [], self.work, exe, system, True, symbols, isolate=("@outer+", "@inner+", "@leaf"))
                data = exe.read_bytes()
                for name, start, size in symbols:
                    at, image = component.extract(data, name, True, retained=True)
                    self.assertEqual(image, body[start:start+size])
                    self.assertEqual(at, component.match(data, name, image, retained=True)["at"])
                if system == "macos":
                    self.assertEqual(component.extract(data, "outer", True)[1], body[:8])
                    with self.assertRaises(Rejected):
                        component.match(data, "outer", body)
                    for label in (b"inner", b"other"):
                        tampered = data.replace(b"pel.span.outer", b"pel.span." + label)
                        self.assertNotEqual(data, tampered)
                        with self.assertRaises(Rejected):
                            component.match(tampered, "outer", body, retained=True)

    def test_crossing_retained_extents(self):
        body = bytes.fromhex("400580d2 c0035fd6 600580d2 c0035fd6 800580d2 c0035fd6")
        symbols = [("left", 0, 16), ("right", 8, 16)]
        for system in self.systems():
            if system == "hosted":
                continue
            with self.subTest(system=system):
                for spans in ((), ("left",), ("right",)):
                    with self.assertRaises(ValueError):
                        program.code_ranges(body, symbols, system, (), spans)
                exe = self.work / system
                program.link(body, [], self.work, exe, system, True, symbols, isolate=("@left+", "@right+"))
                data = exe.read_bytes()
                for name, start, size in symbols:
                    at, image = component.extract(data, name, True, retained=True)
                    self.assertEqual(image, body[start:start+size])
                    self.assertEqual(at, component.match(data, name, image, retained=True)["at"])
                    if system == "macos":
                        self.assertEqual(component.extract(data, name, True)[1], body[start:start+8])

    def test_linux_preserves_the_load(self):
        self.systems()
        body = bytes.fromhex("400580d2 c0035fd6 12345678")
        plain = program.linux(body, [], self.work)
        self.assertEqual(plain, program.linux(body, [], self.work, symbols=iter(())))
        self.assertEqual(plain[40:48], bytes(8))
        self.assertTrue(plain.endswith(body))
        named = program.linux(body, [], self.work, symbols=[("answer", 0, 8)])
        self.assertEqual(objects.areas(plain), objects.areas(named))
        self.assertEqual(plain[64:], named[64:len(plain)])
        self.assertEqual(program.section(named, b".text"), plain[program.HEAD:])

    def test_direct_hosted_link(self):
        if "macos" not in self.systems():
            self.skipTest("macOS linker required")
        body = bytes.fromhex("400580d2 c0035fd6 600580d2 c0035fd6 800580d2 c0035fd6 abcdef")
        for directory, local, symbols in (
            ("plain", True, ()),
            ("named executable", False, (("outer", 0, 24), ("inner", 8, 16), ("leaf", 16, 8))),
            ('path"quoted', True, (("middle", 8, 8), ("last", 16, 8))),
        ):
            with self.subTest(directory=directory):
                folder = self.work / directory
                folder.mkdir()
                exe = folder / "run"
                rooms = [("data", 4096, 1, False)]
                args = body, rooms, folder, exe, "macos", local, symbols
                program.link(*args, isolate=("@*",))
                original = exe.read_bytes()
                exe.unlink()
                program.link(*args, isolate=("@*",), direct=True)
                self.assertEqual(exe.read_bytes(), original)
                self.assertEqual(subprocess.run([exe], timeout=10).returncode, 42)

    def test_adjacent_functions_and_data(self):
        body = bytes.fromhex("400580d2 c0035fd6 600580d2 c0035fd6 abcdef")
        symbols = [("_first", 0, 8), ("X" * 255, 8, 8)]
        for system in self.systems():
            for spans in (symbols, symbols[:1]):
                with self.subTest(system=system, symbols=len(spans)):
                    exe = self.build(system, body, reversed(spans), [("data", 4096, 1, False)])
                    self.assertEqual(exe.read_bytes().count(body), 1)
                    for name, offset, size in spans:
                        self.assertEqual(objects.whole(exe, name), (body[offset:offset + size], []))

    def test_linked_calls(self):
        systems = self.systems()
        sources = {
            "is_space": (CORE / "examples/space.pel").read_bytes(),
            "advance": (CORE / "examples/advance.pel").read_bytes(),
        }
        with Session(BIN, THEORIES) as producer:
            for name, source in sources.items():
                producer.check(source, output=self.work / name)
        images = {name: (self.work / name / "body.bin").read_bytes() for name in sources}
        caller = f""".text
    stp x29, x30, [sp, #-16]!
    mov x0, #32
    bl 1f
    mov x1, #100
    mov x2, #41
    bl 2f
    ldp x29, x30, [sp], #16
    ret
    .long 0xfeedbeef
1:  .byte {','.join(map(str, images["is_space"]))}
    .long 0x89abcdef, 0x76543210
2:  .byte {','.join(map(str, images["advance"]))}
"""
        body = program.section(program.assemble(caller, self.work, "linux").read_bytes(), b".text")
        symbols = [(name, body.index(image), len(image)) for name, image in images.items()]
        with Session(BIN, THEORIES) as receiver:
            for system in systems:
                exe = self.build(system, body, reversed(symbols))
                data = exe.read_bytes()
                self.assertEqual(data.count(body), 1)
                if system == SYSTEM or system == "hosted":
                    self.assertEqual(subprocess.run([exe], timeout=10).returncode, 42)
                for name, offset, size in symbols:
                    with self.subTest(system=system, name=name):
                        self.assertEqual(objects.whole(exe, name), (images[name], []))
                        proof = self.work / name
                        got = receiver.receive(sources[name], proof, linked=(exe, name))
                        self.assertEqual(got["Symbol"], name)
                        self.assertEqual(got["Bytes"], size)
                        self.assertEqual(got["Platform"], "macos-arm64" if system == "macos" else "linux-arm64")
                        self.assertEqual(got["Linked"], digest(data))
                        changed = self.work / "changed"
                        wrong = bytearray(data)
                        wrong[data.index(body) + offset + 1] ^= 1
                        changed.write_bytes(wrong)
                        with self.assertRaisesRegex(Rejected, f"linked bytes differ for {name}"):
                            receiver.receive(sources[name], proof, linked=(changed, name))
            name, offset, size = symbols[0]
            larger = self.build("linux", body, [(name, offset, size + 4)])
            with self.assertRaisesRegex(Rejected, "expected an ELF function of the proved size"):
                receiver.receive(sources[name], self.work / name, linked=(larger, name))


if __name__ == "__main__":
    unittest.main()
