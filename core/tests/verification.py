import argparse
import ast
import contextlib
from concurrent.futures import Future, ThreadPoolExecutor
import functools
import hashlib
import json
import os
from pathlib import Path
import platform
import queue
import random
import re
import resource
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import btree_build
import claimed
from contained import contained
from contract import functions
import document
import expressions
import formats
import forms
import key_paths
import leaks
import meaning
import modular
import page
import signing
import spelling
import trees
import tls
import undone
from fields import exercise
from paused import paused, skip_paused
import model
import shared
from shared import choose, once, parts

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import clauses
import contract
import footprints
import program
import proved
import readings
import rules
sys.path.append(str(Path(__file__).resolve().parents[1] / "check"))
import still
import switches
import verify
from verify import (
    compiled,
    left_out,
    decide,
    Compiler,
    Disagreement,
    CHECKER_ROOMS,
    OUTPUT,
    Proof,
    Rejected,
    SYSTEM,
    Session,
    Undecided,
    Prover,
    Worker,
    build_native,
    check_again,
    check_native,
    imports,
    declare,
    digest,
    stamp,
)

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
EXAMPLES = CORE / "examples"
BIN = ROOT / "target/release"
OWN = [*EXAMPLES.glob("*.pel"), *(CORE / "lib").glob("*.pel")]


SPEC = re.compile(r"^(?:pub )?spec fn (\w+)\((.*?)\) ->", re.M | re.S)
ITEM = re.compile(r"\n(?=(?:pub |inline )*(?:spec|lemma|fn|system|const|enum|record)\b)")


def frames_of(session, path, specs):
    params, claims = [], []
    for i, (name, given) in enumerate(specs):
        pairs = re.findall(r"(\w+): (&\[[^\]]*\]|[^,&]+)", given)
        params += [f"x{i}_{a}: {kind.strip()}" for a, kind in pairs]
        call = f"{name}({', '.join(f'x{i}_{a}' for a, _ in pairs)})"
        claims.append(f"{call} == {call}")
    head = f"\npub fn every_frame({', '.join(params)}) -> usize"
    source = f"{path.read_text()}{head} requires {', '.join(claims)} {{ return 0; }}\n"
    chosen = session.choose(source.encode(), "every_frame", imports(path)).decode()
    items = [
        item
        for item in ITEM.split("\n" + chosen)
        if not re.match(r"(?:pub |inline )*(?:lemma|fn|system)\b", item)
    ]
    source = "\n".join([*items, "fn plain(x: usize) -> usize { return 0; }\n"]).encode()
    session.compiler.render(("candidate.thy",), "whole", source, OUTPUT)
    return source


def installed(name):
    found = shutil.which(name)
    if not found:
        text = f"{name} is not installed, a comparison with it is left out"
        print(text, file=sys.stderr, flush=True)
    return found


def place(name):
    own = CORE / f"lib/{name}.pel"
    return own if own.exists() else EXAMPLES / f"{name}.pel"


def example(name):
    return place(name).read_bytes()


def caller(name):
    return (EXAMPLES / name / "main.pel").read_bytes()


def declaration(name):
    return (EXAMPLES / name / "interface.peli").read_bytes()


def related(text):
    return declare([example("parse_index/numeral"), example("read_be32/word")], text)


def files(root):
    return {kind: (root / (kind + ".thy")).read_bytes() for kind in ("policy", "proof")}


def json_valid(text):
    def refuse(value):
        raise ValueError(value)

    try:
        json.loads(text.decode("latin-1"), parse_constant=refuse)
    except ValueError:
        return False
    return True


def json_texts():
    rng = random.Random(7)
    letters = b'{}[]:,"\\ \n\t0123456789.eE+-truefalsn/ub\x00\x1f\xffAF'

    def value(depth):
        kind = rng.randrange(6 if depth else 4)
        if kind == 0:
            return rng.choice(("true", "false", "null", "0", "-1.50e+7", "9E0"))
        if kind == 1:
            return str(rng.randrange(-1000, 1000))
        if kind < 4:
            parts = ("a", "\\n", "\\u00eF", "\\\\", '\\"', " ", "/")
            return '"' + "".join(rng.choices(parts, k=rng.randrange(5))) + '"'
        items = [value(depth - 1) for _ in range(rng.randrange(4))]
        if kind == 4:
            return "[" + rng.choice((",", " ,\n")).join(items) + "]"
        return "{" + ", ".join('"k" : ' + item for item in items) + "}"

    texts = [b"", *(b"[" * n + b"]" * n for n in range(60))]
    for _ in range(20000):
        text = bytearray(value(4).encode())
        for _ in range(rng.randrange(3)):
            at = rng.randrange(len(text) + 1)
            text[at : at + rng.randrange(2)] = bytes([rng.choice(letters)])
        texts.append(bytes(text))
    texts.extend(
        bytes(rng.choices(letters, k=rng.randrange(1, 6))) for _ in range(20000)
    )
    return texts


def quick(seed, data):
    hash, mask = seed ^ len(data), 2**64 - 1
    for i in range(0, len(data) // 8 * 8 + 1, 8):
        word = int.from_bytes(data[i : i + 8], "little")
        hash = (hash << 23 | hash >> 41) & mask
        hash = (hash ^ word) * 0x9E3779B97F4A7C15 & mask
    return hash ^ hash >> 32


def altered(source, name, old, new):
    start = re.search(rf"\n(?:pub |inline )?fn {name}\(", source).start()
    end = source.index("\n}\n", start)
    body = source[start:end]
    assert old in body, (name, old)
    return source[:start] + body.replace(old, new, 1) + source[end:]


LARGE = 20_000
ONLY_WHOLE = {b"plain_values"}
NO_CLAIMS = "has no claims of its own in this program"
PROBE = b"\nfn probe(x: usize) -> usize\n    ensures result == x\n{ return x; }\n"


class Unclear(Exception):
    pass


HEAD = re.compile(rb"^((?:pub |inline |spec |lemma )*)fn (\w+)", re.M)


def changed_in(plain, changed):
    same = len(os.path.commonprefix([plain, changed]))
    heads = [m for m in HEAD.finditer(plain) if m.start() <= same]
    return heads[-1].groups() if heads else (b"", b"")


def refused_in(source, message):
    line = re.match(r"line (\d+)(?: of (\w+)\.pel)?: ", message)
    if not line:
        return None
    want, names = (int(line[1]), line[2] or "."), []
    at, file = 0, "."
    for text in source.split("\n"):
        mark = re.match(r"//= (\d+) (\S+)$", text)
        if mark:
            at, file = int(mark[1]) - 1, mark[2]
            continue
        at += 1
        names += HEAD.findall(text.encode())
        if (at, file) == want:
            return names[-1][1].decode() if names else None
    return None


def body(source, name):
    heads = list(HEAD.finditer(source.encode()))
    for head, after in zip(heads, [*heads[1:], None]):
        if head[2] == name.encode():
            return source.encode()[head.end() : after and after.start()].decode()
    return ""


UNPROVED = "cannot prove|the proof of the machine code of"


INNER = r"checked_\d|candidate\d*\.thy|source\d*\.thy|\bh\d+: |^/"
PLACE = r"(caller \d+, )?line \d+( of \w+\.pel)?: |choose |supply |there is no |up to eight |compact "


class Told(Session):
    """A session whose refusals name a line and no inner step of the proof."""

    def check(self, source, image=None, *args, **more):
        try:
            made = super().check(source, image, *args, **more)
            if image is None and not more.get("callers"):
                first = left_out(self.without, self.plain)
                built = self.compiler.render(("body.bin",), *first, "compile", source, OUTPUT)
                if digest(built[0]) != made["Image"]:
                    raise AssertionError("check and build make different images")
            return made
        except Rejected as e:
            if more.get("policy") is None:
                self.placed_well(str(e))
            raise

    def open(self, source, name):
        told = super().open(source, name)
        if told is not None:
            self.placed_well(told)
        return told

    def placed_well(self, told):
        if not re.match(PLACE, told) or re.search(INNER, told, re.M):
            raise AssertionError(f"no place or an inner step: {told}")


LESS = b"let mut n = value.len();\n    if n != 0 { n = n - 1; }\n"
LESS += b"    let done = cache_put(t, m, key, value[0..n], 0);"


def unproved(test):
    @functools.wraps(test)
    def run(self):
        work = self.work
        for checks in ("checked", "needed"):
            build = functools.partial(program.build, checks=checks)
            self.work, self.mode = work / checks, f"compile-{checks}"
            self.work.mkdir()
            try:
                with mock.patch.object(program, "build", build):
                    test(self)
            finally:
                self.work, self.mode = work, "compile"
        test(self)

    return run


WHOLE = CORE / "tests/proved.json"
ALONE = """
btree_archive.need_bytes btree_store.draw_salt btree_store.oldest_reader btree_tool.say_number btree_tool.verdict cache.find
column_load.date_value column_print.flushed column_run.bounds column_run.claim column_run.number
column_script.find_name column_script.list_of column_script.plain_number column_script.print_line
column_tool.draw_seed column_tool.tell_number column_tool.tell_row config.bytes_number cover.walk
curve.times_low disk.log_put document.tagged dump.dump_check ed25519.begun ed25519.hashed
forget.clear forget.mark forget.write_node hkdf.hmac hkdf.sha_begin json_check.give_up
json_check.input_file limbs.compare limbs.wholly load.log_lock log.log_frame lz4.repeat lz4.rush
lz4.spread lz4_frame.closing lz4_frame.opening lz4_frame.total lz4_tool.measured matrix.check
nature.pledged net_link.ip_head net_link.link_open net_wire.copy_sum_words rdb.rdb_check
redis.decimal refusal.renamed regex.has regex.mark_class regex.sign regex_fast.judge
regex_fast.seek_two replay.chosen_for replay.ends replay.head server.moment server.odd
sha256.sha_keys sha256.sha_rest sha256.sha_size sha512.sha512_close spelling.copy store.append
store_set.seek tcp.fresh_part tcp.gap_from tcp_input.options tcp_state.near tcp_state.slot_zero
terms.find terms.is_tydef terms.locate terms.save tls.certificates tls.resume tls.told_alert
trace.literal trace.long_code trace.name trace.numeral trace.read_argument trace.seat trace.unlike
undo.placed_again undo.put_rows undo.put_words verdict.next_file verdict.show_counts
verdict.show_names verdict.usage wasm.hashed wasm.head_at wasm.is_zero wasm.label wasm.pop
wasm.slot_of wasm.word_right wasm.words wasm_run.constant_value wasm_tool.message window.fill
window.next_part zstd.counts zstd.entry zstd.fixed zstd.head zstd.prepare zstd.rank
zstd.sorted_by_length zstd.spread_codes zstd_frame.skip zstd_frame.wait_for zstd_tool.chosen
zstd_tool.started
"""
DAILY = "21 to 47 minutes and 3.9 GB, set PEL_DAILY=1 and PEL_MEMORY_MB=6000"


class Verification(unittest.TestCase):
    linked = {"json", "tape", "value", "find_key", "insert", "probe", "nodes"}
    linked |= {"halfway", "powers", "nearest", "limbs", "scan", "exact", "reading"}
    native_only = {"double"}
    known = {}
    rounding = ("double", "halfway", "powers", "nearest", "limbs", "scan", "exact")

    @classmethod
    def setUpClass(cls):
        cls.session = Told(BIN, ROOT / "prover/theories")
        cls.addClassCleanup(cls.session.close)

    resume = False
    mode = "compile"

    def setUp(self):
        skip_paused("verification", self)
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.session.weakened.clear()
        self.addCleanup(lambda: self.assertEqual(self.session.weakened, []))

    frames_missing = {}

    frames_refused = set()

    def test_every_frame(self):
        missing = {}
        with Session(BIN, ROOT / "prover/theories", frames=True) as session:
            for path in sorted(OWN):
                specs = SPEC.findall(path.read_text())
                parts = [specs] if specs else []
                while parts:
                    part = parts.pop()
                    try:
                        source = frames_of(session, path, part)
                    except Rejected:
                        half = len(part) // 2
                        parts += [part[:half], part[half:]] if half else []
                        if not half:
                            missing.setdefault(path.stem, set()).add(part[0][0])
                        continue
                    with self.subTest(name=path.stem):
                        self.assertTrue(session.check(source)["OK"])
            refused = {note.split("'")[3] for note in session.weakened}
        advice = (
            "Nothing is wrong with the example. The compiler {} these specifications. "
            "Bring {} in line with this result and tell the owner of core/src/flow/carry.rs."
        )
        text = advice.format("cannot prove the frame theorem of", "frames_refused")
        self.assertEqual(refused, self.frames_refused, text)
        text = advice.format("cannot read or select", "frames_missing")
        self.assertEqual(missing, self.frames_missing, text)

    def test_every_lemma(self):
        names = () if self.resume else paused()
        for path in sorted(OWN):
            if f"verification.test_every_lemma/{path.stem}" in names:
                continue
            text, _ = self.session.lemmas(path.read_bytes(), imports(path))
            if re.search(rb"^lemma ", text, re.M):
                with self.subTest(name=path.stem):
                    self.assertTrue(self.session.check(text)["OK"])

    def test_a_lemma_without_a_use(self):
        source = b"""lemma right(x: usize) ensures x + 1 > x {}
            lemma wrong(x: usize) ensures x == 3 {}
            pub fn go(x: usize) -> usize { return x; }"""
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "go.pel"
            command = [sys.executable, "-IB", ROOT / "core/verify.py", path]
            command += ["--bin", BIN, "--function", "go"]
            for text, idle in ((source, "right, wrong"), (source.replace(b"x == 3", b"x >= 0"), None)):
                path.write_bytes(text)
                more = [] if idle else ["--lemmas"]
                done = subprocess.run([*command, *more], capture_output=True, text=True)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertEqual(idle is not None, "are not proved" in done.stderr, done.stderr)
                self.assertIn(idle or "", done.stderr)
            path.write_bytes(source)
            done = subprocess.run([*command, "--lemmas"], capture_output=True, text=True)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn("cannot prove lemma (x == 3)", done.stderr)

    def test_examples(self):
        names = () if self.resume else paused()
        skipped = self.linked | self.native_only
        skipped |= {
            n.split("/")[1]
            for n in names
            if n.startswith("verification.test_examples/")
        }
        libraries = []
        for path in sorted(EXAMPLES.glob("*.pel")):
            with self.subTest(name=path.name):
                source = path.read_bytes()
                if b"\npub fn " in source or path.stem in skipped:
                    continue
                try:
                    r = self.session.check(source)
                except Rejected as e:
                    several = source.count(b"\nfn ") > 1
                    if "choose a function" not in str(e) and not (
                        several and "the selected function" in str(e)
                    ):
                        raise
                    libraries.append(path.stem)
                    continue
                self.assertTrue(r["OK"])
                self.assertEqual(r["Files"], 10)
                self.assertGreater(r["Bytes"], 0)
                self.assertEqual(r["Input"], digest(source))
        print(f"{len(libraries)} library files skipped:", *libraries)

    def test_build_takes_the_decision_of_a_check(self):
        source = (
            b"fn find(s: &[u8], x: u8) -> usize ensures result <= s.len() {\n"
            b"    for i in 0..s.len() { if s[i] == x { return i; } }\n"
            b"    return s.len();\n}\n"
        )
        with tempfile.TemporaryDirectory() as folder, mock.patch.dict(
            os.environ, {"PEL_CACHE": folder}
        ), Session(BIN, ROOT / "prover/theories") as session:
            chosen = Path(folder) / "chosen.pel"
            chosen.write_bytes(source)
            tool = BIN / "pel-core"
            self.assertIn("no check of it", compiled(tool, chosen, folder))
            fast = (Path(folder) / "body.bin").read_bytes()
            image = session.check(source)["Image"]
            told = compiled(tool, chosen, folder)
            self.assertIn(f"{image}, the one that 'pel check' accepted", told)
            twice = session.twice
            calls = []

            def refuse(*args):
                calls.append(session.plain)
                if not session.plain or session.plain == "haste" and slow:
                    raise Rejected("refused")
                return twice(*args)

            for slow in (False, True):
                with self.subTest(slow=slow), mock.patch.object(session, "twice", refuse):
                    calls.clear()
                    session.weakened.clear()
                    output = self.work / ("scalar" if slow else "fast")
                    receipt = session.check(source, output=output)
                    selected = receipt["Image"]
                    self.assertEqual(calls, ["", "vectors", "haste"])
                    self.assertEqual(session.plain, "vectors" if slow else "haste")
                    self.assertEqual(len(session.weakened), int(slow))
                    self.assertEqual(session.receive(source, output)["Image"], selected)
                    self.assertEqual(selected == image, not slow)
                    variant = receipt["Selection"]
                    self.assertEqual(variant["Image"], selected)
                    self.assertEqual(variant["InitialImage"], image)
                    self.assertEqual(variant["Without"], session.plain)
                    saved = json.loads((output / "receipt.json").read_bytes())
                    self.assertEqual(saved["Selection"], variant)
                    built = session.compiler.render(
                        ("body.bin",), "--without", variant["Without"], "compile", source, OUTPUT
                    )
                    self.assertEqual(digest(built[0]), selected)
                    told = compiled(tool, chosen, folder)
                    self.assertIn(f"{selected}, the one that 'pel check' accepted", told)
                    self.assertEqual((Path(folder) / "body.bin").read_bytes(), (output / "body.bin").read_bytes())
            self.assertLess((Path(folder) / "body.bin").stat().st_size, len(fast))
            with mock.patch.dict(os.environ, {"PEL_BLOCKS": "0"}):
                self.assertIn("no check of it", compiled(tool, chosen, folder))
            decide(Path(folder), source, session.tools, selected, "")
            self.assertIn("not the image", compiled(tool, chosen, folder))
            for stale in (False, True, "unknown"):
                decide(Path(folder), source, session.tools, selected, stale)
                self.assertIn("no check of it", compiled(tool, chosen, folder))

    def test_short_search_reports_the_unproved_condition(self):
        source = example("btree_page") + b"""
pub fn fill_and_read(key: &[u8], out: &mut [u8]) -> usize
    requires key.len() >= 4
    ensures result == ((key[0] * 256 + key[1]) * 256 + key[2]) * 256 + key[3]
{
    for i in 0..out.len() {
        out[i] = 10;
    }
    let x = key.read_u32_le(0);
    reverse_word(x, key[0], key[1], key[2], key[3]);
    let y = (x & 16711935) << 8 | x >> 8 & 16711935;
    return (y << 16 | y >> 16) & LOW32;
}
"""
        chosen = self.session.choose(source, "fill_and_read")
        line = source[:source.rindex(b"    return ")].count(b"\n") + 1
        reason = ""
        try:
            self.session.compiler.render(("candidate.thy",), "whole", chosen, OUTPUT)
        except Rejected as stopped:
            reason = str(stopped)
            self.assertIn(f"line {line}: cannot prove postcondition", reason)
            self.assertIn("key", reason)
            self.assertIn("--without haste", reason)
            self.assertNotIn("system calls", reason)
        with mock.patch.object(self.session, "cache", None):
            receipt = self.session.check(chosen)
        if reason:
            selected = receipt["Selection"]
            self.assertEqual(selected["Without"], "haste")
            self.assertEqual(selected["Reason"], reason.splitlines()[0])
            self.assertEqual(selected["InitialImage"], receipt["Image"])
            self.assertEqual(selected["Image"], receipt["Image"])

    def test_compiler_snapshots_follow_switches(self):
        source = example("copy_bytes")
        chosen = self.work / "chosen.pel"
        chosen.write_bytes(source)
        tool = BIN / "pel-core"
        with (
            mock.patch.dict(os.environ, PEL_CACHE=str(self.work / "cache"), PEL_BLOCKS="1"),
            Told(BIN, ROOT / "prover/theories") as session,
        ):
            session.check(source, interface=declaration("copy_bytes"), callers=[caller("copy_at")])
            self.assertIn("no check of it", compiled(tool, chosen, self.work))

            def check(blocks, hits):
                with mock.patch.dict(os.environ, PEL_BLOCKS=blocks):
                    report = session.check(source)
                    self.assertEqual(report["CompilerHits"], hits)
                    image = report["Image"]
                    told = compiled(tool, chosen, self.work)
                    self.assertIn(f"{image}, the one that 'pel check' accepted", told)
                    return image

            first = check("0", 0)
            self.assertNotEqual(check("1", 1), first)
            self.assertEqual(check("0", 1), first)

    def test_check_and_build_make_one_image(self):
        """The search of a check may find invariants and facts, but the code is that of a build."""
        found = example("checksum").replace(b"n == total(s, i), ", b"")
        sources = {"found": found, "bound": found.replace(b" invariant n <= i * 255", b"")}
        self.assertEqual(len(set(sources.values())), 2)
        files = ("blocks_of_values", "choices", "merged", "unspoken", "signed", "least")
        for path in (CORE / "tests" / f"{name}.pel" for name in files):
            for name in functions(path.read_text()):
                sources[f"{path.stem} {name}"] = self.session.choose(path.read_bytes(), name)
        render, vectors = self.session.compiler.render, 0
        for name, source in sources.items():
            for without in ("", "vectors", "writable"):
                with self.subTest(name=name, without=without):
                    first = left_out(without, "")
                    whole = render(("body.bin", "body.txt"), *first, "whole", source, OUTPUT)
                    self.assertEqual(whole[0], render(("body.bin",), *first, "compile", source, OUTPUT)[0])
                    vectors += b"Vector" in whole[1]
        self.assertGreater(vectors, 20)

    def test_conditions_in_parentheses(self):
        ghost = "spec fn g(x: usize) -> bool { x == 1 }\n"
        code = "fn is(x: usize) -> bool ensures result == g(x) { return x == 1; }\n"
        for form, plain, wrong in (
            (
                "(a != 0 || g(b) == true)",
                "if a != 0 { return true; } return is(b);",
                "if a != 0 { return is(b); } return false;",
            ),
            (
                "((a != 0 || b == 2) && g(b) == false)",
                "if a == 0 { if b != 2 { return false; } } return !is(b);",
                "if a == 0 { return false; } return !is(b);",
            ),
            (
                "!(a == 1 || g(b))",
                "if is(b) { return false; } return a != 1;",
                "if is(b) { return a != 1; } return a != 1;",
            ),
            (
                "(g(a) ==> b == 1 ==> a == b) && (a == 1 ==> b == 1)",
                "if a == 1 { return b == 1; } return true;",
                "return b == 1;",
            ),
            (
                "((!a) == b || !(!g(a) || b == 2))",
                "if (!a) == b { return true; } if is(a) { return b != 2; } return false;",
                "if (!a) == b { return true; } return is(a);",
            ),
            (
                "a > 5 || b > 3 && if b == 7 { g(a) ==> a == 2 } else if b == 8 { a == 3 } else { !g(a) }",
                "if a > 5 { return true; } if b <= 3 { return false; } if b == 8 { return a == 3; } return !is(a);",
                "if b <= 3 { return false; } if b == 8 { return a == 3; } return !is(a);",
            ),
        ):
            spec = f"spec fn f(a: usize, b: usize) -> bool {{ {form} }}\n"
            head = "fn h(a: usize, b: usize) -> bool ensures result == f(a, b)"
            same = f", result == true ==> ({form}), result == false ==> !({form})"
            with self.subTest(form=form):
                for more in ("", same):
                    source = f"{ghost}{spec}{code}{head}{more}"
                    self.session.check(f"{source} {{ {plain} }}".encode())
                    with self.assertRaises(Rejected):
                        self.session.check(f"{source} {{ {wrong} }}".encode())

    def test_sources_and_images_are_distinct(self):
        source = example("exchange")
        compiled = self.session.check(source)
        other = bytes.fromhex("421c40d3e90300aa080080d22069683822692838c0035fd6")
        external = self.session.check(source, image=other)
        self.assertEqual(compiled["Reference"], external["Reference"])
        self.assertNotEqual(compiled["Image"], external["Image"])
        self.assertEqual(external["Image"], digest(other))
        self.assertEqual(external["Mode"], "external")
        with self.assertRaises(Rejected):
            self.session.check(source, image=bytes(4))
        with self.assertRaises(Rejected):
            self.session.check(source, image=bytes.fromhex("c0035fd6"))
        with self.assertRaises(Rejected):
            self.session.check(source, image=other[:-1])

    def test_branches_after_a_simplified_compare(self):
        def image(setup, compare, branch):
            words = (*setup, compare, branch, 0xD2800500, 0xD65F03C0, 0xD2800000, 0xD65F03C0)
            return struct.pack(f"<{len(words)}I", *words)

        same = b"fn plain(n: usize) -> usize { if n != n { return 40; } return 0; }"
        different = b"fn cmp(a: usize, b: usize) -> usize { if a != b { return 40; } return 0; }"
        eq, ne, hs = 0x54000060, 0x54000061, 0x54000062
        self_cmp, pair = 0xEB00001F, 0xEB01001F
        add_zero = (0x91000001,)
        literals = (0xD2800921, 0xD2800922)
        for source, setup, compare, branch in (
            (same, (), self_cmp, eq),
            (same.replace(b"!=", b"=="), (), self_cmp, ne),
            (same, add_zero, pair, eq),
            (same, literals, 0xEB02003F, hs),
            (different, (), pair, eq),
            (different.replace(b"!=", b"=="), (), pair, ne),
        ):
            code = image(setup, compare, branch)
            with self.subTest(code=code.hex()):
                answer = self.session.check(source, image=code)
                self.assertEqual(answer["Image"], digest(code))
                with self.assertRaises(Rejected):
                    self.session.check(source, image=image(setup, compare, branch ^ 1))

    def test_forwarded_comparisons_with_a_stack_bound(self):
        for base in (0, 65536):
            keys = " || ".join(f"x == {base + n}" for n in (31, 7, 11, 2, 19))
            head = f"""fn contains(x: usize) -> bool stack 16
    ensures result == true ==> ({keys}), result == false ==> !({keys})"""
            with self.subTest(base=base):
                self.session.check(f"{head} {{ return {keys}; }}".encode())
                wrong = keys.replace(f"x == {base + 7}", f"x == {base + 8}")
                with self.assertRaisesRegex(Rejected, "postcondition"):
                    self.session.check(f"{head} {{ return {wrong}; }}".encode())

    def test_literal_matches(self):
        for name, source in (
            ("header", example("header")),
            ("begin", example("begin")),
            ("find_block", example("find_block")),
            (
                "consume",
                rb"""fn chunks(s: &[u8]) -> usize
    ensures result <= s.len()
{
    let mut i = 0;
    while i < s.len() {
        if s.matches_at(i, b"ABC") {
            i = i + 3;
            continue;
        }
        return i;
    }
    return i;
}""",
            ),
            (
                "long",
                rb"""fn check(s: &[u8], at: usize) -> bool
    ensures result == s.matches_at(at, b"pel-hol-4\nbegin\n")
{
    return s.matches_at(at, b"pel-hol-4\nbegin\n");
}""",
            ),
            (
                "escapes",
                rb"""fn prefix(s: &[u8]) -> bool {
    let ok = s.starts_with(b"\0\x80\n\xFF\t\"\\");
    if !ok { return false; }
    return true;
}""",
            ),
        ):
            with self.subTest(name=name):
                out = self.work / ("match-" + name)
                fast = self.session.check(source, output=out)
                (scalar,) = self.session.compiler.render(
                    ("body.bin",), "compile-scalar", source, OUTPUT
                )
                other = self.work / ("scalar-" + name)
                slow = self.session.check(source, image=scalar, output=other)
                received = self.session.receive(source, other, image=scalar)
                for field in ("Input", "Reference", "Demands", "Source"):
                    self.assertEqual(fast[field], slow[field])
                    self.assertEqual(received[field], slow[field])
                self.assertEqual(received["Image"], digest(scalar))
                self.assertNotEqual(fast["Image"], slow["Image"])
                self.assertLess(fast["Bytes"], slow["Bytes"])
                with self.assertRaises(Rejected):
                    self.session.receive(source, out, image=scalar)

        source = example("header")
        image = (self.work / "match-header" / "body.bin").read_bytes()
        words = [w for (w,) in struct.iter_unpack("<I", image)]
        for instruction, mask in (
            (0xF8606800, 1 << 30),
            (0x78606800, 1 << 31),
            (0xF2800000, 1 << 5),
        ):
            selected = 0xFF800000 if instruction == 0xF2800000 else 0xFFE0FC00
            i = next(i for i, w in enumerate(words) if w & selected == instruction)
            wrong = words.copy()
            wrong[i] ^= mask
            candidate = struct.pack(f"<{len(wrong)}I", *wrong)
            with self.subTest(word=i), self.assertRaises(Rejected):
                self.session.check(source, image=candidate)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(source.replace(b"pel-hol-4", b"pel-hol-3", 1))

    def test_write_windows(self):
        for bits in (16, 32, 64):
            n = bits // 8
            bound = f", x < {1 << bits}" if bits < 64 else ""
            source = f"""fn put(a: &mut [u8], i: usize, x: usize) -> usize
    requires i <= a.len(), a.len() - i >= {n}{bound}
    ensures a.read_u{bits}_le(i) == x, result == x
{{
    a.write_u{bits}_le(i, x);
    return a.read_u{bits}_le(i);
}}""".encode()
            with self.subTest(bits=bits):
                self.assertEqual(self.session.check(source)["Bytes"], 12)
                short = source.replace(f">= {n}".encode(), f">= {n - 1}".encode())
                with self.assertRaisesRegex(Rejected, "cannot prove access"):
                    self.session.check(short)
                if bits != 64:
                    with self.assertRaisesRegex(Rejected, "cannot prove narrowing"):
                        self.session.check(source.replace(b"x <", b"x <="))
        with self.assertRaisesRegex(Rejected, "cannot prove access"):
            self.session.check(b"""fn put(a: &mut [u8]) -> usize {
    a.write_u16_le(18446744073709551615, 0);
    return 0;
}""")

    def test_interleaved_accesses(self):
        programs = (
            b"""fn back(buf: &mut [u8], i: usize, b: u8) -> usize
    requires i < buf.len(), buf.len() >= 4
    ensures result == buf.read_u32_le(0), buf[i] == b
{
    buf[i] = b;
    return buf.read_u32_le(0);
}""",
            b"""fn fields(buf: &mut [u8], i: usize, pos: usize, x: u8) -> usize
    requires i < buf.len(), pos < buf.len()
    ensures result <= 2
{
    buf[i] = x;
    let code = buf[pos];
    buf[i] = 0;
    if buf[pos] == 0 {
        if code == 0 {
            return 2;
        }
        return 1;
    }
    return 0;
}""",
            b"""fn run(buf: &mut [u8], i: usize, value: usize, b: u8) -> usize
    requires i < buf.len(), buf.len() >= 8
    ensures buf[i] == b
{
    let zero = buf.read_u16_le(0);
    buf.write_u64_le(0, value);
    let code = buf.read_u16_le(1);
    buf[i] = b;
    let next = buf.read_u16_le(2);
    return zero + code + next;
}""",
            b"""fn edit(buf: &mut [u8], src: &[u8], i: usize, value: usize) -> usize
    requires i < buf.len(), buf.len() >= 8
    ensures src.len() >= 4 && buf[i] == 0 ==> result == src.read_u32_le(0)
{
    buf.write_u64_le(0, value);
    if buf[i] == 0 {
        if src.len() >= 4 {
            return src.read_u32_le(0);
        }
    }
    return 0;
}""",
            b"""fn second(a: &mut [u8], b: &mut [u8], value: usize) -> usize
    requires a.len() >= 8, b.len() >= 4
    ensures result == old(b.read_u32_le(0)), a.read_u64_le(0) == value
{
    a.write_u64_le(0, value);
    return b.read_u32_le(0);
}""",
            b"""fn row(buf: &mut [u8], x: usize, flag: u8) -> usize
    requires buf.len() >= 5
    ensures result == old(buf.read_u32_le(0)), buf[4] == flag
{
    buf[4] = flag;
    return buf.read_u32_le(0);
}""",
        )
        for source in programs:
            with self.subTest(source=source.splitlines()[0]):
                self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(
                programs[0].replace(
                    b"== buf.read_u32_le(0)", b"== old(buf.read_u32_le(0))"
                )
            )

    def test_writer_implementations_and_changed_images(self):
        source = example("exchange_word")
        spec = declaration("exchange_word")
        built = self.session.check(source, interface=spec)
        other = bytes.fromhex("066862f8036822f8e00306aac0035fd6")
        out = self.work / "alternative"
        alt = self.session.check(
            source, image=other, output=out, interface=spec, compact=True
        )
        self.assertEqual(built["Policy"], alt["Policy"])
        self.assertNotEqual(built["Image"], alt["Image"])
        self.assertEqual(
            self.session.receive(None, out, interface=spec)["Image"], alt["Image"]
        )
        for at, mask in [(3, 0x40), (7, 0x40), (6, 1), (4, 1)]:
            changed = bytearray(other)
            changed[at] ^= mask
            with self.subTest(at=at):
                with self.assertRaises(Rejected):
                    self.session.check(source, image=bytes(changed))
                (out / "body.bin").write_bytes(changed)
                with self.assertRaises(Rejected):
                    self.session.receive(None, out, interface=spec)

    def test_slices_in_either_order(self):
        source = b"""fn put(to: &mut [u8], a: &[u8], b: &[u8], n: usize) -> usize
    requires n <= to.len(), n <= a.len(), n <= b.len()
{
    let mut i = 0;
    while i < n
        invariant i <= n
    {
        to[i] = a[i] ^ b[i];
        i = i + 1;
    }
    return n;
}
fn both(to: &mut [u8], from: &[u8], also: &mut [u8], n: usize) -> usize
    requires n <= to.len(), n <= from.len(), n <= also.len()
{
    let mut i = 0;
    while i < n
        invariant i <= n
    {
        to[i] = from[i];
        also[i] = from[i];
        i = i + 1;
    }
    return n;
}
pub fn mixed(p: &mut [u8], t: usize, x: usize, y: usize) -> usize
    requires p.len() == 1024, t < 16, x < 16, y < 16, t != x, t != y
{
    return CALL;
}"""
        put = b"put(p[64 * t..64 * t + 64], p[64 * x..64 * x + 64], p[64 * y..64 * y + 64], 64)"
        both = b"both(p[64 * t..64 * t + 64], p[64 * y..64 * y + 64], p[64 * x..64 * x + 64], 64)"
        between = source.replace(b"t != y", b"t != y, x < t, x != y").replace(b"CALL", both)
        between = between.replace(b"\n{\n    return both", b"""
    ensures forall k in 0..1024: k < 64 * x || k >= 64 * x + 64 && k < 64 * t || k >= 64 * t + 64 ==> p[k] == old(p[k])
{
    assert 64 * x + 64 <= 64 * t;
    return both""")
        for text in (
            source.replace(b"CALL", put),
            source.replace(b"CALL", put.replace(b"* y", b"* x")),
            source.replace(b"CALL", put).replace(b"t != y", b"x < t, t < y"),
            source.replace(b"CALL", put).replace(b"t != y", b"y < t, t < x"),
            between,
        ):
            with self.subTest(source=text):
                self.session.check(self.session.choose(text, "mixed"))
        for text in (
            source.replace(b"CALL", put).replace(b", t != y", b""),
            source.replace(b"CALL", put).replace(b"t != x, ", b""),
            source.replace(b"CALL", put.replace(b"* x + 64", b"* x + 65")).replace(b"1024", b"1025"),
            source.replace(b"CALL", both).replace(b"t != y", b"t != y, x != y"),
        ):
            with self.subTest(source=text), self.assertRaisesRegex(Rejected, "overlap|disjoint"):
                self.session.check(self.session.choose(text, "mixed"))

    def test_guarded_traversals(self):
        for src in (
            example("count").replace(
                b"let mut hits",
                b"if bytes.len() == 0 || bytes[0] != target {return 0;} let mut hits",
            ),
            example("count").replace(
                b"let mut hits",
                b"if bytes.len() != 0 && bytes[0] != target {return 0;} let mut hits",
            ),
            example("find_from").replace(
                b"for i in", b"if start >= xs.len() {return xs.len();} for i in"
            ),
            example("find_from")
            .replace(b"    ensures", b"    requires start <= xs.len()\n    ensures")
            .replace(b"for i in", b"if start > xs.len() {return xs.len();} for i in"),
            b"""fn record(data: &[u8]) -> usize
    ensures result <= data.len()
{
    if !data.matches_at(0, b"DATA") { return 0; }
    for i in 4..data.len() {
        if data[i] == 0 { return i; }
    }
    return data.len();
}""",
            b"""fn end_at(b: &[u8], index: usize, stop: u8) -> usize
    ensures result <= b.len(), result < b.len() ==> b[result] == stop
{
    if index > b.len() { return b.len(); }
    let mut i = index;
    while i < b.len() {
        if b[i] == stop { return i; }
        i = i + 1;
    }
    return b.len();
}""",
            b"""fn copy(dst: &mut [u8], src: &[u8]) -> usize
    ensures result <= dst.len(),
        forall j in 0..result: dst[j] == src[j],
        forall j in result..dst.len(): dst[j] == old(dst[j])
{
    if src.len() <= dst.len() {
        for i in 0..src.len() { dst[i] = src[i]; }
        return src.len();
    }
    return 0;
}""",
        ):
            with self.subTest(source=src.splitlines()[0]):
                self.assertTrue(self.session.check(src)["OK"])

    @mock.patch.dict(os.environ, {"PEL_BLOCKS": "0"})
    def test_record_entry_conditions(self):
        src = example("try_encode")
        contract = declaration("try_encode")
        out = self.work / "direct"
        grouped = self.session.check(src, output=out, interface=contract)
        (scalar,) = self.session.compiler.render(
            ("body.bin",), "compile-scalar", src, OUTPUT
        )
        slow = self.session.check(src, image=scalar, interface=contract)
        self.assertEqual(slow["Reference"], grouped["Reference"])
        self.assertEqual(slow["Interface"], grouped["Interface"])
        self.assertNotEqual(slow["Image"], grouped["Image"])
        for data in (scalar, (out / "body.bin").read_bytes()):
            broken = bytearray(data)
            broken[8] ^= 1
            with self.assertRaises(Rejected):
                self.session.check(src, image=broken, interface=contract)
        for old, new, reason in (
            (b"dst.len() < 4 || ", b"", "subtraction"),
            (b"payload.len() > dst.len() - 4 || ", b"", "access"),
            (b" || payload.len() >= 4294967296", b"", "narrowing"),
            (b"return 4 + payload.len();", b"return 0;", "postcondition"),
        ):
            with self.subTest(guard=old), self.assertRaisesRegex(Rejected, reason):
                self.session.check(src.replace(old, new))

    @mock.patch.dict(os.environ, {"PEL_BLOCKS": "0"})
    def test_shifted_transfers(self):
        for source in (
            example("encode_record"),
            b"""fn strip(dst: &mut [u8], src: &[u8]) -> usize
    requires src.len() >= 5, dst.len() <= src.len() - 5
    ensures result == dst.len(), forall j in 0..result: dst[j] == src[5+j]
{
    for i in 0..dst.len() {
        dst[i] = src[5+i];
    }
    return dst.len();
}""",
        ):
            with self.subTest(name=source.splitlines()[0]):
                out = self.work / source.split()[1].split(b"(")[0].decode()
                fast = self.session.check(source, output=out)
                (scalar,) = self.session.compiler.render(
                    ("body.bin",), "compile-scalar", source, OUTPUT
                )
                slow = self.session.check(source, image=scalar)
                self.assertEqual(fast["Reference"], slow["Reference"])
                self.assertNotEqual(fast["Image"], slow["Image"])
                for offset in (9, 13):
                    code = bytearray((out / "body.bin").read_bytes())
                    code[offset] ^= 4
                    with self.assertRaises(Rejected):
                        self.session.check(source, image=bytes(code))
        src = example("encode_record")
        for wrong in (
            src.replace(b"= payload[i]", b"= 0"),
            src.replace(b"write_u32_le(0, payload.len())", b"write_u32_le(0, 0)"),
        ):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(wrong)

    def test_read_windows(self):
        for bits in (16, 32, 64):
            n = bits // 8
            src = f"""fn get(s: &[u8], i: usize) -> usize
    requires s.len() >= {n}, i <= s.len() - {n}
    ensures result == s.read_u{bits}_le(i)
{{
    return s.read_u{bits}_le(i);
}}""".encode()
            with self.subTest(bits=bits):
                self.assertEqual(self.session.check(src)["Bytes"], 8)
                short = src.replace(
                    str(n).encode() + b", i", str(n - 1).encode() + b", i"
                )
                short = short.replace(
                    b"len() - " + str(n).encode(), b"len() - " + str(n - 1).encode()
                )
                with self.assertRaisesRegex(Rejected, "access"):
                    self.session.check(short)
        self.session.check(b"""fn update(s: &mut [u8], x: u8) -> usize
    requires s.len() >= 8
    ensures result == old(s.read_u64_le(0)), s[0] == x
{
    let previous = s.read_u64_le(0);
    s[0] = x;
    return previous;
}""")
        self.session.check(b"""fn fixed(s: &[u8]) -> usize
    requires s.len() >= 4, s.read_u32_le(0) == 123456789
    ensures result == 123456789
{
    return s.read_u32_le(0);
}""")
        self.session.check(rb"""fn body(s: &[u8]) -> usize
    requires s.starts_with(b"GET ")
    ensures result == s.len() - 4
{
    return s.len() - 4;
}""")
        with self.assertRaisesRegex(Rejected, "access"):
            self.session.check(b"""fn short(s: &[u8], i: usize) -> usize {
    let dead = s.read_u64_le(i);
    return 0;
}""")

    def test_rejected_source_has_no_export(self):
        s = example("exchange")
        stage = example("stage")
        search = example("find_byte")
        cases = [
            (s, b"page.len() >= 1", b"page.len() == 0, page.len() >= 1", "witness"),
            (s, b"page.len() >= 1", b"page[0] == 7, page.len() >= 1", "access"),
            (s, b"let previous", b"let dead = page[1]; let previous", "access"),
            (s, b"let previous", b"page[0] = 256; let previous", "byte"),
            (
                s,
                b"let previous",
                b"let dead = 18446744073709551615 + 1; let previous",
                "addition",
            ),
            (stage, b"staged[1]", b"page[1]", "assertion"),
            (search, b"xs[j] !=", b"xs[j] ==", "postcondition"),
            (search, b"result < xs.len()", b"result <= xs.len()", "postcondition"),
        ]
        for src, old, new, cause in cases:
            bad = src.replace(old, new)
            out = self.work / "rejected"
            self.assertNotEqual(src, bad)
            with self.subTest(reason=cause), self.assertRaisesRegex(Rejected, cause):
                self.session.check(bad, output=out)
            self.assertFalse(out.exists())

    def test_loop_control(self):
        source = example("find_from")
        out = self.work / "loop"
        bottom_tested = self.compiled(source, "compile-scalar")
        current = self.session.check(source, image=bottom_tested, output=out)
        top_tested = bytes.fromhex(
            "e80303aa1f0101eb02010054096868383f0102eb61000054"
            "e00308aac0035fd608050091f8ffff17e00301aac0035fd6"
        )
        other = self.session.check(source, image=top_tested)
        self.assertEqual(current["Reference"], other["Reference"])
        self.assertNotEqual(current["Image"], other["Image"])
        self.assertEqual(other["Reused"], list(range(8)))
        body = (out / "body.bin").read_bytes()
        for index, delta in [(4, 1), (5, 1024), (5, -1024), (7, -32)]:
            raw = bytearray(body)
            at = index * 4
            old = struct.unpack_from("<I", raw, at)[0]
            struct.pack_into("<I", raw, at, old + delta)
            with self.assertRaises(Rejected):
                self.session.check(source, image=raw)
            self.assertEqual(
                self.session.check(source, image=bottom_tested)["Hits"], 10
            )
        self.session.check(source)
        alternative = source.replace(b"xs[i] == target", b"xs[i] != target").replace(
            b"return i;\n        }", b"continue;\n        }\n        return i;"
        )
        self.session.check(alternative)
        self.session.check(b"""fn first(data:&[u8], limit:usize)->usize
            ensures result<=data.len()
            {
                for i in 0..data.len() {
                    if i < limit { continue; }
                    if data[i] == 4 { return i; }
                }
                return data.len();
            }""")

    def link(self, host, name, clients, calls=None, sources=None, relations=()):
        sources = sources or {}
        chosen_by_symbol = {}
        calls = calls or {}
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in (
            "linux",
            "darwin",
        ):
            self.skipTest("native AArch64 required")
        target = "macos" if sys.platform == "darwin" else "linux"
        exe = self.work / name
        objects = []
        for symbol, options in clients.items():
            out = self.work / ("linked-" + symbol)
            leaf, names = calls.get(symbol, (symbol, ()))
            checked = self.session.check(
                sources[leaf] if leaf in sources else example(leaf),
                output=out,
                callers=[declare(relations, caller(c)) for c in names],
                **options,
            )
            self.assertTrue(checked["OK"])
            chosen_by_symbol[symbol] = [
                declare(relations, declaration(c)) for c in names
            ]
            obj = self.work / (symbol + ".o")
            obj.write_bytes(
                subprocess.check_output(
                    [BIN / "pel-receive", "--object", target, symbol],
                    input=(out / "body.bin").read_bytes(),
                )
            )
            objects.append(obj)
        subprocess.run(
            ["cc", "-Wall", "-Wextra", "-Werror", "-O2", host, *objects, "-o", exe],
            check=True,
        )
        data = exe.read_bytes()
        for symbol, options in clients.items():
            out = self.work / ("linked-" + symbol)
            chosen = {k: v for k, v in options.items() if k != "proof"}
            r = self.session.receive(
                None
                if "interface" in chosen
                else (sources[symbol] if symbol in sources else example(symbol)),
                out,
                **chosen,
                callers=chosen_by_symbol[symbol],
                linked=(exe, symbol),
            )
            self.assertEqual(r["Linked"], digest(data))
            self.assertEqual(r["Symbol"], symbol)
            self.assertEqual(r["Platform"], target + "-arm64")
        return exe

    def compiled(self, source, action="compile"):
        (image,) = self.session.compiler.render(("body.bin",), action, source, OUTPUT)
        return image

    def scan(self, relation):
        (src,) = self.session.compiler.render(("scan.pel",), "scan", relation, OUTPUT)
        return src

    def native(self, host, symbol, source):
        return self.natives(host, {symbol: source})

    def natives(self, host, sources, mode=None, flags=()):
        mode = mode or self.mode
        if platform.machine() not in ("arm64", "aarch64"):
            self.skipTest("native AArch64 required")
        target = "macos" if sys.platform == "darwin" else "linux"
        objects = []
        for symbol, source in sources.items():
            out = self.work / ("native-" + symbol)
            file = self.work / (symbol + ".pel")
            if b"pub fn" in source:
                source = self.session.choose(source, symbol)
            file.write_bytes(source)
            subprocess.run([BIN / "pel-core", mode, file, out], check=True)
            with open(out / "body.bin", "rb") as body:
                made = subprocess.check_output(
                    [BIN / "pel-receive", "--object", target, symbol], stdin=body
                )
            objects.append(out / "body.o")
            objects[-1].write_bytes(made)
        exe = objects[0].parent / "client"
        flags = ["-Wall", "-Wextra", "-Werror", "-O2", *flags]
        if mode in ("compile-checked", "compile-needed"):
            flags.append(CORE / "checks.c")
        subprocess.run(["cc", *flags, host, *objects, "-o", exe], check=True)
        return exe

    def test_checks_reach_far_tables(self):
        tables = "\n".join(
            f"const T{k}: [u64; 65536] = [for i in 0..65536: i * 3 + {k}];" for k in range(3)
        )
        body = "{ return T0[i] + T1[i] + T2[i]; }"
        source = f"{tables}\nfn far(i: usize) -> usize requires i < 65536 {body}\n".encode()
        file = self.work / "far.pel"
        file.write_bytes(source)
        run = subprocess.run(
            [BIN / "pel-core", "compile", file, self.work / "far"], capture_output=True, text=True
        )
        self.assertIn("the tables do not fit in the image", run.stderr)
        host = self.work / "far.c"
        host.write_text(
            "#include <stdint.h>\nuint64_t far(uint64_t);\n"
            "int main(void) { for (uint64_t i = 0; i < 65536; i++) "
            "if (far(i) != 9 * i + 3) return 1; return 0; }\n"
        )
        out = self.work / "far"
        subprocess.run([BIN / "pel-core", "compile-checked", file, out], check=True)
        words = struct.iter_unpack("<I", (out / "body.bin").read_bytes())
        name = "_" * (sys.platform == "darwin") + "far"
        lines = [f".text\n.p2align 4\n.globl {name}\n{name}:"]
        lines += [f".long {w:#x}" for (w,) in words]
        (out / "far.s").write_text("\n".join(lines) + "\n")
        exe = out / "far"
        subprocess.run(["cc", host, out / "far.s", "-o", exe], check=True)
        subprocess.run([exe], check=True, timeout=20)

    def test_checks_at_run_time(self):
        self.checks_stop_at_run_time("compile-checked")

    def test_checks_that_remain(self):
        self.checks_stop_at_run_time("compile-needed")
        file, out = self.work / "checks.pel", self.work / "native-checks"
        counts, images = [], set()
        for mode, workers in (("checked", 1), ("needed", 1), ("needed", 7)):
            command = [BIN / "pel-core", f"compile-{mode}", file, out]
            subprocess.run(command, env={**os.environ, "PEL_WORKERS": str(workers)}, check=True)
            counts.append(int((out / "checks.txt").read_text().split()[0]))
            images.add((out / "body.bin").read_bytes())
        self.assertLess(counts[1], counts[0])
        self.assertEqual(len(images), 2)

    def checks_stop_at_run_time(self, mode):
        source = (CORE / "tests/checks.pel").read_bytes()
        host = CORE / "tests/checks.c"
        exe = self.natives(host, {"checks": source}, mode)
        lines = self.session.choose(source, "checks").decode().splitlines()
        most = 2**64 - 1

        def run(*given):
            command = [exe, *map(str, given)]
            made = subprocess.run(command, capture_output=True, text=True, timeout=20)
            return made.returncode, (made.stdout + made.stderr).strip()

        for given, result in (
            ((1, 7), 7),
            ((2, 4), 0x07060504),
            ((3, 3, 2**32 - 1), 2**32 - 1),
            ((4, most - 1, 1), most),
            ((5, 6, 6), 0),
            ((6, 2**32 - 1, 2**32 + 1), most),
            ((6, most, 0), 0),
            ((7, most // 24), most // 24 * 24),
            ((8, 7, 2), 4),
            ((9, 1, 63), 2**63),
            ((10, 3), 9),
            ((11, 100), 50),
            ((12, 4, 8), 4),
            ((12, 0, 0), 0),
            ((13, 0, 2), 2),
            ((13, 2, 0), 2),
            ((14, 1, 2), 1),
            ((15, 5, 0), 1),
            ((15, 6, 6), 1),
            ((16, 255), 255),
            ((17, 0), 1),
            ((17, most), 0),
            ((18, 0, 5), 10),
            ((19, 3, 1), 2),
            ((20, 255), 255),
            ((21, 3, 1), 3),
            ((21, 6, 0), 6),
            ((22, 5), 5),
            ((23, 9), 9),
            ((23, 11), 11),
            ((24, 7), 7),
            ((25, 2, 1), 6),
            ((26, 5, 5 << 4 | 1), 6),
            ((26, 1, 4 << 4 | 2), 5),
            ((26, 1, most), 2**60),
        ):
            with self.subTest(given=given):
                self.assertEqual(run(*given), (0, str(result)))
        index = "an index is outside its slice"
        for given, line, cause in (
            ((1, 8), "return s[a];", index),
            ((1, most), "return s[a];", index),
            ((2, 5), "read_u32_le", index),
            ((2, most - 2), "read_u32_le", index),
            ((3, 4), "w[a] = b", index),
            ((3, 0, 2**32), "w[a] = b", "a value does not fit into its type"),
            ((4, most, 1), "return a + b;", "a sum overflows"),
            ((5, 1, 2), "return a - b;", "a difference is negative"),
            ((6, 2**32, 2**32), "return a * b;", "a product overflows"),
            ((6, 3, most // 2), "return a * b;", "a product overflows"),
            ((7, most // 24 + 1), "a * 24", "a product overflows"),
            ((8, 1, 0), "a / b", "a division by zero"),
            ((9, 1, 64), "a << b", "a shift by 64 or more"),
            ((10, 4), "SQUARES[a]", index),
            ((11, 1), "half(a)", "the precondition in line {} is false"),
            ((11, 101), "half(a)", "the precondition in line {} is false"),
            ((12, 3, 9), "s[a..b]", "a range is outside its slice"),
            ((12, 5, 4), "s[a..b]", "a range is outside its slice"),
            ((12, 3, 7), "s[a..b]", "the precondition in line {} is false"),
            ((13, 1, 2), "s[b..b + 2]", "two slices of a call overlap"),
            ((13, 3, 3), "s[b..b + 2]", "two slices of a call overlap"),
            ((14, 2, 2), "assert a < b", "an assertion is false"),
            ((15, 6, 5), "assert a > 5", "an assertion is false"),
            ((16, 256), "s[0] = a", "a value does not fit into a byte"),
            ((18, 11, 1), "invariant i <= 10", "an invariant is false"),
            ((18, 8, 3), "invariant i <= 10", "an invariant is false"),
            ((19, most, 0), "choose(", "a sum overflows"),
            ((20, 256), "let k: u8", "a value does not fit into a byte"),
            ((4, 1000, 234), "return a + b;", "the postcondition in line {} is false"),
            ((21, 0, 1), "return before;", "the postcondition in line {} is false"),
            ((21, 2, 9), "return before + 1;", "the postcondition in line {} is false"),
            ((22, 8), "small(a, s.len())", index),
            ((23, 10), "{ return a; }", "the postcondition in line {} is false"),
            ((24, 8), "let k = s[at];", index),
            ((26, 6, 5 << 4 | 1), "return moved(", "the precondition in line {} is false"),
            ((26, most, 1), "return moved(", "the precondition in line {} is false"),
            ((26, 1, 3 << 4 | 2), "return moved(", "the precondition in line {} is false"),
            ((26, most // 3 + 1, most ^ 13), "return moved(", "the precondition in line {} is false"),
            ((25, 2, 2), "third(s, a, b)", "the precondition in line {} is false"),
            ((25, most // 3 + 1, 0), "third(s, a, b)", "the precondition in line {} is false"),
            ((25, 1, most), "third(s, a, b)", "the precondition in line {} is false"),
            ((27,), "few - 4", "a difference is negative"),
            ((28,), "SQUARES[4]", index),
            ((29,), "assert 1 == 2", "an assertion is false"),
            ((30,), "return 2;", "the postcondition in line {} is false"),
            ((31,), "half(1)", "the precondition in line {} is false"),
            ((100,), "which < 100", "a precondition is false"),
            ((1, 77, 77), "which < 100", "a precondition is false"),
        ):
            with self.subTest(given=given):
                (at,) = (i for i, text in enumerate(lines, 1) if line in text)
                contract = {4: "!= 1234", 11: "n >= 2", 21: "result <= 6", 23: "!= 1234", 25: "3 * n + by", 26: "a + n <= b", 30: "result == 1", 31: "n >= 2"}
                contract = contract.get(given[0], "d.len() ==")
                if given == (21, 2, 9):
                    contract = "result == old"
                stated = [i for i, text in enumerate(lines, 1) if contract in text]
                want = f"line {at}: {cause.format(stated[0])}"
                self.assertEqual(run(*given), (134, want))
        hidden = ("lemma small", "requires within", "forall k")
        hidden = hidden[: 2 if mode == "compile-needed" else 3]
        hidden = [i for i, text in enumerate(lines, 1) if any(h in text for h in hidden)]
        told = (self.work / "native-checks/checks.txt").read_text().splitlines()
        self.assertEqual([int(line.split()[0]) for line in told[1:]], hidden)
        plain = self.compiled(self.session.choose(source, "checks"))
        self.assertNotIn(0xD4200000 >> 21, [w >> 21 for (w,) in struct.iter_unpack("<I", plain)])

    def test_stack_frames(self):
        names = ("pressure", "tree", "reverse")
        sources = {n: (CORE / f"tests/frame/{n}.pel").read_bytes() for n in names}
        subprocess.run(
            [self.natives(CORE / "tests/frame.c", sources)], check=True, timeout=20
        )
        for name, old, new, reason in (
            ("tree", b"    stack 4096\n", b"", "stack bound"),
            ("tree", b"stack 4096", b"stack 1024", "bytes of stack"),
            ("tree", b"stack 4096", b"stack 4095", "multiple of 16"),
            ("tree", b"    decreases left\n", b"", "decreases clause"),
            ("reverse", b"    stack 512\n", b"", "stack bound"),
            ("pressure", b"    stack 2048\n", b"", "register pressure"),
            (
                "tree",
                b"walk(t, node >> 16, left - 1)",
                b"walk(t, node >> 16, left)",
                "progress",
            ),
            (
                "tree",
                b"ensures result.0 <= left + 1",
                b"ensures result.0 <= left",
                "postcondition",
            ),
            ("reverse", b"i < buf.len()", b"i <= buf.len()", "cannot prove"),
            (
                "reverse",
                b"load(s, at, buf)",
                b"load(buf, at, buf)",
                "two slices of this call overlap",
            ),
        ):
            self.assertIn(old, sources[name])
            with self.subTest(old=old), self.assertRaisesRegex(Rejected, reason):
                self.session.check(sources[name].replace(old, new))

        sources["ledger"] = (CORE / "tests/frame/ledger.pel").read_bytes()
        for name, source in sources.items():
            with self.subTest(name=name):
                self.assertTrue(self.session.check(source)["OK"])
        kept = b"    for k in 0..8 invariant out[0] == old(out[0]) {"
        self.assertIn(kept, sources["ledger"])
        found = sources["ledger"].replace(kept, b"    for k in 0..8 {")
        self.assertTrue(self.session.check(found)["OK"])
        written = b"    out[1] = a & 65535;"
        self.assertIn(written, found)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(found.replace(written, b"    out[0] = a & 65535;"))

    def test_stack_tables(self):
        source = (CORE / "tests/frame/marks.pel").read_bytes()
        self.assertTrue(self.session.check(source)["OK"])
        exe = self.natives(CORE / "tests/marks.c", {"marks": source})
        subprocess.run([exe], check=True, timeout=300)
        for old, new in (
            (b"result <= 380", b"result <= 379"),
            (b"out[0] == STEP[j]\n", b"out[0] == STEP[k]\n"),
            (b"t[i] <= 31", b"t[i] <= 30"),
            (b"requires k <= 12, j < 4", b"requires k <= 12, j <= 4"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_tables_need_no_words(self):
        source = (CORE / "tests/frame/own.pel").read_bytes()
        source = self.session.choose(source, "own")
        out = self.work / "own"
        self.assertTrue(self.session.check(source, output=out)["OK"])
        exe = self.natives(CORE / "tests/own.c", {"own": source})
        subprocess.run([exe], check=True, timeout=300)
        for old, new in (
            (b"ensures a[i] == table0[i]", b"ensures a[i] == SIXTH[i]"),
            (b"b[i] = ODD[i];", b"b[i] = table0[i];"),
            (b"first(SIXTH[1..4], x)", b"first(SIXTH[1..6], x)"),
            (b"out[m] = table0[m];", b"out[m] = table0[n];"),
            (b"requires i < 5\n    ensures result == ODD", b"requires i < 6\n    ensures result == ODD"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))
        image = (out / "body.bin").read_bytes()
        words = [w for (w,) in struct.iter_unpack("<I", image)]
        near = [k for k, w in enumerate(words) if w & 0x9F000000 == 0x10000000]
        self.assertGreater(len(near), 7)
        for at in (4 * near[0], 4 * near[-1], len(image) - 8):
            changed = bytearray(image)
            changed[at if at not in (4 * k for k in near) else at + 3] ^= 0x20
            with self.subTest(at=at), self.assertRaises(Rejected):
                self.session.check(source, image=bytes(changed))
        swapped = list(words)
        far = {k: (words[k] >> 5 & 0x7FFFF) + k for k in near}
        a = near[0]
        b = next(k for k in near if far[k] != far[a])
        for k, to in ((a, far[b]), (b, far[a])):
            swapped[k] = words[k] & 0xFF00001F | (to - k) << 5
        with self.assertRaises(Rejected):
            self.session.check(source, image=struct.pack(f"<{len(words)}I", *swapped))

    def test_far_slices(self):
        source = (CORE / "tests/frame/far.pel").read_bytes()
        chosen = {n: self.session.choose(source, n) for n in ("far", "eight")}
        for text in chosen.values():
            self.assertTrue(self.session.check(text)["OK"])
        arrays = self.session.choose(source, "arrays")
        with self.assertRaisesRegex(Rejected, "extended call frames have no machine-code proof yet"):
            self.session.check(arrays)
        exe = self.natives(CORE / "tests/far.c", chosen | {"arrays": arrays})
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new in (
            ("far", b"e[i] = TWOS[i];", b"e[i] = TWOS[i + 1];"),
            ("far", b"i < d.len(), i < e.len(),", b"i < d.len(), i <= e.len(),"),
            ("eight", b"return x + FOURS[i];", b"return x + FOURS[i + 1];"),
            ("eight", b"a[i] = TWOS[i];", b"b[i] = TWOS[i];"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_program_tables(self):
        path = CORE / "tests/frame/rooms.pel"
        chosen = self.session.choose(path.read_bytes(), "rooms", imports(path))
        self.assertTrue(self.session.check(chosen)["OK"])
        exe = self.work / "rooms"
        program.build(path, "rooms", SYSTEM, exe, {"more": 4096})
        self.assertEqual(subprocess.run([exe]).returncode, 0)

        def crowd():
            held = resource.getrlimit(resource.RLIMIT_AS)[1]
            room = 1 << 39 if held == resource.RLIM_INFINITY else min(held, 1 << 39)
            resource.setrlimit(resource.RLIMIT_AS, (room, room))

        path = self.work / "vast.pel"
        path.write_text(
            "pub fn vast(args: &[u8], big: &mut [u8]) -> usize with io\n"
            "{\n    big[0] = 1;\n    return 0;\n}\n"
        )
        program.build(path, "vast", SYSTEM, exe, {"big": 1 << 40})
        done = subprocess.run([exe], preexec_fn=crowd, capture_output=True)
        said = f"cannot reserve {1 << 40} bytes for the room big: ".encode()
        self.assertEqual((done.returncode, done.stderr[: len(said)]), (125, said))

    def test_constant_comparisons(self):
        source = (CORE / "tests/fixed.pel").read_bytes()
        self.assertTrue(self.session.check(source)["OK"])
        folded = b"result == 7"
        self.assertIn(folded, source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(folded, b"result == 5"))

    def test_stack_bounds(self):
        source = (CORE / "tests/frame/depth.pel").read_bytes()
        self.assertTrue(self.session.check(source)["OK"])
        for old, new, reason in (
            (b"stack 1616", b"stack 1600", "cannot prove stack"),
            (b"walk(n - 1)", b"walk(n)", "cannot prove progress"),
            (b"result == n", b"result < n", "cannot prove postcondition"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaisesRegex(Rejected, reason):
                self.session.check(source.replace(old, new))
        head = b"fn depth(n: u64) -> u64\n%s    requires n <= 100\n    ensures result <= 100;\n"
        self.session.check(source, interface=head % b"    stack 1616\n")
        for bound in (b"", b"    stack 1632\n"):
            with self.subTest(bound=bound):
                self.session.check(source, interface=head % bound)
        with self.assertRaisesRegex(Rejected, "contract"):
            self.session.check(source, interface=head % b"    stack 1600\n")

    def test_recursive_descent(self):
        sources = {"json_valid": example("descent"), "validate": example("json")}
        subprocess.run(
            [self.natives(CORE / "tests/descent.c", sources)], check=True, timeout=300
        )

    def chosen(self, *names):
        sources = {}
        for name in names:
            file, function = name.split(".")
            path = EXAMPLES / f"{file}.pel"
            sources[function] = self.session.choose(
                path.read_bytes(), function, imports(path)
            )
        return sources

    def test_matrix(self):
        sources = self.chosen("matrix.matrix_plain", "matrix.matrix_multiply")
        exe = self.natives(CORE / "tests/matrix.c", sources)
        subprocess.run([exe], check=True, timeout=300)

    def test_matrix_proofs(self):
        for source in self.chosen("matrix.matrix_plain", "matrix.matrix_multiply").values():
            self.session.check(source)

    def test_matrix_faults(self):
        for name, old, new in (
            ("fits", b"return rows - 1 <= ", b"return rows <= "),
            ("put", b"(row[j] & keep).wrapping_add", b"row[j].wrapping_add"),
            ("put_rows", b"put(out[r * so..], sums[WIDTH * r..]", b"put(out[r * so..], sums[WIDTH * r + r..]"),
            ("pack", b"let at = k * stride;", b"let at = k * w;"),
            ("one", b"let at = i * so + j;", b"let at = i * so;"),
            ("strip", b"i = i + 4;", b"i = i + 5;"),
            ("layer", b"if p == 0 { keep = 0; }", b"if p == 1 { keep = 0; }"),
            ("layer", b"b[p * sb + j..], sb, n, w)", b"b[p * sb..], sb, n, w)"),
            ("matrix_plain", b"let y = b[k * sb + j];", b"let y = b[k * sb + k];"),
            ("matrix_multiply", b"p = p + n;", b"p = p + DEPTH;"),
        ):
            source = self.chosen(f"matrix.{name}")[name]
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), "cannot prove|not proved")

    def test_lanes(self):
        source = (CORE / "tests/lanes.pel").read_bytes()
        widths = [f"lanes_{w}" for w in (8, 16, 32, 64)]
        sources = {n: source for n in (*widths, "lanes_bytes", "lanes_first", "lanes_join", "swaps", "over_vector")}
        exe = self.natives(CORE / "tests/lanes.c", sources)
        subprocess.run([exe], check=True, timeout=300)

    def test_theories_define_each_name_once(self):
        parts = [t for _, layer in verify.theory_files(ROOT / "prover/theories", verify.MODEL) for t in layer]
        parts.extend(verify.execution_files(b" covered 1\ndefine lowered "))
        made = [n for t in [*parts, *verify.crew_files()] for n in re.findall(rb"^(?:define|primrec|datatype) \(?([\w']+)", t, re.M)]
        self.assertEqual({n for n in made if made.count(n) > 1}, set())
        carried = [(ROOT / f"core/proof/{name}.thy").read_bytes() for name in ("vectors", "wipe")]
        said = {}
        for text in [*parts, *carried]:
            for name, claim in re.findall(rb"^theorem ([\w']+)\s*:(.*?)^\s*proof\b", text, re.M | re.S):
                said.setdefault(name, set()).add(b" ".join(claim.split()))
        self.assertGreater(len(said), 1000)
        self.assertEqual({n for n, claims in said.items() if len(claims) > 1}, set())

    def test_no_instruction_names_x18(self):
        """The model and the receivers know the same words that name this register."""
        words = [0xAA1203F1, 0xAA0003F2, 0xF9400240, 0xA9404801, 0x9E670240, 0x9E660240, 0x4E183E40, 0x4E1F0640, 0x4E010E40, 0xFA5218E4, 0x9B004812, 0xD61F0240]
        chosen = random.Random(18)
        while len(words) < 400:
            w, at = chosen.getrandbits(32), chosen.choice((0, 5, 10, 16))
            words.append(w & ~(31 << at) | 18 << at)
        self.assertGreater(sum(18 in still.general(w) for w in words), 100)
        self.assertGreater(sum(18 not in still.general(w) for w in words), 50)
        rules = "names18_def, names18_in_def, names18_at_def"
        rows = [f"theorem word_{w}: {'' if 18 in still.general(w) else '~'}names18 {w}\nproof compute [{rules}] qed\n" for w in words]
        rows.append(f"theorem no_meaning: understood 2853307378 = Undefined /\\ understood 2852127730 = Undefined\nproof split >> compute [understood_def, {rules}] qed\n")
        self.session.reference.build("names18", self.session.base, ["\n".join(rows).encode()])

    def test_old_words_keep_their_meaning(self):
        text = (CORE / "tests/kept_words.thy").read_bytes()
        prover, base = self.session.reference, self.session.base
        prover.build("kept_words", base, [text])
        old = b"if DIV w 2097152 = 1238 "
        self.assertEqual(text.count(old), 1)
        with self.assertRaisesRegex(Rejected, "old_words_stay"):
            prover.build("kept_words", base, [text.replace(old, b"if DIV w 2097152 = 1239 ")])
        self.assertEqual(text.count(b"Wtable 0 "), 1)
        with self.assertRaisesRegex(Rejected, "old_wide_words_stay"):
            prover.build("kept_words", base, [text.replace(b"Wtable 0 ", b"Wtable 1 ")])

    def test_threads(self):
        system = "macos" if sys.platform == "darwin" else "linux"
        lead = "_" if system == "macos" else ""
        stubs = program.STUBS[system]
        for own, name in (("spawn", "real_spawn"), ("finish", "real_finish")):
            stubs = stubs.replace(f"pel.threads.{own}:", f".globl {lead}{name}\n{lead}{name}:")
        entry = program.ENTRY.replace("b pel.threads.spawn", f"b {lead}start_part")
        entry = entry.replace("b pel.threads.finish", f"b {lead}end_part")
        text = [".text\n", stubs]
        for name in ("sum_four", "mix_parts", "dive_parts", "gather", "spans", "taps", "jumps", "halves", "names"):
            source = self.session.choose((CORE / "tests/crew.pel").read_bytes(), name)
            file, out = self.work / f"{name}.pel", self.work / name
            file.write_bytes(source)
            subprocess.run([BIN / "pel-core", "compile", file, out], check=True)
            body = struct.iter_unpack("<I", (out / "body.bin").read_bytes())
            symbol = f".globl {lead}{name}\n{lead}{name}:\n"
            text += [
                entry.replace("8:\n", symbol),
                *(f".long {w:#x}\n" for (w,) in body),
            ]
            for args in (
                ["prove", out / "body.bin", file],
                ["whole", file],
                ["reference", file],
            ):
                if name in ("sum_four", "taps", "jumps", "names"):
                    continue
                run = subprocess.run(
                    [BIN / "pel-core", *args, self.work / "claimed"],
                    capture_output=True,
                    text=True,
                )
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("no proof is available yet for together", run.stderr)
        code, exe = self.work / "crew.s", self.work / "crew"
        code.write_text("".join(text))
        flags = ["-Wall", "-Wextra", "-Werror", "-O2", "-pthread"]
        parts = (CORE / "tests/crew.c", CORE / "tests/kept.S")
        subprocess.run(
            ["cc", *flags, *parts, code, "-o", exe], check=True
        )
        subprocess.run([exe], check=True, timeout=60)

    def test_two_results_with_io(self):
        path = CORE / "tests/two_results.pel"
        text, used = path.read_bytes(), imports(path)
        for name in ("take_some", "take_named", "take_framed"):
            source = self.session.choose(text, name, used)
            image = self.compiled(source)
            with self.subTest(name=name):
                self.assertEqual(self.session.check(source)["Image"], digest(image))
            size = b"result.size" if name == "take_named" else b"result.1"
            for right, wrong in (
                (size + b" <= out.len()", size + b" < out.len()"),
                (b"==> " + size + b" == 0", b"==> " + size + b" == 1"),
            ):
                self.assertEqual(source.count(right), 1)
                with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                    self.session.check(source.replace(right, wrong))
        source = self.session.choose(text, "take_some", used)
        words = [w for (w,) in struct.iter_unpack("<I", self.compiled(source))]
        told = [i for i, w in enumerate(words) if w & 0x7F80001F == 0x52800001 or w & 0x7FE0FFFF == 0x2A0003E1]
        self.assertTrue(told)
        for i in told:
            wrong = words[:i] + [0xD2800021] + words[i + 1 :]
            with self.subTest(word=i), self.assertRaises(Rejected):
                self.session.check(source, image=struct.pack(f"<{len(wrong)}I", *wrong))

    def test_narrow_reads_are_parts_of_wide_reads(self):
        path = CORE / "tests/two_results.pel"
        text, used = path.read_bytes(), imports(path)
        source = self.session.choose(text, "narrow_in_wide", used)
        self.session.check(source)
        for right, wrong in (
            (b"p.read_u16_le(a + 2)", b"p.read_u16_le(a + 3)"),
            (b"p.read_u16_le(a + 2)", b"p.read_u16_le(a)"),
            (b"p.read_u32_le(a + 4)", b"p.read_u32_le(a + 2)"),
            (b"x >> 16 & 65535", b"x >> 16 & 32767"),
        ):
            self.assertEqual(source.count(right), 1)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_subreads_with_equivalent_offsets(self):
        source = b"""fn fields(p: &[u8], i: usize) -> usize
    requires p.len() == 256, 1 <= i, i <= 25
    ensures result & 65535 == p.read_u16_le(16 + (i - 1) * 8),
        result >> 16 & 65535 == p.read_u16_le(18 + (i - 1) * 8),
        result >> 32 == p.read_u32_le(20 + (i - 1) * 8)
{
    return p.read_u64_le(8 + i * 8);
}
"""
        self.session.check(source)
        for right, wrong in (
            (b"16 + (i", b"18 + (i"),
            (b"18 + (i", b"19 + (i"),
            (b"20 + (i", b"16 + (i"),
            (b"1 <= i", b"0 <= i"),
        ):
            self.assertEqual(source.count(right), 1)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_one_flag_of_a_word(self):
        path = CORE / "tests/two_results.pel"
        source = self.session.choose(path.read_bytes(), "one_flag", imports(path))
        self.session.check(source)
        for right, wrong in (
            (b"result.0 == 0 ==> p.read_u16_le(a) < 32768", b"result.0 == 0 ==> p.read_u16_le(a) < 32767"),
            (b"result.0 != 0 ==> p.read_u16_le(a) >= 32768", b"result.0 != 0 ==> p.read_u16_le(a) > 32768"),
            (b"/ 16 % 2 * 16", b"/ 8 % 2 * 16"),
            (b"x & 32768", b"x & 16384"),
        ):
            self.assertEqual(source.count(right), 1)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_facts_beside_a_write(self):
        path = CORE / "tests/unmoved.pel"
        text, used = path.read_bytes(), imports(path)
        changes = {
            "cells_beside_a_read": ((b"forall j in 0..t[4]: t[j] == old(t[j])", b"forall j in 0..t[4]: area[0] == old(area[0])"),),
            "counts_beside_a_read": (
                (b"t[3] + t[4] <= t.len(), area.len() <= 4096", b"t[3] + t[4] <= t.len() + 1, area.len() <= 4096"),
                (b"ensures forall f in 0..268435456: count(t, f, t[4]) + count_from(t, f, t[4]) <= 1", b"ensures forall f in 0..268435456: count(t, f, t[4]) + count_from(t, f, t[4]) < 1"),
            ),
            "count_beside_a_store": ((b"t[3] + t[4] <= k", b"t[3] + t[4] <= k + 1"), (b"t[k] = 7;", b"t[3] = 7;")),
            "joined_by_or": ((b"y < 16", b"y <= 16"), (b"x % 16 == 0", b"x % 8 == 0")),
            "odd_after": ((b"x * 2 | 1 == x * 2 + 1", b"x * 2 | 1 == x * 2 + 2"),),
        }
        for name, pairs in changes.items():
            source = self.session.choose(text, name, used)
            with self.subTest(name=name):
                self.session.check(source)
            for right, wrong in pairs:
                self.assertEqual(source.count(right), 1, right)
                with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                    self.session.check(source.replace(right, wrong))

    def test_a_page_enters_the_cache(self):
        path = CORE / "examples/btree_store.pel"
        text, used = path.read_bytes(), imports(path)
        self.session.check(self.session.choose(text, "load", used))
        for name, right, wrong in (
            ("enter", b"+ frame * 16 + flags && known", b"+ frame * 32 + flags && known"),
            ("enter", b"+ hit(frame, f),", b"+ 0,"),
            ("forget", b"Store::at(t).open < Store::at(t).frames,\n        bucket", b"Store::at(t).open <= Store::at(t).frames,\n        bucket"),
            ("forget", b"store.open = store.open + 1;", b"store.open = store.open + 2;"),
        ):
            source = self.session.choose(text, name, used)
            self.assertEqual(source.count(right), 1, right)
            with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))
        self.session.check(source)

    def test_pages_by_number(self):
        text = (CORE / "tests/pages.pel").read_bytes()
        for name, right, wrong in (
            ("pages_beside_a_call", b"68 + t[1] <= a.len() / SIDE", b"68 + t[1] <= a.len() / SIDE + 1"),
            ("size_from_a_shift", b"t[1] == 15", b"t[1] == 16"),
        ):
            source = self.session.choose(text, name)
            self.assertEqual(source.count(right), 1, right)
            with self.subTest(name=name):
                self.session.check(source)
            with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_widths_in_bits(self):
        text = (CORE / "tests/widths_in_bits.pel").read_bytes()
        for name, right, wrong in (
            ("step_past", b"result <= cells(p) + 1", b"result <= cells(p)"),
            ("width_of", b"1 << result <= 4 * x", b"1 << result <= 3 * x"),
            ("mask_of", b">> 64 - b", b">> 63 - b"),
            ("zeros_of", b"x > 1 ==> result == 36", b"x > 1 ==> result == 35"),
            ("set_bit", b"x & 2 == 0", b"x & 3 == 1"),
            ("mix", b"x & y == 0", b"x & y == 1"),
        ):
            source = self.session.choose(text, name)
            self.assertEqual(source.count(right), 1, right)
            with self.subTest(name=name):
                self.session.check(source)
            with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_places_from_a_fixed_result(self):
        text = (CORE / "tests/result_places.pel").read_bytes()
        for name, right, wrong in (
            ("dot", b"room[result - 1] == 0", b"room[result - 2] == 0"),
            ("past", b"room[result + 1] == 7", b"room[result + 1] == 8"),
        ):
            source = self.session.choose(text, name)
            self.assertEqual(source.count(right), 1, right)
            with self.subTest(name=name):
                self.session.check(source)
            with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_a_key_is_read_from_disk(self):
        path = CORE / "examples/timed_store.pel"
        self.session.check(self.session.choose(path.read_bytes(), "timed_get", imports(path)))
        path = CORE / "examples/btree.pel"
        text, used = path.read_bytes(), imports(path)
        for name, right, wrong in (
            ("btree_get", b"t[Store::list] == 514", b"t[Store::list] == 515"),
            ("read_long", b"take = out.len() - at;", b"take = out.len();"),
        ):
            source = self.session.choose(text, name, used)
            self.assertEqual(source.count(right), 1, right)
            with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_btree_repeat(self):
        path = CORE / "tests/btree_repeat.pel"
        repeated = self.session.choose(path.read_bytes(), "btree_repeat", imports(path))
        self.assertIsNone(self.session.open(repeated, "btree_repeat"))
        kept = "Store::at(t).root_stamp == old(Store::at(t).root_stamp)"
        weak = altered(repeated.decode(), "btree_get", kept, f"result.status == 0 ==> {kept}")
        weak = altered(weak, "btree_repeat", ", " + kept, "")
        self.assertRegex(self.session.open(weak.encode(), "btree_repeat"), "cannot prove precondition")
        path = CORE / "examples/btree.pel"
        sources = {"btree_repeat": repeated}
        for name in ("btree_open", "btree_put", "btree_commit", "btree_close"):
            sources[name] = self.session.choose(path.read_bytes(), name, imports(path))
        exe = self.natives(CORE / "tests/btree_repeat.c", sources)
        subprocess.run([exe, self.work / "tree"], check=True, timeout=30)

    def test_btree_rollback(self):
        path = CORE / "examples/btree.pel"
        source = self.session.choose(path.read_bytes(), "btree_undo", imports(path))
        self.accept(source)
        for right, wrong, goal in (
            (b"t[k] = t[Store::kept + k];", b"t[k] = t[k];", "invariant"),
            (b"while fuel > 0 && b <= mask", b"while fuel > 1 && b <= mask", "assertion"),
            (b"(cell & PLACE) << 8).stamp", b"(cell & PLACE) << 9).stamp", "access"),
            (b"cache_ready(t, area) == true, old(", b"cache_ready(t, area) == false, old(", "postcondition"),
            (b"return BROKEN;", b"return 0;", "postcondition"),
        ):
            with self.subTest(wrong=wrong):
                self.assertEqual(source.count(right), 1, right)
                self.why_wrong(source, source.replace(right, wrong), f"cannot prove {goal}")

    def test_threads_are_proved(self):
        text = (CORE / "tests/sums_apart.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", text.decode(), re.M)
        for name in names:
            with self.subTest(name=name):
                source = self.session.choose(text, name)
                image = self.compiled(source)
                report = self.session.check(source)
                self.assertEqual(report["Image"], digest(image))
        source = self.session.choose(text, "sum_four")
        image = self.compiled(source)
        words = [w for (w,) in struct.iter_unpack("<I", image)]
        for ordered, plain in ((0xC89FFC00, 0xF9000000), (0xF8BFC000, 0xF9400000)):
            told = [i for i, w in enumerate(words) if w & 0xFFFFFC00 == ordered]
            self.assertEqual(len(told), 2)
            for i in told:
                wrong = words[:i] + [words[i] - ordered + plain] + words[i + 1 :]
                image = struct.pack(f"<{len(wrong)}I", *wrong)
                with self.subTest(word=i), self.assertRaises(Rejected):
                    self.session.check(source, image=image)
        for right, wrong in (
            (b"result == total(a, a.len())\n{\n    let mut part", b"result == total(a, a.len() / 2)\n{\n    let mut part"),
            (b"ensures part[i] == total(a[i", b"ensures part[i] == 1 + total(a[i"),
            (b"part[i] = add(a[i * a.len()", b"part[i] = add(a[0 * a.len()"),
        ):
            self.assertEqual(source.count(right), 1)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))
        declared = (
            b"fn sum_four(a: &[u64], threads: &mut Threads) -> u64 with io stack 32768;"
        )
        with self.assertRaisesRegex(Rejected, "a contract file cannot say"):
            self.session.check(source, interface=declared)
        source = self.session.choose(text, "multiples")
        old = b"return x.wrapping_mul(i);"
        self.assertIn(old, source)
        source = b"const FACTORS: [u64; 2] = [3, 5];\n" + source
        source = source.replace(old, b"return x.wrapping_mul(FACTORS[i % 2]);")
        with self.assertRaisesRegex(Rejected, "together beside a constant table"):
            self.session.check(source)

    def test_threads_write_their_pieces(self):
        text = (CORE / "tests/pieces.pel").read_bytes()
        for name in re.findall(r"^pub fn (\w+)", text.decode(), re.M):
            with self.subTest(name=name):
                source = self.session.choose(text, name)
                report = self.session.check(source)
                self.assertEqual(report["Image"], digest(self.compiled(source)))
        for name, right, wrong in (
            ("eight", b"out.len() >= 64", b"out.len() >= 63"),
            ("eight", b"for i in 0..out.len()", b"for i in 0..out.len() + 1"),
            ("overlap", b"8 * n + 1 <= out.len()", b"8 * n <= out.len()"),
            ("chosen", b"7 * n <= out.len()", b"6 * n <= out.len()"),
        ):
            source = self.session.choose(text, name)
            self.assertEqual(source.count(right), 1)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))
        source = self.session.choose(text, "overlap").decode()
        refused = self.refused(source.replace(" apart {", " {"))
        self.assertIn("two parts may write the same element of 'out'", refused)

    def test_one_turn_of_a_loop(self):
        text = (CORE / "tests/sums_apart.pel").read_bytes()
        both = self.session.choose(text, "sum_four").decode()
        lines = both.split("\n")
        clause = next(k for k, x in enumerate(lines) if x.startswith("        ensures part[i]"))
        loop = both
        for old, new in (
            ("together i in", "for i in"),
            ("} stack 4096;", "}"),
            (", threads: &mut Threads) -> u64 with io stack 32768", ") -> u64\n    stack 32768"),
        ):
            self.assertEqual(both.count(old), 1)
            loop = loop.replace(old, new)
        self.session.check(loop.encode())
        block = "'ensures' of together "
        cases = (
            (both, "part[i] == result", "'result' has no meaning in a loop"),
            (both, "forall j in 0..2: part[i] == j", "takes no forall"),
            (both, "part[i + 1] == 0", block + "speaks only about the element"),
            (both, "total(part, 1) == 0", block + "speaks only about the element"),
            (both, "part[i] == old(a[0])", block + "cannot use 'old' yet"),
            (loop, "part[i] == result", "'result' has no meaning in a loop"),
        )
        for source, claim, reason in cases:
            with self.subTest(claim=claim):
                body = source.split("\n")
                at = body.index(lines[clause])
                body[at] = "        ensures " + claim
                run = self.refused("\n".join(body))
                self.assertIn(f"line {at + 1}: ", run)
                self.assertIn(reason, run)
        early = loop.replace("part[i] = add(", "if i == 2 { break; } part[i] = add(")
        self.assertIn("cannot leave with break", self.refused(early))
        turned = loop.replace("for i in 0..4\n", "while i < 4\n")
        self.assertIn("use 'invariant'", self.refused(turned))
        later = loop.replace("part[i] = add(", "part[0] = 0; part[i] = add(")
        with self.assertRaises(Rejected):
            self.session.check(later.encode())

    def refused(self, source):
        file = self.work / "refused.pel"
        file.write_text(source)
        command = [BIN / "pel-core", "compile", file, self.work / "refused"]
        run = subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(run.returncode, 0)
        return run.stderr

    def test_threads_can_start(self):
        text = (CORE / "tests/sums_apart.pel").read_bytes()
        file, out = self.work / "sum_four.pel", self.work / "whole"
        file.write_bytes(self.session.choose(text, "sum_four"))
        subprocess.run([BIN / "pel-core", "whole", file, out], check=True)
        folder = CORE / "proof/threads"
        names = (folder / "order.txt").read_text().split()
        names.remove("grants")
        reference = (out / "reference.thy").read_bytes()
        at = re.search(rb"conforms_crew (\d+) 2 ", reference)[1].decode()
        size = (out / "body.bin").stat().st_size
        case = (folder / "case.txt").read_text()
        for name, value in (("SIZE", size), ("END", 65536 + size), ("AT", at)):
            case = case.replace(name, str(value))
        with contextlib.closing(Worker(BIN / "pel-prover", "--worker")) as worker:
            prover = Prover(worker, self.work, limit=len(names) + 16)
            proofs = list(self.session.base)
            for name in names:
                theory = (folder / f"{name}.thy").read_bytes()
                proofs.append(prover.build(name, proofs, [theory])[0])
            proofs.append(prover.build("reference", proofs, [reference])[0])
            scripts = [(out / "candidate.thy").read_bytes(), case.encode()]
            prover.build("case", proofs, scripts, "four_starts")
            breaks = (folder / "breaks.txt").read_bytes()
            for name in re.findall(rb"^theorem (\w+)", breaks, re.M):
                prover.build("breaks", proofs, [breaks], name.decode())

    @unproved
    def test_thread_programs(self):
        exe = self.work / "team"
        rooms = {"room": 1 << 24}
        for threads in (131071, 131072, 1 << 20, 1 << 24):
            rooms["threads"] = threads
            program.build(EXAMPLES / "team.pel", "team", SYSTEM, exe, rooms)
            for args in (
                "sum 0 1",
                "sum 1 4",
                "sum 999999 3",
                "sum 1000 250",
                "product 7 3",
                "product 300 4",
                "product 200 199",
            ):
                found = subprocess.check_output([exe, *args.split()], timeout=60)
                self.assertEqual(found, b"same\n", args)

    def test_every_condition_is_tested_or_listed(self):
        source = (CORE / "tests/places.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        call, first = "the precondition in line", "a precondition is false"
        invariant, value = "an invariant is false", "a value does not fit into"
        stops = {
            "given": (4, 5, 0, first),
            "answer": (4, 5, 0, "the postcondition in line"),
            "call": (4, 5, 0, call),
            "inlined": (4, 5, 0, call),
            "result": (4, 5, 0, "the postcondition in line"),
            "asserted": (4, 5, 0, "an assertion is false"),
            "entered": (4, 5, 0, invariant),
            "turned": (1, 9, 0, invariant),
            "counted": (4, 5, 0, invariant),
            "shown": (4, 5, 0, first),
            "shorter": (0, 0, 0, "a recursive call makes no progress"),
            "viewed": (4, 6, 0, "an index is outside its slice"),
            "narrow": (255, 256, 0, value),
            "filled": (255, 256, 0, value),
            "flag": (1, 2, 0, value),
            "kind": (1, 2, 0, value),
            "signs": (4, (1 << 64) - 6, 0, first),
            "sums": (4, 6, 0, first),
            "equal": (4, 5, 0, first),
            "apart": (4, 5, 0, first),
            "either": (4, 1, 0, "two slices of a call overlap"),
            "fixed_length": (4, 3, 0, "a slice has another length"),
            "counted_length": (3, 4, 3, "a slice has another length"),
        }
        listed = {"proved": "lemma", "deep": "stack", "roomy": "stack"}
        listed |= {"all": "precondition", "named": "precondition"}
        listed |= {"hidden": "postcondition", "ruled": "postcondition", "left": "invariant", "emptied": "cleared"}
        self.assertEqual(sorted(names), sorted([*stops, *listed]))
        last = (1 << 64) - 1
        for mode in ("compile-checked", "compile-needed"):
            exe = self.natives(CORE / "tests/places.c", {n: source for n in names}, mode)
            for name, (good, bad, more, text) in stops.items():
                with self.subTest(mode=mode, name=name):
                    fine = [exe, name, str(good), str(more or 1)]
                    subprocess.run(fine, check=True, timeout=20, stdout=subprocess.DEVNULL)
                    run = [exe, name, str(bad), str(more)]
                    run = subprocess.run(run, capture_output=True, text=True, timeout=20)
                    self.assertEqual(run.returncode, 134, run.stderr)
                    self.assertIn(text, run.stderr)
            for name, a, b, fine in (
                ("sums", 5, last, True),
                ("sums", 6, last, False),
                ("sums", last, 1, False),
                ("sums", 1, last - 3, True),
                ("equal", 4, last, True),
                ("equal", 5, last, False),
                ("equal", last, 5, False),
                ("apart", 5, last, False),
                ("apart", last, 1, True),
                ("apart", 4, last, True),
                ("either", 0, 6, True),
                ("either", 6, 0, True),
                ("either", 2, 4, True),
                ("either", 3, 4, False),
                ("either", 4, 3, False),
                ("either", 4, 4, False),
            ):
                with self.subTest(mode=mode, name=name, a=a, b=b):
                    run = [exe, name, str(a), str(b)]
                    run = subprocess.run(run, capture_output=True, timeout=20)
                    self.assertEqual(run.returncode == 0, fine)
            for name, kind in listed.items():
                with self.subTest(mode=mode, name=name):
                    told = (self.work / f"native-{name}/checks.txt").read_text().splitlines()
                    self.assertIn(kind, [row.split("\t")[1] for row in told[1:]])
        cases = {*stops, *listed, "threads", ""}
        words = {
            "requires": "given call inlined shown all named",
            "ensures": "answer result proved left",
            "invariant": "entered turned counted",
            "decreases": "shorter",
            "stack": "deep roomy",
            "assert": "asserted",
            "forall": "all",
            "rule": "ruled",
            "spec": "named",
            "lemma": "shown proved",
            "layout": "viewed",
            "inline": "inlined",
            "for": "counted",
            "while": "entered turned",
            "enum": "kind",
            "ghost": "hidden",
            "cleared": "emptied",
            "together": "threads",
            "apart": "threads either",
            "splat": "filled",
        }
        from command import Command
        from components import Components

        external = {
            "test_a_small_signed_number_from_c": "macos bool signed unsigned",
            "test_constants_beside_given_code": "beside page",
            "test_slices_that_may_be_the_same_memory": "same or",
            "test_a_place_as_a_number": "address",
        }
        for test in external:
            self.assertTrue(callable(getattr(Command, test)))
        local = {
            "test_a_borrow_keeps_its_source": "from is",
            "test_the_order_of_deferred_calls": "defer",
            "test_an_owner_cannot_be_discarded": "_",
            "test_changes_at_calls": "changes",
        }
        for test in local:
            self.assertTrue(callable(getattr(self, test)))
        linked = {"test_complete_named_machine_image": "be le"}
        for test in linked:
            self.assertTrue(callable(getattr(Components, test)))
        groups = (*external.values(), *local.values(), *linked.values())
        interface = {word for group in groups for word in group.split()}
        silent = """as at break choose const continue else empty error example false find fn fold if in
            induction initial invalid io join len let loop matches_at mut old per pub read relation releases
            result return snapshot struct system true use usize with write"""
        found = set()
        for file in (ROOT / "core/src/parse.rs", *(ROOT / "core/src/parse").glob("*.rs")):
            text = file.read_text()
            for part in re.findall(
                r'(?:eat|expect|follows|claims)\("[a-z_]+"\)|== "[a-z_]+"|"[a-z]+"(?: \| "[a-z]+")+', text
            ):
                found |= set(re.findall(r'"([a-z_]+)"', part))
        self.assertEqual(sorted(found), sorted({*words, *interface, *silent.split()}))
        self.assertLessEqual({c for row in words.values() for c in row.split()}, cases)
        kinds = {
            "Access": "viewed",
            "Range": "test_checks_at_run_time",
            "Length": "fixed_length counted_length",
            "Disjoint": "test_checks_at_run_time",
            "Byte": "narrow filled",
            "Narrowing": "flag kind",
            "Addition": "test_checks_at_run_time",
            "Multiplication": "test_checks_at_run_time",
            "Subtraction": "test_checks_at_run_time",
            "Assertion": "asserted",
            "Precondition": "given call",
            "Postcondition": "answer result",
            "Progress": "shorter",
            "Invariant": "entered turned",
            "Division": "test_checks_at_run_time",
            "Shift": "test_checks_at_run_time",
        }
        text = (ROOT / "core/src/model.rs").read_text()
        reasons = re.search(r"pub enum Reason \{(.*?)\}", text, re.S)[1]
        self.assertEqual(re.findall(r"\w+", reasons), list(kinds))

    def test_checks_in_threads(self):
        folder, exe = self.work / "threads", self.work / "team"
        shutil.copytree(EXAMPLES, folder)
        file = folder / "team.pel"
        text = file.read_text()
        old = "for j in 0..n {\n            out[at + j] = 0;"
        self.assertEqual(text.count(old), 1)
        file.write_text(text.replace(old, old.replace("0..n", "0..n + 1")))
        line = text[: text.index("out[at + j] = 0;")].count("\n") + 1
        rooms = {"room": 1 << 24, "threads": 1 << 20}
        for checks in ("checked", "needed"):
            with self.subTest(checks=checks):
                program.build(file, "team", SYSTEM, exe, rooms, checks=checks)
                run = subprocess.run(
                    [exe, "product", "7", "3"], capture_output=True, text=True, timeout=60
                )
                said = f"line {line}: an index is outside its slice\n"
                self.assertEqual(run.returncode, 134)
                self.assertEqual(set(run.stderr.splitlines(keepends=True)), {said})

    @unproved
    def test_matrix_threads(self):
        exe = self.work / "matrix_threads"
        source = EXAMPLES / "matrix_threads.pel"
        rooms = {"room": 1 << 24, "threads": 1 << 21}
        program.build(source, "matrix_time", SYSTEM, exe, rooms)
        for size in (1, 4, 5, 8, 9, 31, 130, 257, 400):
            for count in (1, 2, 3, 7, 20, 32):
                for gap in (0, 5):
                    args = [str(n) for n in (size, count, 1, gap)]
                    found = subprocess.check_output([exe, *args], timeout=60)
                    self.assertRegex(found, rb"\A[0-9]+ microseconds\n\Z", args)
        for args in ("", "0 1 1", "4 0 1", "4 33 1", "4 1 0", "2000 1 1", "4 1 x"):
            found = subprocess.run([exe, *args.split()], timeout=60)
            self.assertEqual(found.returncode, 2, args)

    def test_guard_pages(self):
        exe, ends = self.work / "guard", []
        region = 131072
        for at in (
            16384 - 8,
            16384,
            32768 - 8,
            32768,
            region + 16384,
            2 * region + 32760,
            2 * region + 32768,
        ):
            words = (0xD2800008 | (at & 0xFFFF) << 5, 0xF2A00008 | at >> 16 << 5)
            words += (0xF828685F, 0xD2800000, 0xD65F03C0)
            body = struct.pack("<5I", *words)
            rooms = [("threads", 3 * region, 8, True)]
            if SYSTEM == "macos":
                program.hosted(body, rooms, self.work, exe, SYSTEM)
            else:
                exe.write_bytes(program.linux(body, rooms, self.work))
                exe.chmod(0o755)
            ends.append(subprocess.run([exe], timeout=20).returncode < 0)
        self.assertEqual(ends, [False, True, True, False, True, True, False])

    def test_threads_stay_apart(self):
        text = """layout Pair: u64 { left, right }
fn put(own: &mut [u64], all: &[u64], x: usize) -> u64 { own[0] = all[0] + x; return x; }
fn act(own: &mut [u64]) -> usize with io { return own[0]; }
fn hand(threads: &mut Threads) -> usize { return 0; }
fn pass(a: &mut [u64], b: &[u64], threads: &mut Threads) -> usize {
    together i in 0..8 { put(a[i..i + 1], b, i); } stack 4096;
    return 0;
}
pub fn wrong(a: &mut [u64], b: &mut [u64], n: usize, x: usize, threads: &mut Threads) -> usize with io stack 65536 {
    BODY
    return 0;
}
"""
        block = "together i in 0..n { PART } stack 4096;"
        tested = "together i in 0..n apart { PART } stack 4096;"
        most = "choose((i + 1) * 4 < a.len(), (i + 1) * 4, a.len())"
        right = (
            "put(a[i..i + 1], b, i);",
            "b[i] = put(a[i * 8..(i + 1) * 8], TABLE, i);",
            "b[2 * i + 1] = put(a[i * 8..i * 8 + 5], TABLE, n);",
            "put(a[i * n / 3 * 4..(i + 1) * n / 3 * 4], b[0..n], i);",
            "put(a[n - i..n - i + 1], b, i);",
            "put(a[i << 4..(i + 1) << 4], b, b[i]);",
            "put(a[n + i..n + i + 1], a[0..n], i);",
            "a[n - i - 1] = put(b[i..i + 1], a[n..n + 4], i);",
            f"let end = {most}; put(a[4 * i..end], b, i);",
            f"let end = {most}; let low = 4 * i; put(a[low..end], b, end - low);",
            "let end = choose(i + 1 == n, a.len(), (i + 1) * 4); put(a[4 * i..end], b, b[end]);",
            "let end = choose(i * 7 / n < 3, i * 7 / n, 3); let to = choose((i + 1) * 7 / n < 3, (i + 1) * 7 / n, 3);"
            " put(a[end * x..to * x], b, i);",
        )
        same, reads = (
            "two parts may write the same element",
            "may read what another part writes",
        )
        room, now = "only together reads and writes", "before the block"
        wrong = (
            (block.replace("PART", "put(a, b, i);"), same),
            (block.replace("PART", "put(a[0..1], b, i);"), same),
            (block.replace("PART", "put(a[i..i + 2], b, i);"), same),
            (block.replace("PART", "put(a[n - i..n - i + 2], b, i);"), same),
            (block.replace("PART", "put(a[i % 4..i % 4 + 1], b, i);"), same),
            (block.replace("PART", "put(a[b[i]..b[i + 1]], b, i);"), same),
            (block.replace("PART", "put(a[i.wrapping_mul(8)..i.wrapping_mul(8) + 8], b, i);"), same),
            (block.replace("PART", f"let end = {most}; put(a[3 * i..end], b, i);"), same),
            (block.replace("PART", "let end = choose(i + 2 == n, a.len(), (i + 1) * 4); put(a[4 * i..end], b, i);"), same),
            (block.replace("PART", "let first = i; let more = 0; put(a[first..more + n], b, i);"), same),
            (block.replace("PART", "let n = 5; put(a[i * n..i * n + 6], b, i);"), same),
            ("let first = 1; together i in 0..n { put(a[first..first + 1], b, i); } stack 4096;", same),
            ("for i in 0..1 { together i in 0..i { put(a[0..1], b, i); } stack 4096; }", same),
            (block.replace("PART", "let n = n + 1; put(a[i..i + 1], b, n);"), None),
            (block.replace("PART", "let u = x; let x = 1; put(a[u * i..u * i + x], b, i);"), "two parts may write the same element of 'a'"),
            (block.replace("PART", "let u = a[i]; put(a[i..i + 1], b, u);"), reads),
            (block.replace("PART", "put(a[n + i..n + i + 1], a[0..n + 1], i);"), reads),
            (block.replace("PART", "a[i] = put(b[i..i + 1], a[n..n + 4], i);"), None),
            (block.replace("PART", "a[i + 1] = put(b[i..i + 1], a[n..n + 4], i);"), reads),
            (block.replace("PART", "put(a[i / 2..i / 2 + 1], b, i);"), same),
            (block.replace("PART", "a[0] = put(b[i..i + 1], TABLE, i);"), same),
            (block.replace("PART", "put(a[i..i + 1], a, i);"), reads),
            (block.replace("PART", "put(a[i..i + 1], a[i + 1..i + 2], i);"), reads),
            (block.replace("PART", "a[i] = put(b[i..i + 1], a, i);"), reads),
            (block.replace("PART", "put(a[i..i + 1], b, a[i]);"), reads),
            (block.replace("PART", "put(a[i..i + 1], b, put(b, b, 1));"), now),
            (block.replace("PART", "act(a[i..i + 1]);"), "cannot act on the system"),
            (block.replace("PART", "put(threads, b, i);"), "goes only to a parameter"),
            (block.replace("PART", "hand(threads);"), "cannot be a part"),
            (block.replace("PART", "missing(a, i);"), "private function"),
            (tested.replace("PART", "put(a[a[i]..a[i + 1]], b, i);"), reads),
            (tested.replace("PART", "let u = a[i]; put(a[b[i]..b[i + 1]], b, u);"), reads),
            (tested.replace("PART", "put(a[b[i]..b[i + 1]], a[i..i + 1], i);"), reads),
            (tested.replace("PART", "b[b[i]] = put(a[i..i + 1], TABLE, i);"), reads),
            (tested.replace("PART", "put(a, b, i);"), same),
            ("threads[0] = 1;", room),
            ("if threads.len() > 0 { return 1; }", room),
            ("let x = put(threads, b, 1);", "goes only to a parameter"),
            ("let x = hand(b);", "goes only to a parameter"),
            ("let pair = Pair::at(a, n); " + block.replace("PART", "a[i] = put(b[i..i + 1], TABLE, pair.right);"), "may read what another part writes"),
            (block.replace("PART", "put(a[i * TABLE[1]..i * TABLE[1] + 1], b, i);"), "two parts may write"),
            ("let y = put(a[0..2], a[1..3], 1);", "two slices of this call overlap"),
            ("let y = pass(a[0..8], a[4..12], threads);", "two slices of this call overlap"),
            (
                "together i in 1..n { put(a[i..i + 1], b, i); } stack 4096;",
                "count from 0",
            ),
            ("together i in 0..n { put(a[i..i + 1], b, i); } stack 16;", "needs"),
            (
                "together i in 0..n { put(a[i..i + 1], b, i); } stack 100000;",
                "up to 65536",
            ),
        )
        text = "const TABLE: [u64; 2] = [1, 2];\n" + text
        for body, reason in [
            *((block.replace("PART", r), None) for r in right),
            (tested.replace("PART", "put(a[b[i]..b[i + 1]], b, i);"), None),
            (tested.replace("PART", "let u = b[i]; put(a[u..u + 1], b, u);"), None),
            (tested.replace("PART", "put(a[i..i + 1], b, i);"), None),
            *wrong,
        ]:
            with self.subTest(body=body):
                try:
                    source = self.session.choose(
                        text.replace("BODY", body).encode(), "wrong"
                    )
                except Rejected as refused:
                    self.assertIsNotNone(reason, refused)
                    self.assertIn(reason, str(refused))
                    continue
                file = self.work / "wrong.pel"
                file.write_bytes(source)
                run = subprocess.run(
                    [BIN / "pel-core", "compile", file, self.work / "wrong"],
                    capture_output=True,
                    text=True,
                )
                self.assertEqual(run.returncode == 0, reason is None, run.stderr)
                self.assertIn(reason or "", run.stderr)

    def test_constant_borrowed_fields(self):
        table = b"""struct Bytes { part: &[u8] }
const T: [u8; 3] = b"xyz";
pub fn run(data: &[u8]) -> usize ensures result == 121 {
    let view = Bytes { part: T[1..3] };
    let word = view.part[..1];
    return word[0];
}
"""
        strings = b"""struct View { bytes: &[u8] }
fn size(view: View) -> usize ensures result == view.bytes.len() { return view.bytes.len(); }
pub fn run(s: &[u8]) -> usize stack 512 ensures result == 5 {
    let a = View { bytes: b"" };
    let x = size(a);
    let y = size(View { bytes: b"hello" });
    return x + y;
}
"""
        for source, true, false in ((table, b"121", b"120"), (strings, b"== 5", b"== 4")):
            self.assertTrue(self.session.check(self.session.choose(source, "run"))["OK"])
            with self.assertRaises(Rejected):
                self.session.check(self.session.choose(source.replace(true, false), "run"))

    @unproved
    def test_extended_call_frames(self):
        count = 21
        names = [f"x{i}" for i in range(count)]
        fields = ", ".join(f"{x}: usize" for x in names)
        args = ", ".join(f"{x}: seed + {i}" for i, x in enumerate(names))
        bindings = "\n    ".join(f"let mut {x} = data.{x};" for x in names)
        updates = "\n        ".join(f"{x} = {x} + i;" for x in names)
        repeated = f"""struct State {{ {fields} }}
fn update(data: State, count: usize) -> usize {{
    {bindings}
    for i in 0..count {{
        {updates}
    }}
    return {' + '.join(names)};
}}
pub fn sweep(seed: usize, n: usize) -> usize stack 8192 {{
    return update(State {{ {args} }}, n);
}}
""".encode()
        source = (CORE / "tests/call_frames.pel").read_bytes()
        name = "render_channels"
        claimed = self.session.choose(source, name)
        exe = self.natives(CORE / "tests/call_frames.c", {name: source, "sweep": repeated})
        subprocess.run([exe], check=True, timeout=20)
        body = (self.work / f"native-{name}/body.bin").read_bytes()
        with self.assertRaisesRegex(Rejected, "extended call frames have no machine-code proof"):
            self.session.check(claimed, image=body)
        if self.mode == "compile":
            with self.assertRaisesRegex(Rejected, "extended call frames have no machine-code proof"):
                self.session.check(claimed)

    @unproved
    def test_private_call_inputs(self):
        source = (CORE / "tests/call_inputs.pel").read_bytes()
        names = ("last_window", "step", "change_tail")
        exe = self.natives(CORE / "tests/call_inputs.c", dict.fromkeys(names, source))
        subprocess.run([exe], check=True, timeout=20)
        if self.mode == "compile":
            claimed = self.session.choose(source, "last_window")
            body = (self.work / "native-last_window/body.bin").read_bytes()
            for image in (None, body):
                with self.assertRaisesRegex(Rejected, "extended call frames have no machine-code proof"):
                    self.session.check(claimed, image=image)
            return
        for case, reason in (
            ("index", "an index is outside its slice"),
            ("limit", "the precondition"),
            ("alias", "two slices of a call overlap"),
        ):
            with self.subTest(case=case):
                run = subprocess.run([exe, case], capture_output=True, text=True, timeout=20)
                self.assertEqual(run.returncode, 134)
                self.assertIn(reason, run.stderr)

    def test_argument_words(self):
        source = (CORE / "tests/arguments.pel").read_bytes()
        names = ("nine", "five_slices", "narrow_first", "twenty", "with_table", "with_array")
        exe = self.natives(CORE / "tests/arguments.c", {name: source for name in names})
        subprocess.run([exe], check=True, timeout=60)
        file, out = self.work / "narrow_first.pel", self.work / "native-narrow_first"
        for args in (["prove", out / "body.bin", file], ["whole", file], ["reference", file]):
            run = subprocess.run(
                [BIN / "pel-core", *args, self.work / "claimed"], capture_output=True, text=True
            )
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("argument words with narrow numbers", run.stderr)
        words = ", ".join(f"a{k}: usize" for k in range(8))
        text = "fn many(WORDS, last: LAST) -> usize { return a0; }"
        for last, reason in (
            ("u32", "'last' is argument word 9"),
            ("bool", "'last' is argument word 9"),
            ("&[u64], more: u8", "'more' is argument word 11"),
            (", ".join(["usize"] + [f"b{k}: usize" for k in range(12)]), "too many input words"),
        ):
            file.write_text(text.replace("WORDS", words).replace("LAST", last))
            run = subprocess.run(
                [BIN / "pel-core", "compile", file, out], capture_output=True, text=True
            )
            self.assertNotEqual(run.returncode, 0)
            self.assertIn(reason, run.stderr)

    def test_specification_parameters(self):
        def text(count):
            names = [f"a{k}" for k in range(count)]
            params, total = ", ".join(f"{x}: usize" for x in names), " + ".join(names)
            given = ", ".join(["x"] + ["0"] * (count - 1))
            return f"""spec fn sum({params}) -> usize {{ {total} }}

lemma grows({params})
    ensures {names[-1]} <= sum({", ".join(names)})
{{}}

pub fn main(x: usize) -> usize
    ensures result <= sum({given})
{{
    grows({given});
    return x;
}}
""".encode()

        self.accept(self.session.choose(text(16), "main"))
        with self.assertRaisesRegex(Rejected, "too many specification parameters"):
            self.session.check(self.session.choose(text(17), "main"))

    def test_proved_argument_words(self):
        text = (CORE / "tests/proved_arguments.pel").read_bytes()
        names = ("nine", "fill", "far", "table", "wide", "twenty", "array")
        sources = {name: self.session.choose(text, name) for name in names}
        clients = {name: {} for name in names}
        exe = self.link(CORE / "tests/proved_arguments.c", "more", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=60)
        fill = sources["fill"]
        for right, wrong in (
            (b"result == at", b"result == n"),
            (b"out[at] == n", b"out[at] == at"),
            (b"requires at < out.len()", b"requires at <= out.len()"),
        ):
            self.assertIn(right, fill)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(fill.replace(right, wrong))
        built = (self.work / "linked-fill" / "body.bin").read_bytes()
        for image in (built[4:], built[4:8] + built[:4] + built[8:], b"\xe8\x07\x40\xf9" + built[4:]):
            self.assertNotEqual(image, built)
            with self.assertRaises(Rejected):
                self.session.check(fill, image=image)

    def test_ghost_parameters(self):
        """The claim holds for every value of a parameter that the machine never sees."""
        text = (CORE / "tests/ghosts.txt").read_text()
        shaded = re.sub("[«»]", "", text).encode()
        plain = re.sub("«.*?»", "", text, flags=re.S).encode()
        for name in ("same", "put", "fill", "first", "look", "two"):
            source, bare = [self.session.choose(t, name) for t in (shaded, plain)]
            with self.subTest(name=name):
                self.session.check(source, output=self.work / name)
                built = (self.work / name / "body.bin").read_bytes()
                claim = (self.work / name / "reference.thy").read_text()
                self.assertIn("define request image = !(g_", claim)
                self.assertEqual("define ghosts_chosen" in claim, name == "first")
                self.assertNotIn("spec_shade", claim.split("define ghosts_typed")[-1].split("define agreed")[0])
                make = functools.partial(self.session.compiler.render, ("body.bin",))
                self.assertEqual(make("compile", source, OUTPUT)[0], built)
                once = "--without", "vectors", "compile"
                self.assertEqual(make(*once, source, OUTPUT), make(*once, bare, OUTPUT))
        first = self.session.choose(shaded, "first")
        put = self.session.choose(shaded, "put")
        two = self.session.choose(shaded, "two")
        for source, right, wrong in (
            (first, b"p < result ==> a[p] != x\n", b"p <= result ==> a[p] != x\n"),
            (first, b"requires a.len() == key.len()", b"requires p < 3, p > 3, a.len() == key.len()"),
            (put, b"==> agree(out, key[at", b"==> agree(key, out[at"),
            (two, b"5 < k && k < a.len()", b"k < 5 && k < a.len()"),
        ):
            self.assertIn(right, source)
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(source.replace(right, wrong))

    def test_ghosts_stay_in_contracts(self):
        text = """pub fn f(a: &[u8], x: usize, ghost k: usize, ghost s: &[u8]) -> usize
    ensures k == 1 && s.len() == 3 ==> result <= x
{ BODY }"""
        no = "exists only in contracts"
        for body, reason in (
            ("if k == 1 { return 0; } return x;", f"'k' {no}"),
            ("let y = k; return 0;", f"'k' {no}"),
            ("if x < a.len() { return a[k]; } return 0;", f"'k' {no}"),
            ("return s.len();", f"'s' {no}"),
            ("if s[0] == 1 { return 0; } return x;", f"'s' {no}"),
            ("let k = 1; k = 2; return 0;", "expected a mutable variable"),
        ):
            self.stopped(text.replace("BODY", body), reason)
        kept = "ensures k == x ==> result == k { return x; }"
        for source, reason in (
            ("pub fn f(ghost a: &mut [u8]) -> usize ensures a.len() == 0 { return 0; }", "only be read"),
            ("pub fn f(x: usize, ghost a: usize) -> usize ensures result == x { return x; }", "names the ghost 'a'"),
            (f"fn g(x: usize, ghost k: usize) -> usize {kept} pub fn f(x: usize) -> usize {{ return g(x); }}", "only C can call"),
            (f"pub fn f(x: usize, ghost k: usize) -> usize with io {kept}", "plain function"),
        ):
            self.stopped(source, reason)

    def stopped(self, source, reason):
        with self.subTest(source=source):
            with self.assertRaisesRegex(Rejected, reason):
                chosen = self.session.choose(source.encode(), "f")
                self.session.compiler.render(("body.bin",), "compile", chosen, OUTPUT)

    def test_a_slice_is_shorter_than_half_the_words(self):
        """The claim says it for every slice, so a caller shows it and an author need not."""
        text = b"""fn after(xs: &[u8], end: usize) -> usize
    requires end <= xs.len()
    ensures result == end + 1
{ return end + 1; }
fn both(xs: &[u8], ys: &[u8]) -> usize
    ensures result == xs.len() + ys.len()
{ return xs.len() + ys.len(); }
pub fn parts(xs: &[u8], cells: &mut [u64], ys: &[u8], ghost g: &[u16]) -> usize
    stack 256
    requires xs.len() > 4
    ensures g.len() == 3 ==> result == xs.len() + ys.len()
{
    let mut own: [u8; 9];
    own[0] = 1;
    let a = after(xs[1..xs.len()], 2);
    let b = after(own, 9);
    let c = both(xs[0..a], own);
    return both(xs, ys);
}"""
        source = self.session.choose(text, "parts")
        self.session.check(source, output=self.work / "parts")
        claim = (self.work / "parts" / "reference.thy").read_text()
        for size in ("r 1", "r 3 * 8", "r 5", "g_g_len * 2"):
            self.assertIn(f"{size} < 9223372036854775808", claim)
        self.assertNotIn("r 1 < WORD", claim)
        three = b"""fn f(a: &[u8], b: &[u8], c: &[u8]) -> usize { return a.len() + b.len() + c.len(); }"""
        with self.assertRaisesRegex(Rejected, "cannot prove addition"):
            self.session.check(three)
        self.session.check(three.replace(b"-> usize {", b"-> usize requires c.len() < 2 {"))
        peli = b"fn f(xs: &[u32], end: usize) -> usize requires end <= xs.len() ensures result == end + 1;"
        files = self.session.compiler.render(("policy.thy",), "interface", peli, OUTPUT)
        self.assertIn("r 1 * 4 < 9223372036854775808", files[0].decode())
        made = b"fn f(xs: &[u32], end: usize) -> usize requires end <= xs.len() ensures result == end + 1 { return end + 1; }"
        self.session.check(made, interface=peli)
        far, long = "no entry witness found", b"requires a.len() > 9223372036854775807"
        for kind in (b"", b"ghost "):
            for room, fits in ((long, False), (long.replace(b"> 9", b">= 9"), True)):
                part = b"pub fn f(" + kind + b"a: &[u8]) -> usize " + room + b" ensures a.len() == 0 ==> result == 3 { return 0; }"
                part = self.session.choose(part, "f")
                with self.subTest(part=part):
                    if fits:
                        self.session.check(part)
                        continue
                    with self.assertRaisesRegex(Rejected, far):
                        self.session.check(part)
        wide = b"fn f(xs: &[u32]) -> usize requires xs.len() > 2305843009213693951 ensures result == 1"
        with self.assertRaisesRegex(Rejected, far):
            self.session.check(b"fn f(xs: &[u32]) -> usize ensures result == 1 { return 1; }", interface=wide + b";")

    def test_predicates_given_by_rules(self):
        """The smallest predicate that meets the rules, over links, a tree and a changing store."""
        cases = {
            "walk": (example("reached"), (
                (b"        follow(next, from, x);\n", b""),
                (b"if x >= next.len() { return x; }", b"if x >= next.len() { return i; }"),
                (b"follow(next, from, x);", b"follow(next, x, x);"),
                (b"if x >= next.len() { return x; }", b"if x > next.len() { return x; }"),
            )),
            "is_tree": (example("tree"), (
                (b" || t[i * 3 + 2] >= i", b""),
                (b"t[i * 3 + 1] >= i", b"t[i * 3 + 1] > i"),
                (b"            leaf(t, i);\n", b"            fork(t, i);\n"),
            )),
            "twice": (None, ((b"x = x + 2", b"x = x + 1"),)),
            "onward": (None, (
                (b"if open[i] != 0 && ", b"if "),
                (b"e[i].from == y", b"e[i].to == y"),
            )),
            "fill": (None, (
                (b"    all_unchanged(before, a, n);\n", b""),
                (b"if a[n - 1] == 0 { return false; }", b""),
                (b"    a[n] = kind;\n", b"    a[n] = kind;\n    if n > 0 { a[n - 1] = kind; }\n"),
                (b"forall k in 0..i + 1: b[k] == a[k]", b"forall k in 0..i + 1: b[k] == a[k], a[i] == FACT"),
            )),
        }
        text = (CORE / "tests/least.pel").read_bytes()
        for name, (source, changes) in cases.items():
            source = self.session.choose(source or text, name)
            with self.subTest(name=name):
                self.assertTrue(self.session.check(source)["OK"])
            for right, wrong in changes:
                self.assertIn(right, source)
                with self.subTest(name=name, wrong=wrong), self.assertRaises(Rejected):
                    self.session.check(source.replace(right, wrong))

    def test_the_claim_shows_the_rules(self):
        source = self.session.choose(example("reached"), "walk")
        out = self.work / "walk"
        self.session.check(source, output=out)
        claim = (out / "reference.thy").read_text()
        for name in ("rule_start", "rule_follow", "contents_reached", "rules_reached", "spec_reached"):
            self.assertEqual(claim.count(f"define {name} "), 1)
        self.assertNotIn("rule_anything", claim)
        wrong = source.replace(b"    return x;\n}", b"    return steps;\n}")
        with self.assertRaises(Rejected):
            self.session.check(wrong)
        rule = b"-> bool {\n    rule anything(next: &[u32], from: usize, x: usize) ensures reached(next, from, x) == true;"
        loose = wrong.replace(b"-> bool {", rule, 1).replace(b"    return steps;", b"    anything(next, from, steps);\n    return steps;")
        self.session.check(loose, output=self.work / "loose")
        claim = (self.work / "loose" / "reference.thy").read_text()
        line = next(x for x in claim.splitlines() if x.startswith("define rule_anything "))
        self.assertTrue(line.endswith(" = !(a0:num -> num) (a1:num) (a2:num) (a3:num) (a4:num). ((any_reached a0 a1 a2 a3 a4) = 1);"))
        self.assertIn("= rule_anything any_reached /\\ rule_start any_reached /\\", claim)
        with self.assertRaises(Rejected):
            self.session.check(loose, interface=None, image=(out / "body.bin").read_bytes())

    def test_rules_are_refused(self):
        text = """spec fn low(s: &[u8], i: usize) -> bool { s[i] < 9 }
spec fn good(s: &[u8], i: usize) -> bool {
    rule first(s: &[u8]) ensures good(s, 0) == true;
    rule more(s: &[u8], i: usize)
        requires NEED
        ensures END;
}
spec fn far(s: &[u8]) -> bool { good(s, 3) }
pub fn f(s: &[u8]) -> usize START ensures good(s, result) == true { first(s); return 0; }"""
        right = {"NEED": "good(s, i) == true, i < s.len()", "END": "good(s, i + 1) == true", "START": ""}

        def made(**changes):
            out = text
            for key, value in {**right, **changes}.items():
                out = out.replace(key, value)
            return out

        for need in (
            "good(s, i) == true || i == 3",
            "i == 3 || good(s, i)",
            "low(s, i) == true, good(s, i)",
            "forall k in 0..i: s[k] == 1 ==> good(s, k) == true",
            "(if i == 0 { good(s, i) } else { i < 4 })",
        ):
            with self.subTest(need=need):
                self.assertTrue(self.session.check(self.session.choose(made(NEED=need).encode(), "f"))["OK"])
        asks = "rule 'more' asks that 'good' does not hold"
        left = "rule 'more' names 'good' on the left of '==>'"
        ends = "line 6: rule 'more' must end with 'ensures good"
        for changes, reason in (
            ({"NEED": "good(s, i) == false"}, f"line 5: {asks}"),
            ({"NEED": "i < 4,\n !good(s, i)"}, f"line 6: {asks}"),
            ({"NEED": "good(s, i) == true ==> s[i] < 9"}, f"line 5: {left}"),
            ({"NEED": "good(s, i) || good(s, i + 1)"}, left),
            ({"NEED": "forall k in 0..i: good(s, k) == true ==> s[k] == 1"}, left),
            ({"NEED": "low(s, i) == good(s, i)"}, "names 'good' inside another expression"),
            ({"END": "s[i] < 9"}, ends),
            ({"END": "good(s, i + 1) == false"}, ends),
            ({"END": "good(s, i + 1) == true, s[i] < 9"}, ends),
            ({"END": "forall k in 0..i: good(s, k) == true"}, ends),
            ({"END": "i < 4 ==> good(s, i) == true"}, ends),
            ({"START": "requires good(s, 3) == true"}, "line 9: 'good' is given by rules"),
            ({"START": "requires far(s) == true"}, "line 9: 'far' is given by rules"),
        ):
            self.stopped(made(**changes), reason)
        self.stopped(made().replace("rule more", "rule low"), "duplicate name 'low'")
        self.stopped(made().replace("-> bool {\n    rule", "-> usize {\n    rule"), "must return bool")

    def test_rules_of_two_files(self):
        def part(name, step):
            return f"""spec fn {name}(n: usize) -> bool {{
    rule none() ensures {name}(0) == true;
    rule more(n: usize) requires {name}(n) == true ensures {name}(n + {step}) == true;
}}
fn next_{name}(n: usize) -> usize requires n < 100, {name}(n) == true ensures result == n + {step}, {name}(result) == true
{{ more(n); return n + {step}; }}
""".encode()

        main = b"""use twos;
use threes;
pub fn both(x: usize) -> (usize, usize) ensures even(result.0) == true, third(result.1) == true
{ zero_two(); zero_three(); return (next_even(0), next_third(0)); }"""
        twos, threes = part("even", 2), part("third", 3)
        twos += b"lemma zero_two() ensures even(0) == true { none(); }"
        threes += b"lemma zero_three() ensures third(0) == true { none(); }"
        source = self.session.choose(main, "both", [twos, threes])
        self.assertTrue(self.session.check(source)["OK"])
        wrong = main.replace(b"next_third(0)", b"next_even(0)")
        with self.assertRaises(Rejected):
            self.session.check(self.session.choose(wrong, "both", [twos, threes]))

    def test_rules_in_every_receiver(self):
        serve = (CORE / "tests/least.pel").read_bytes()
        serve = b"use system;\n" + serve[serve.index(b"const FACT") :].replace(b"pub fn fill", b"fn fill") + b"""
pub fn serve(a: &mut [u8], input: &mut [u8]) -> usize with io
    requires a.len() < 1000000, input.len() < 1000000
    ensures forall j in 0..a.len(): result <= a.len() && j < result ==> derived(a, j) == true
{
    let (got, wrong) = read(0, input);
    if wrong != 0 { return a.len() + 1; }
    let n = fill(a, input[0..got]);
    let (sent, failed) = write(1, input[0..got]);
    if failed != 0 { return a.len() + 1; }
    return n;
}
"""
        system = (CORE / "system" / (SYSTEM + ".pel")).read_bytes()
        checker = ROOT / "hol/check.py"
        with Session(BIN, ROOT / "prover/theories", checker, native=build_native(BIN)) as session:
            for source, name, used in ((example("tree"), "is_tree", ()), (serve, "serve", (system,))):
                with self.subTest(name=name):
                    made = session.check(session.choose(source, name, used))
                    self.assertTrue(made["OK"])
                    self.assertTrue(made["Pel"])

    def test_examples_with_partial_words(self):
        text = b"""spec fn prefix(t: &[u8], n: usize) -> bool {
    if n == 0 { true } else { t[n - 1] == 0 && prefix(t, n - 1) }
}
spec fn valid(t: &[u8]) -> bool {
    8 * t.read_u16_le(0) + 32 <= t.read_u16_le(2) && t.read_u16_le(2) <= 4096 && prefix(t, t.read_u16_le(0)) == true
}
pub fn top(t: &[u8]) -> usize
    requires t.len() == 4096, valid(t) == true
    ensures result == t.read_u16_le(2)
{
    return t.read_u16_le(2);
}"""
        auto = self.session.choose(text, "top")
        self.session.check(auto)
        for data in (b"t[2] == 32", b"t[3] == 16", b"t[2] == 1, t[3] == 16", b"t[2] == 31"):
            given = b"    example t.len() == 4096, " + data + b"\n    ensures"
            case = self.session.choose(text.replace(b"    ensures", given), "top")
            with self.subTest(data=data):
                if data in (b"t[2] == 32", b"t[3] == 16"):
                    self.session.check(case)
                else:
                    with self.assertRaisesRegex(Rejected, "the example does not meet"):
                        self.session.check(case)

    def test_example_of_a_start(self):
        """An author names a start that meets the preconditions, and the prover checks it."""
        text = b"""spec fn chain(t: &[u64], n: usize) -> bool {
    if n == 0 { true } else { t[n - 1] == t[n] + 3 && chain(t, n - 1) }
}
pub fn last(t: &[u64], x: usize, ghost k: usize) -> usize
    requires t.len() == 4, chain(t, 3) == true, t[3] > 10, x == t[1], k == t[2] / 7
    example t.len() == 4, t[0] == 20, t[1] == 17, t[2] == 14, t[3] == 11, x == 17, k == 2
    ensures k == 2 ==> result == t[3]
{
    return t[3];
}"""
        self.session.check(self.session.choose(text, "last"), output=self.work / "last")
        source = (self.work / "last" / "source.thy").read_text()
        self.assertIn("then 17 else", source)
        for right, wrong, reason in (
            (b"t[3] == 11,", b"t[3] == 12,", "line 5: the example does not meet"),
            (b", k == 2\n", b", k == 3\n", "the example does not meet"),
            (b"t[0] == 20", b"t[0] >= 20", "line 6: an example gives numbers"),
            (b"x == 17", b"y == 17", "line 6: an example gives numbers"),
            (b"t[0] == 20", b"t[0] == t[1]", "line 6: an example gives numbers"),
            (b"t[0] == 20", b"t[0] == 20, t[0] == 20", "line 6: the example names this place twice"),
            (b"t[0] == 20", b"t[0] == 20, t[4] == 0", "line 6: the example names a place outside"),
        ):
            self.assertIn(right, text)
            with self.subTest(wrong=wrong), self.assertRaisesRegex(Rejected, reason):
                self.session.check(self.session.choose(text.replace(right, wrong), "last"))
        self.weigh("last", {"then 17 else": "then 18 else"})

    def test_examples_of_forwarded_arguments(self):
        text = b"""struct Batch { counts: &[u64], header: &[u8] }
spec fn paired(header: &[u8], counts: &[u64], tag: usize) -> bool {
    header[0] * header[0] == 1369 && counts[0] == header[0] + 314 && tag + header[0] == 46
}
fn inspect(tag: usize, header: &[u8], counts: &[u64]) -> usize
    requires header.len() == 1, counts.len() == 1, paired(header, counts, tag) == true
    example tag == 9, header.len() == 1, header[0] == 37, counts.len() == 1, counts[0] == 351
    ensures result == counts[0]
{
    return counts[0];
}
pub fn read_batch(batch: Batch, mode: usize) -> usize
    requires batch.header.len() == 1, batch.counts.len() == 1, paired(batch.header, batch.counts, mode) == true
    ensures result == batch.counts[0]
{
    return inspect(mode, batch.header, batch.counts);
}"""
        self.session.check(self.session.choose(text, "read_batch"), output=self.work / "batch")
        self.weigh("batch", {"then 37 else": "then 38 else"})
        missing = "no entry witness found"
        for right, wrong, error in (
            (b"requires batch.header", b"requires mode == 7, batch.header", missing),
            (b"inspect(mode, batch.header,", b"inspect(mode, batch.header[..1],", missing),
            (b"inspect(mode,", b"inspect(mode + 1,", missing),
            (b"mode: usize", b"mode: u8", missing),
            (
                b"    ensures result == batch",
                b"    example mode == 7\n    ensures result == batch",
                "the example does not meet",
            ),
        ):
            self.assertIn(right, text)
            with self.subTest(wrong=wrong), self.assertRaisesRegex(Rejected, error):
                self.session.check(self.session.choose(text.replace(right, wrong), "read_batch"))

    def test_examples_of_nested_calls(self):
        text = b"""const TOKEN: [u8; 1] = b"x";
spec fn packed(w: &[u16]) -> bool {
    w[1] * 7 == 2163
}
fn pixel(w: &[u16]) -> usize
    requires w.len() == 2, packed(w) == true
    example w.len() == 2, w[1] == 309
    ensures result == w[1]
{
    return w[1];
}
fn row(w: &[u16]) -> usize
    requires w.len() == 2, packed(w) == true
    ensures result == w[1]
{
    return pixel(w);
}
pub fn second(k: usize, data: &[u16]) -> usize
    requires k == 4, data.len() == 2, packed(data) == true
    ensures result == data[1]
{
    if TOKEN[0] == 0 { return 0; }
    return row(data);
}"""
        self.session.check(self.session.choose(text, "second"), output=self.work / "nested")
        self.weigh("nested", {"then 53 else": "then 54 else"})

    def weigh(self, name, changes):
        folder = self.work / name
        script = folder / "source.thy"
        text = script.read_text()
        for right, wrong in changes.items():
            self.assertIn(right, text)
            script.write_text(text.replace(right, wrong))
            known = [*self.session.base, self.session.refer(folder)[0]]
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.authorize(known, folder)
        script.write_text(text)

    def test_examples_of_prepared_states(self):
        for file, name in (
            ("lz4_write", "lz4_put"),
            ("wasm_run", "wasm_run"),
            ("regex_threads", "regex_search"),
            ("regex_threads", "regex_groups"),
            ("regex_fast", "regex_open"),
        ):
            folder = self.work / name
            folder.mkdir()
            path = EXAMPLES / (file + ".pel")
            source = self.session.choose(path.read_bytes(), name, imports(path))
            with self.subTest(name=name):
                self.session.outline(source, folder)
                known = [*self.session.base, self.session.refer(folder)[0]]
                self.session.authorize(known, folder)

    def test_square_roots_are_exact(self):
        text = (CORE / "tests/roots.thy").read_bytes()
        prover, base = self.session.reference, self.session.base
        prover.build("roots", base, [text])
        old = b"==> fisq n = k"
        self.assertEqual(text.count(old), 1)
        with self.assertRaisesRegex(Rejected, "fisq_only"):
            prover.build("roots", base, [text.replace(old, b"==> fisq n = k + 1")])

    def test_records_in_blocks(self):
        source = (CORE / "tests/forms.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        chosen = {name: self.session.choose(source, name) for name in names}
        for name, one in chosen.items():
            words = struct.iter_unpack("<I", self.compiled(one))
            with self.subTest(name=name):
                self.assertTrue(any(w & 0xFFC00000 == 0x3DC00000 or w & 0xFFE0FC00 == 0x3CE06800 for (w,) in words))
        exe = self.link(CORE / "tests/forms.c", "forms", {name: {} for name in names}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for name, right, wrong in (
            ("gray", b"150 * s[4 * j + 1]", b"151 * s[4 * j + 1]"),
            ("fourth", b"== s[8 * j + 5]", b"== s[8 * j + 4]"),
            ("narrower", b"& 255\n{", b"& 127\n{"),
        ):
            self.assertIn(right, chosen[name])
            with self.subTest(name=name), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(chosen[name].replace(right, wrong))

    def test_table_lookups_in_blocks(self):
        source = (CORE / "tests/looks.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        chosen = {name: self.session.choose(source, name) for name in names}
        exe = self.link(CORE / "tests/looks.c", "looks", {name: {} for name in names}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for name, one in chosen.items():
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(one))]
            with self.subTest(name=name):
                form = {"letters32": 0x4E002000, "letters64": 0x4E006000}.get(name, 0x4E000000)
                self.assertEqual([w & 0xFFE0FC00 for w in words if w & 0xFFE09C00 == 0x4E000000][:1], [form])
        for name, right, wrong in (
            ("hex_low", b"= HEX[s[i] & 15];", b"= HEX[s[i] & 7];"),
            ("hex_high", b"= HEX[s[i] >> 4];", b"= HEX[s[i] >> 5];"),
            ("letters32", b"= FIVE[s[i] & 31];", b"= FIVE[s[i] & 63];"),
            ("letters64", b"s[j] < 64", b"s[j] < 65"),
            ("letters64", b"= LETTERS[s[i]];", b"= LETTERS[s[i] ^ 1];"),
            ("given16", b"t.len() == 16", b"t.len() == 15"),
            ("ones", b"0, 1, 1, 2, 1, 2, 2, 3, 1,", b"0, 1, 1, 2, 1, 2, 2, 254, 1,"),
            ("turned", b"15] * 16 + BACK[s[i]", b"15] * 15 + BACK[s[i]"),
            ("digits", b"s[j] < 16", b"s[j] < 17"),
        ):
            self.assertIn(right, chosen[name])
            with self.subTest(name=name, wrong=wrong), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(chosen[name].replace(right, wrong))

    def test_elements_grow_in_blocks(self):
        source = (CORE / "tests/widths.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        chosen = {name: self.session.choose(source, name) for name in names}
        exe = self.link(CORE / "tests/widths.c", "widths", {name: {} for name in names}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for name, one in chosen.items():
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(one))]
            with self.subTest(name=name):
                self.assertTrue(any(w & 0xFF20BC00 == 0x4E003800 for w in words))
        for name, right, wrong in (
            ("grow16", b"out[j] == s[j]", b"out[j] == s[j] + 1"),
            ("blend", b"(256 - x)) >> 8\n{", b"(255 - x)) >> 8\n{"),
            ("times", b"out[j] == s[j] * b[j]", b"out[j] == s[j] * s[j]"),
        ):
            self.assertIn(right, chosen[name])
            with self.subTest(name=name), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(chosen[name].replace(right, wrong))

    def test_signed_sums_in_blocks(self):
        source = (CORE / "tests/signed_sums.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        chosen = {name: self.session.choose(source, name) for name in names}
        exe = self.link(CORE / "tests/signed_sums.c", "signed_sums", {name: {} for name in names}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for name, one in chosen.items():
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(one))]
            with self.subTest(name=name):
                self.assertTrue(any(w & 0xFFFFFC00 == 0x4EB03800 for w in words))
        for name, right, wrong in (
            ("total", b"(!v[n - 1]) as u64 + 1", b"(!v[n - 1]) as u64"),
            ("total", b"v.len() < 2147483648", b"v.len() < 8589934593"),
            ("sum_below", b"if keep[i] < limit", b"if keep[i] <= limit"),
        ):
            self.assertIn(right, chosen[name])
            with self.subTest(name=name, wrong=wrong), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(chosen[name].replace(right, wrong))

    def test_counts_under_a_mask(self):
        source = (CORE / "tests/masks.pel").read_bytes()
        names = re.findall(r"^pub fn (\w+)", source.decode(), re.M)
        chosen = {name: self.session.choose(source, name) for name in names}
        exe = self.link(CORE / "tests/masks.c", "masks", {name: {} for name in names}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for name, one in chosen.items():
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(one))]
            with self.subTest(name=name):
                self.assertTrue(any(w & 0xBF20FC00 == 0x0E201C00 for w in words))
        for name, right, wrong in (
            ("count_chars", b"/ 64 == 2", b"/ 64 == 3"),
            ("count_odd", b"v[i] & 1 == 1", b"v[i] & 3 == 1"),
        ):
            self.assertIn(right, chosen[name])
            with self.subTest(name=name), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(chosen[name].replace(right, wrong))

    def test_mixed_lanes(self):
        source = (CORE / "tests/evens.pel").read_bytes()
        chosen = {name: self.session.choose(source, name) for name in ("pairs", "zips")}
        exe = self.link(CORE / "tests/evens.c", "evens", {name: {} for name in chosen}, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        for source in chosen.values():
            self.session.check(source)
        for right, wrong, reason in (
            (b"a.evens(b)", b"a.evens(3)", None),
            (b"a.evens(b)", b"a.evens()", "another number of arguments"),
            (b"a.evens(b)", b"a.evens(b as u32x4)", "both vectors need the same type"),
            (b"s.read_u8x16(16)", b"s.read_u8x16(17)", "cannot prove access"),
        ):
            self.assertIn(right, chosen["pairs"])
            source = chosen["pairs"].replace(right, wrong, 1)
            with self.subTest(wrong=wrong):
                if reason is None:
                    self.session.check(source)
                    continue
                with self.assertRaisesRegex(Rejected, reason):
                    self.session.check(source)

    def test_lanes_are_known_when_compiling(self):
        head = "fn f(s: &[u32], n: usize) -> u32 requires s.len() >= 4, n < 4 "
        ghost = "spec fn g(v: u32x4) -> usize { v[0] }\n"
        vector = "let v = s.read_u32x4(0);"
        for before, body, reason in (
            ("", "return v[3];", None),
            ("", "return v[4];", "this vector has 4 lanes, so it has no lane 4"),
            ("", "return v[n];", "the index of a lane must be known when compiling"),
            ("", "assert v[4] == s[0]; return v[0];", "this vector has 4 lanes, so it has no lane 4"),
            ("", "let mut i = 0; while i < n invariant v[5] == s[1] { i = i + 1; } return v[0];", "no lane 5"),
            (ghost, "assert g(v) == s[0]; return v[0];", "'v' is a vector, but a specification function takes only numbers"),
        ):
            source = f"{before}{head}{{ {vector} {body} }}".encode()
            with self.subTest(body=body):
                if reason is None:
                    self.session.check(source)
                    continue
                with self.assertRaisesRegex(Rejected, reason):
                    self.session.check(source)

    def test_sums_of_lanes(self):
        cell = "a[k].wrapping_add(b[k]) & 4294967295"
        kept = f"i <= n, forall k in 0..i: out[k] == {cell}"
        text = f"""fn sum(out: &mut [u32], a: &[u32], b: &[u32]) -> usize
    requires a.len() == out.len(), b.len() == out.len()
    ensures forall k in 0..out.len(): out[k] == {cell}
{{
    let n = out.len();
    let mut i = 0;
    while n - i >= 4
        invariant {kept}
    {{
        out.write_u32x4(i, a.read_u32x4(i).wrapping_add(b.read_u32x4(i)));
        i = i + 4;
    }}
    while i < n
        invariant {kept}
    {{
        out[i] = a[i].wrapping_add(b[i]) as u32;
        i = i + 1;
    }}
    return 0;
}}"""
        out = self.work / "sums"
        self.session.check(text.encode(), output=out)
        words = [w for (w,) in struct.iter_unpack("<I", (out / "body.bin").read_bytes())]
        add = next(i for i, w in enumerate(words) if w & 0xFFE0FC00 == 0x4EA08400)
        for step, flip in ((0, 1 << 16), (1, 1 << 5), (1, 1 << 16), (1, 1)):
            wrong = words.copy()
            wrong[add + step] ^= flip
            candidate = struct.pack(f"<{len(wrong)}I", *wrong)
            with self.subTest(step=step), self.assertRaises(Rejected):
                self.session.check(text.encode(), image=candidate)
        for old, new, reason in (
            ("i = i + 4;", "i = i + 5;", "cannot prove"),
            (" >= 4", " >= 3", "cannot prove access"),
            ("    while i < n", "    if i < n { i = i + 1; }\n    while i < n", "invariant"),
            ("    while i < n", "    while i + 1 < n", "postcondition"),
            ("(b.read_u32x4(i))", "(a.read_u32x4(i))", "cannot prove invariant"),
        ):
            self.assertIn(old, text)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, reason):
                self.session.check(text.replace(old, new, 1).encode())

        fixed = f"""fn pairs(out: &mut [u32], a: &[u32], b: &[u32]) -> usize
    requires a.len() >= 8, b.len() >= 8, out.len() >= 8
    ensures forall k in 0..8: out[k] == {cell}
{{
    let x = a.read_u32x4(0).wrapping_add(b.read_u32x4(0));
    let y = a.read_u32x4(4).wrapping_add(b.read_u32x4(4));
    out.write_u32x4(0, x);
    out.write_u32x4(4, y);
    return 0;
}}"""
        self.session.check(fixed.encode())
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(fixed.replace("(4, y)", "(4, x)").encode())
        first = "let first = a.read_u32x4(0);\n    while n - i >= 4"
        carried = text.replace("    while n - i >= 4", "    if n < 4 { return 0; }\n    " + first, 1)
        carried = carried.replace("(b.read_u32x4(i))", "(first)", 1)
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(carried.encode())

    def rows(self, name):
        return self.session.choose((CORE / "tests/rows.pel").read_bytes(), name)

    def test_rows(self):
        for name in modular.functions((CORE / "tests/rows.pel").read_text()):
            with self.subTest(name=name):
                self.session.check(self.rows(name))

    def test_rows_faults(self):
        for name, old, new in (
            ("clear", b"let at = i * stride;", b"let at = i * columns;"),
            ("clear", b"while j < columns", b"while j < stride"),
            ("pack", b"at = at + stride;", b"at = at + w;"),
            ("pack", b"panel.write_u32x4(to + 8, x);", b"panel.write_u32x4(to + 8, y);"),
            ("row_of_flat", b"b[t / 16 * stride + t % 16]", b"b[t / 16 * w + t % 16]"),
            ("pair0", b"return pair(row, 16, 0);", b"return pair(row, 16, 1);"),
            ("pair15", b"% 16 + t", b"% 8 + t"),
            ("cut0", b"row[t] == x % 16", b"row[t] == old(row[t]) % 2 + x % 16"),
            ("cut255", b"return cut(row, x, 255);", b"return cut(row, x, 127);"),
        ):
            source = self.rows(name)
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), "cannot prove|not proved")

    def test_frames_in_several_steps(self):
        """A frame above 4080 bytes is made in several steps, and each byte of it lies inside the stack clause."""
        text = (CORE / "tests/deep.pel").read_bytes()
        names = ("turned_round", "picked", "nested", "beside")
        sources = {name: self.session.choose(text, name) for name in names}
        exe = self.natives(CORE / "tests/deep.c", sources)
        self.assertEqual(subprocess.run([exe], check=True, timeout=60, capture_output=True).stdout, b"ok\n")
        for name in (*names, "wiped", "descending"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(text, name))

    def test_frames_in_several_steps_faults(self):
        text = (CORE / "tests/deep.pel").read_bytes()
        two = b"let mut a: [u8; 6000];\n    let mut b: [u8; 5000];"
        for name, old, new, why in (
            ("turned_round", b"stack 8192", b"stack 5984", "bytes of stack"),
            ("turned_round", b"[u8; 6000]", b"[u8; 5999]", "cannot prove|not proved"),
            ("turned_round", b"[u8; 6000]", b"[u8; 32769]", "a local array holds 1 to 32768 bytes"),
            ("turned_round", b"let mut a: [u8; 6000];", two, "more than 4080 bytes"),
            ("turned_round", b"out[i] = a[s.len() - 1 - i];", b"out[i] = a[i];", "cannot prove|not proved"),
            ("picked", b"a[i] = s[i];", b"a[i] = s[0];", "cannot prove|not proved"),
            ("picked", b"few[k % 8] = a[k];", b"few[k % 7] = a[k];", "cannot prove|not proved"),
            ("nested", b"stack 13120", b"stack 8000", "bytes of stack"),
            ("beside", b"a[i] = t[i];", b"a[i] = t[0];", "cannot prove|not proved"),
            ("nested", b"copied(a[0..1250], s);", b"copied(a[1..1251], s);", "cannot prove|not proved"),
        ):
            source = self.session.choose(text, name)
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), why)

    def products(self, name):
        return self.session.choose((CORE / "tests/products.pel").read_bytes(), name)

    def test_products_of_bounded_factors(self):
        for name in modular.functions((CORE / "tests/products.pel").read_text()):
            with self.subTest(name=name):
                self.session.check(self.products(name))

    def test_products_of_bounded_factors_faults(self):
        for name, old, new in (
            ("values", b"result <= 281470681677825", b"result <= 281470681677824"),
            ("values", b"y <= 65535", b"y <= 65536"),
            ("values", b"x <= 4294967295, ", b""),
            ("cells", b"result <= 281470681677825", b"result <= 281470681677824"),
            ("wide", b"b: &[u16]", b"b: &[u64]"),
            ("added", b"s <= i * 281470681677825", b"s <= i * 281470681677826"),
            ("product", b"a.len() < 65536", b"a.len() < 65539"),
            ("product", b"sum += a[i] * b[i];", b"sum += a[i] * a[i];"),
        ):
            source = self.products(name)
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), "cannot prove|not proved|may exceed")

    def test_products_at_the_start_of_an_induction(self):
        """The start of an induction keeps the facts as they are, also when one of them is a rule for a product."""
        source = b"""spec fn power(b: usize, n: usize) -> usize { if n == 0 { 1 } else { power(b, n - 1) * b } }
lemma positive(b: usize, n: usize)
    ensures b > 0 ==> power(b, n) > 0
{ induction n; }
lemma joined(b: usize, m: usize, n: usize)
    ensures power(b, m + n) == power(b, m) * power(b, n)
{ induction n; }
lemma stretch(x: usize, y: usize, p: usize)
    requires x <= y
    ensures x * p <= y * p
{}
lemma rise(t: usize, b: usize, n: usize, c: usize, by: usize)
    requires c <= n, by == power(b, c), b > 0
    ensures t * by * power(b, n - c) == t * power(b, n), t * by <= t * power(b, n)
{
    joined(b, c, n - c);
    positive(b, n - c);
    stretch(1, power(b, n - c), t * by);
}
fn same(b: usize, x: usize) -> usize
    requires b > 0, x == power(b, 2)
    ensures result == x
{
    rise(3, b, 5, 2, x);
    return x;
}"""
        self.session.check(source)

    def test_every_item_of_a_file_is_read(self):
        """No part of a file is proved while another part of it cannot be read."""
        good = b"pub fn one(n: usize) -> usize requires n < 9 ensures result == n + 1 { return n + 1; }\n"
        broken = {
            b"spec fn half(n: usize) -> usize { if n == 0 { 0 } else if }\n": "expected a name",
            b"fn two(n: usize) -> usize { let x = ; return x; }\n": "expected a name",
            b"lemma sum(a: usize) ensures a + + 1 > a {}\n": "expected a name",
            b"const SIZE: usize = ;\n": "expected",
            b"struct Pair { a: usize, b }\n": "expected",
        }
        self.assertTrue(self.session.check(self.session.choose(good, "one"))["OK"])
        for text, why in broken.items():
            for source, line in ((good + text, 2), (text + good, 1)):
                with self.subTest(text=text, line=line):
                    with self.assertRaisesRegex(Rejected, f"^line {line}: .*{why}"):
                        self.session.choose(source, "one")

    def test_an_assertion_with_several_clauses(self):
        """Each clause of an assertion is proved with those before it and refused under its own line."""
        source = b"""lemma three(a: usize, b: usize)
    requires a < b, b < 100
    ensures a + 1 <= b
{
    assert a < 100, a + 1 < 101;
    if a == 3 { assert b > 3, b >= 4; } else if a == 4 { assert b >= 5; } else { assert a != 3, a != 4; }
}
fn sum(a: &[u8], n: usize) -> usize
    requires n <= a.len(), n < 50
    ensures result <= n * 255
{
    let mut t = 0;
    let mut i = 0;
    while i < n
        invariant i <= n, t <= i * 255
    {
        t = t + a[i];
        i = i + 1;
        assert t <= i * 255, i <= n,
            forall j in 0..i: a[j] <= 255,
            i > 0;
    }
    three(3, 9);
    return t;
}"""
        self.assertTrue(self.session.check(source)["OK"])
        for old, new, line in (
            (b"            i > 0;", b"            i > 1;", 21),
            (b"i <= n,\n            forall", b"i < n,\n            forall", 19),
            (b"a + 1 < 101;", b"a + 1 < 99;", 5),
            (b"b >= 4;", b"b >= 5;", 6),
        ):
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, f"^line {line}: cannot prove assertion"):
                self.session.check(source.replace(old, new))

    def test_a_lemma_alone(self):
        """A lemma can be chosen like a function, and a refusal names the case of an induction or the call."""
        source = b"""spec fn total(a: &[u8], n: usize) -> usize { if n == 0 { 0 } else { total(a, n - 1) + a[n - 1] } }
lemma most(a: &[u8], n: usize)
    requires n <= a.len()
    ensures total(a, n) <= n * 255
{ induction n; }
lemma more(a: &[u8], n: usize)
    requires n <= a.len()
    ensures total(a, n) <= n * 256
{ most(a, n); }"""
        self.assertTrue(self.session.check(self.session.choose(source, "more"))["OK"])
        for name, old, new, why in (
            ("most", b"<= n * 255", b"<= n * 254", "line 2: cannot prove lemma .*step of the induction, from n to n [+] 1"),
            ("most", b"total(a, n) <= n * 255", b"total(a, n) >= 1", "line 2: cannot prove lemma .*start of the induction, where n is 0"),
            ("more", b"most(a, n);", b"most(a, n + 1);", "line 6: cannot prove lemma .*`n [+] 1 <= a.len[(][)]` is open.*the call of 'most' needs it"),
        ):
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, f"(?s)^{why}"):
                self.session.check(self.session.choose(source.replace(old, new), name))

    def test_a_number_is_returned_behind_a_loop(self):
        """What a loop leaves behind also holds with the number that it ended at, for 'not equal' and with a condition."""
        source = b"""fn last(xs: &[u8], m: usize) -> usize
    requires 0 < m, m <= xs.len()
    ensures result < m, forall j in result + 1..m: CLAIM
{
    let mut r = m - 1;
    while r > 0
        invariant r < m, forall j in r + 1..m: CLAIM
    {
        if xs[r] == 3 { return r; }
        r = r - 1;
    }
    return 0;
}"""
        for claim in (b"xs[j] != 3", b"xs[j] < 9 ==> xs[j] != 3"):
            text = source.replace(b"CLAIM", claim)
            with self.subTest(claim=claim):
                self.assertTrue(self.session.check(text)["OK"])
                wrong = text.replace(b"in result + 1..m", b"in result..m")
                self.assertNotEqual(wrong, text)
                with self.assertRaisesRegex(Rejected, "(?s)^line .*cannot prove"):
                    self.session.check(wrong)

    def test_a_test_protects_a_read_two_calls_away(self):
        """A read behind a test inside a called specification function asks for nothing outside that test."""
        source = b"""spec fn dots(s: &[u8], from: usize, to: usize) -> usize {
    if to == from + 2 && s[from + 1] == b'.' { 1 }
    else if to == from + 3 && s[from + 1] == b'.' && s[from + 2] == b'.' { 2 }
    else { 0 }
}
spec fn end(s: &[u8], from: usize) -> usize { if from < s.len() { dots(s, from, s.len()) } else { 0 } }
spec fn count(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { count(s, n - 1) + end(s, n - 1) } }
fn put(out: &mut [u8], i: usize) -> usize
    requires i < out.len()
    ensures out[i] == 0
{ out[i] = 0; return 0; }
pub fn cleared(out: &mut [u8], s: &mut [u8], m: usize) -> usize
    requires count(s, s.len()) == m
    ensures count(s, s.len()) == m
{
    for i in 0..out.len()
        invariant count(s, s.len()) == m
    { let _ = put(out, i); }
    return 0;
}"""
        self.assertTrue(self.session.check(self.session.choose(source, "cleared"))["OK"])
        outside = source.replace(b"to == from + 3 && ", b"")
        self.assertNotEqual(outside, source)
        with self.assertRaisesRegex(Rejected, r"^line 17: cannot prove invariant [(]count"):
            self.session.check(self.session.choose(outside, "cleared"))

    def test_the_store_does_not_choose_the_code(self):
        """The same code comes out with an empty store, with a full one and after a run without vectors."""
        source = b"""fn add(a: &mut [u32], b: &[u32], n: usize) -> usize
    requires a.len() == n, b.len() == n, forall i in 0..n: a[i] <= 1000 && b[i] <= 1000
    ensures forall i in 0..n: a[i] == old(a[i]) + b[i]
{
    let mut i = 0;
    while i < n
        invariant i <= n, forall j in 0..i: a[j] == old(a[j]) + b[j], forall j in i..n: a[j] == old(a[j])
    { a[i] = a[i] + b[i]; i = i + 1; }
    return i;
}"""
        path = self.work / "add.pel"
        path.write_bytes(source)
        store = self.work / "store"
        store.mkdir()
        made = []
        for k, options in enumerate(((), ("--without", "vectors"), (), ())):
            out = self.work / f"made{k}"
            subprocess.run([BIN / "pel-core", *options, "whole", path, out, store], check=True, capture_output=True)
            made.append((out / "candidate.thy").read_bytes())
        self.assertNotEqual(made[0], made[1])
        self.assertEqual(made[0], made[2])
        self.assertEqual(made[0], made[3])

    def arrays(self, name):
        return self.session.choose((CORE / "tests/arrays.pel").read_bytes(), name)

    def test_arrays(self):
        for name in modular.functions((CORE / "tests/arrays.pel").read_text()):
            with self.subTest(name=name):
                self.session.check(self.arrays(name))

    def test_arrays_faults(self):
        for name, old, new in (
            ("pairs", b"t[r][k] = x;", b"t[k][k] = x;"),
            ("pairs", b"t[r][1]) as", b"t[r][0]) as"),
            ("pairs", b"s[4 * r + k]", b"s[4 * k + r]"),
            ("lanes", b"8 * i + 4 * r", b"8 * i + 4 - 4 * r"),
            ("lanes", b"out.write_u32x4(4 * r, acc[r])", b"out.write_u32x4(4 * r, acc[0])"),
            ("typed", b"t[1]", b"t[0]"),
            ("records", b"t[1].high", b"t[1].low"),
            ("inside", b"[t[0][0], t[1][0]]", b"[t[0][0], t[0][1]]"),
        ):
            source = self.arrays(name)
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), "cannot prove|not proved")
        head = "fn f(s: &[u32], n: usize) -> usize requires s.len() == 4, n < 4"
        for body, reason in (
            ("{ let t = [s[0], s[1]]; return t[n]; }", "the index of an array in registers must be known when compiling"),
            ("{ let t = [s[0], s[1]]; return t[2]; }", "this array has 2 elements, so it has no element 2"),
            ("{ let t = [0; 65]; return t[0]; }", "holds 1 to 64 numbers"),
            ("{ let t = [[0; 9]; 9]; return t[0][0]; }", "holds 1 to 64 numbers"),
            ("{ let t = [0; 2]; let u: [u32; 3] = t; return u[0]; }", "expected the struct"),
            ("{ let t = [0; 2]; return t.low; }", "choose an element of the array first"),
            ("{ inline for r in 0..n { assert r < 4; } return 0; }", "needs bounds that are known when compiling"),
            ("{ inline for r in 0..65 { assert r < 65; } return 0; }", "at most 64 turns"),
            ("{ inline for r in 0..2 { if s[r] == 0 { return 1; } } return 0; }", ""),
            ("{ inline for r in 0..2 { return r; } return 0; }", "always runs to its end"),
            ("{ let mut i = 0; while i < n { inline for r in 0..2 { if s[r] == 0 { break; } } i = i + 1; } return i; }", "always runs to its end"),
            ("ensures forall r in 0..n, k in 0..n: s[r] == s[k] { return 0; }", "only one may have bounds that are not constants"),
            ("ensures result == 0 { let t = [0; 2]; assert forall r in 0..n: t[r] == 0; return 0; }", "its bounds must be constants"),
        ):
            source = f"{head} {body}".encode()
            with self.subTest(body=body):
                if not reason:
                    self.session.check(source)
                    continue
                with self.assertRaises(Rejected) as refused:
                    self.session.check(source)
                self.assertIn(reason, str(refused.exception))

    def vectors(self, name):
        return self.session.choose((CORE / "tests/vectors.pel").read_bytes(), name)

    def test_vectors(self):
        for name in modular.functions((CORE / "tests/vectors.pel").read_text()):
            with self.subTest(name=name):
                self.session.check(self.vectors(name))

    def test_vectors_faults(self):
        for name, old, new in (
            ("copy_u64", b"n - i >= 2", b"n - i >= 1"),
            ("copy_u64", b"d.write_u64x2(i, v)", b"d.write_u64x2(0, v)"),
            ("find_u16", b"if at < 8 { return i + at; }", b"if at < 7 { return i + at; }"),
            ("find_u16", b"return i + at;", b"return i + at + 1;"),
            ("find_u16", b".eq(k)", b".gt(k)"),
            ("differ", b" ^ b.read_u8x16(i)", b" & b.read_u8x16(i)"),
            ("clamp_u8", b"v.gt(most)", b"v.lt(most)"),
            ("clamp_u8", b".select(most, v)", b".select(v, most)"),
            ("either", b"v.eq(lo) | v.eq(hi)", b"v.eq(lo) & v.eq(hi)"),
            ("lower", b".le(25)", b".le(26)"),
            ("lower", b"v.wrapping_add(32)", b"v.wrapping_add(31)"),
            ("mul_u16", b"v.wrapping_mul(a)", b"v.wrapping_mul(v)"),
            ("sub_u64", b"v.wrapping_sub(a)", b"v.wrapping_add(a)"),
            ("shl_u32", b"i, v << 3", b"i, v << 4"),
            ("shr_u8", b"i, v >> 3", b"i, v >> 2"),
            ("take_u8", b"d[1] = v[15]", b"d[1] = v[14]"),
            ("take_u64", b"d[1] = v[1]", b"d[1] = v[0]"),
            ("total_u8", b"i = i + 16;", b"i = i + 15;"),
            ("count_eq", b".eq(x) >> 7", b".ge(x) >> 7"),
            ("swap", b".select(b, v)", b".select(a, v)"),
            ("fill", b"n - i >= 16", b"n - i >= 15"),
            ("lane_u16", b"return v[1];", b"return v[2];"),
            ("sum_where", b"v.ge(x) & v", b"v.gt(x) & v"),
            ("count_digits", b"le(9)", b"le(10)"),
            ("sum_value", b"select(v, 0)", b"select(v, 1)"),
            ("filter", b"(n + q12), i + 15)", b"(n + q12), i + 16)"),
            ("filter", b"(n + p4), i + 6)", b"(n + q4), i + 6)"),
            ("lane_u64", b"return v[0];", b"return v[1];"),
            ("same", b"(v ^ w)", b"(v & w)"),
            ("same", b"if at < 16 {", b"if at < 15 {"),
            ("fold", b"w.wrapping_sub(65).le(25)", b"w.wrapping_sub(65).le(24)"),
            ("fold", b"i = i + 16;", b"i = i + 17;"),
            ("row_product", b"wrapping_mul(x[2])", b"wrapping_mul(x[1])"),
            ("row_product", b"4 * k + 8", b"4 * k + 4"),
            ("row_product", b"splat(0)", b"splat(1)"),
            ("rows_product", b"r1 = more(r1, b1, x1[1]);", b"r1 = more(r1, b1, x0[1]);"),
            ("rows_product", b"out.write_u32x4(12, r1.w1);", b"out.write_u32x4(12, r1.w0);"),
            ("least_u8", b".min(y.read", b".max(y.read"),
            ("most_u16", b".max(y.read_u16x8(i))", b".max(x.read_u16x8(i))"),
            ("least_u32", b"x.write_u32x4(i, x", b"x.write_u32x4(i, y"),
            ("add_product", b"wrapping_mul(z.read_u32x4(i))", b"wrapping_mul(y.read_u32x4(i))"),
            ("add_product", b".wrapping_add(y.read", b".wrapping_sub(y.read"),
            ("sub_product", b".wrapping_sub(y.read", b".wrapping_add(y.read"),
            ("add_row", b"wrapping_mul(f[3])", b"wrapping_mul(f[2])"),
            ("add_row", b"wrapping_add(w)", b"wrapping_add(v)"),
            ("sub_row", b"wrapping_mul(f[1])", b"wrapping_mul(f[0])"),
            ("sub_row", b"wrapping_mul(f[0])", b"wrapping_mul(f[1])"),
        ):
            source = self.vectors(name)
            self.assertEqual(source.count(old), 1, (name, old))
            with self.subTest(name=name, new=new), self.assertRaises(Rejected) as refused:
                self.session.check(source.replace(old, new))
            self.assertRegex(str(refused.exception), "cannot prove|not proved")

    def test_lanes_have_no_proof(self):
        swaps = self.session.choose((CORE / "tests/lanes.pel").read_bytes(), "swaps")
        largest = b"""fn largest(x: &mut [u32], y: &[u32]) -> usize
    requires x.len() >= 4, y.len() >= 4
{
    x[0] = y.read_u32x4(0).largest() as u32;
    return 0;
}
"""
        sources = (swaps, largest)
        for k, source in enumerate(sources):
            file, out = self.work / f"lanes{k}.pel", self.work / f"lanes{k}"
            file.write_bytes(source)
            subprocess.run([BIN / "pel-core", "compile", file, out], check=True)
            for args in (["prove", out / "body.bin", file], ["whole", file]):
                run = subprocess.run(
                    [BIN / "pel-core", *args, self.work / "claimed"], capture_output=True, text=True
                )
                with self.subTest(source=source, args=args[0]):
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn("no proof is available yet for vectors", run.stderr)

    @unproved
    def test_regex(self):
        sources = self.chosen(
            "regex.regex_parse",
            "regex_threads.regex_search",
            "regex_threads.regex_groups",
            "regex_fast.regex_open",
            "regex_fast.regex_find",
            "regex_fast.regex_first",
        )
        exe = self.natives(CORE / "tests/regex.c", sources)
        subprocess.run([exe], check=True, timeout=300)

    @unproved
    def test_number_transform(self):
        names = ("ntt_prepare", "ntt_forward", "ntt_inverse", "ntt_convolve")
        sources = self.chosen(*(f"fft_prime.{name}" for name in names))
        exe = self.natives(CORE / "tests/fft_prime.c", sources)
        subprocess.run([exe], env=self.told(), check=True, timeout=300)
        sources = self.chosen("fft_prime.ntt_prepare", "fft_integer.integer_multiply")
        exe = self.natives(CORE / "tests/fft_integer.c", sources)
        subprocess.run([exe], env=self.told(), check=True, timeout=300)

    def told(self):
        tested = {} if self.mode == "compile" else {"TESTED": "1"}
        return {**os.environ, **tested}

    @unproved
    def test_fixed_transform(self):
        sources = self.chosen("fft.fft_prepare", "fft.fft_transform")
        exe = self.natives(CORE / "tests/fft.c", sources)
        subprocess.run([exe], env=self.told(), check=True, timeout=300)

    def test_wasm(self):
        sources = {}
        for name in ("load", "open", "find", "call", "run"):
            path = EXAMPLES / ("wasm.pel" if name == "load" else "wasm_run.pel")
            sources[f"wasm_{name}"] = self.session.choose(path.read_bytes(), f"wasm_{name}", imports(path))
        exe = self.natives(CORE / "tests/wasm.c", sources)
        modules = self.work / "modules"
        modules.mkdir()
        subprocess.run([exe, "3000"], check=True, timeout=600)
        subprocess.run([exe, "15", "1", modules], check=True, timeout=300)
        library = self.work / "wasm.so"
        objects = [self.work / f"native-{name}/body.o" for name in sources]
        subprocess.run(["cc", "-shared", *objects, "-o", library], check=True)
        command = [sys.executable, "-B", CORE / "tests/wasm.py", library, modules]
        contained(command, 600)
        path = CORE / "tests/wasm_table.pel"
        table = {name: sources[name] for name in ("wasm_call", "wasm_run")}
        table["table_ok"] = self.session.choose(path.read_bytes(), "table_ok", [EXAMPLES / "wasm.pel"])
        exe = self.natives(CORE / "tests/wasm_table.c", table)
        subprocess.run([exe, "20000"], check=True, timeout=600)

    def wasm_part(self, root, texts, few=False):
        texts = dict(texts)
        if few:
            kept = "OP_HALT|OP_CALL|OP_CALLI|OP_RET|OP_LOAD32|OP_STORE32"
            whole = texts["wasm_run"]
            start, end = whole.index("\nfn steps("), whole.index("\nfn turn(")
            loop = re.sub(rf"        if op == (?!(?:{kept}) )OP_\w+ \{{\n.*?\n        \}}\n", "", whole[start:end], flags=re.S)
            self.assertEqual(loop.count("        if op == OP_"), 6)
            texts["wasm_run"] = whole[:start] + loop + whole[end:]
        file = "wasm" if f"fn {root}(" in texts["wasm"] else "wasm_run"
        source = re.sub(rf"\n(?:pub )?fn {root}\(", f"\npub fn {root}(", texts[file]).encode()
        used = () if file == "wasm" else (texts["wasm"].encode(),)
        return self.session.choose(source, root, used)

    def wasm_texts(self):
        return {name: example(name).decode() for name in ("wasm", "wasm_run")}

    def test_wasm_loads(self):
        self.session.check(self.wasm_part("wasm_load", self.wasm_texts()))

    def test_wasm_opens(self):
        for name in ("wasm_find", "wasm_call", "wasm_open"):
            with self.subTest(name=name):
                self.session.check(self.wasm_part(name, self.wasm_texts()))

    def test_wasm_runs(self):
        self.session.check(self.wasm_part("wasm_run", self.wasm_texts(), few=True))
        source = self.wasm_part("wasm_run", self.wasm_texts())
        now = {"source": digest(source), "image": digest(self.compiled(source))}
        old = json.loads(WHOLE.read_text())["wasm_run"]
        for part in now:
            if now[part] != old[part]:
                line = f"test_wasm_whole_loop: proved for another {part}"
                line += f" ({old[part][:12]}, now {now[part][:12]})"
                shared.older.append(line)
                print(line, file=sys.stderr)

    @unittest.skipUnless(os.environ.get("PEL_DAILY") == "1", DAILY)
    def test_wasm_whole_loop(self):
        result = self.session.check(self.wasm_part("wasm_run", self.wasm_texts()))
        found = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True)
        made = {
            "source": result["Input"],
            "image": result["Image"],
            "commit": os.environ.get("PEL_COMMIT") or found.stdout.strip(),
            "date": time.strftime("%Y-%m-%d", time.gmtime()),
        }
        proved = json.loads(WHOLE.read_text()) | {"wasm_run": made}
        WHOLE.write_text(json.dumps(proved, indent=2) + "\n")
        print(json.dumps(proved))

    @parts(
        ("leb", "leb", "leb", "if shift == 28 {", "if shift == 35 {"),
        ("finished", "finished", "head_at", "at >= end", "at > end"),
        ("finished", "finished", "areas", " || m[PAGES_MOST] > 65536", ""),
        ("finished", "finished", "special", "        if j + 1 >= end { return false; }\n", ""),
        ("finished", "finished", "special", "(w >> 8 & 65535) + d <= wide", "d <= wide"),
        ("finished", "finished", "word_right", "w >> 40 >= end", "w >> 40 > end"),
        ("finished", "finished", "word_right", "    if kind & 1 == 1 && (w >> 24 & 65535) >= wide { return false; }\n", ""),
        ("wasm_find", "wasm_find", "wasm_find", "long == title.len()", "long >= title.len()"),
        ("wasm_call", "wasm_call", "wasm_call", "f >= m[FUNC_COUNT]", "f > m[FUNC_COUNT]"),
        ("wasm_open", "wasm_open", "open_pages", "    if m[PAGES_MOST] > most { mark(m, PAGES_MOST, most); }\n", ""),
        ("wasm_open", "wasm_open", "seat_all", " || f >= m[FUNC_COUNT]", ""),
        ("frame", "wasm_run", "steps", "next + m[WIDEST] >= top", "next + m[WIDEST] > top"),
        ("store", "wasm_run", "steps", "at + 4 > size", "at + 3 > size"),
        ("entry", "wasm_run", "steps", "i >= m[TABLE_LEN]", "i > m[TABLE_LEN]"),
        ("grow", "wasm_run", "grow", "if from >= m[WIDEST] || to >= m[WIDEST] { return 0; }", ""),
    )
    def test_wasm_safety_faults(self, rows):
        plain = self.wasm_texts()
        for _, root, name, old, new in rows:
            file = "wasm" if f"fn {name}(" in plain["wasm"] else "wasm_run"
            changed = plain | {file: altered(plain[file], name, old, new)}
            few = root == "wasm_run"
            with self.subTest(name=name, new=new):
                self.refuse(self.wasm_part(root, plain, few), self.wasm_part(root, changed, few))

    @unproved
    def test_wasm_command(self):
        exe = self.work / "wasm"
        rooms = {"memory": 1 << 20}
        program.build(EXAMPLES / "wasm_tool.pel", "wasm", SYSTEM, exe, rooms)
        module = bytes.fromhex(
            "0061736d01000000010c0260027f7f0060027f7e017e020d0103656e76057772697465000003020101050301000107060102"
            "676f00010a1b011900200045047f41010541000b1a410041031000200120017e0b0b09010041000b0368690a"
        )
        file = self.work / "module.wasm"
        file.write_bytes(module)

        def run(*options):
            done = subprocess.run([exe, *options], capture_output=True)
            return done.returncode, done.stdout, done.stderr

        self.assertEqual(run(file, "go", "1", "-7"), (0, b"hi\n49\n", b""))
        self.assertEqual(run("--steps", "2", file, "go", "1", "7")[::2], (1, b"wasm: out of steps\n"))
        self.assertEqual(run("--pages", "0", file, "go", "1", "7")[::2], (2, b"wasm: not enough room\n"))
        self.assertEqual(run(file, "stop", "1", "7")[::2], (2, b"wasm: no such function\n"))
        self.assertEqual(run(file, "go", "4294967296", "7")[::2], (2, b"wasm: wrong arguments\n"))
        file.write_bytes(module[:-1])
        self.assertEqual(run(file, "go", "1", "7")[::2], (2, b"wasm: invalid module\n"))

    @unproved
    def test_column(self):
        path = EXAMPLES / "column_run.pel"
        source = self.session.choose(path.read_bytes(), "column_run", imports(path))
        self.assertEqual(source.count(b"PRUNED: usize = 8192;"), 1)
        source = source.replace(b"PRUNED: usize = 8192;", b"PRUNED: usize = 16;")
        for limit in (b"GUESSED: usize = 64;", b"LOOKS: usize = 8;"):
            self.assertEqual(source.count(limit), 1)
            source = source.replace(limit, limit.split(b"=")[0] + b"= 2;")
        exe = self.natives(CORE / "tests/column.c", {"column_run": source})
        subprocess.run([exe, "400"], check=True, timeout=300)

    @unproved
    def test_column_threads(self):
        system = "macos" if sys.platform == "darwin" else "linux"
        lead = "_" if system == "macos" else ""
        text = [".text\n", program.STUBS[system]]
        for file, name in (("column_run", "column_run"), ("column_threads", "column_threads")):
            path = EXAMPLES / f"{file}.pel"
            source = self.session.choose(path.read_bytes(), name, imports(path))
            if name == "column_threads":
                for limit in (b"FEWEST: usize = 65536;", b"ENOUGH: usize = 32768;", b"CACHED: usize = 1048576;", b"FITS: usize = 49152;"):
                    self.assertEqual(source.count(limit), 1)
                    source = source.replace(limit, limit.split(b"=")[0] + {b"CACHED": b"= 2000;", b"FITS": b"= 100;"}.get(limit.split(b":")[0], b"= 1;"))
            self.assertEqual(source.count(b"PRUNED: usize = 8192;"), 1)
            source = source.replace(b"PRUNED: usize = 8192;", b"PRUNED: usize = 16;")
            for limit in (b"GUESSED: usize = 64;", b"LOOKS: usize = 8;"):
                self.assertEqual(source.count(limit), 1)
                source = source.replace(limit, limit.split(b"=")[0] + b"= 2;")
            chosen, out = self.work / f"{name}.pel", self.work / name
            chosen.write_bytes(source)
            subprocess.run([BIN / "pel-core", self.mode, chosen, out], check=True)
            body = struct.iter_unpack("<I", (out / "body.bin").read_bytes())
            later = "    ldp x8, x9, [sp]\n    ldr x10, [sp, #16]\n" * (name == "column_threads")
            text += [
                f".p2align 4\n.globl {lead}{name}\n{lead}{name}:\n{later}    b 7f\n",
                program.ENTRY.replace("8:\n", "7:\n"),
                *(f".long {w:#x}\n" for (w,) in body),
            ]
        code, exe = self.work / "threads.s", self.work / "threads"
        code.write_text("".join(text))
        flags = ["-Wall", "-Wextra", "-Werror", "-O2", "-pthread", "-DTHREADS"]
        subprocess.run(["cc", *flags, CORE / "tests/column.c", code, "-o", exe], check=True)
        subprocess.run([exe, "150"], check=True, timeout=600)

    @unproved
    def test_crypto(self):
        sources = self.chosen(
            "chacha.chacha20", "chacha.chacha_seal", "chacha.chacha_open", "poly.poly1305"
        )
        exe = self.natives(CORE / "tests/chacha.c", sources)
        subprocess.run([exe], check=True, timeout=300)
        exe = self.natives(CORE / "tests/curve.c", self.chosen("curve.x25519"))
        subprocess.run([exe], check=True, timeout=300)
        names = ("multiply", "square", "scaled", "minus", "finish")
        text = (EXAMPLES / "curve.pel").read_bytes()
        for name in names:
            text, count = re.subn(rb"\n(?:inline )?fn (%s\()" % name.encode(), rb"\npub fn \1", text)
            self.assertEqual(count, 1)
        helpers = {name: self.session.choose(text, name) for name in names}
        exe = self.natives(CORE / "tests/limbs.c", helpers)
        subprocess.run([exe], check=True, timeout=300)
        subprocess.run([sys.executable, "-IB", CORE / "tests/crypto.py"], check=True, timeout=300)

    def test_signing(self):
        sources = self.chosen(
            "sha512.sha512",
            "hkdf.hmac_sha256",
            "hkdf.hkdf_expand",
            "ed25519.ed25519_public",
            "ed25519.ed25519_sign",
        )
        exe = self.natives(CORE / "tests/signing.c", sources)
        self.assertGreater(signing.compare(exe), 1500)

    def test_tls(self):
        parts = ("open", "accept", "receive", "send", "end", "made", "alerts")
        sources = self.chosen(*(f"tls.tls_{part}" for part in parts))
        exe = self.natives(CORE / "tests/tls.c", sources)
        with tempfile.TemporaryDirectory(dir=self.work) as work:
            tls.main(exe, Path(work))
        path = EXAMPLES / "tls.pel"
        text = path.read_bytes() + (CORE / "tests/rehearse.pel").read_bytes()
        source = self.session.choose(text, "rehearse", imports(path))
        tls.vectors(self.natives(CORE / "tests/rehearse.c", {"rehearse": source}))

    @unproved
    def test_pem(self):
        exe = self.natives(CORE / "tests/pem.c", self.chosen("pem.tls_identity"))
        subprocess.run([sys.executable, "-IB", CORE / "tests/pem.py", exe], check=True)

    def test_serve_tls(self):
        rooms = {"table": 1 << 29, "memory": 1 << 32, "area": 1 << 32}
        server = self.work / "serve"
        program.build(EXAMPLES / "serve.pel", "serve", SYSTEM, server, rooms)
        contained([sys.executable, "-IB", CORE / "tests/veiled.py", server], 900)

    def test_secrets(self):
        """No secret decides a branch, an address or the time of an instruction.

        Arm does not promise a fixed time for FMOV between the two kinds of registers. So a word enters a vector
        with a clear and an INS, which are two instructions on purpose.
        """
        stream = ("out", None, "secret", None, None, "text", None)
        seal = ("out", None, "secret", None, "extra", None, "text", None)
        parts = (0, "keys"), (320, "state"), (416, "heard"), (512, "made")
        state = ("state", *parts, (576, "buffer")), None
        writer = ("state", *parts, (576, "plain")), None
        fresh = ("fresh", (0, "random"), (32, "private")), None
        name = ("name", (0, "seed"), (32, "chain")), None
        io = ("out", None, "input", None)
        pairs = {f"tls.tls_{part}" for part in ("accept", "receive", "send", "end")}
        cases = (
            ("chacha.chacha20", stream, "secret text", 0),
            ("chacha.chacha_seal", seal, "secret text extra out", 0),
            ("chacha.chacha_open", seal, "secret text extra out", 1),
            ("poly.poly1305", ("tag", None, "key", None, "text", None), "key text", 0),
            ("curve.x25519", ("out", None, "secret", None, "point", None), "secret point", 1),
            ("hkdf.hmac_sha256", ("out", None, "key", None, "text", None), "key text", 0),
            ("hkdf.hkdf_expand", ("out", None, "key", None, "info", None), "key", 0),
            ("ed25519.ed25519_public", ("out", None, "seed", None), "seed", 0),
            ("ed25519.ed25519_sign", ("out", None, "seed", None, "text", None), "seed", 0),
            ("tls.tls_open", (*state, *fresh), "keys heard private", 0),
            ("tls.tls_accept", (*state, *io, *name), "keys heard seed", 3),
            ("tls.tls_receive", (*state, *io), "keys heard", 1),
            ("tls.tls_send", (*writer, "out", None, "text", None), "keys heard plain text", 0),
            ("tls.tls_end", (*state, "out", None), "keys heard", 0),
        )
        for name, words, hidden, branches in cases:
            with self.subTest(name=name):
                (source,) = self.chosen(name).values()
                results = 2 if name in pairs else 1
                found = leaks.Check(self.compiled(source), words, hidden.split(), results)
                self.assertEqual(found.left, set())
                self.assertEqual(len(found.branches), branches)
                self.assertEqual(found.places, set())
                self.assertLessEqual(found.given, {"out", "tag"})
                self.assertEqual(found.told(), {})
        head = b"fn leak(key: &[u8], t: &[u8]) -> usize requires key.len() > 3, t.len() > 255 "
        for body, branches, places, told in (
            (b"{ return key[1] as usize ^ t[2] as usize; }", 0, 0, {}),
            (b"{ if key[1] == 7 { return 1; } return 0; }", 1, 0, {}),
            (b"{ let k = key[1]; return t[k]; }", 0, 1, {}),
            (b"{ let k = key[1] + 1; return 1000 / k; }", 0, 0, {"udiv": 1}),
            (b"{ let r = choose(key[1] == 7, 3, 4); return r; }", 0, 0, {}),
            (b"{ let r = choose(key[1] == 7, 3, 4); return t[r]; }", 0, 1, {}),
        ):
            with self.subTest(body=body):
                found = leaks.Check(
                    self.compiled(head + body), ("key", None, "t", None), ("key",)
                )
                self.assertEqual((len(found.branches), len(found.places)), (branches, places))
                self.assertEqual(found.told(), told)
        head = (
            b"fn leak(key: &[u8], t: &mut [u8]) -> usize stack 128 "
            b"requires key.len() > 40, t.len() > 99 "
        )
        words = ("key", None, ("t", (0, "secret"), (64, "open")), None)
        for body, branches, given in (
            (b"{ if t[70] == 7 { return 1; } return 0; }", 0, set()),
            (b"{ if t[63] == 7 { return 1; } return 0; }", 1, set()),
            (b"{ t[70] = key[1]; return 0; }", 0, {"open"}),
            (b"{ t[7] = key[1]; return 0; }", 0, set()),
            (
                b"{ let mut a: [u8; 32]; let mut i = 0; while i < 32 { "
                b"a[i] = key[i]; i = i + 1; } if a[9] == 7 { return 1; } return 0; }",
                1,
                set(),
            ),
        ):
            with self.subTest(body=body):
                image = self.compiled(head + body)
                found = leaks.Check(image, words, ("key", "secret"))
                self.assertEqual((len(found.branches), found.given), (branches, given))

    def left(self, images, rows):
        target = "macos" if sys.platform == "darwin" else "linux"
        objects = []
        for symbol, image in images.items():
            made = subprocess.run(
                [BIN / "pel-receive", "--object", target, symbol],
                input=image, capture_output=True, check=True,
            )
            objects.append(self.work / f"left-{symbol}.o")
            objects[-1].write_bytes(made.stdout)
        table, exe = self.work / "left.h", self.work / "left"
        table.write_text("".join(f"X({', '.join(map(str, row))})\n" for row in rows))
        flags = ["-Wall", "-Wextra", "-Werror", "-O2", f'-DLIST="{table}"']
        subprocess.run(["cc", *flags, CORE / "tests/cleared.c", *objects, "-o", exe], check=True)
        told = subprocess.check_output([exe], text=True, timeout=60).splitlines()
        return {name: tuple(map(int, rest)) for name, *rest in map(str.split, told)}

    def test_cleared_functions(self):
        head = b"fn mix(out: &mut [u8], key: &[u8]) -> usize stack 128 cleared "
        body = b"""requires out.len() == 32, key.len() == 32 ensures result == 7 {
            let mut held: [u8; 32];
            for i in 0..32 { held[i] = key[31 - i]; }
            for i in 0..32 { out[i] = held[31 - i]; }
            return 7;
        }"""
        image = self.compiled(head + body)
        words = [w for (w,) in struct.iter_unpack("<I", image)]
        size = words.index(0xD65F03C0) + 1
        self.assertEqual(size, 51)
        images = {"mix": image, "mix_plain": self.compiled((head + body).replace(b" cleared", b""))}
        self.assertEqual(image[4 * size :], images["mix_plain"])
        for i in (*range(5, 42), 45, 47, 48):
            changed = [*words[:i], 0xD503201F, *words[i + 1 :]]
            images[f"mix_{i}"] = struct.pack(f"<{len(changed)}I", *changed)
        changed = [*words[:42], words[42] - (1 << 5), *words[43:]]
        images["mix_less"] = struct.pack(f"<{len(changed)}I", *changed)
        copied = self.compiled(head + body.replace(b"key[31 - i]", b"key[i]"))
        wide = [w for (w,) in struct.iter_unpack("<I", copied)]
        self.assertTrue(any(w & 0xFFE0FC00 == 0x3CE06800 for w in wide[size:]))
        images["copied"] = copied
        for k in (i for i, w in enumerate(wide[:size]) if w == 0x6E201C00):
            wide[k] = 0xD503201F
            images["copied_v0"] = struct.pack(f"<{len(wide)}I", *wide)
        self.assertIn("copied_v0", images)
        found = self.left(images, [(name, 128, 1, 32, 32, 7, 9) for name in images])
        self.assertEqual(found.pop("mix"), (0, 0, 0, 0))
        self.assertEqual(found.pop("copied"), (0, 0, 0, 0))
        for name, told in found.items():
            with self.subTest(name=name):
                self.assertNotEqual(told, (0, 0, 0, 0))
        for source, cause in (
            (b"fn f(a: usize) -> usize stack 48 cleared { return a; }", "multiple of 32"),
            (b"fn f(a: usize) -> usize with io stack 64 cleared { return a; }", "does not return"),
            (
                b"fn f(out: &mut [u8]) -> usize stack 64 cleared\n    releases out[0..out.len()]\n{ return 0; }",
                "cannot have 'releases'",
            ),
            (
                b"fn f(a: &[u8], b: &[u8], c: &[u8], d: &[u8], e: usize) -> usize"
                b" stack 64 cleared { return e; }",
                "at most eight argument words",
            ),
            (
                b"fn g(a: usize) -> usize stack 64 cleared { return a; }"
                b" pub fn f(a: usize) -> usize { return g(a); }",
                "only a public function can be cleared",
            ),
        ):
            with self.subTest(cause=cause), self.assertRaisesRegex(Rejected, cause):
                self.compiled(self.session.choose(source, "f") if b"pub" in source else source)

    def test_cleared_proofs(self):
        text = b"""fn body(out: &mut [u8], key: &[u8]) -> usize
            requires out.len() == 32, key.len() == 32 ensures result == 7 {
            let mut held: [u8; 32];
            for i in 0..32 { held[i] = key[i]; }
            for i in 0..32 { out[i] = held[31 - i]; }
            return 7;
        }
        const POWERS: [u8; 4] = [1, 2, 4, 8];
        pub fn mix(out: &mut [u8], key: &[u8]) -> usize stack 128 cleared
            requires out.len() == 32, key.len() == 32 ensures result == 7 {
            return body(out, key);
        }
        pub fn both(a: usize, b: usize) -> (usize, usize) stack 64 cleared
            requires a < 1000, b < 1000 ensures result.0 == a + b, result.1 == a {
            return (a + b, a);
        }
        pub fn thin(out: &mut [u8], a: u8, b: u32) -> u8 stack 32 cleared
            requires out.len() == 4 ensures result == a {
            out[0] = a;
            out[1] = b as u8;
            return a;
        }
        pub fn power(out: &mut [u8], k: usize) -> usize stack 96 cleared
            requires out.len() == 1, k < 4 ensures result == 5 {
            let mut held: [u8; 16];
            held[k] = POWERS[k];
            out[0] = held[k];
            return 5;
        }"""
        sources = {name: self.session.choose(text, name) for name in ("mix", "both", "thin", "power")}
        real = self.chosen("hkdf.hmac_sha256", "hkdf.hkdf_expand")
        for name, source in (*sources.items(), *real.items()):
            with self.subTest(name=name):
                self.session.check(source)

        def checked(name, file, old, new):
            folder = self.work / "claimed"
            shutil.rmtree(folder, ignore_errors=True)
            folder.mkdir()
            self.session.propose(sources[name], None, folder)
            path = folder / file
            before, line, after = path.read_text().partition(old)
            self.assertTrue(line)
            path.write_text(before + new + after)
            reference, _ = self.session.refer(folder)
            common = [*self.session.base, reference]
            self.session.certify(common, folder, lambda message: False, queue.SimpleQueue())

        claims = (
            ("both", "t 2 (r 31) 64;", "t 1 (r 31) 64;"),
            ("mix", "t 1 (r 31) 128;", "t 0 (r 31) 128;"),
            ("mix", "t 1 (r 31) 128;", "t 1 (r 31) 160;"),
            ("mix", "t 1 (r 31) 128;", "t 1 (r 31 + 16) 128;"),
        )
        for name, old, new in claims:
            old, new = f"cleared {old}", f"cleared {new}"
            checked(name, "reference.thy", old, old)
            with self.subTest(name=name, new=new), self.assertRaises(Rejected):
                checked(name, "reference.thy", old, new)
        (line,) = re.findall(r"(?m)^define wipe1 .*$", (CORE / "proof/wipe.thy").read_text())
        for old, new in (
            ("Movz 1 0", "Movz 2 0"),
            ("Movz 9 0", "Movz 10 0"),
            ("Veor 7 7 7", "Veor 6 6 6"),
            ("Veor 31 31 31", "Veor 31 31 30"),
            ("Movz 2 n", "Movz 2 1"),
            ("Spadd 3 0", "Spadd 3 16"),
            ("Subi 3 3 32", "Subi 3 3 48"),
            ("Wtwin 2 0 0 0 3 0", "Wtwin 2 0 0 1 3 0"),
            ("Cmp 2 2", "Cmp 2 1"),
        ):
            self.assertEqual(line.count(old), 1)
            with self.subTest(old=old), self.assertRaises(Rejected):
                checked("mix", "candidate.thy", line, line.replace(old, new))

    @unproved
    def test_regex_command(self):
        exe = self.work / "lines"
        program.build(EXAMPLES / "regex_tool.pel", "lines", SYSTEM, exe, {})
        text = b"one\ntwo\n\nthree 33" + b"\nfour" * 300000
        folder = self.work / "texts"
        folder.mkdir()
        (folder / "a").write_bytes(text)
        (folder / "b").write_bytes(b"to\n")

        def run(*options, text=text):
            done = subprocess.run(
                [exe, *options], input=text, capture_output=True, cwd=folder
            )
            return done.returncode, done.stdout

        self.assertEqual(run("t[a-z]"), (0, b"two\nthree 33\n"))
        self.assertEqual(run("-n", "^$|3$"), (0, b"3:\n4:three 33\n"))
        self.assertEqual(run("-c", "o"), (0, b"300002\n"))
        self.assertEqual(run("-vn", "our"), (0, b"1:one\n2:two\n3:\n4:three 33\n"))
        self.assertEqual(run("-ivc", "FOUR"), (0, b"4\n"))
        self.assertEqual(run("a", text=b"b"), (1, b""))
        self.assertEqual(run("-", text=b"")[0], 1)
        self.assertEqual(run("t.o?$", "a", "b"), (0, b"a:two\nb:to\n"))
        self.assertEqual(run("t.$", "b", "none"), (2, b"b:to\n"))
        self.assertEqual(run("(")[0], 2)
        self.assertEqual(run()[0], 2)

    @unproved
    def test_distinct(self):
        exe, tiny, inspect = (self.work / name for name in ("distinct", "tiny", "check_set"))
        source = EXAMPLES / "distinct.pel"
        rooms = {"line": (1 << 20) + 1, "slots": 65536, "keys": 1 << 21}
        program.build(source, "distinct", SYSTEM, exe, rooms)
        small = {"line": 32, "slots": 64, "keys": 96}
        program.build(source, "distinct", SYSTEM, tiny, small)
        for short in ({"slots": 56}, {"keys": 7}):
            with self.assertRaisesRegex(ValueError, "for these rooms"):
                program.build(source, "distinct", SYSTEM, self.work / "invalid", small | short)
        program.build(CORE / "tests/check_set.pel", "check_set", SYSTEM, inspect, {"input": 65536})
        contained([sys.executable, "-B", CORE / "tests/distinct.py", exe, tiny, inspect], 60)

    def test_packed_contracts(self):
        path = CORE / "lib/packed.pel"
        faults = {
            "packed_count": (
                ("packed_next", b"if size > data.len() - first", b"if size >= data.len() - first"),
                ("packed_count", b"if !ok { return (n, false); }", b"if !ok { return (n, true); }"),
            ),
            "packed_erase": (("packed_erase", b"if from > to", b"if from >= to"),),
            "packed_splice": (("packed_splice", b"buf.write_u32_le(from, value.len());", b"buf.write_u32_le(from, 0);"),),
        }
        for name, changes in faults.items():
            with self.subTest(name=name):
                source = self.session.choose(path.read_bytes(), name, imports(path))
                self.session.check(source)
                for place, plain, wrong in changes:
                    self.assertEqual(source.count(plain), 1)
                    self.refuse(source, source.replace(plain, wrong), place=place)

    def test_ordered_contracts(self):
        path = CORE / "lib/ordered.pel"
        faults = {
            "ordered_count": (b"return (count, true);", b"return (count, false);"),
            "ordered_remove": (b"return (size, ok);", b"return (used, ok);"),
            "ordered_put": (b"change = OrderedEdit::Added;", b"change = OrderedEdit::Changed;"),
        }
        for name, (plain, wrong) in faults.items():
            with self.subTest(name=name):
                source = self.session.choose(path.read_bytes(), name, imports(path))
                self.session.check(source)
                self.assertEqual(source.count(plain), 1)
                self.refuse(source, source.replace(plain, wrong), place=name)

    @unproved
    def test_packed_values(self):
        exe = self.work / "packed"
        program.build(CORE / "tests/packed_driver.pel", "packed_driver", SYSTEM, exe, {})
        contained([sys.executable, "-IB", CORE / "tests/packed.py", exe], 90)

    @unproved
    def test_packed_batches(self):
        exe = self.work / "packed_batch"
        rooms = {"buf": 262160, "edits": 262144, "work": 1310720}
        program.build(CORE / "tests/packed_batch_driver.pel", "packed_batch_driver", SYSTEM, exe, rooms)
        contained([sys.executable, "-IB", CORE / "tests/packed_batch.py", exe], 90)

    def test_byte_map_contracts(self):
        path = CORE / "lib/byte_map.pel"
        for name, plain, wrong in (
            ("map_room", b"slots = 8;", b"slots = 7;"),
            ("map_home", b"digest(key) % capacity", b"digest(key) % capacity + 1"),
            ("map_shift", b"home <= hole && home > at", b"home < hole && home > at"),
            ("map_key", b"return data[m[d + START] + 8", b"return data[m[d + START] + 7"),
        ):
            with self.subTest(name=name):
                source = self.session.choose(path.read_bytes(), name, imports(path))
                self.session.check(source)
                self.assertEqual(source.count(plain), 1)
                self.refuse(source, source.replace(plain, wrong), place=name)

    @unproved
    def test_byte_map(self):
        inspect = self.work / "check_map"
        program.build(CORE / "tests/check_map.pel", "check_map", SYSTEM, inspect, {"input": 1 << 19})
        contained([sys.executable, "-B", CORE / "tests/byte_map.py", inspect], 60)

    @unproved
    def test_tally(self):
        exe = self.work / "tally"
        program.build(EXAMPLES / "tally.pel", "tally", SYSTEM, exe, {})
        contained([sys.executable, "-B", CORE / "tests/tally.py", exe], 60)

    def test_byte_pool_contracts(self):
        path = CORE / "lib/byte_pool.pel"
        for name in ("block_live", "pool_init", "block_view", "slide_left"):
            with self.subTest(name=name):
                source = self.session.choose(path.read_bytes(), name, imports(path))
                self.session.check(source)
                if name == "block_live":
                    plain = b"return m[i + STAMP] == b.stamp;"
                    self.assertEqual(source.count(plain), 1)
                    self.refuse(source, source.replace(plain, plain.replace(b"==", b"!=")), place=name)

    @unproved
    def test_tail(self):
        inspect, exe, tiny = (self.work / name for name in ("check_pool", "tail", "tiny"))
        program.build(CORE / "tests/check_pool.pel", "check_pool", SYSTEM, inspect, {})
        contained([sys.executable, "-B", CORE / "tests/byte_pool.py", inspect], 60)
        source = EXAMPLES / "tail.pel"
        rooms = {"line": 1 << 20, "data": 1 << 21, "meta": 41040, "order": 16384}
        program.build(source, "tail", SYSTEM, exe, rooms)
        small = {"line": 64, "data": 64, "meta": 480, "order": 160}
        program.build(source, "tail", SYSTEM, tiny, small)
        contained([sys.executable, "-B", CORE / "tests/tail.py", exe, tiny], 60)

    @unproved
    def test_column_command(self):
        exe = self.work / "column"
        rooms = {"cells": 1 << 23, "area": 1 << 24}
        program.build(EXAMPLES / "column_tool.pel", "column", SYSTEM, exe, rooms)
        files = self.work / "tables"
        files.mkdir()
        for name in ("column.py", "tables.py"):
            contained([sys.executable, "-B", CORE / "tests" / name, exe, files], 600)

    def refuse_all(self, source, changes):
        for old, new, place in changes:
            with self.subTest(wrong=old.decode()):
                self.assertEqual(source.count(old), 1)
                self.refuse(source, source.replace(old, new), place=place)

    def test_column_tables(self):
        path = EXAMPLES / "column_load.pel"
        source = self.session.choose(path.read_bytes(), "build_table", imports(path))
        changes = (
            (b"if row == rows { return (Load::Fields, row); }", b"", "fill_table"),
            (b"if next == ONES { return (Load::Fields, row); }", b"", "fill_table"),
            (b"if to > area.len() - (b - a) { return false; }", b"", "put_field"),
            (b"at + size + map + 8 > high", b"at + size + map > high + 8", "place_one"),
            (b"if cells[k + BYTES] > WORD { return ONES; }", b"", "place_one"),
            (b"if a + 1 < b {", b"if a < b {", "put_field"),
        )
        self.refuse_all(source, changes)

    def test_column_script(self):
        path = EXAMPLES / "column_tool.pel"
        source = self.session.choose(path.read_bytes(), "read_script", imports(path))
        changes = (
            (b"made >= MOST_STEPS", b"made > MOST_STEPS", "step_line"),
            (b"count >= MOST_COLUMNS", b"count > MOST_COLUMNS", "column_line"),
            (b"made >= MOST_SHAPES", b"made > MOST_SHAPES", "print_line"),
            (b" && name <= s.len() - n {", b" {", "find_name"),
            (b"if path > area.len() - size {", b"if path > area.len() {", "load_one"),
            (b"if stop == ONES { return ONES; }", b"", "put_part"),
        )
        self.refuse_all(source, changes)

    def test_column_print(self):
        path = EXAMPLES / "column_print.pel"
        source = self.session.choose(path.read_bytes(), "print_rows", imports(path))
        changes = (
            (b"if cells.len() - width <= at { return ONES; }", b"", "print_rows"),
            (b"if width > MOST_WIDTH { return ONES; }", b"", "print_rows"),
            (b"if (x >> 24) + (x & 16777215) > base { return ONES; }", b"", "put_field"),
            (b"if form & 255 == S_WIDE && last {", b"if last && form == S_WIDE {", "form_of"),
            (b"if n > SHORT { n = SHORT; }", b"", "put_parts"),
            (b"if o == ONES { return ONES; }\n    }\n    return o;", b"}\n    return o;", "put_parts"),
        )
        self.refuse_all(source, changes)

    @unproved
    def test_lz4(self):
        source = (EXAMPLES / "lz4.pel").read_bytes()
        exe = self.natives(CORE / "tests/lz4.c", {"lz4_block": source})
        subprocess.run([exe], check=True, timeout=300)
        for name in ("lz4_pack", "lz4_best"):
            path = EXAMPLES / f"{name}.pel"
            text = self.session.choose(path.read_bytes(), name, imports(path))
            exe = self.natives(CORE / f"tests/{name}.c", {name: text})
            subprocess.run([exe], check=True, timeout=600)
        exe = self.natives(CORE / "tests/lz4_frame.c", self.lz4_readers())
        subprocess.run([exe], check=True, timeout=300)

    def lz4_readers(self):
        files = {
            "xxh32": "xxhash",
            "lz4_block": "lz4",
            "lz4_open": "lz4_frame",
            "lz4_drop": "lz4_frame",
            "lz4_read": "lz4_frame",
        }
        paths = {name: EXAMPLES / f"{file}.pel" for name, file in files.items()}
        return {
            name: self.session.choose(path.read_bytes(), name, imports(path))
            for name, path in paths.items()
        }

    def test_lz4_readers(self):
        sources = self.lz4_readers()
        clients = {name: {} for name in sources}
        exe = self.link(CORE / "tests/lz4_frame.c", "lz4", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=300)

    def test_lz4_readers_faults(self):
        sources = self.lz4_readers()
        faults = {
            "lz4_block": (
                (b" || o + run > full {", b" {"),
                (
                    b"copy(out[o..o + run], src[from..from + run]);",
                    b"copy(out[o..o + run + 1], src[from..from + run + 1]);",
                ),
                (
                    b"out.write_u64_le(k, out.read_u64_le(k - far));",
                    b"out.write_u64_le(k, out.read_u64_le(k - far - 1));",
                ),
                (b"back == 0 || back > o {", b"back == 0 || back > o + 1 {"),
            ),
            "lz4_read": ((b"    t[REST] = 0;\n", b""),),
            "lz4_drop": ((b"    t[HASHED] = first;\n", b""),),
        }
        for name, changes in faults.items():
            source = sources[name]
            for old, new in changes:
                self.assertIn(old, source)
                with self.subTest(name=name, new=new):
                    self.refuse(source, source.replace(old, new), "cannot prove")

    def zstd_readers(self):
        path = EXAMPLES / "zstd_frame.pel"
        names = ("open", "book", "read", "drop", "decompress")
        return {
            f"zstd_{n}": self.session.choose(path.read_bytes(), f"zstd_{n}", imports(path))
            for n in names
        }

    def test_zstd_readers(self):
        sources = self.zstd_readers()
        clients = {name: {} for name in sources}
        exe = self.link(CORE / "tests/zstd.c", "zstd", clients, sources=sources)
        frames = sorted((CORE / "tests/zstd").glob("*.zst"))
        self.assertEqual(len(frames), 8)
        subprocess.run([exe, *frames], check=True, timeout=300)

    @parts(
        ("tree", "open", "zstd_open", "        t[BOOK_TREE + k] = 0;\n", ""),
        ("hashed", "drop", "zstd_drop", "hashed < from, from,", "hashed < shift, shift,"),
        ("weights", "book", "lengths", "        if used > s.len() { return (0, 0); }\n", ""),
        ("room", "book", "plant", "            if end > TREE_OWN + 2048 { return 0; }\n", ""),
        ("input", "read", "part", "    if s.len() < used { return wait_for(t, used); }\n", ""),
        ("bits", "read", "letters", "            if bits > p - floor { return false; }\n", ""),
        ("literals", "read", "dash", " || l + run > n {", " {"),
        ("window", "read", "dash", "if a > at - low || a == 0", "if a == 0"),
    )
    def test_zstd_readers_faults(self, rows):
        sources = self.zstd_readers()
        for label, entry, name, old, new in rows:
            source = sources[f"zstd_{entry}"]
            changed = altered(source.decode(), name, old, new)
            with self.subTest(label=label):
                self.refuse(source, changed.encode(), "cannot prove", place=name)

    def test_zstd(self):
        sources = self.zstd_readers()
        book = sources.pop("zstd_book")
        exe = self.natives(CORE / "tests/zstd.c", sources)
        frames = sorted((CORE / "tests/zstd").glob("*.zst"))
        self.assertEqual(len(frames), 8)
        subprocess.run([exe, *frames], check=True, timeout=300)
        tool = installed("zstd")
        root = Path(tool).resolve().parents[1] if tool else None
        if not tool or not (root / "include/zstd.h").exists():
            return
        flags = [f"-I{root}/include", f"-L{root}/lib", "-Wno-parentheses", "-lzstd"]
        if sys.platform != "darwin":
            flags.insert(0, "-Wl,--no-as-needed")
        exe = self.natives(
            CORE / "tests/zstd_peer.c", {**sources, "zstd_book": book}, flags=flags
        )
        rounds, seeds = (int(x) for x in os.environ.get("PEL_ZSTD", "60,2").split(","))
        runs = [subprocess.Popen([exe, str(rounds), str(seed), "20"]) for seed in range(seeds)]
        self.assertEqual([run.wait() for run in runs], [0] * seeds)

    def test_zstd_command(self):
        exe = self.work / "unzstd"
        rooms = {"area": 1 << 29}
        program.build(EXAMPLES / "zstd_tool.pel", "unzstd", SYSTEM, exe, rooms)

        def run(*given, text=b""):
            done = subprocess.run([exe, *given], input=text, capture_output=True)
            return done.returncode, done.stdout

        frame = bytes.fromhex("28b52ffd0000") + bytes([5 << 3 | 1, 0, 0]) + b"hello"
        self.assertEqual(run(text=frame * 2), (0, b"hellohello"))
        self.assertEqual(run(text=frame[:-1])[0], 1)
        self.assertEqual(run(text=b"hello")[0], 1)
        self.assertEqual(run("-x")[0], 2)
        if installed("zstd"):
            test = [sys.executable, "-IB", CORE / "tests/zstd.py", exe]
            contained(test, 600)

    def test_lz4_helpers(self):
        source = (EXAMPLES / "lz4.pel").read_bytes()
        helpers = {
            "lz4": ("extend", "copy", "slide", "spread"),
            "lz4_pack": ("clear",),
            "lz4_frame": ("moved",),
        }
        for file, names in helpers.items():
            path = EXAMPLES / f"{file}.pel"
            text = path.read_bytes()
            for name in names:
                with self.subTest(name=name):
                    head = f"\nfn {name}(".encode()
                    self.assertEqual(text.count(head), 1)
                    public = text.replace(head, head.replace(b"fn", b"pub fn"))
                    chosen = self.session.choose(public, name, imports(path))
                    self.assertTrue(self.session.check(chosen)["OK"])
        broken = source.replace(b"\nfn slide(", b"\npub fn slide(").replace(
            b"while end - k >= 32 && back >= 32", b"while end - k >= 32"
        )
        with self.assertRaises(Rejected):
            self.session.check(self.session.choose(broken, "slide"))

    def test_btree(self):
        out = self.work / "btree"

        def run(*changes):
            exe = btree_build.build(out, changes, BIN / "pel-core")
            return subprocess.run([exe, "10"], capture_output=True, timeout=300)

        found = run()
        self.assertEqual(found.returncode, 0, found.stderr)
        for seed, part in (("2000021", "3"), ("8200018", "4")):
            known = [out / "btree", "1", seed, part]
            self.assertEqual(subprocess.run(known, timeout=300).returncode, 0)
        for old, new in (
            ("oldest_reader(t) >= store.held_txn", "store.held_txn < LOW32"),
            ("    let next = 1 - store.record;", "    let next = store.record;"),
        ):
            with self.subTest(old=old):
                self.assertNotEqual(run((old, new)).returncode, 0)

    @unproved
    def test_btree_command(self):
        exe = self.work / "btree-command"
        rooms = {"state": 1 << 23, "area": 1 << 25, "room": 1 << 27}
        program.build(EXAMPLES / "btree_tool.pel", "btree", SYSTEM, exe, rooms)
        for name in ("btree", "btree_archive"):
            test = [sys.executable, "-IB", CORE / f"tests/{name}.py", exe]
            contained(test, 600)

    @unproved
    def test_tcp_service(self):
        exe = self.work / "echo"
        rooms = {"t": 16384, "input": 1 << 26, "output": 1 << 26}
        program.build(CORE / "tests/tcp_echo.pel", "echo_service", SYSTEM, exe, rooms)
        contained([sys.executable, "-IB", CORE / "tests/tcp_service.py", exe], 120)

    @unproved
    def test_disk_server(self):
        tree, data, live, server = (self.work / n for n in ("tree", "data", "live", "server"))
        rooms = {"state": 1 << 23, "area": 1 << 25, "room": 1 << 27}
        program.build(EXAMPLES / "btree_tool.pel", "btree", SYSTEM, tree, rooms)
        rooms = {"state": 1 << 14, "area": 196 * 4096, "input": 1 << 18, "buf": 1 << 17}
        program.build(CORE / "tests/timed_cases.pel", "timed_cases", SYSTEM, data, rooms)
        program.build(EXAMPLES / "live_archive.pel", "live_archive", SYSTEM, live, {})
        program.build(EXAMPLES / "disk_server.pel", "disk_server", SYSTEM, server, {})
        contained([sys.executable, "-IB", CORE / "tests/timed_store.py", data, tree], 120)
        contained([sys.executable, "-IB", CORE / "tests/live_archive.py", live, tree, data], 120)
        contained([sys.executable, "-IB", CORE / "tests/disk_server.py", server, tree, live], 180)
        if self.mode == "compile" and SYSTEM == "macos" and platform.machine() == "arm64":
            contained([sys.executable, "-IB", CORE / "tests/disk_interrupt.py", server, BIN / "pel-core"], 90)

    @unproved
    def test_tree_diff(self):
        tree, diff = self.work / "btree", self.work / "tree_diff"
        rooms = {"state": 1 << 23, "area": 1 << 25, "room": 1 << 27}
        program.build(EXAMPLES / "btree_tool.pel", "btree", SYSTEM, tree, rooms)
        rooms = {"state": 1 << 18, "area": 1 << 21, "room": 1 << 20, "out": 1 << 15}
        program.build(EXAMPLES / "tree_diff.pel", "tree_diff", SYSTEM, diff, rooms)
        contained([sys.executable, "-IB", CORE / "tests/tree_diff.py", diff, tree], 120)

    @unproved
    def test_lz4_command(self):
        exe = self.work / "lz4"
        rooms = {"area": 1 << 25}
        program.build(EXAMPLES / "lz4_tool.pel", "lz4", SYSTEM, exe, rooms)

        def run(text, *options):
            done = subprocess.run([exe, *options], input=text, capture_output=True)
            return done.returncode, done.stdout

        header = bytes.fromhex("04224d1860408205000080")
        self.assertEqual(run(header + b"hello" + bytes(4), "-d"), (0, b"hello"))
        self.assertEqual(run(header + b"hello", "-d")[0], 1)
        self.assertEqual(run(b"", "-x")[0], 2)
        for text in (b"", b"hello", b"hello " * 50000, os.urandom(70000)):
            for options in ((), ("-B4", "-BD", "-BX"), ("--no-frame-crc",)):
                status, made = run(text, *options)
                self.assertEqual(status, 0)
                self.assertEqual(run(made, "-d"), (0, text))
        if installed("lz4"):
            test = [sys.executable, "-IB", CORE / "tests/lz4.py", exe]
            contained(test, 600)

    @unproved
    def test_backup_stream(self):
        tree, lz4 = self.work / "btree", self.work / "lz4"
        rooms = {"state": 1 << 23, "area": 1 << 25, "room": 1 << 27}
        program.build(EXAMPLES / "btree_tool.pel", "btree", SYSTEM, tree, rooms)
        program.build(EXAMPLES / "lz4_tool.pel", "lz4", SYSTEM, lz4, {"area": 1 << 25})
        compare = self.work / "cmp"
        program.build(EXAMPLES / "cmp.pel", "cmp", SYSTEM, compare, {})
        test = [sys.executable, "-IB", CORE / "tests/backup_stream.py", tree, lz4, compare]
        contained(test, 120)

    def reader(self):
        names = (*self.rounding, "value", "nesting", "integer", "spelling")
        names += ("events", "refusals", "reader", "dotted", "rounds", "reading")
        return tuple(map(example, names))

    def test_nearest_double(self):
        entry = b"""
pub fn part(w: u64, scale: usize, bias: usize) -> u64
    requires scale <= 4 * BIAS, bias <= BIAS
    ensures rounded_to(w * power(10, scale), power(10, bias), result)
{
    return scaled(w, scale, bias);
}
"""
        files = {name: example(name) for name in self.rounding}
        files["double"] += entry

        def chosen(**changed):
            top, *used = {**files, **changed}.values()
            return self.session.choose(top, "part", tuple(used))

        plain = chosen()
        self.accept(plain)
        wrong = (
            (b"+ (bits + (bits >> 1 & 1) >> 1)", b"+ (bits + 1 >> 1)"),
            (b"if low == 0 && row >= 338", b"if low == 1 && row >= 338"),
            (b"&& row <= 365 {", b"&& row <= 364 {"),
            (b"if high & 511 == 511 {", b"if high & 511 == 510 {"),
            (b"let down = lead + 52 - scale;", b"let down = lead + 53 - scale;"),
            (b"if place >= 2046 {", b"if place >= 2047 {"),
            (b"if down >= 64 {", b"if down >= 53 {"),
            (b"return INFINITE;", b"return 0;"),
            (b"a.mul_high(b), a.wrapping_mul(b)", b"a.mul_high(b), a"),
        )
        text = files["double"]
        for old, new in wrong:
            self.assertEqual(text.count(old), 1 + (old == b"return INFINITE;"))
            with self.subTest(new=new):
                self.refuse(plain, chosen(double=text.replace(old, new, 1)))
        table = files["powers"]
        for old in (b"17218479456385750618,", b"14757395258967641293,"):
            self.assertEqual(table.count(old), 1)
            row = b"%d," % (int(old[:-1]) - 1)
            with self.subTest(row=row), self.assertRaisesRegex(Rejected, UNPROVED):
                self.session.check(chosen(powers=table.replace(old, row)))

    def test_exact_double(self):
        files = {name: example(name) for name in self.rounding}
        entries = {
            "wholly": b"""
pub fn part(big: &mut [u64], s: &[u8], from: usize, end: usize) -> usize
    requires 96 <= big.len(), from <= end, end <= s.len()
{
    let (n, skip) = wholly(big, s, from, end);
    return n;
}
""",
            "exceeds": b"""
pub fn part(a: &mut [u64], n: usize, b: &mut [u64], e: usize, bits: u64) -> usize
{
    if n < n { return exceeds(a, n, b, e, bits); }
    return 0;
}
""",
            "precise": b"""
pub fn part(big: &mut [u64], s: &[u8], from: usize, end: usize) -> u64
    requires from <= end, end <= s.len(), 192 <= big.len(), s.len() < FAR
    ensures rounded_to(digits_value(s, from, figures_end(s, from, end)) * power(10, tens_above(s, from, end)), power(10, tens_below(s, from, end)), result)
{
    return precise(big, s, from, end);
}
""",
        }

        def chosen(entry, **changed):
            now = {**files, **changed}
            if entry == "wholly":
                top = now["limbs"]
                used = [now[name] for name in ("halfway", "powers", "scan")]
            else:
                top, *used = now.values()
            return self.session.choose(top + entries[entry], "part", tuple(used))

        plain = {entry: chosen(entry) for entry in entries}
        wrong = (
            ("wholly", "limbs", b"carry = x >> 32;", b"carry = x >> 31;"),
            ("wholly", "limbs", b"big[len] = carry;", b"big[len] = 0;"),
            ("wholly", "limbs", b"if taken >= 770 {", b"if taken >= 700 {"),
            ("wholly", "limbs", b"{ rest = 1; }", b"{ rest = 0; }"),
            ("exceeds", "limbs", b"left = left - 13;", b"left = left - 12;"),
            ("exceeds", "limbs", b"if n < m {", b"if n < m + 1 {"),
            ("exceeds", "limbs", b"if a[k] < b[k] {", b"if a[k] <= b[k] {"),
            ("exceeds", "double", b"exponent + 1076;", b"exponent + 1075;"),
            ("exceeds", "double", b"m = m + HIDDEN;", b"m = m + 1;"),
            ("precise", "double", b"if e < 2 * FAR {", b"if e < FAR {"),
            ("precise", "double", b"{ sticky = 1; }", b"{ sticky = 0; }"),
            ("precise", "double", b"&& low & 1 == 0 {", b"&& low & 1 == 1 {"),
            ("precise", "double", b"scaled(w + 1, base", b"scaled(w, base"),
        )
        for entry, name, old, new in wrong:
            text = files[name]
            self.assertEqual(text.count(old), 1)
            with self.subTest(new=new):
                changed = chosen(entry, **{name: text.replace(old, new)})
                self.refuse(plain[entry], changed)

    def test_nearest_text(self):
        used = tuple(map(example, (*self.rounding, "reading", "value")))
        head = b"""use double;
use reading;
use value;

"""
        ends = b"""    ensures result < INFINITE ==> nearest_double(s, p, z, result) == true,
        result >= INFINITE ==> huge(s, p) == true
"""
        text = b"""pub fn part(big: &mut [u64], s: &[u8], p: usize, a: usize, z: usize) -> u64
    requires 192 <= big.len(), s.len() < FAR, p < z, z <= s.len(),
        a == p && s[p] != 45 || a == p + 1 && s[p] == 45, s[p] == 45 || digit(s[p]),
        state(s, p + 1) == begin(state(s, p) / 128, s[p]), mode(s, z) != EXP,
        extent(s, p, z) == z, extent(s, p, s.len()) == z
%s{
    let bits = precise(big, s, a, z);
    text_nearest(s, p, a, z, bits);
    return bits;
}
"""
        row = b"""pub fn part(s: &[u8], p: usize, z: usize, w: u64, x: usize, b: usize) -> u64
    requires x <= 4 * BIAS, b <= BIAS, extent(s, p, s.len()) == z,
        w == decimal(s, p, mark(s, p, z)), x + below(s, p, z) == b + above(s, p, z)
%s{
    let bits = scaled(w, x, b);
    row_nearest(s, p, z, w, x, b, bits);
    return bits;
}
"""
        size = row.replace(b"row_nearest", b"size_nearest").replace(
            b"x + below(s, p, z) == b + above(s, p, z)",
            b"""w <= 10000000000000000000,
        x + below(s, p, z) == b + above(s, p, z)
            || above(s, p, z) >= below(s, p, z) + 309 && x >= b + 309
            || x + 400 <= b && above(s, p, z) + 400 <= below(s, p, z)""",
        )
        plain = [
            self.session.choose(head + body % ends, "part", used)
            for body in (text, row, size)
        ]
        chosen = set(re.findall(rb"\nlemma (\w+)", b"\n".join(plain)))
        lemmas = set(re.findall(rb"\nlemma (\w+)", example("reading")))
        self.assertEqual(lemmas - chosen, set())
        for k, old, new in (
            (0, b"precise(big, s, a, z)", b"precise(big, s, p, z)"),
            (0, b"return bits;\n}\n", b"return bits ^ 1;\n}\n"),
            (1, b"scaled(w, x, b)", b"scaled(w, b, b)"),
            (2, b"scaled(w, x, b)", b"scaled(w / 2, x, b)"),
        ):
            head, tail = plain[k].rsplit(b"\nfn part(", 1)
            self.assertEqual(tail.count(old), 1)
            changed = head + b"\nfn part(" + tail.replace(old, new)
            with self.subTest(new=new):
                self.refuse(plain[k], changed)

    @unproved
    def test_json_document(self):
        source = self.session.choose(
            example("document"), "json_read", self.reader()
        )
        deep = b"[" * 50000
        texts = (deep + b"]" * 50000, deep)
        halves = document.halves()
        host = CORE / "tests/document.c"
        exe = self.natives(host, {"json_read": source})
        found = document.compare(exe, document.documents())
        self.assertGreater(min(found[:3]), 100)
        self.assertEqual(found[document.FULL], 0)
        self.assertEqual(document.compare(exe, halves)[0], len(halves))
        (code, _, shape), (refused, _, _) = document.answers(exe, texts)
        self.assertEqual((code, len(shape)), (document.OK, 50000))
        self.assertNotEqual(refused, document.OK)

    def test_bytes_of_a_word(self):
        ascii = """fn ascii(s: &[u8], i: usize) -> bool
    requires i + 8 <= s.len(), s.len() < 1152921504606846976
    ensures result == true ==> s[i] < 128 && s[i + 7] < 128
{
    return s.read_u64_le(i) & 9259542123273814144 == 0;
}
"""
        absent = """fn absent(s: &[u8], i: usize) -> bool
    requires i + 4 <= s.len(), s.len() < 1152921504606846976
    ensures result == true ==> s[i] != 44 && s[i + 3] != 44
{
    let x = s.read_u32_le(i);
    let y = (x & 2139062143 ^ 741092396).wrapping_add(2139062143);
    return (y | x) & 2155905152 == 2155905152;
}
"""
        fields = """fn fields(a: usize, b: usize, c: usize) -> usize
    requires a < 65536, b < 4096, c < 256
    ensures result == a + 4294967296 * c
{
    return a + 65536 * b + 4294967296 * c & 1095216726015;
}
"""
        for source in (ascii, absent, fields):
            self.assertTrue(self.session.check(source.encode())["OK"])
        changed = (
            (ascii, "9259542123273814144", "9259542123273814016"),
            (ascii, "s[i] < 128", "s[i] < 127"),
            (absent, "741092396", "741092397"),
            (fields, "1095216726015", "1099511562239"),
        )
        for source, old, new in changed:
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new).encode())

    def test_json_spelling(self):
        used = (example("value"), example("halfway"))
        source = self.session.choose(example("spelling"), "spelling", used)
        self.assertTrue(self.session.check(source)["OK"])
        changed = (
            ("lead == 224 && s[i + 1] < 160", "lead == 224 && s[i + 1] < 159"),
            ("128 + (third & 63)", "128 + (third & 31)"),
            ("if c == b't' { return 9; }", "if c == b't' { return 8; }"),
            ("if c < 194 {", "if c < 195 {"),
            ("if x >= 56320 {", "if x >= 56319 {"),
        )
        head, tail = source.decode().split("\nfn plain(")
        for old, new in changed:
            self.assertIn(old, tail)
            text = head + "\nfn plain(" + tail.replace(old, new)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(text.encode())

    def test_json_refusals(self):
        names = ("value", "halfway", "nesting", "spelling", "events")
        source = self.session.choose(
            example("refusals"), "refusals", tuple(map(example, names))
        )
        lemmas = [
            set(re.findall(rb"\nlemma (\w+)", x)) for x in (example("refusals"), source)
        ]
        self.assertLessEqual(lemmas[0], lemmas[1])
        self.assertTrue(self.session.check(source)["OK"])
        for old, new in (
            (b"n, up) == true, stops(s, i) == true, i <", b"n, up) == true, i <"),
            (b"s[i] != 125 || n != up + 2", b"s[i] != 125 || n > up"),
            (b"room <= 198", b"room <= 199"),
        ):
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_bit_counts_in_preconditions(self):
        source = b"""fn free(mask: usize, occupied: usize) -> usize
    requires occupied.trailing_zeros() <= 64, occupied.leading_zeros() <= 64
    ensures result == (occupied ^ mask).trailing_zeros()
{
    return (occupied ^ mask).trailing_zeros();
}
"""
        self.assertTrue(self.session.check(source)["OK"])
        for count in [b"trailing_zeros()", b"leading_zeros()"]:
            with self.subTest(count=count), self.assertRaises(Rejected):
                self.session.check(source.replace(count + b" <= 64", count + b" > 64"))

    def test_trailing_zeros(self):
        source = """fn below(x: usize) -> usize
    ensures result <= 8, result > 0 ==> x % 256 == 0, result > 1 ==> x % 65536 == 0,
        result == 8 ==> x / 72057594037927936 == 0
{
    return x.trailing_zeros() >> 3;
}
"""
        self.assertTrue(self.session.check(source.encode())["OK"])
        for old, new in ((">> 3", ">> 2"), ("x % 65536", "x % 131072")):
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new).encode())

    def test_leading_zeros(self):
        source = b"""spec fn power(b: usize, n: usize) -> usize {
    if n == 0 { 1 } else { power(b, n - 1) * b }
}

lemma two(k: usize)
    ensures k < 64 ==> 1 << k == power(2, k)
{
    induction k;
}

fn unit(k: usize) -> usize
    requires k < 64
    ensures result == power(2, k)
{
    two(k);
    return 1 << k;
}

fn raised(w: u64) -> u64
    requires w > 0
    ensures result >= 9223372036854775808
{
    return w << w.leading_zeros();
}

pub fn part(w: u64, k: usize) -> usize
{
    if w == 0 || k >= 64 { return 0; }
    return raised(w) | unit(k);
}
"""
        source = self.session.choose(source, "part")
        for old, new in (
            (b"return 1 << k;", b"return 2 << k;"),
            (b"return 1 << k;", b"return k << 1;"),
            (b"return w << w.leading_zeros();", b"return w << w.leading_zeros() >> 1;"),
            (b"return w << w.leading_zeros();", b"return w << w.trailing_zeros();"),
        ):
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new))

    def test_known_factor(self):
        source = """fn scale(x: usize, k: usize) -> usize
    requires x < 65536, k <= 8
    ensures k == 3 ==> result == x * 8
{
    if k != 3 { return 0; }
    return x << k;
}
"""
        self.assertTrue(self.session.check(source.encode())["OK"])
        with self.assertRaises(Rejected):
            self.session.check(source.replace("x * 8", "x * 4").encode())

    def test_json_meaning(self):
        source = self.session.choose(
            example("document"), "json_read", self.reader()
        )
        exe = self.natives(CORE / "tests/document.c", {"json_read": source})
        rules = meaning.load((example("halfway") + b"\n" + example("value")).decode())
        claim = b"""use value;

pub fn claim(tape: &[u64], out: &[u8], s: &[u8], place: usize) -> usize
    requires place < s.len()
    ensures result == place,
        represents(tape, out, s, place) == true ==> valid(s) == true,
        too_large(s, place) == true ==> starts(s, place) == true,
        too_short(tape, s) == true && valid(s) == true ==> tape.len() < s.len() + 200
{
    return place;
}
"""
        used = (example("value"), example("halfway"))
        self.assertTrue(
            self.session.check(self.session.choose(claim, "claim", used))["OK"]
        )
        edges = [
            b'{"a":[1,-2,3.5],"b":{}}',
            b'"a\\u00e9\\ud83d\\ude00b"',
            b'"\\ud800"',
            b'"\xed\xa0\x80"',
            b'{"a":1,"a":2}',
            b"-0",
            b"-0.0",
            b"1e400",
            b"1" + b"0" * 320 + b"e-1-5",
            b"5e-324",
            b"18446744073709551615",
            b"18446744073709551616",
            b"-9223372036854775808",
            b"-9223372036854775809",
            b"-1e-400",
            b"1.7976931348623159e308",
            b"9007199254740993.0",
            b"2.4703282292062327e-324",
            b"2.4703282292062328e-324",
        ]
        short = [t for t in document.documents() if len(t) < 200][:1500]
        halves = [t for t in document.halves() if len(t) < 400][:300]
        texts = edges + short + halves
        found = zip(texts, document.tapes(exe, texts))
        depth = sys.getrecursionlimit()
        sys.setrecursionlimit(20000)
        self.addCleanup(sys.setrecursionlimit, depth)
        self.assertGreater(meaning.survey(rules, found), 5000)

    def test_json_answers(self):
        source = self.session.choose(
            example("document"), "json_read", self.reader()
        )
        exe = self.natives(CORE / "tests/document.c", {"json_read": source})
        rules = meaning.load((example("halfway") + b"\n" + example("value")).decode())
        pattern = r"^\| `([^`]+)` \| `text\.len\(\) \+ (\d+)` \| `(\w+)` \| (\d+) \|"
        rows = re.findall(pattern, (ROOT / "docs/programs/json.md").read_text(), re.M)
        names = ["Ok", "Invalid", "Range", "Full"]
        self.assertEqual([row[2] for row in rows], names)
        for text, spare, name, place in rows:
            with self.subTest(text=text):
                text, spare = text.encode(), int(spare)
                ((code, *rest),) = document.tapes(exe, [text], spare=spare)
                self.assertEqual((names[code], rest[0]), (name, int(place)))
                self.assertTrue(meaning.check(rules, text, code, *rest, spare=spare))

    def test_json_document_proof(self):
        source = self.session.choose(
            example("document"), "json_read", self.reader()
        )
        chosen = set(re.findall(rb"\nlemma (\w+)", source))
        names = ("nesting", "integer", "events", "refusals", "reader", "dotted")
        for name in (*names, "rounds", "reading"):
            lemmas = set(re.findall(rb"\nlemma (\w+)", example(name)))
            self.assertLessEqual(lemmas, chosen, name)
        self.accept(source)

    @parts(
        ("word", "plain_values", b"tape[n + 1] = w;", b"tape[n + 1] = tape[n - 1];"),
        ("place", "plain_values", b"                    n = n + 2;", b""),
        ("copy", "decode", b"out[o] = f;", b"out[o] = f ^ 1;"),
        ("end", "plain_values", b"if s.len() - i < 4 {", b"if s.len() - i < 5 {"),
        (
            "room",
            "plain_values",
            b"if n + ROOM > tape.len()",
            b"if n + ROOM + 8 > tape.len()",
        ),
        ("sign", "plain_values", b"tape[n + 1] = bits + minus;", b"tape[n + 1] = bits;"),
        ("top", "plain_values", b"if bits >= INFINITE {", b"if bits > INFINITE {"),
        ("far", "exponent", b"if e < 2 * FAR {", b"if e < 1000 {"),
        ("minus", "settle", b"tag, bits + (1 << 63));", b"tag, bits);"),
        ("tag", "number", b"tagged(s, from + 1, end)", b"tagged(s, from, end)"),
        ("large", "json_read", b" || tag == LARGE)", b")"),
        ("spot", "json_read", b"(Reply::Range, at)", b"(Reply::Range, 0)"),
    )
    def test_json_document_faults(self, rows):
        source = self.session.choose(
            example("document"), "json_read", self.reader()
        )
        for label, name, old, new in rows:
            changed = altered(source.decode(), name, old.decode(), new.decode())
            with self.subTest(label=label):
                self.refuse(source, changed.encode(), "cannot prove", place=name)

    def answering(self):
        path = EXAMPLES / "get.pel"
        return self.session.choose(path.read_bytes(), "json_get", imports(path))

    @unproved
    def test_json_lines(self):
        exe = self.work / "json_lines"
        program.build(EXAMPLES / "json_lines.pel", "json_lines", SYSTEM, exe, {})
        contained([sys.executable, "-IB", CORE / "tests/json_lines.py", exe], 60)

    @unproved
    def test_json_batch(self):
        exe, tree = self.work / "json_batch", self.work / "btree"
        program.build(EXAMPLES / "json_batch.pel", "json_batch", SYSTEM, exe, {})
        rooms = {"state": 1 << 23, "area": 1 << 25, "room": 1 << 27}
        program.build(EXAMPLES / "btree_tool.pel", "btree", SYSTEM, tree, rooms)
        contained([sys.executable, "-IB", CORE / "tests/json_batch.py", exe, tree], 120)

    def test_json_get(self):
        exe = self.work / "json_get"
        rooms = {"tape": (1 << 23) + 4096, "out": 1 << 20, "room": 1 << 20}
        program.build(EXAMPLES / "get.pel", "json_get", SYSTEM, exe, rooms)
        names = ("halfway", "value", "nesting", "events", "members", "get")
        rules = meaning.load(b"\n".join(map(example, names)).decode())
        file = self.work / "text.json"
        self.assertGreater(min(key_paths.survey(exe, rules, file)), 200)
        file.write_bytes(b" " * (1 << 20))
        for args in ([], [self.work / "none.json"], [file]):
            run = subprocess.run([exe, *args], capture_output=True, timeout=60)
            self.assertEqual((run.returncode, run.stdout), (4, b""))
            self.assertIn(b"usage", run.stderr)

    def test_json_get_proof(self):
        source = self.answering()
        lemmas = set(re.findall(rb"\nlemma (\w+)", example("members")))
        self.assertLessEqual(lemmas, set(re.findall(rb"\nlemma (\w+)", source)))
        self.accept(source)

    @parts(
        ("size", "key_of", b"if size != key.len() {", b"if size < key.len() {"),
        ("step", "find", b"i = i + 4;", b"i = i + 2;"),
        ("skip", "find", b"tape[i + 2] & 255", b"tape[i] & 255"),
        ("kind", "find", b"!= b'{' {", b"!= b'[' {"),
        ("key", "seek", b"from = end + 1;", b"from = end;"),
        ("lost", "seek", b"return (false, 0);", b"return (true, e);"),
        ("digit", "put_decimal", b"if x == 0 {", b"if x < 10 {"),
        ("minus", "show", b"= b'-';", b"= b'+';"),
        ("word", "show", b"LITERALS[5..10]", b"LITERALS[0..4]"),
        ("full", "json_get", b" || size == room.len()", b""),
        ("answer", "json_get", b"return ABSENT;", b"return BEYOND;"),
    )
    def test_json_get_faults(self, rows):
        source = self.answering()
        for label, name, old, new in rows:
            changed = altered(source.decode(), name, old.decode(), new.decode())
            with self.subTest(label=label):
                self.refuse(source, changed.encode(), "cannot prove", place=name)

    def test_bit_counts(self):
        source = b"""fn counts(a: u64, b: u64) -> (u64, u64) {
    return (a.leading_zeros(), b.trailing_zeros());
}
"""
        exe = self.natives(CORE / "tests/counts.c", {"counts": source})
        subprocess.run([exe], check=True, timeout=300)

    def test_word_operations(self):
        sources = {
            "away": (
                b"""fn away(a: u64, b: u64) -> u64
    ensures b <= a ==> result == a - b,
        a < b ==> result == a + (18446744073709551615 - b) + 1
{
    return a.wrapping_sub(b);
}
""",
                (
                    (b"return a.wrapping_sub(b)", b"return b.wrapping_sub(a)"),
                    (b"return a.wrapping_sub(b)", b"return a - b"),
                    (b"- b) + 1", b"- b)"),
                ),
            ),
            "near": (
                b"""fn near(a: u64) -> u64
    ensures a >= 4095 ==> result == a - 4095, a == 0 ==> result == !4094
{
    return a.wrapping_sub(4095);
}
""",
                ((b"sub(4095)", b"sub(4094)"), (b"!4094", b"!4095")),
            ),
            "flip": (
                b"""fn flip(a: u64, b: u64) -> (u64, u64)
    ensures result.0 == 18446744073709551615 - a, result.0 == !a,
        b > 0 ==> result.1 == !b + 1
{
    return (!a, 0.wrapping_sub(b));
}
""",
                (
                    (b"return (!a", b"return (a"),
                    (b"return (!a", b"return (!b"),
                    (b"0.wrapping_sub", b"1.wrapping_sub"),
                ),
            ),
            "wide": (
                b"""fn wide(low: u64, high: u64, x: u64) -> (u64, u64)
    requires high < 1000000
    ensures low + x <= 18446744073709551615 ==> result.1 == high,
        x > 18446744073709551615 - low ==> result.1 == high + 1
{
    return (low.wrapping_add(x), high + low.add_high(x));
}
""".replace(b"low + x <= 18446744073709551615", b"x <= 18446744073709551615 - low"),
                (
                    (b"high + low.add_high(x)", b"high"),
                    (b"high + low.add_high(x)", b"high + low.add_high(high)"),
                    (b"high + low.add_high(x)", b"high + 1 - low.add_high(x)"),
                ),
            ),
            "turned": (
                b"""fn turned(x: u64, y: u64) -> (u64, u64)
    ensures result.0 == x.swap_bytes(), result.1 <= 1, result.1 == y.add_high(x),
        x == 258 ==> result.0 == 144396663052566528
{
    return (x.swap_bytes(), y.add_high(x));
}
""",
                (
                    (b"return (x.swap_bytes()", b"return (y.swap_bytes()"),
                    (b"return (x.swap_bytes()", b"return (x"),
                    (b"result.1 <= 1", b"result.1 == 1"),
                ),
            ),
        }
        exe = self.natives(
            CORE / "tests/words.c", {n: s for n, (s, _) in sources.items()}
        )
        subprocess.run([exe], check=True, timeout=20)
        for name, (source, wrong) in sources.items():
            with self.subTest(name=name):
                self.assertTrue(self.session.check(source)["OK"])
            for old, new in wrong:
                self.assertIn(old, source)
                with self.subTest(name=name, new=new), self.assertRaises(Rejected):
                    self.session.check(source.replace(old, new, 1))

    def test_complement_of_comparison(self):
        for test, right in (("!a == b", False), ("(!a) == b", True), ("!(a == b)", True)):
            source = f"fn t(a: u64, b: u64) -> u64 {{ if {test} {{ return 1; }} return 0; }}"
            path = self.work / "complement.pel"
            path.write_text(source)
            found = subprocess.run(
                [BIN / "pel-core", "compile", path, self.work / "complement"],
                capture_output=True,
                text=True,
            )
            with self.subTest(test=test):
                self.assertEqual(found.returncode == 0, right, found.stderr)
                if not right:
                    self.assertIn("(!a) == b", found.stderr)

    def test_opposite_of_truth(self):
        self.session.check(b"""fn opposite(a: bool) -> bool
    ensures result == true ==> a == false, a == false ==> result == true
{
    return !a;
}
""")
        self.session.check(b"""struct Door { open: bool, code: u32 }

fn even(x: u64) -> bool
    ensures result == true ==> x % 2 == 0, x % 2 == 0 ==> result == true
{
    return x % 2 == 0;
}

fn mixed(d: Door, x: u64, a: bool) -> u64
    ensures a == false && d.open == false && x % 2 == 1 ==> result == !x,
        a == true ==> result == x
{
    let y = !x;
    let b = !a;
    let c = !d.open;
    let e = !even(x);
    if b && c && e { return y; }
    return x;
}
""")
        with self.assertRaises(Rejected):
            self.session.check(b"""fn opposite(a: bool) -> bool
    ensures result == true ==> a == false
{
    return !!a;
}
""")

    def test_recursive_cover(self):
        source = example("cover")
        sources = {"cover": source}
        subprocess.run(
            [self.natives(CORE / "tests/cover.c", sources)], check=True, timeout=300
        )
        for old, new in (
            (b"if one == 1 { return 1; }", b"if one == 1 { return 0; }"),
            (b"if kind > BOUND { return 0; }", b""),
            (b"stack 32768", b"stack 16384"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_wide_division_compiles(self):
        out = self.work / "division"
        source = CORE / "tests/division.pel"
        subprocess.run([BIN / "pel-core", "compile", source, out], check=True)
        self.assertGreater((out / "body.bin").stat().st_size, 0)

    def test_trace_checker(self):
        used = (example("terms"), example("trace"))
        checker = self.session.choose(example("replay"), "trace_check", used)
        reader = self.session.choose(example("trace"), "trace_read")
        speller = self.session.choose(example("trace"), "trace_names")
        sources = {
            "trace_check": checker,
            "trace_read": reader,
            "trace_names": speller,
            "trace_begin": self.session.choose(example("replay"), "trace_begin", used),
        }
        guarded = self.natives(CORE / "tests/replay.c", sources)
        logic = EXAMPLES / "checker/logic.trace"
        traces = [p.path for p in self.session.base]
        shown = subprocess.run(
            [guarded, "2048", logic, *traces],
            check=True,
            capture_output=True,
            timeout=300,
        )
        rows = [list(map(int, x.split())) for x in shown.stdout.splitlines()]
        self.assertEqual(len(rows), len(traces) + 1)
        named = [
            p.read_bytes().count(b"\nlemma ") + p.read_bytes().count(b"\ntheorem ")
            for p in (logic, *traces)
        ]
        self.assertEqual([row[2] for row in rows], named)
        deepest = max(row[4] for row in rows)
        self.assertTrue(1000 < deepest <= 2048, deepest)
        short = subprocess.run([guarded, "512", logic, *traces], capture_output=True)
        self.assertLess(short.returncode, 0)

    def checker(self, name, replay=None, nodes=None, rooms=CHECKER_ROOMS):
        folder = self.work / f"checker-{name}"
        folder.mkdir()
        path = EXAMPLES / "holrecords.pel"
        for file in (path, *verify.used_files(path)):
            shutil.copy(file, folder)
        if replay is not None:
            (folder / "replay.pel").write_bytes(replay)
        if nodes is not None:
            shared = folder / "verdict.pel"
            text = shared.read_text()
            memo = int(re.search(r"const MEMO: usize = (\d+);", text)[1])
            store = f"const STORE: usize = {memo - 8 * nodes};"
            shared.write_text(re.sub(r"const STORE: usize = \d+;", store, text))
        program.build(folder / path.name, path.stem, SYSTEM, folder / "run", rooms)
        return folder / "run"

    def test_lack_of_room_is_no_verdict(self):
        logic = ("--logic", EXAMPLES / "checker/logic.trace")
        text = (EXAMPLES / "checker/logic.trace").read_text()
        lines = text.count("\n")
        kernel = example("replay").decode()
        old = re.search(r"const LOGGED: usize = \d+;", kernel)[0]
        less = kernel.replace(old, f"const LOGGED: usize = {lines // 2};")
        table = int(re.search(r"const TABLE: usize = (\d+);", kernel)[1])
        state = int(re.search(rb"const STATE: usize = (\d+);", example("verdict"))[1])
        rooms = {**CHECKER_ROOMS, "m": 4 * (state + table + lines)}
        for name, options in (
            ("log", {"replay": less.encode()}),
            ("table", {"rooms": rooms}),
            ("nodes", {"nodes": 100}),
        ):
            with self.subTest(name=name):
                run = subprocess.run(
                    [self.checker(name, **options), *logic], capture_output=True
                )
                self.assertEqual(run.returncode, 2, run.stderr)
                why = b"no room" if name == "nodes" else b"too large"
                self.assertIn(why, run.stderr)

    def test_forgetting_keeps_the_store_sound(self):
        """After a move every kept node still follows from the rules or is a record."""
        path = CORE / "tests/forget_store.pel"
        source = path.read_bytes()
        used = verify.imports(path)
        self.accept(self.session.choose(source, "forget_store", used))

    def test_kept_nodes_remain_ordered_after_rebuilding(self):
        path = CORE / "tests/forget_store.pel"
        source = self.session.choose(path.read_bytes(), "forget_store", verify.imports(path))
        self.assertIsNone(self.session.open(source, "store_forget"))

    @parts(
        ("recall", "if k == THM { u = RECALL; }", ""),
        ("moved", "let z = moved_part(m, three, z0, j);", "let z = z0;"),
        ("firm", "if firm == false { return NONE; }", ""),
        ("index", "        m[i] = j + 1;", "        m[i] = j;"),
        ("singles", "    let g2 = move_singles(m, w, n);\n", "    let g2 = true;\n"),
        ("age", "    w[AGE] = w[AGE] + 1;\n", ""),
        key=0,
    )
    def test_forgetting_faults(self, rows):
        path = CORE / "tests/forget_store.pel"
        used = verify.imports(path)
        plain = self.session.choose(path.read_bytes(), "forget_store", used)
        for name, old, new in rows:
            with self.subTest(name=name):
                self.assertEqual(plain.count(old.encode()), 1)
                self.why_wrong(plain, plain.replace(old.encode(), new.encode()), UNPROVED)

    def test_undoing_keeps_the_store_sound(self):
        """After an undo the tables are the old ones and every kept node is reachable."""
        path = CORE / "tests/undo_store.pel"
        used = verify.imports(path)
        self.accept(self.session.choose(path.read_bytes(), "undo_whole", used))

    @parts(
        ("reachable", "let r = all_placed(h, a, low);", "let r = true;"),
        ("sweep", "if s[SEALS + i * 2] == file &&", "if s[SEALS + i * 2] == 0 &&"),
        ("names", "let w4 = put_rows(s, held, names);", "let w4 = 0;"),
        ("words", "let w5 = put_words(s, held);", "let w5 = 0;"),
        ("room", "if n > NODE_ROOM || s[AGE] >= NONE - 1 {", "if n > NODE_ROOM {"),
        key=0,
    )
    def test_undoing_faults(self, rows):
        path = CORE / "tests/undo_store.pel"
        used = verify.imports(path)
        plain = self.session.choose(path.read_bytes(), "undo_whole", used)
        for name, old, new in rows:
            with self.subTest(change=name):
                self.assertEqual(plain.count(old.encode()), 1)
                self.why_wrong(plain, plain.replace(old.encode(), new.encode()), "cannot prove")

    def test_the_window_shows_the_input(self):
        """After each part the text in memory is the matching piece of the input."""
        path = CORE / "tests/window_text.pel"
        used = verify.imports(path)
        self.accept(self.session.choose(path.read_bytes(), "two_parts", used))

    @parts(
        ("place", "read_piece(file, text[at..to])", "read_piece(file, text[from..to])"),
        ("count", "        at = at + got;", "        at = at + 1;"),
        ("ended", "if error != 0 { return (at, UNREAD); }", "if error != 0 { return (at, 1); }"),
        ("moved", "text[HEADER + i] = text[cut + i];", "text[HEADER + i] = text[i];"),
        ("rest", "if state == 1 { return (end, end, at, 1); }", "if state == 1 { return (at, end, at, 1); }"),
        key=0,
    )
    def test_window_faults(self, rows):
        path = CORE / "tests/window_text.pel"
        used = verify.imports(path)
        plain = self.session.choose(path.read_bytes(), "two_parts", used)
        for name, old, new in rows:
            with self.subTest(change=name):
                self.assertEqual(plain.count(old.encode()), 1)
                with self.assertRaisesRegex(verify.Rejected, "cannot prove"):
                    self.session.check(plain.replace(old.encode(), new.encode()))

    def test_the_shell_of_the_checker_stays_in_its_rooms(self):
        """Messages, digest and arguments leave the input and the store alone."""
        path = CORE / "tests/checker_shell.pel"
        used = verify.imports(path)
        for name in ("write_everything", "hash_everything", "read_arguments"):
            with self.subTest(name=name):
                self.accept(self.session.choose(path.read_bytes(), name, used))

    @parts(
        ("shut", "read_arguments", "if last > FILES { last = FILES; }", ""),
        ("next", "read_arguments", "return (from, stop);", "return (end, stop);"),
        ("name", "write_everything", "n + 4 > out.len() - at", "n > out.len() - at"),
        ("tail", "hash_everything", "if left >= 56 { end = 128; }", "if left >= 56 { end = 136; }"),
        key=0,
    )
    def test_shell_faults(self, rows):
        path = CORE / "tests/checker_shell.pel"
        used = verify.imports(path)
        for name, entry, old, new in rows:
            with self.subTest(change=name):
                plain = self.session.choose(path.read_bytes(), entry, used)
                self.assertGreater(plain.count(old.encode()), 0)
                with self.assertRaisesRegex(verify.Rejected, "cannot prove"):
                    self.session.check(plain.replace(old.encode(), new.encode()))

    def record_texts(self):
        path = EXAMPLES / "holrecords.pel"
        files = [path, *verify.used_files(path)]
        return {f.stem: f.read_text() for f in files if f.parent == EXAMPLES}

    def test_no_function_of_the_records_is_only_assumed(self):
        """Each function below `holrecords` is proved by some test, not only emptied."""
        texts, stops = self.record_texts(), set(claimed.REFUSALS)
        proved = set()
        for name in claimed.CALLS:
            proved |= claimed.called(texts, [name], stops) - (stops - {name})
        for file, entries in claimed.ENTRIES.items():
            own = {**texts, "entry": (CORE / f"tests/{file}.pel").read_text()}
            proved |= claimed.called(own, entries)
        proved |= claimed.called(texts, claimed.WHOLE)
        emptied = modular.emptied(texts["terms"], texts["replay"])
        for name in [*modular.functions(texts["replay"]), "trace_check"]:
            proved |= claimed.called(texts, [name], emptied) - (emptied - {name})
        reached = claimed.called(texts, ["holrecords"])
        self.assertGreater(len(reached), 400)
        self.assertEqual(sorted(reached - proved), [])
        self.assertEqual(sorted(stops - set(claimed.CALLS) - proved), [])

    def one_claim(self, name, file=None, old=None, new=None):
        texts = self.record_texts()
        if old is not None:
            self.assertEqual(texts[file].count(old), 1, old)
            texts[file] = texts[file].replace(old, new)
        file, made, entry = claimed.alone(texts, name)
        used = [
            made[f.stem].encode() if f.stem in made else f.read_bytes()
            for f in verify.used_files(EXAMPLES / f"{file}.pel")
        ]
        return self.session.choose(made[file].encode(), entry, used)

    def test_a_run_without_a_theorem_is_refused(self):
        """Like the Go checker: only a whole run without a theorem is refused."""
        logic = "--logic", EXAMPLES / "checker/logic.trace"
        full = CORE / "tests/traces/fair.trace"
        table = "ta bool\nta fun 0 0\nta fun 0 1\nc = 2\n"
        bare = self.work / "bare.trace"
        bare.write_text(f"pel-hol-4\nbegin\n{table}b 0 0\nl 1 1\nREFL 2\nseal 1 0\nend\n")
        for host in (verify.proved_native(BIN), build_native(BIN)):
            for files, status in (
                ((), 0),
                ((bare,), 1),
                ((bare, bare), 1),
                ((bare, full), 0),
                ((full, bare), 0),
            ):
                with self.subTest(host=host.name, files=[f.name for f in files]):
                    run = subprocess.run([host, *logic, *files], capture_output=True)
                    self.assertEqual(run.returncode, status, run.stderr)
                    self.assertEqual(b"the file proves nothing" in run.stderr, status == 1)

    def claims(self, part):
        for name in [*claimed.CALLS][part::3]:
            with self.subTest(name=name):
                self.accept(self.one_claim(name))

    def test_the_claim_of_records_first(self):
        """Each theorem line of an accepted file has its theorem, one function at a time."""
        self.claims(0)

    def test_the_claim_of_records_second(self):
        self.claims(1)

    def test_the_claim_of_records_third(self):
        self.claims(2)

    @parts(
        ("statement", "note_part", "if a[u * 8 + 2] != a[t * 8 + 2] { return i; }", ""),
        ("theorem", "note_part", "if a[t * 8] != THM || a[t * 8 + 1] != EMPTY { return i; }", ""),
        ("words", "take_part", "if good == false { return (HALT, line, text.len()); }", ""),
        ("skipped", "turn_part", "if text[cut - 1] != 10 || ", "if "),
        ("started", "turn_part", "if line == 2 || m[STATE + TABLE + 1] % 64 != 8 { return (HALT, line, cut); }", ""),
        ("header", "read_on", "if good == false { return (full, end, at, HEADLESS, upto); }", ""),
        ("unread", "wrap_up", "state == 1 && cut < end || ", ""),
        ("place", "check_parts", "        upto = till;\n", ""),
        key=0,
    )
    def test_claim_faults(self, rows):
        self.claim_faults(rows, "parts")

    @parts(
        ("mode", "first_text", "m[STATE + LOOSE] != 1 || ", ""),
        ("size", "check_first", "if size != LOGIC_END {", "if size == 0 {"),
        ("row", "between", "    let shown = set_hidden(", "    m[STATE + BOOK + 5] = 7;\n    let shown = set_hidden("),
        ("line", "check_on", "    return (ACCEPTED, got);", "    return (ACCEPTED, got + 1);"),
        ("empty", "check_on", " || m[STORE + EMPTY * 8] != NIL {", " {"),
        ("store", "check_on", "    let z = between(m, told, 0", "    m[STORE + 9] = 7;\n    let z = between(m, told, 0"),
        key=0,
    )
    def test_defined_names_faults(self, rows):
        self.claim_faults(rows, "holrecords")

    @parts(
        ("bottom", "within", "s[NODES] == 0 || a[0] != NIL", "s[NODES] == 0"),
        ("above", "limit_of", "    if s[NODES] > limit { return ALL; }\n", ""),
        ("later", "within", "    store_over(h, a[0..limit * 8], a, s[NODES]);\n", "    a[1] = 7;\n    store_over(h, a[0..limit * 8], a, s[NODES]);\n"),
        ("wrong", "within", "    if good != 1 { return (good, line); }\n", "    if good != 1 { return (1, line); }\n"),
        key=0,
    )
    def test_store_limit_faults(self, rows):
        self.claim_faults(rows, "parts")

    def test_only_derived_theorems_are_grounded(self):
        path = CORE / "tests/derived.pel"
        used = [f.read_bytes() for f in verify.used_files(path)]
        text = path.read_text()
        self.accept(self.session.choose(text.encode(), "stores", used))
        for old, new in (
            (", forall j in from..n: recalled(a, j) == false", ""),
            ("forall j in 0..n: fine(a, j) == true", "forall j in from..n: fine(a, j) == true"),
            ("forall j in 0..n: new(a, j, j) == true, ", ""),
            ("        forall j in low..to: came(m, n, j) == true, all_grounded", "        all_grounded"),
            (", forall j in 0..to: fine(a, j) == true", ""),
            (", forall j in 0..to: new(a, j, j) == true", ""),
            ("forall c in low..n: carried(o, a, m, c) == true,", ""),
            ("a[n * 8 + 1] = 7;", "a[n * 8 - 7] = 7;"),
        ):
            with self.subTest(old=old):
                self.assertEqual(text.count(old), 1)
                changed = self.session.choose(text.replace(old, new).encode(), "stores", used)
                with self.assertRaisesRegex(verify.Rejected, "cannot prove"):
                    self.session.check(changed)

    def test_attacks_on_derived_theorems(self):
        """Each attack is refused, and the same steps with one number changed are right."""
        held = "a.len() == 4000, derived(a, 20) == true"
        sent = "forall e in 0..21: m[e] != 0 ==> m[e] * 8 <= {}, forall e in {}..21: m[e] != 0 ==> copied({}, m, e, m[e] - 1) == true, m[20] == 31, forall j in {}..31: fine(a, j) == true, forall j in {}..31: new(a, j, j) == true"
        step = "a.len() == 4000, forall x in 0..168: a[x] <= 4294967295, forall j in {}..21: fine(a, j) == true, forall j in {}..21: new(a, j, j) == true, field(a, 20, 0) == THM, {}forall j in {}..20: field(a, j, 0) == THM ==> derived(a, j) == true"
        write = "snapshot o = a; a[{}] = 7; by_cells(o, a, 20);"
        cut, plain = "by_cells(a, a[0..{}], 20);", "recalled(a, 20) == false, "
        lens = "o.len() == {}, m.len() == {}, a.len() == {}, derived(o, 20) == true, "
        one, two = "a: &[u32]", "o: &[u32], a: &[u32], m: &[u32]"
        both = [(168, 21, 248), (167, 21, 248), (168, 20, 248), (168, 21, 247)]
        rows = [
            ("a write into the theorem", "a: &mut [u32]", held, write, (168,), [(160,), (162,), (167,)], "derived(a, 20)"),
            ("a write into its statement", "a: &mut [u32]", held, write, (168,), [(0,), (42,)], "derived(a, 20)"),
            ("a shorter slice", one, held, cut, (168,), [(167,), (160,), (8,)], "derived(a[0..{}], 20)"),
        ]
        for name, params, needs, body, right, wrong, claim in rows:
            for given in (right, *wrong):
                with self.subTest(name=name, given=given):
                    self.attack(params, needs, body.format(*given), claim.format(*given), given == right)
        for low in (0, 1, 20):
            with self.subTest(name="a node that was not copied", low=low):
                needs = "a.len() == 4000, m.len() == 100, derived(a, 20) == true, " + sent.format("a.len()", low, "a, a", 0, 0)
                self.attack("a: &[u32], m: &[u32]", needs, "by_copy(a, a, m, 20);", "derived(a, 30)", low == 0)
        for sizes in both:
            with self.subTest(name="a copy at the edge", sizes=sizes):
                needs = lens.format(*sizes) + sent.format(248, 0, "o, a", 0, 0)
                self.attack(two, needs, "by_copy(o, a, m, 20);", "derived(a, 30)", sizes == both[0])
        for low in ((1, 0), (31, 0), (0, 10), (0, 31)):
            with self.subTest(name="a copy into a store with a bad node", low=low):
                needs = lens.format(*both[0]) + sent.format(248, 0, "o, a", *low)
                self.attack(two, needs, "by_copy(o, a, m, 20);", "derived(a, 30)", False)
        for fine, only, fresh, low in ((0, 0, plain, 0), (1, 0, plain, 0), (20, 0, plain, 0), (0, 10, plain, 0), (0, 21, plain, 0), (0, 0, "", 0), (0, 0, plain, 10)):
            with self.subTest(name="a theorem without its evidence", fine=fine, only=only, fresh=fresh, low=low):
                good = (fine, only, fresh, low) == (0, 0, plain, 0)
                self.attack(one, step.format(fine, only, fresh, low), "by_rule(a, 20);", "derived(a, 20)", good)
        for claim in ("derived(a[0..400], 20)", "derived(a[8..408], 20)", "derived(a[8..408], 19)", "derived(a[0..408], 20)", "derived(a[0..400], 19)"):
            with self.subTest(name="another view of one store", claim=claim):
                needs = "a.len() == 4000, derived(a[0..400], 20) == true"
                self.attack(one, needs, "", claim, claim == "derived(a[0..400], 20)")

    def test_a_derived_theorem_lies_before_the_end_mark(self):
        """At place 4294967295 a list of hypotheses would count as empty, and a theorem above it could lose them."""
        needs = "(i + 1) * 8 <= a.len(), forall x in 0..(i + 1) * 8: a[x] <= 4294967295, forall j in 0..i + 1: fine(a, j) == true, forall j in 0..i + 1: new(a, j, j) == true, field(a, i, 0) == THM, recalled(a, i) == false, forall j in 0..i: field(a, j, 0) == THM ==> derived(a, j) == true"
        for limit, good in ((4294967295, True), (4294967296, False), (4294967299, False)):
            with self.subTest(limit=limit):
                self.attack("a: &[u32], i: usize", f"i < {limit}, {needs}", "by_rule(a, i);", "derived(a, i)", good)

    def test_attacks_with_a_part_taken_back(self):
        """After an undo only the kept nodes count, and a node that is used again needs its own evidence."""
        needs = "a.len() == 4000, low < n, n < 400, all_grounded(a, n) == true"
        body = "snapshot o = a; a[low * 8 + 1] = 7; grounded_open(o, n); grounded_shut(o, low, n); root_same(o, a, low);"
        for claim in ("all_grounded(a, low)", "all_grounded(a, low + 1)", "all_grounded(a, n)"):
            with self.subTest(claim=claim):
                self.attack("a: &mut [u32], n: usize, low: usize", needs, body, claim, claim == "all_grounded(a, low)")
        same = "o.len() == 4000, a.len() == 4000, all_grounded(o, 21) == true, forall x in 0..160: a[x] == o[x], forall x in 0..168: a[x] <= 4294967295, forall j in 0..21: fine(a, j) == true, forall j in 0..21: new(a, j, j) == true"
        body = "grounded_open(o, 21); grounded_shut(o, 20, 21); root_step(o, a, 20, 21);"
        for more in (", recalled(a, 20) == false", "", ", field(o, 20, 0) == THM, field(a, 20, 0) == THM"):
            with self.subTest(more=more):
                self.attack("o: &[u32], a: &[u32]", same + more, body, "all_grounded(a, 21)", "recalled" in more)

    def test_attacks_on_shown_files(self):
        """A file is shown only by a store that has everything the rule asks for."""
        params = "u: &[u8], a: &[u32], b: &[u32], w: &[u32], v: &[u32], n: usize, k: usize, g: usize, h: usize"
        needs = [
            "shown_files(u, k, g) == true", "topped(u, g) == true", "g < h", "h <= u.len()", "n * 8 <= a.len()",
            "forall i in 0..n: fine(a, i) == true", "all_grounded(a, n) == true", "fixed_words(w, 7) == true",
            "forall y in 0..h: answered(a, b, n, u, w, v, y, g) == true",
            "b.len() == TABLE - BOOK", "w.len() == TABLE - WORDS", "v.len() == NAMED_ROOM",
            "last_byte(u, h) == 10", "forall i in 0..n: new(a, i, i) == true", "EMPTY < n", "at_cell(a, EMPTY * 8) == NIL",
            "forall i in 0..w[0]: others(w, i, w[0]) == true", "n < 1000000", "k < 1000000",
        ]
        step = "next_shown(u, k, g, h, a, b, n, w, v);"

        def shown(needs, claim="shown_files(u, k + 1, h)", good=False):
            self.attack(params, ", ".join(needs), step, claim, good, "shown")

        shown(needs, good=True)
        for lost in range(len(needs) - 2):
            with self.subTest(lost=needs[lost]):
                shown(needs[:lost] + needs[lost + 1 :])
        for old, new in (
            ("answered(a, b, n, u, w, v, y, g)", "sworn(a, b, n, u, w, y)"),
            ("y in 0..h", "y in g..h"),
            ("shown_files(u, k, g)", "shown_files(u, k, g - 1)"),
        ):
            with self.subTest(new=new):
                shown([n.replace(old, new) for n in needs])
        for claim in ("shown_files(u, k, h)", "shown_files(u, k + 2, h)", "shown_files(u, k + 1, h + 1)"):
            with self.subTest(claim=claim):
                shown(needs, claim)

    def attack(self, params, needs, body, claim, good, more=None):
        kinds = {"&[u8]": "u", "usize": "1"}
        names = ", ".join(kinds.get(x.split(": ")[1], "e") for x in params.split(", "))
        extra = "use trace: last_byte;\nuse replay: NAMED_ROOM, BOOK, WORDS, TABLE, EMPTY, at_cell;\nuse vouch;\nuse shown;\n" if more else ""
        text = f"""use terms: THM, NIL, fine, recalled, field, new;
use moved;
use forget;
use derive;
{extra}
fn attack({params}) -> usize
    requires {needs}
    ensures {claim} == true
{{
    {body}
    return 0;
}}

pub fn start(e: &mut [u32], u: &[u8]) -> usize
{{
    let z = 1;
    if z == 2 {{ return attack({names}); }}
    return 0;
}}
"""
        path = self.work / "attack.pel"
        path.write_text(text)
        used = [f.read_bytes() for f in verify.used_files(path)]
        source = self.session.choose(text.encode(), "start", used)
        if good:
            self.session.check(source)
            return
        with self.assertRaisesRegex(verify.Rejected, "cannot prove"):
            self.session.check(source)

    def test_a_derived_theorem_lies_in_the_store(self):
        """A copy outside its slice, or below its statement, could come back with another statement."""
        good = b",\n            forall j in 0..m[i]: fine(a, j) == true, forall j in 0..m[i]: new(a, j, j) == true"
        inside = b"(i + 1) * 8 <= o.len(), m[i] != 0, forall e in 0..i + 1: m[e] != 0 ==> m[e] * 8 <= a.len(),"
        for name, starts, lost in (
            ("derived_outside", ("leave", "back"), ((good, b""), (inside, b"m[i] != 0,"))),
            ("derived_upside", ("flip", "swap"), ((good, b""),)),
        ):
            path = CORE / f"tests/{name}.pel"
            text, used = path.read_bytes(), [f.read_bytes() for f in verify.used_files(path)]
            open_rules = used
            for old, new in lost:
                self.assertEqual(sum(f.count(old) for f in open_rules), 1)
                open_rules = [f.replace(old, new) for f in open_rules]
            with self.subTest(name=name):
                self.accept(self.session.choose(text, "start", open_rules))
                for start in starts:
                    head, tail = text.split(f"fn {start}(".encode())
                    calls = re.sub(rb"(let a|let b|return) ?=? ?(?!0)\w+\(e.*\);", b"", head + b"fn " + start.encode() + b"(" + tail)
                    source = self.session.choose(calls, start, used)
                    with self.assertRaisesRegex(verify.Rejected, "cannot prove precondition"):
                        self.session.check(source)

    def test_a_derived_theorem_is_well_formed(self):
        """Each rule keeps: inside the slice, all nodes up to the theorem are right, and no node is there twice."""
        path = CORE / "tests/planted.pel"
        text, used = path.read_bytes(), imports(path)
        self.assertTrue(self.session.check(self.session.lemmas(text, used)[0])["OK"])
        copied = b"        forall j in 0..m[i]: fine(a, j) == true, forall j in 0..m[i]: new(a, j, j) == true\n"
        for old, new in (
            (copied, b"        forall j in 0..m[i]: fine(a, j) == true\n"),
            (copied, b"        forall j in 0..m[i]: new(a, j, j) == true\n"),
            (b"forall j in 0..i + 1: new(a, j, j) == true, field", b"field"),
            (b"forall x in 0..(i + 1) * 8: b[x] == a[x]", b"forall x in 0..i * 8: b[x] == a[x]"),
        ):
            with self.subTest(old=old):
                self.assertEqual(text.count(old), 1)
                with self.assertRaisesRegex(verify.Rejected, "cannot prove lemma"):
                    self.session.check(self.session.lemmas(text.replace(old, new), used)[0])

    def conclude(self, extra, name, change=lambda used: used, lemmas=False, entry="tests/planted_use", after=None):
        """The proof of `name` from `extra`, after the definitions that the claim shows.

        With `lemmas` the proved lemmas of the program come before it too.
        """

        class Theory(Session):
            def certify(self, common, folder, renew, parts):
                text, pieces = extra, ()
                if lemmas:
                    text = (folder / "candidate.thy").read_bytes() + b"\n" + extra
                    pieces = self.divide(common, folder, parts)
                whole = "provable" if after else "candidate"
                node, _ = self.candidate.build(whole, common, [text], name, pieces=pieces)
                self.files = [p.path.read_bytes() for p in verify.expand([*common, node])]
                if after:
                    after(self, common, folder, node)
                raise verify.Rejected("proved")

        path = CORE / f"{entry}.pel"
        used = change([f.read_bytes() for f in verify.used_files(path)])
        with Theory(BIN, ROOT / "prover/theories") as session:
            selected = session.choose(path.read_bytes(), "start", used)
            extra = page.bound_names(extra, SYSTEM, selected)
            with self.assertRaises(verify.Rejected) as stopped:
                session.check(selected)
            files = []
            for i, text in enumerate(getattr(session, "files", ())):
                files.append(self.work / f"part{i}.holproof")
                files[-1].write_bytes(text)
        return files, str(stopped.exception.__cause__ or stopped.exception)

    def concluded(self, extra, name, **options):
        files, why = self.conclude(extra, name, **options)
        self.assertEqual(why, "proved")
        run = subprocess.run([sys.executable, "-IB", ROOT / "hol/check.py", *files], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr[-2000:])
        return run.stdout

    def test_every_derived_theorem_is_well_formed(self):
        """The induction over the rules, in HOL, on the definition that the claim shows."""
        extra = (CORE / "tests/planted.thy").read_bytes()
        self.assertIn("derived_planted", self.concluded(extra, "derived_planted", lemmas=True))

    def provable(self, last="whole"):
        self.assertEqual({f.stem for f in page.FOLDER.glob("*.thy")}, set(page.PROVABLE))
        return page.theories(page.PROVABLE[: page.PROVABLE.index(last) + 1])

    def test_every_derived_theorem_is_provable(self):
        """What the claim calls derived follows by the rules of the logic, written on trees."""
        extra = self.provable()
        said = self.concluded(extra, "derived_is_provable")
        self.assertIn("axioms: eta, infinity, select\n", said)
        shown = r"derived_is_provable: .*spec_derived x0 x1 x2 x3\) = 1\) /\\ .* 8\)\) ==> \(provable \(\\x4\. F\)"
        self.assertRegex(said, shown)

    def test_every_line_that_was_read_holds(self):
        """If the claim holds, each theorem line writes down a proposition that the rules prove."""
        said = self.concluded(self.provable("said"), "every_line_holds", entry="tests/shown_use")
        self.assertIn("axioms: eta, infinity, select\n", said)
        self.assertRegex(said, r"every_line_holds: .*spec_shown_files .* = 1\).* ==> \(+line_holds")

    def follows(self, system, name, code=b""):
        path = EXAMPLES / "holrecords.pel"
        made, text = self.session, self.work / "input.pel"
        text.write_bytes(made.choose(path.read_bytes(), "holrecords", imports(path, system)))
        files = [*made.base, made.select(text)[0]]
        demands = (self.work / "demands.thy").read_bytes()
        files.append(made.demands.build("demands", files, [demands])[0])
        files.append(made.policies.build("policy", made.base, [page.page(system, code)])[0])
        files.append(made.clients.build("client", files, [page.proof(system, code)], name)[0])
        command = [sys.executable, "-IB", ROOT / "hol/check.py", *(f.path for f in files)]
        run = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr[-2000:])
        self.assertIn("axioms: eta, infinity, select\n", run.stdout)
        return run.stdout

    def test_the_page_follows_from_the_contract(self):
        """The page for a stranger, from the contract of the checker's image, for every image."""
        said = self.follows("macos", "fits")
        self.assertRegex(said, r"fits: \(!x0\. \(\(guaranteed x0\) ==> \(policy x0\)\)\)")

    def test_the_process_follows_from_the_contract(self):
        """On Linux the page is about the process: the bytes before the image are proved too."""
        file = self.work / "holrecords"
        rooms = CHECKER_ROOMS
        program.build(EXAMPLES / "holrecords.pel", "holrecords", "linux", file, rooms)
        code = file.read_bytes()[program.HEAD :][: page.STARTED]
        said = self.follows("linux", "process_fits", code)
        self.assertRegex(said, r"process_fits: \(!x0\. \(\(guaranteed x0\) ==> \(policy x0\)\)\)")

    def test_a_file_left_out_does_not_end_well(self):
        """The page refuses status 0 after another name, an early close or a file that was left out."""
        made = self.session
        sheet = made.policies.build("policy", made.base, [page.page("linux", bytes(page.STARTED))])[0]
        proof = (CORE / "tests/unopened.thy").read_bytes()
        names = ("other_name", "closed_early", "lost_never_ends_well", "fewer_never_end_well", "open_never_ends_well", "lost_stays")
        for name in names:
            file = made.clients.build("client", [*made.base, sheet], [proof], name)[0]
        files = [*(f.path for f in made.base), sheet.path, file.path]
        run = subprocess.run([sys.executable, "-IB", ROOT / "hol/check.py", *files], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr[-2000:])
        self.assertIn(f"{names[-1]}: ", run.stdout)

    def test_the_hash_on_the_page(self):
        """The numbers of SHA-256 are the ones of the standard, and the eight words belong to the shipped logic."""

        def root(n, power):
            low, high = 0, n << 32 * power
            while high - low > 1:
                half = (low + high) // 2
                low, high = (half, high) if half**power <= n << 32 * power else (low, half)
            return low % 2**32

        text = (page.CHECKER / "sha256.thy").read_text()
        lists = re.findall(r"define (\w+)_words = item\s((?:\s*\(Byte \d+)+) End\)+;", text)
        said = {name: [int(n) for n in re.findall(r"\d+", words)] for name, words in lists}
        primes = [n for n in range(2, 312) if all(n % k for k in range(2, n))]
        logic = hashlib.sha256((page.CHECKER / "logic.trace").read_bytes()[:17008]).digest()
        self.assertEqual(said["first"], [root(n, 2) for n in primes[:8]])
        self.assertEqual(said["round"], [root(n, 3) for n in primes])
        self.assertEqual(said["logic"], [int.from_bytes(logic[i : i + 4]) for i in range(0, 32, 4)])

    def test_a_looser_rule_proves_everything(self):
        """Six rules without a condition, one at a time: each proves everything."""
        extra = b"\n".join(f.read_bytes() for f in (ROOT / "prover/theories/provable/rules.thy", CORE / "tests/false.thy"))
        for name in ("wrong_rules", "ours_plain"):
            self.assertIn(f"{name}: ", self.concluded(extra, name))

    def test_each_condition_of_derived_is_needed(self):
        """Without one condition the proof stops at the step that uses it.

        A true condition takes its place, so that nothing else in the proof moves.
        """
        fine = b"forall j in 0..m[i]: fine(a, j) == true"
        new = b"forall j in 0..m[i]: new(a, j, j) == true"
        empty = b"field(a, l, 0) == NIL && field(a, l, 1) == 0"
        extra = self.provable()
        for name, rows, step, goal in (
            ("a copy with broken nodes", ((fine, b"0 <= i"),), "granted_copy", r"spec_fine .* = 1"),
            ("a copy with twin nodes", ((new, b"0 <= i"),), "granted_copy", r"spec_new .* = 1"),
            ("a rule at the end mark", ((b"requires i < NONE, (i + 1) * 8", b"requires 0 <= i, (i + 1) * 8"),), "granted_rule", r"a3 < 4294967295"),
            ("a rule with twin nodes", ((b"forall j in 0..i + 1: new(a, j, j) == true, field(a, i, 0) == THM, recalled", b"0 <= i, field(a, i, 0) == THM, recalled"),), "granted_rule", r"spec_new .* = 1"),
            ("two empty lists", ((empty, b"field(a, l, 0) == NIL", 2),), "parts_tyapp", r"spec_field .* 1 = 0"),
        ):
            def change(used):
                for old, by, *times in rows:
                    at = [i for i, f in enumerate(used) if old in f and re.search(rb"(rule by_rule|spec fn chained)\(", f)]
                    self.assertEqual([used[i].count(old) for i in at], times or [1])
                    used[at[0]] = used[at[0]].replace(old, by)
                return used

            with self.subTest(name=name):
                files, why = self.conclude(extra, "derived_is_provable", change)
                self.assertEqual(files, [])
                self.assertIn(f": {step}: ", why)
                self.assertRegex(why.rsplit("|-", 1)[1], goal)

    def test_bad_lines_write_nothing(self):
        """Words between two blanks, wrong digits, a name before its declaration and a wrong body."""
        text = page.theories(("rules", "text", "words")) + (CORE / "tests/unread.thy").read_bytes()
        self.assertIn("defined_before: ", self.concluded(text, "defined_before"))

    def test_each_condition_on_the_text_is_needed(self):
        """The gaps that the proof found in the claim: with one open, its step has no proof."""
        others = "(!v11. 0 <= v11 ==> v11 < (load 4 a13 a14) ==> ((spec_others (load 4 a13 a14) a13 a14 a15 v11) = 1))"
        new = "(!v10. 0 <= v10 ==> v10 < a12 ==> ((spec_new v10 a6 a7 a8 v10) = 1))"
        letters = "((spec_all_letters a4 a0 a1 a2 (spec_begins_at a0 a1 a2 a3)) = 1)"
        referred = "((spec_referred (spec_count a2 a0 a1 a2 a3 0) a0 a1 a2 a3) = 1)"
        bare = "((spec_bare a0 a1 a2 a6 (spec_arg_in a0 a1 a2 a3 a4 a5 a6 1)) = 1)"
        next_rule = "rule_next_shown", "rules_shown_files"
        rows = (
            ("the node of the empty list", next_rule, "((spec_at_cell a6 a7 a8 8) = 8)", "reached_rules", r"spec_at_cell a6 a7 a8 8 = 8"),
            ("too few nodes", next_rule, "(1 < a12)", "reached_rules", r"1 < a12"),
            ("a word twice", next_rule, others, "reached_rules", r"spec_others .* = 1"),
            ("a node twice", next_rule, new, "reached_rules", r"spec_new .* = 1"),
            ("the first header", ("rule_shown_logic", "rules_shown_files"), "((spec_topped a0 a1 a2 0) = 1)", "reached_rules", r"spec_topped a0 a1 a2 0 = 1"),
            ("letters of fixed words", ("spec_reads_as", "spec_fixed_name_at"), letters, "name_letters", r"spec_all_letters .* = 1"),
            ("a reference to nothing", ("spec_read_line",), referred, "read_rightly", r"spec_referred .* = 1"),
            ("arguments of fixed types", ("spec_known_name",), bare, "bare_given", r"spec_ended .* = 1"),
        )
        found = {}

        def variants(session, common, folder, node):
            reference = (folder / "reference.thy").read_bytes()
            for i, (name, names, old, step, _) in enumerate(rows):
                proof = page.theorem(step)
                for changed in (step, *names):
                    proof = page.loose(proof, changed)
                whole = page.loosened(reference, old, old, *names)
                session.candidate.build(f"kept{i}", [*common, node], [whole + proof])
                text = page.loosened(reference, old, "(a0 = a0)", *names)
                try:
                    session.candidate.build(f"gap{i}", [*common, node], [text + proof])
                except verify.Rejected as e:
                    found[name] = str(e.__cause__ or e)

        self.concluded(self.provable("said"), "every_line_holds", entry="tests/shown_use", after=variants)
        for name, _, _, step, goal in rows:
            with self.subTest(open=name):
                self.assertIn(f"loose_{step}: ", found[name])
                self.assertRegex(found[name].rsplit("|-", 1)[1], goal)

    def claim_faults(self, rows, file):
        for name, entry, old, new in rows:
            with self.subTest(change=name):
                plain, changed = self.one_claim(entry), self.one_claim(entry, file, old, new)
                self.assertNotEqual(plain, changed)
                self.why_wrong(plain, changed, "cannot prove")

    @parts(
        (
            "round",
            "known_logic",
            "sha256",
            "    return ((x >> 17 |",
            "    return ((x >> 16 |",
        ),
        ("mark", "known_logic", "sha256", "    tail[i] = 128;", "    tail[i] = 127;"),
        (
            "length",
            "known_logic",
            "sha256",
            "text.len() * 8 >> x",
            "text.len() * 4 >> x",
        ),
        ("word", "known_logic", "verdict", " && m[SUM + 7] == 394730507;", ";"),
        (
            "option",
            "first_name",
            "verdict",
            "if first != DIGEST_WORD || four",
            "if four",
        ),
        (
            "range",
            "next_file",
            "verdict",
            "word_after(args, v)",
            "word_after(args, end)",
        ),
        (
            "stopped",
            "holrecords",
            "holrecords",
            "    while from < args.len()\n",
            "    while from + 1 < args.len()\n",
        ),
        ("last", "holrecords", "holrecords", "        mark = got;\n", ""),
        (
            "ended",
            "holrecords",
            "holrecords",
            "result.2 == ACCEPTED ==> io.ended == 1 && begun",
            "result.2 == ACCEPTED ==> begun",
        ),
        (
            "uncounted",
            "one_file",
            "holrecords",
            "m[0] >= NONE || g <= from",
            "g <= from",
        ),
        key=0,
    )
    def test_start_faults(self, rows):
        """Mistakes in the hash of the first file and in the loop over the files."""
        for name, entry, file, old, new in rows:
            with self.subTest(change=name):
                self.why_wrong(self.one_claim(entry), self.one_claim(entry, file, old, new), "cannot prove")

    def test_the_proved_checker(self):
        page = (ROOT / "docs/programs/checker.md").read_text()
        for system in ("linux", "macos"):
            known = proved.sums(system)
            data = proved.image(system)
            self.assertEqual(digest(data), known["image.bin"])
            self.assertIn(f"`{known['image.bin']}`", page)
            told = (proved.HOME / system / "page.thy").read_bytes()
            self.assertEqual(digest(told), known["page.thy"])
            self.assertEqual(sum(n.endswith(".holproof") for n in known), 57)
        home = self.work / "proved"
        shutil.copytree(proved.HOME, home)
        name = home / SYSTEM / ("holrecords" if SYSTEM == "linux" else "image.bin")
        data = bytearray(name.read_bytes())
        data[-100] ^= 1
        name.write_bytes(data)
        with mock.patch.object(proved, "HOME", home):
            with self.assertRaisesRegex(Rejected, "not the proved one"):
                proved.link(SYSTEM, self.work / "changed")
        folder = self.work / "proof"
        folder.mkdir()
        (folder / "00-base.holproof").write_bytes(b"other")
        with self.assertRaisesRegex(Rejected, "00-base.holproof is another file"):
            proved.proofs("linux", folder)
        host = verify.proved_native(BIN)
        logic = ["--logic", CORE / "examples/checker/logic.trace"]
        base = self.session.base[0].path
        run = subprocess.run([host, *logic, base], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        lines = Path(base).read_bytes().splitlines(keepends=True)
        k = next(i for i, x in enumerate(lines) if x.startswith(b"lemma "))
        wrong = self.work / "wrong.holproof"
        lines[k] = lines[k].rsplit(b" ", 1)[0] + b" 1\n"
        wrong.write_bytes(b"".join(lines[: k + 1]))
        run = subprocess.run([host, *logic, wrong], capture_output=True, text=True)
        self.assertEqual(run.returncode, 1, run.stderr)

    def test_records_keep_their_contract(self):
        kernel = "terms", "trace", "replay", "moved", "forget"
        texts = {n: example(n).decode() for n in kernel}
        less = 1 << 26, 1 << 20
        texts["replay"] = texts["replay"].replace(
            f"const NODE_ROOM: usize = {less[0]};",
            f"const NODE_ROOM: usize = {less[1]};",
        )
        tables = "COVERS RESULTS PARTS CODES LOG BOOK WORDS TABLE".split()
        for i, table in enumerate(tables, 1):
            old = re.search(rf"^const {table}: usize = (\d+);", texts["replay"], re.M)
            place = int(old[1]) - 2 * min(i, 5) * (less[0] - less[1])
            new = f"const {table}: usize = {place};"
            texts["replay"] = texts["replay"].replace(old[0], new)

        def chosen(name, file, forget=texts["forget"]):
            own = forget if file == "forget" else texts[file]
            own = own.replace(f"\nfn {name}(", f"\npub fn {name}(")
            used = [texts[n].encode() for n in re.findall(r"^use (\w+);", own, re.M)]
            return self.session.choose(own.encode(), name, used)

        def header(forget):
            parts = [*list(texts.values())[:-1], forget]
            made, rules = clauses.header(parts, "trace_forget")
            (self.work / "clauses.h").write_text(made)
            return rules

        logic = EXAMPLES / "checker/logic.trace"
        small = [CORE / f"tests/traces/{x}.trace" for x in ("fair", "refute")]
        traces = [logic, self.session.base[0].path, *small]
        host, flags = CORE / "tests/forget.c", [f"-I{self.work}", "-pthread"]
        names = {
            "trace_read": "trace",
            "trace_begin": "replay",
            "trace_check": "replay",
        }
        sources = {name: chosen(name, file) for name, file in names.items()}
        rules = header(texts["forget"])
        exe = self.natives(
            host,
            {**sources, "trace_forget": chosen("trace_forget", "forget")},
            flags=flags,
        )
        run = subprocess.run([exe, *traces], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(len(run.stdout.splitlines()), 4)
        flags += [self.work / f"native-{name}/body.o" for name in names]

        def broken(forget, at):
            found = header(forget)
            source = {"trace_forget": chosen("trace_forget", "forget", forget)}
            exe = self.natives(host, source, flags=flags)
            run = subprocess.run([exe, *traces], capture_output=True, text=True)
            self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
            rule = found[int(run.stdout.splitlines()[-1].split()[4]) - 1]
            self.assertIn(at, rule)

        for old, new, at in (
            (
                "let k6 = move_told(m, w[NAMED..NAMED + NAMED_ROOM], n);",
                "let k6 = true;",
                "NAMED..REPORT",
            ),
            (
                "if k == THM { u = RECALL; }",
                "",
                "earned(",
            ),
            (
                "v = height_of(m, k, a[i * 8 + 6], j);",
                "v = a[i * 8 + 6];",
                "",
            ),
            (
                "    w[AGE] = w[AGE] + 1;\n",
                "",
                "s[AGE]",
            ),
            (
                "let z = moved_part(m, three, z0, j);",
                "let z = z0;",
                "",
            ),
            (
                "    w[WITNESS] = 0;\n",
                "",
                "s[WITNESS] == 0",
            ),
            (
                "    w[LASTN] = NONE;\n",
                "    w[LASTN] = NONE;\n    w[HIDDEN] = 1;\n",
                "HIDDEN..WITNESS",
            ),
            (
                "let g3 = move_open(m, w[SEALS..CASTS], f, open, n);",
                "let g3 = true;",
                "seal_row",
            ),
            (
                "let g2 = move_singles(m, w, n);",
                "let g2 = true;",
                "DIGITS",
            ),
            (
                "let g2 = forget_tables(m, w, b, told, n, to);",
                "let g2 = forget_tables(m, w, b, told, n, to);\n    c[RESULTS - CASTS] = ALWAYS;",
                "RESULTS + i",
            ),
            (
                "let g2 = forget_tables(m, w, b, told, n, to);",
                "let g2 = forget_tables(m, w, b, told, n, to + 1);",
                "came(",
            ),
            (
                "let g2 = forget_tables(m, w, b, told, n, to);",
                "let g2 = forget_tables(m, w, b, told, n, to);\n    c[RESULTS - CASTS + n * 2] = ALWAYS;",
                "old(s[RESULTS + i])",
            ),
            (
                "    if g == false { return false; }\n    assert forall i in low..n:",
                "    if g == false { return false; }\n    s[OWNERS] = 1;\n    assert forall i in low..n:",
                "LOG + NODE_ROOM..BOOK",
            ),
            (
                "result == true && old(s[FILE]) > 1 ==> s[AGE] ==",
                "result == true ==> s[AGE] ==",
                "s[AGE]",
            ),
        ):
            with self.subTest(change=new or old):
                self.assertEqual(texts["forget"].count(old), 1, old)
                broken(texts["forget"].replace(old, new), at)
        self.assertGreater(len(rules), 25)

    def small_records(self, name, *sizes):
        folder = self.work / name
        folder.mkdir()
        path = EXAMPLES / "holrecords.pel"
        for file in (path, *verify.used_files(path)):
            shutil.copy(file, folder)
        undone.small(folder, *sizes)
        rooms = CHECKER_ROOMS
        source = folder / "holrecords.pel"
        program.build(source, "holrecords", SYSTEM, folder / "run", rooms)
        return folder / "run"

    def test_all_receivers_read_the_same_texts(self):
        """The Go, Python and Pel checkers give one verdict on each text."""
        small = self.small_records("spelling", 4000, 30000, 1000, 800)
        go = self.work / "pel-check"
        subprocess.run(["go", "build", "-o", go, ROOT / "hol/check.go"], check=True)
        natives = {
            "proved": verify.proved_native(BIN),
            "holrecords": build_native(BIN),
            "small parts": small,
        }
        readers = spelling.Receivers(small.parent, go, natives)
        refused, accepted = spelling.refused(), spelling.accepted()
        self.assertGreater(len(refused), 250)
        made = readers.judge({name: text for name, (text, _) in refused.items()})
        for name, (_, line) in refused.items():
            with self.subTest(refused=name):
                for reader, (status, place, said) in made[name].items():
                    self.assertEqual((status, place), (1, line), (reader, said))
        for name, answers in readers.judge(accepted).items():
            with self.subTest(accepted=name):
                for reader, (status, _, said) in answers.items():
                    self.assertEqual(status, 0, (reader, said))
        proof = spelling.opening(self.session.base[0].path, 600)
        texts = {"unchanged": proof, **spelling.changed(proof, 800, 5)}
        verdicts = []
        for name, answers in readers.judge(texts).items():
            with self.subTest(changed=name):
                found = {status for status, _, _ in answers.values()}
                self.assertEqual(len(found), 1, answers)
                self.assertLessEqual(found, {0, 1}, answers)
                go_line, python_line = (answers[x][1] for x in ("Go", "Python"))
                self.assertEqual(go_line, python_line, answers)
                verdicts.append(min(found))
        self.assertEqual(verdicts[0], 0)
        self.assertGreater(verdicts.count(0), 5)
        self.assertGreater(verdicts.count(1), 500)

    def test_all_readers_give_one_tree(self):
        """The Go and Python checkers keep the statement that each line writes."""
        paths = [p.path for p in self.session.base]
        paths += [CORE / "tests/traces" / f"{x}.trace" for x in ("fair", "refute", "hidden")]
        text = trees.ask("text", paths)
        self.assertGreater(len(text), 3000)
        self.assertEqual(trees.ask("python", paths), text)
        self.assertEqual(trees.ask("go", paths), text)

    def test_records_give_the_same_verdicts(self):
        logic = ("--logic", EXAMPLES / "checker/logic.trace")
        traces = [p.path for p in self.session.base]
        small = self.small_records("parts", 524288, 1048576, 1048576, 60000)
        hosts = verify.proved_native(BIN), build_native(BIN), small
        rng = random.Random(3)
        lines = traces[2].read_text().splitlines(keepends=True)
        files = sorted((CORE / "tests/traces").glob("*.trace"))
        for i in range(12):
            some = list(lines)
            while True:
                k = rng.randrange(1, len(some) - 1)
                words = some[k].split()
                if words[-1].isdigit():
                    break
            if i % 4 == 0:
                some[k], some[k + 1] = some[k + 1], some[k]
            elif i % 4 == 1:
                del some[k]
            else:
                words[-1] = str(int(words[-1]) + rng.choice((1, 2)))
                some[k] = " ".join(words) + "\n"
            files.append(self.work / f"changed{i}.trace")
            files[-1].write_text("".join(some))
        first = lines.index("begin\n")
        same = "c T 0\nc = 2\nREFL 0\na 1 0\na 2 0\n{} twice 0 3\n"
        other = "b 0 0\nl 1 0\nc = 4\nREFL 1\na 2 1\na 3 1\n{} twice 0 4\n"
        same = "begin\nta bool\nta fun 0 0\nta fun 0 1\n" + same
        other = (
            "begin\nta bool\nta fun 0 0\nta fun 1 0\nta fun 0 1\nta fun 1 2\n" + other
        )
        twice = set()
        for i, (old, new, after) in enumerate(
            (
                ("theorem", "theorem", same),
                ("lemma", "theorem", same),
                ("theorem", "lemma", same),
                ("theorem", "theorem", other),
                ("lemma", "theorem", other),
                ("theorem", "lemma", other),
            )
        ):
            files.append(self.work / f"twice{i}.trace")
            whole = [
                *lines[:first],
                same.format(old),
                *lines[first:-1],
                after.format(new),
                lines[-1],
            ]
            files[-1].write_text("".join(whole))
            if after is other:
                twice.add(files[-1])
        table = "ta bool\nta fun 0 0\nta fun 0 1\nc T 0\nc = 2\na 1 0\na 2 0\n"
        make = f"begin\n{table}REFL 0\nseal 900000 0\n"
        use = f"begin\n{table}SEALED 900000\ntheorem used{{}} 0 3\n"
        twice_sealed = b"the number is already sealed"
        unsealed = b"no theorem is sealed under this number"
        cases = {
            "far": ([make], [use.format(1)], b""),
            "often": ([make, use.format(1)], [use.format(2), use.format(3)], b""),
            "again": ([make], [make, use.format(1)], twice_sealed),
            "again after use": ([make, use.format(1)], [make], twice_sealed),
            "before": ([use.format(1)], [make], unsealed),
            "never made": ([], [use.format(1)], unsealed),
        }
        sealed = {}
        plain = traces[0].read_text().splitlines(keepends=True)
        truth = next(i for i, x in enumerate(plain) if x.startswith("define T "))
        start = plain.index("begin\n", truth)
        for name, (front, back, wanted) in cases.items():
            files.append(self.work / f"sealed {name}.trace")
            files[-1].write_text(
                "".join([*plain[:start], *front, *plain[start:-1], *back, plain[-1]])
            )
            sealed[files[-1]] = wanted
        seen, undos = set(), 0
        for file in files:
            with self.subTest(file=file.name):
                before = [] if file in sealed else traces[:2]
                command = [*logic, *before, file]
                plain, *others = (
                    subprocess.run([x, *command], capture_output=True) for x in hosts
                )
                for other in others:
                    lines = other.stderr.splitlines(keepends=True)
                    kept = [x for x in lines if not x.startswith(b"undo ")]
                    undos += len(lines) - len(kept)
                    self.assertEqual(plain.returncode, other.returncode, other.stderr[-500:])
                    self.assertEqual(plain.stderr, b"".join(kept))
                    if plain.returncode == 0:
                        shown = (x.stdout.splitlines() for x in (plain, other))
                        names = ([y for y in x if y[:2] == b"  "] for x in shown)
                        self.assertEqual(*names)
                seen.add(plain.returncode)
                if file.name.startswith("twice"):
                    self.assertEqual(plain.returncode, int(file in twice))
                    why = b"this file states something else under the same name"
                    self.assertEqual(why in plain.stderr, file in twice)
                if file in sealed:
                    self.assertEqual(plain.returncode, int(sealed[file] != b""))
                    self.assertIn(sealed[file], plain.stderr)
        self.assertEqual(seen, {0, 1})
        self.assertGreater(undos, 50)

    def test_undoing_a_part_leaves_nothing_behind(self):
        small = self.small_records("undone", 4000, 30000, 1000, 800)
        folder = small.parent
        plain, whole = verify.proved_native(BIN), build_native(BIN)
        logic = EXAMPLES / "checker/logic.trace"
        files = folder / "files"
        jobs = [(s, whole, plain, {"small": small}, logic, files, None) for s in range(40)]
        refused = 0
        with ThreadPoolExecutor(4) as pool:
            for stat, trouble in pool.map(undone.case, jobs):
                self.assertEqual(trouble, [])
                refused += stat["small refused after an undo"]
        self.assertGreater(refused, 300)
        file = folder / "unclosed.trace"
        file.write_text(undone.unclosed(5000))
        for exe, status, why in (plain, 0, ""), (whole, 0, ""), (small, 2, "ends inside a block"):
            code, _, said, _ = undone.ask(exe, logic, [file])
            self.assertEqual((code, why in said), (status, True), said)

    def test_trace_command(self):
        logic = EXAMPLES / "checker/logic.trace"
        host = [self.checker("own"), "--logic", logic]
        traces = [p.path for p in self.session.base]
        run = subprocess.run([*host, *traces], capture_output=True, timeout=300)
        self.assertEqual((run.returncode, run.stderr), (0, b""))
        shown = []
        for path in (logic, *traces):
            found = re.findall(
                rb"^(?:lemma|theorem) (\S+)", path.read_bytes(), re.MULTILINE
            )
            shown.append((b"%s: %d theorems, " % (bytes(path), len(found)), found))
        rows = run.stdout.splitlines()
        for head, found in shown:
            count = rows.pop(0 if head.startswith(bytes(logic)) else len(found))
            self.assertTrue(count.startswith(head), count)
            self.assertEqual(rows[: len(found)], [b"  " + x for x in found])
            del rows[: len(found)]
        self.assertEqual(rows, [])
        missing = self.work / "missing"
        loose = CORE / "tests/traces/loose.trace"
        for args in (
            host[:1],
            [host[0], loose],
            [host[0], logic, loose],
            [*host[:2], loose, logic],
            [*host, missing],
            [*host, ROOT],
        ):
            run = subprocess.run(args, capture_output=True, timeout=300)
            self.assertEqual(run.returncode, 2)
            self.assertTrue(run.stderr)
        lines = traces[0].read_text().splitlines()[:30000]
        while lines[-1].split()[0] not in ("seal", "define", "lemma", "theorem"):
            lines.pop()
        self.compare(lines, *host)
        self.witnesses(*host)
        defined = [i for i, line in enumerate(lines) if line.startswith("define ")]
        file = self.work / "defined.trace"

        fair = CORE / "tests/traces/fair.trace"

        def judge(text, *more):
            file.write_text("\n".join([*text, "end", ""]))
            return subprocess.run([*host, file, *more], capture_output=True).returncode

        own = subprocess.run([*host, CORE / "tests/traces/own.trace"], capture_output=True)
        self.assertEqual(own.returncode, 1)
        self.assertIn(b"own.trace:15: ", own.stderr)
        once = fair.read_text().splitlines()[:-1]
        self.assertTrue(once[-1].startswith("theorem "))
        self.assertEqual(judge(once), 0)
        self.assertEqual(judge([*once, once[-1]]), 0)
        self.assertEqual(judge([*once[:-1], "lemma fair 9 14", once[-1]]), 0)
        other = (CORE / "tests/traces/refute.trace").read_text().splitlines()[:-1]
        twice = [*once, "begin", *other[1:-1], other[-1].replace("refuted", "fair")]
        for text, line, why in (
            (["pel-hol-2"], 1, "unknown format, expected pel-hol-4"),
            (["pel-hol-3"], 1, "the old format pel-hol-3, make the proof again"),
            ([*once[:3], "word 1"], 4, "unknown kind of line"),
            ([*once[:3], "v x"], 4, "the words do not fit this kind of line"),
            ([*once[:3], "a 900 1"], 4, "a reference to a type, term or theorem"),
            ([*once, "ta ind"], len(once) + 2, "the file ends inside a block"),
            ([*once, "end", "begin"], len(once) + 2, "a line after the last line"),
            (twice, len(twice), "this file states something else under the same"),
        ):
            judge(text)
            run = subprocess.run([*host, file], capture_output=True, text=True)
            self.assertIn(f"{file}:{line}: {why}", run.stderr)
            at_fault = [*text, "end"][line - 1]
            self.assertTrue(run.stderr.endswith(f"\n  {at_fault}\n"), run.stderr)
        first, last = defined[0], defined[9]
        self.assertEqual(judge(lines, fair), 0)
        self.assertEqual(judge(lines[: last + 1]), 1)
        self.assertEqual(judge(lines[: last + 1], fair), 0)
        self.assertEqual(judge(lines[:last], fair), 1)
        self.assertEqual(judge(lines[: defined[8] + 1], fair), 1)
        for place in defined[:10]:
            self.assertEqual(judge(lines[:place] + lines[place + 1 :], fair), 1)
            self.assertEqual(judge(lines[: place + 1] + lines[place:], fair), 1)
        for line in ("AXIOM infinity", "NAMED %truth", "DEF T"):
            text = lines[:first] + [line] + lines[first : last + 1]
            self.assertEqual(judge(text, fair), 1)

        for name, old, new in (
            (
                "term_line",
                "variable(h, a, q, s, x, t)",
                "variable(h, a, q, s, x + 1, t)",
            ),
            ("report", "REPORT + n * 2, x)", "REPORT + n * 2, x + 1)"),
            ("log_line", "s[TERMS + x], x, 1)", "s[TERMS], x, 1)"),
        ):
            with self.subTest(name=name, new=new):
                text = altered(example("replay").decode(), name, old, new).encode()
                exe = self.checker(name, text)
                shown = subprocess.run([exe, *host[1:], traces[0]], capture_output=True)
                self.assertEqual(shown.returncode, 1)
                self.assertIn(b"the second look found a difference", shown.stderr)

    def test_trace_contexts(self):
        logic = EXAMPLES / "checker/logic.trace"
        host = [build_native(BIN), "--digest", "--logic", logic]
        traces = [p.path for p in self.session.base]
        shown = subprocess.check_output([*host, *traces[:3]], text=True).splitlines()
        rows = [x for x in shown if not x.startswith("  ")]
        for row, path in zip(rows, [logic, *traces[:3]], strict=True):
            self.assertTrue(row.endswith(f", sha256 {digest(path.read_bytes())}"), row)
        lone = CORE / "tests/traces/fair.trace"
        for hidden, last, status in (
            ([], traces[2], 0),
            (["--hide", "3"], traces[2], 2),
            (["--hide", "2-3"], traces[2], 2),
            (["--hide", "2"], traces[2], 1),
            (["--hide", "1-2"], traces[2], 1),
            (["--hide", "1"], lone, 0),
            (["--hide", "0"], lone, 2),
            (["--hide", "2-1"], lone, 2),
            (["--hide", "x"], lone, 2),
            (["--hide"], lone, 2),
        ):
            with self.subTest(hidden=hidden, last=last.name):
                run = subprocess.run(
                    [*host, *traces[:2], *hidden, last], capture_output=True
                )
                self.assertEqual(run.returncode, status, run.stderr)

    def test_native_receiver(self):
        src, api = example("copy_bytes"), declaration("copy_bytes")
        names = ("copy_if_fits", "copy_value")
        impls, decls = map(caller, names), [declaration(x) for x in names]
        out = self.work / "layers"
        native = build_native(BIN)
        with Session(BIN, ROOT / "prover/theories", native=native) as session:
            made = session.check(src, output=out, interface=api, callers=list(impls))
            self.assertTrue(made["Pel"])
            self.assertEqual(len(made["Layers"]), 2)
            got = session.receive(None, out, interface=api, callers=decls)
            self.assertTrue(got["Pel"])
        with Session(BIN, ROOT / "prover/theories", native=native, apart=True) as apart:
            made = apart.check(example("cover"))
            self.assertGreater(len(made["Pieces"]), 1)
            self.assertTrue(made["Pel"])
        base = [(p.path, p.sha) for p in self.session.base]
        roles = ["reference", "demands", "source", "candidate", "delivery"]
        roles += ["policy", "client", "policy1", "caller1", "assembly1"]
        roles += ["policy2", "caller2", "assembly2"]
        files = [out / f"{x}.holproof" for x in roles]
        nodes = [Proof(*x, "") for x in base]
        nodes += [Proof(x, digest(x.read_bytes()), "") for x in files]
        binary = out / "body.bin"
        sha = digest(binary.read_bytes())
        check_native(native, nodes, binary, sha)
        other = self.work / "other.bin"
        other.write_bytes(binary.read_bytes()[:-4] + bytes(4))

        def edited(i, old, new):
            path = self.work / "edited.holproof"
            text = nodes[i].path.read_bytes()
            self.assertEqual(text.count(old), 1, old)
            path.write_bytes(text.replace(old, new))
            return [
                *nodes[:i],
                Proof(path, digest(path.read_bytes()), ""),
                *nodes[i + 1 :],
            ]

        def exchanged(i, j):
            some = list(nodes)
            some[i], some[j] = some[j], some[i]
            return some

        with self.assertRaisesRegex(Undecided, "no room for more terms"):
            check_native(self.checker("small", nodes=30000), nodes, binary, sha)
        with self.assertRaises(Undecided):
            check_native(self.work / "absent", nodes, binary, sha)

        wrong = [*nodes[:9], Proof(nodes[9].path, nodes[8].sha, ""), *nodes[10:]]
        for name, files, image, cause in (
            ("image", nodes, other, "a different image"),
            ("digest", wrong, binary, "changed proof"),
            ("count", nodes[:-1], binary, "invalid proof count"),
            ("label", edited(9, b"theorem delivered", b"theorem reached"), binary, ""),
            (
                "source",
                edited(7, b"theorem source_valid", b"lemma x"),
                binary,
                "one theorem",
            ),
            ("callers", exchanged(13, 16), binary, ""),
            ("roles", exchanged(8, 11), binary, ""),
        ):
            with self.subTest(name=name), self.assertRaisesRegex(Rejected, cause):
                check_native(native, files, image, digest(image.read_bytes()))

    def test_native_receiver_of_a_program(self):
        path = EXAMPLES / "json_check.pel"
        source = self.session.choose(path.read_bytes(), "json_check", imports(path))
        for native in (verify.proved_native(BIN), build_native(BIN)):
            claim = self.work / "claim"
            with Session(
                BIN, ROOT / "prover/theories", native=native, claim=claim
            ) as session:
                made = session.check(source)
            self.assertTrue(made["OK"] and made["Pel"])
            told = claim.read_text()
            self.assertIn("\ntheorem delivered: guaranteed body", told)
            self.assertIn("spec_finished (spec_state ", told)

    def test_command_meets_the_sizes_of_the_checker(self):
        own = example("replay").decode()
        body = own.index("\n{", own.index("pub fn trace_check(")) + 1
        end = own.index("\n}\n", body)
        own = own[:body] + "{\n    return (0, 0);" + own[end:]
        command = example("verdict").decode()
        sizes = re.findall(r"^const (?:HEAD|STORE|MEMO|STATE): .*$", command, re.M)
        self.assertEqual(len(sizes), 4)
        parts = "m[MEMO..STATE], m[STATE..m.len()]"
        probe = f"""use terms;
use trace;
use replay;

{chr(10).join(sizes)}

pub fn probe(m: &mut [u32]) -> usize
    stack 4096
    requires m.len() == {CHECKER_ROOMS["m"] // 4}
{{
    let clear = trace_begin({parts});
    let (good, line) = trace_check(m[HEAD..STORE], m[STORE..MEMO], {parts});
    return good;
}}
"""
        for name in ("HEAD..STORE], m[STORE..MEMO", "trace_begin", "trace_check"):
            self.assertIn(name, command + example("parts").decode())

        def check(replay):
            used = (example("terms"), example("trace"), replay.encode())
            self.session.check(self.session.choose(probe.encode(), "probe", used))

        check(own)
        bound = "a.len() <= 536870912"
        self.assertEqual(own.count(bound), 1)
        with self.assertRaisesRegex(Rejected, "precondition"):
            check(own.replace(bound, "a.len() <= 268435456"))

    def test_receivers_must_agree(self):
        out = self.work / "sent"
        src = example("exchange")
        with Session(BIN, ROOT / "prover/theories", native="unused") as session:
            with mock.patch.object(verify, "check_native") as native:
                self.assertTrue(session.check(src, output=out)["Pel"])
                native.side_effect = Rejected("no")
                with self.assertRaisesRegex(Disagreement, "holrecords refuses"):
                    session.receive(src, out)
                native.side_effect = Undecided("full")
                with self.assertRaisesRegex(Undecided, "full"):
                    session.receive(src, out)
                proof = out / "delivery.holproof"
                proof.write_bytes((out / "candidate.holproof").read_bytes())
                with self.assertRaises(Rejected):
                    session.receive(src, out)
                native.side_effect = None
                with self.assertRaisesRegex(Disagreement, "Go refuses"):
                    session.receive(src, out)

    def test_sha256(self):
        host = self.natives(CORE / "tests/sha256.c", {"sha256": example("sha256")})
        text = bytes(random.Random(1).randbytes(1 << 20))
        for size in (0, 1, 55, 56, 63, 64, 65, 119, 120, 128, 1000, len(text)):
            made = subprocess.check_output([host, str(size)], input=text[:size])
            self.assertEqual(made.decode(), digest(text[:size]))

    def test_trace_second_look(self):
        logic = EXAMPLES / "checker/logic.trace"
        loose = (
            "    if s[FILE] == 1 { let set7 = poke(h, a, q, s, LOOSE, 1); return 0; }\n"
        )
        for trace, *edits in (
            ("swap", ("place_var", "before(w, x, y)", "before(w, y, x)")),
            (
                "arity",
                ("type_line", "if m != 3 { return NONE; }", ""),
                ("type_line", " || s[SORTS + x * 4 + 3] != m - 1", ""),
            ),
            ("mist", ("typed_by", "if g == false { return false; }", "")),
            (
                "open",
                ("define", "if a[t * 8 + 5] != 0 || a[t * 8 + 6] != 0", "if t == 0"),
                ("define", "if d == NONE { return NONE; }", ""),
            ),
            (
                "loose",
                ("visible", "s[FILE] != 1", "s[FILE] != 1 && x != 32 && x != 33"),
                ("open_file", loose, "    let set7 = poke(h, a, q, s, LOOSE, 1);\n"),
            ),
        ):
            with self.subTest(trace=trace):
                text = example("replay").decode()
                for name, old, new in edits:
                    text = altered(text, name, old, new)
                exe = self.checker(trace, text.encode())
                file = CORE / f"tests/traces/{trace}.trace"
                run = subprocess.run([exe, "--logic", logic, file], capture_output=True)
                self.assertEqual(run.returncode, 1, run.stdout)

    def accept(self, source, wait=True):
        key = digest(source)
        if key not in self.known:
            tools = [stamp(BIN / name) for name in ("pel-core", "pel-prover")]
            shelf = digest("".join([key, *tools]).encode())
            try:
                if not once(shelf, lambda: self.session.check(source), wait):
                    self.addCleanup(self.accept, source)
                    return
                self.known[key] = None
            except Rejected as e:
                self.known[key] = str(e)
        if self.known[key] is not None:
            self.fail(f"the unchanged source is refused: {self.known[key]}")

    def open_claim(self, plain, changed, name):
        """What the change leaves open in its own function, the called ones by contract; None if the whole program must decide."""

        def closed():
            try:
                told = self.session.open(plain, name)
            except Rejected as e:
                told = str(e)
            if told is not None:
                raise Unclear(told)

        tools = [stamp(BIN / tool) for tool in ("pel-core", "pel-prover")]
        try:
            once(digest("".join([digest(plain), name, *tools]).encode()), closed)
        except Unclear as e:
            print(f"the whole program decides for {name}: {str(e).splitlines()[0][:200]}")
            return None
        try:
            return self.session.open(changed, name)
        except Rejected as e:
            return None if NO_CLAIMS in str(e) else str(e)

    def why_wrong(self, plain, changed, cause):
        """Why the changed program is wrong: from its changed function alone if that decides, else from the whole program."""
        self.accept(plain, wait=False)
        kind, name = changed_in(plain, changed)
        text = None
        alone = name not in ONLY_WHOLE and not set(kind.split()) & {b"spec", b"lemma", b"inline"}
        if len(plain) > LARGE and alone:
            text = self.open_claim(plain, changed, name.decode())
        if text is None:
            with self.assertRaisesRegex(Rejected, cause) as caught:
                self.session.check(changed)
            text = str(caught.exception)
        self.assertRegex(text, cause)
        return text

    def test_a_planted_fault_that_passes_fails_its_test(self):
        """The function alone decides, then the whole program; a fault that passes both, or a wrong control, is told."""
        leaf = b"fn half(x: usize) -> usize\n    requires x < 1000\n    ensures result <= x\n{ return x / 2; }\n"
        head = b"pub fn work(s: &mut [u8], x: usize) -> usize\n    ensures result <= s.len()\n{\n"
        loop = b"    let mut n = 0;\n    for i in 0..s.len()\n        invariant n <= i\n    {\n        s[i] = 0;\n        n = n + 1;\n    }\n"
        plain = leaf + head + loop + b"    if x < 1000 { let h = half(x); if h <= n { return h; } }\n    return n;\n}\n"
        plain = self.session.choose(plain, "work")
        self.assertIsNone(self.session.open(plain, "work"))
        faults = {
            "postcondition": (b"    return n;\n", b"    return n + 1;\n"),
            "precondition": (b"if x < 1000 {", b"if x < 1001 {"),
            "invariant": (b"n = n + 1;", b"n = n + 2;"),
            "access": (b"s[i] = 0;", b"s[i + 1] = 0;"),
        }
        for kind, (old, new) in faults.items():
            self.assertEqual(plain.count(old), 1)
            changed = plain.replace(old, new)
            with self.subTest(kind=kind), mock.patch(f"{__name__}.LARGE", 0):
                with mock.patch.object(self.session, "check", side_effect=AssertionError("asked for the whole program")):
                    with mock.patch.object(self, "accept"):
                        self.assertRegex(self.why_wrong(plain, changed, UNPROVED), kind)
                with mock.patch.object(self.session, "open", return_value=None):
                    self.assertRegex(self.why_wrong(plain, changed, UNPROVED), kind)
                    with mock.patch.object(self.session, "check"), self.assertRaisesRegex(AssertionError, "Rejected not raised"):
                        self.why_wrong(plain, changed, UNPROVED)
                with (
                    mock.patch.dict(os.environ, PEL_SHARED=""),
                    mock.patch.object(self.session, "open", return_value="line 1: cannot prove anything") as refused,
                ):
                    self.assertRegex(self.why_wrong(plain, changed, UNPROVED), kind)
                    refused.assert_called_once_with(plain, "work")
        with mock.patch(f"{__name__}.LARGE", 0), self.assertRaisesRegex(AssertionError, "Rejected not raised"):
            self.why_wrong(plain, plain.replace(b"    return n;\n", b"    return n + 0;\n"), UNPROVED)
        weak = plain.replace(b"ensures result <= x\n", b"ensures result <= x + 1\n")
        self.assertIsNone(self.session.open(weak, "half"))
        with self.assertRaisesRegex(Rejected, NO_CLAIMS):
            self.session.open(plain, "nobody")
        spare = plain.replace(b"{ return x / 2; }\n", b"{ return x / 2; }\nfn third(x: usize) -> usize\n    ensures result <= x\n{ return x / 3; }\n")
        spare = spare.replace(b"let h = half(x);", b"let h = third(x);")
        self.assertIsNone(self.open_claim(spare, spare.replace(b"fn third", b"fn fourth").replace(b"third(x)", b"fourth(x)"), "third"))

    @unittest.skipUnless(os.environ.get("PEL_LONG"), "seven large programs, once before each pull request: set PEL_LONG=1")
    def test_the_prover_refuses_each_kind_of_fault(self):
        """The other tests stop where the search finds an open claim; here the prover gets that claim of a large program."""
        for kind, name in (
            ("postcondition", "test_commands_keep_faults"),
            ("precondition [(]", "test_lookup_touch_faults"),
            ("precondition of the call", "test_commands_remaining_faults"),
            ("assertion", "test_put_vacate_faults"),
            ("invariant", "test_commands_count_all_faults"),
            ("subtraction", "test_lookup_find_faults"),
            ("access", "test_zstd_readers_weights_faults"),
        ):
            refused, build, wrong = [], verify.Prover.build, self.why_wrong

            def seen(prover, *args, **more):
                try:
                    return build(prover, *args, **more)
                except verify.Unplaced as e:
                    refused.append(str(e))
                    raise

            def whole(plain, changed, cause):
                refused.clear()
                text = wrong(plain, changed, cause)
                self.assertRegex("\n".join(refused), r"checked_\d+: ", "the prover refused no claim")
                told.append(text)
                return text

            told = []
            with (
                self.subTest(kind=kind),
                mock.patch(f"{__name__}.LARGE", sys.maxsize),
                mock.patch.object(verify.Prover, "build", seen),
                mock.patch.object(self, "why_wrong", whole),
                mock.patch.object(self, "accept"),
            ):
                getattr(self, name)()
                self.assertRegex("\n".join(told), f"cannot prove (the )?{kind}")

    def refuse(self, plain, changed, cause=UNPROVED, place=None):
        self.assertNotEqual(plain, changed)
        kind, name = changed_in(plain, changed)
        if b"spec" in kind or b"lemma" in kind:
            self.fail(f"the change is in {(kind + b'fn ' + name).decode()}")
        text = self.why_wrong(plain, changed, cause)
        if place:
            source = changed.decode()
            found = refused_in(source, text)
            if "cannot prove precondition" in text and found != place:
                self.assertIn(f"{found}(", body(source, place), text)
            else:
                self.assertEqual(found, place, text)

    def alone(self, name, old=None, new=None, root=None):
        terms, replay = example("terms").decode(), example("replay").decode()
        if old is not None:
            replay = altered(replay, name, old, new)
        kernel, own, chosen = modular.isolated(terms, replay, root or name)
        return self.session.choose(own, chosen, (kernel, example("trace")))

    def helpers(self, part):
        source = example("replay").decode()
        names = [*modular.functions(source), "trace_check"]
        self.assertGreater(len(names), 140)
        for name in names[part::6]:
            with self.subTest(name=name):
                self.session.check(self.alone(name))

    def test_checker_helpers_first(self):
        self.helpers(0)

    def test_checker_helpers_second(self):
        self.helpers(1)

    def test_checker_helpers_third(self):
        self.helpers(2)

    def test_checker_helpers_fourth(self):
        self.helpers(3)

    def test_checker_helpers_fifth(self):
        self.helpers(4)

    def test_checker_helpers_sixth(self):
        self.helpers(5)

    def test_checker_statement_faults(self):
        for name, old, new, root in (
            ("same_term", "p == f && a[i * 8 + 2] == x", "p == f", "trace_check"),
            ("same_constant", "e == 0 || ", "", "trace_check"),
            ("same_new", " || a[i * 8 + 1] != y", "", "trace_check"),
            ("same_define", " || y >= n", "", "trace_check"),
            ("same_new", " || a[i * 8 + 3] != x", "", "trace_check"),
            ("ranks", "if g == false { return false; }", "", "trace_check"),
            ("same_size", "m == 0 && z == 0", "z == 0", "trace_check"),
            ("same_instance", " && a[e * 8 + 2] == p", "", "trace_check"),
            ("trace_check", "return (0, n);", "return (2, n);", "trace_check"),
            ("same_report", " && a[i * 8 + 2] == x", "", "trace_check"),
            ("found", "    if j >= k { return NONE; }\n", "", "trace_check"),
            ("agreed", "|| g[TAGS + k] != e * 8 + y", "", "trace_check"),
            ("enter", "    if e != 0 {", "    if e == 2 {", "booked"),
            ("same_constant", "|| b[x * 4 + 3] > k", "", "trace_check"),
            (
                "same_report",
                "if g[HOMES + v] != x { return false; }",
                "",
                "trace_check",
            ),
            (
                "enter_maps",
                "(b, d, k, y, i, 2, l)",
                "(b, d, k, y + 1, i, 2, l)",
                "booked",
            ),
            ("enter", "b[z * 4 + 3] = k + 1;", "b[z * 4 + 3] = 0;", "booked"),
        ):
            with self.subTest(name=name, new=new):
                plain = self.alone(name, root=root)
                self.refuse(plain, self.alone(name, old, new, root))

    def test_trace_names(self):
        source = self.session.choose(example("trace"), "trace_names")
        words = {0: b"bool", 12: b"ind", 28: b"=", 30: b"fun", 31: b"@"}
        for at, word in words.items():
            value = int.from_bytes(word, "big")
            self.assertIn(b"fixed_name(w, %d, %d, %d)" % (at, len(word), value), source)
        self.session.check(source)
        for old, new in (
            (b"if c <= 32 || w[b + i] != c", b"if c <= 32"),
            (b"if f == e + 1 {", b"if f != 0 {"),
            (
                b"        if r == false { return false; }\n        j = j + 1;",
                b"        j = j + 1;",
            ),
            (b"    if f == 2 {", b"    if f == 3 {"),
            (b"    if e >= w[0] || e > NAMES / 2", b"    if e > NAMES / 2"),
            (b"w[b + i] <= 32 || w[b + i] >= 256", b"w[b + i] >= 256"),
            (b"w[b + i] <= 32 || w[b + i] >= 256", b"w[b + i] <= 32"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_write_to_part_of_a_slice(self):
        self.session.check(b"""fn clear(d: &mut [u32]) -> usize
            requires d.len() == 8
            ensures d[0] == 0
        { d[0] = 0; return 0; }
        fn part(a: &mut [u32], d: &mut [u32]) -> usize
            requires a.len() >= 1, d.len() > 16
            ensures forall i in 0..a.len(): a[i] == old(a[i]), d[4] == 0
        { let x = clear(d[4..12]); return x; }""")

    def test_checker_helper_faults(self):
        for name, old, new in (
            ("mk", "s, c, s[AGE], s[SP])", "s, c + 1, s[AGE], s[SP])"),
            ("derive", "    if f == false { return NONE; }\n", ""),
            ("derive", "let g = s[AGE] + 1;", "let g = s[AGE];"),
            ("poke", "if i < 3 ||", "if i < 1 ||"),
            ("hold", "    if v > ROOM { return NONE; }\n", ""),
            ("remake", "    if k == NONE { return NONE; }\n", ""),
            ("cells", "while b + i < TYPES", "while b + i <= TYPES"),
            ("confirmed", "|| a[t * 8 + 1] != EMPTY", ""),
            (
                "confirmed",
                "        if s[LOOSE] == 0 && a[c * 8 + 6] != 0 { return false; }\n",
                "",
            ),
            ("run", "o = o + m + 1;", "o = o + m;"),
            (
                "run",
                "        if r == NONE { return (0, n); }\n        if n - 2",
                "        if r == NONE { return (1, n); }\n        if n - 2",
            ),
            ("mk", "    return j;", "    return i;"),
        ):
            with self.subTest(name=name, new=new):
                self.refuse(self.alone(name), self.alone(name, old, new))

    def test_changes_at_calls(self):
        footprints.caller(self)

    def test_changes_on_return(self):
        footprints.regions(self)

    def test_changes_require_entry_values(self):
        footprints.syntax(self)

    def test_calls_use_contracts_only(self):
        source = """fn quiet(s: &mut [u32]) -> usize
            requires s.len() >= 2
            ensures result <= 9
        { return 9; }
        fn caller(s: &mut [u32]) -> usize
            requires s.len() >= 2
            ensures CLAIM
        { let r = quiet(s); return r; }"""
        self.session.check(source.replace("CLAIM", "result <= 9").encode())
        for claim in ("result == 9", "s[0] == old(s[0])"):
            with self.subTest(claim=claim), self.assertRaises(Rejected):
                self.session.check(source.replace("CLAIM", claim).encode())

    def test_layouts(self):
        text = (ROOT / "docs/reference.md").read_text().split("## Layouts\n")[1]
        *_, wire = parts = text.split("```")[1:6:2]
        for part in parts:
            self.session.check(part.encode())
        for old, new in (
            ("target: u16be, position", "target: u16, position"),
            ("head.target = port", "head.source = port"),
            (", port < 65536", ""),
        ):
            changed = wire.replace(old, new)
            self.assertNotEqual(changed, wire)
            if new == "target: u16, position":
                self.session.check(changed.encode())
                changed = changed.replace("head.target = port", "head.target = port.swap_bytes() >> 48")
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(changed.encode())
        whole = "layout L { a: u32be, b: u64be }\nfn f(p: &mut [u8], x: usize, y: usize) -> usize\n"
        whole += "    requires p.len() == 12, x < 4294967296\n    ensures L::at(p).a == x, L::at(p).b == y\n"
        self.session.check(f"{whole}{{ L::at(p).b = y; L::at(p).a = x; return 0; }}".encode())
        fixed = whole.replace("L::at(p).a == x, L::at(p).b == y", "L::at(p).a == 80, L::at(p).b == 80, p[3] == 80")
        self.session.check(f"{fixed}{{ L::at(p).b = 80; L::at(p).a = 80; return 0; }}".encode())
        with self.assertRaises(Rejected):
            self.session.check(f"{fixed}{{ L::at(p).b = 80; L::at(p).a = 81; return 0; }}".encode())
        source = b"""layout Head { source: u16be, target: u16be, place: u32be, stamp: u64be }
fn wire(p: &mut [u8], port: usize, place: usize, stamp: usize) -> (usize, usize)
    requires p.len() == 24, port < 65536, place < 4294967296
{
    let head = Head::at(p);
    let seen = head.place;
    head.target = port;
    head.place = place;
    head.stamp = stamp;
    return (head.source, seen);
}
"""
        self.session.check(source)
        exe = self.native(CORE / "tests/wire.c", "wire", source)
        subprocess.run([exe], check=True)
        source = """layout Head { size: u32, kind: u16 }
        layout Mark { word: u16 at 4 }
        fn set(p: &mut [u8], at: usize) -> usize
            requires at <= 1000000, at + 8 <= p.len()
            ensures result == 7, Head::at(p, at).kind == 7
        {
            let head = Head::at(p, at);
            let mark = Mark::at(p, at);
            let before = head.kind;
            mark.word = 7;
            return head.kind;
        }"""
        self.session.check(source.encode())
        for old, new in (
            ("return head.kind", "return before"),
            ("at + 8", "at + 5"),
            ("word: u16 at 4", "word: u16 at 6"),
        ):
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new).encode())

    def test_operations_side_by_side(self):
        source = (CORE / "tests/joined.pel").read_bytes()
        names = [n.decode() for n in re.findall(rb"^pub fn (\w+)", source, re.M)]
        exe = self.natives(CORE / "tests/joined.c", dict.fromkeys(names, source))
        subprocess.run([exe], check=True, timeout=60)
        for name in names:
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name))
        for name, old, new in (
            ("above", b"(c << 3) + a.add_high(b)", b"(c << 3) + b.add_high(c)"),
            ("packed", b"(c << 8)", b"(c << 7)"),
            ("without", b"return (!a)", b"return a"),
            ("step", b"0, n + 1)", b"0, n + 2)"),
            ("sign", b"1, 0)", b"2, 0)"),
            ("joined", b"pair.low = 80", b"pair.low = 81"),
        ):
            chosen = self.session.choose(source, name)
            self.assertIn(old, chosen)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(chosen.replace(old, new, 1))

    def test_passes_an_error_on(self):
        text = (ROOT / "docs/reference.md").read_text().split("### Passing an error on\n")[1]
        source = text.split("```")[1]
        self.session.check(source.encode())
        for old, new in (
            ("result.1 == 0 ==> s.len() > 0 && result.0 == s[0] / 2 * 2", "s.len() > 0"),
            ("let x = first(s)?;", "let (x, _) = first(s);"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new).encode())

    STORE = b"""fn store(s: &mut [u8], i: usize, value: u8) -> usize
    requires i < s.len()
    ensures result == 0, s[i] == value, forall j in 0..s.len(): j != i ==> s[j] == old(s[j])
{
    s[i] = value;
    return 0;
}

"""
    CLEAN = b"""fn clean(s: &mut [u8], tag: u8, code: usize) -> error
    requires s.len() >= 1
    ensures result == code, s[0] == tag, forall i in 1..s.len(): s[i] == old(s[i])
{
    s[0] = tag;
    return code;
}

"""
    ATTEMPT = b"""fn attempt(code: usize) -> (usize, error)
    ensures result.0 == 41, result.1 == code
{
    return (41, code);
}

"""

    def test_the_arguments_of_a_deferred_call(self):
        source = self.STORE + b"""fn release(s: &mut [u8], earlier: u8, later: u8) -> u8
    requires s.len() >= 2
    ensures result == later, s[0] == earlier, s[1] == old(s[1]),
        forall j in 2..s.len(): s[j] == old(s[j])
{
    let mut at = 0;
    defer store(s, at, earlier);
    at = 1;
    s[0] = later;
    return s[0];
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer store(s, at, earlier);", b"defer store(s, at, later);"))

    def test_the_order_of_deferred_calls(self):
        source = self.STORE + self.ATTEMPT + b"""fn unwind(s: &mut [u8], code: usize) -> (usize, error)
    requires s.len() >= 3
    ensures result.1 == code,
        code != 0 ==> result.0 == 0,
        code == 0 ==> result.0 == 41,
        s[0] == 12,
        s[1] == old(s[0]),
        code == 0 ==> s[2] == 25,
        code != 0 ==> s[2] == old(s[2]),
        forall j in 3..s.len(): s[j] == old(s[j])
{
    defer store(s, 0, 12);
    defer store(s, 1, s[0]);
    s[0] = 7;
    if code != 7 {
        defer store(s, 0, 13);
        let value = attempt(code)?;
        defer store(s, 2, 25);
        return (value, 0);
    }
    return (0, 7);
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer store(s, 0, 12);", b"defer store(s, 0, 11);"))

    def test_defer_at_break_and_continue(self):
        source = self.STORE + b"""fn unwind(s: &mut [u8], stop: usize) -> usize
    requires s.len() >= 2, stop < 4
    ensures result == stop, s[0] == 99, s[1] == stop,
        forall j in 2..s.len(): s[j] == old(s[j])
{
    defer store(s, 0, 99);
    let mut i = 0;
    while i < 4
        invariant i <= stop, i > 0 ==> s[1] == i - 1,
            forall j in 2..s.len(): s[j] == old(s[j])
    {
        defer store(s, 1, i);
        if i == stop { break; }
        i = i + 1;
        continue;
    }
    return i;
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer store(s, 1, i);", b"defer store(s, 1, 0);"))

    def test_a_cleanup_error_keeps_the_first_failure(self):
        source = self.CLEAN + self.ATTEMPT + b"""fn finish(s: &mut [u8], primary: usize, a: usize, b: usize) -> (usize, error)
    requires s.len() >= 1
    ensures s[0] == 17, forall i in 1..s.len(): s[i] == old(s[i]),
        primary != 0 ==> result.1 == primary,
        primary == 0 && b != 0 ==> result.1 == b,
        primary == 0 && b == 0 ==> result.1 == a,
        result.1 != 0 ==> result.0 == 0, result.1 == 0 ==> result.0 == 41
{
    defer clean(s, 17, a)?;
    defer clean(s, 23, b)?;
    let x = attempt(primary)?;
    return (x, 0);
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer clean(s, 23, b)?;", b"defer clean(s, 23, a)?;"))

    def test_a_cleanup_at_the_end_of_a_block(self):
        source = self.CLEAN + b"""fn scoped(s: &mut [u8], code: usize, done: usize) -> (usize, error)
    requires s.len() >= 1
    ensures s[0] == 17, forall i in 1..s.len(): s[i] == old(s[i]),
        code != 0 ==> result.1 == code,
        code == 0 ==> result.1 == done,
        result.1 != 0 ==> result.0 == 0, result.1 == 0 ==> result.0 == 23
{
    defer clean(s, 17, done)?;
    if code == 0 || done == 0 {
        defer clean(s, 23, code)?;
    } else {
        return (0, code);
    }
    return (s[0], 0);
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer clean(s, 23, code)?;", b"defer clean(s, 23, 0)?;"))

    def test_a_tail_call_before_cleanup(self):
        source = self.CLEAN + self.ATTEMPT + b"""fn finish(s: &mut [u8], primary: usize, a: usize, b: usize) -> (usize, error)
    requires s.len() >= 1
    ensures s[0] == 17, forall i in 1..s.len(): s[i] == old(s[i]),
        primary != 0 ==> result.1 == primary,
        primary == 0 && b != 0 ==> result.1 == b,
        primary == 0 && b == 0 ==> result.1 == a,
        primary != 0 ==> result.0 == 41,
        primary == 0 && result.1 != 0 ==> result.0 == 0, result.1 == 0 ==> result.0 == 41
{
    defer clean(s, 17, a)?;
    defer clean(s, 23, b)?;
    return attempt(primary);
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"return attempt(primary);", b"return attempt(0);"))

    def test_a_deferred_slice_uses_the_original_bounds(self):
        source = self.STORE + b"""fn clean_view(s: &mut [u8], begin: usize, value: u8) -> usize
    requires begin < s.len()
    ensures result == begin + 1, s[begin] == value,
        forall i in 0..s.len(): i != begin ==> s[i] == old(s[i])
{
    let mut at = begin;
    defer store(s[at..at + 1], 0, value);
    at = at + 1;
    return at;
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"0, value);", b"0, 0);"))

    def test_a_returned_loan_uses_the_original_bounds(self):
        source = self.STORE + b"""fn head(s: &mut [u8]) -> &mut [u8]
    requires s.len() > 0, s[0] < s.len()
    ensures result is s[..old(s[0])], s[0] == 0, forall i in 1..s.len(): s[i] == old(s[i])
{
    defer store(s, 0, 0);
    return s[..s[0]];
}

fn measure(s: &mut [u8]) -> usize
    requires s.len() > 0, s[0] < s.len()
    ensures result == old(s[0]), s[0] == 0, forall i in 1..s.len(): s[i] == old(s[i])
{
    let part = head(s);
    return part.len();
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"return s[..s[0]];", b"return s[..0];"))

    def test_a_loop_cleanup_can_fail_on_either_exit(self):
        source = self.CLEAN + b"""fn turn(s: &mut [u8], leaving: usize, first: usize, second: usize) -> (usize, error)
    requires s.len() >= 1
    ensures s[0] == 17, first != 0 ==> result.1 == first,
        first == 0 ==> result.1 == second,
        result.1 != 0 ==> result.0 == 0, result.1 == 0 ==> result.0 == 22
{
    defer clean(s, 17, second)?;
    let mut i = 0;
    while i < 1
        invariant i <= 1, i == 1 ==> first == 0, i == 1 ==> s[0] == 22
    {
        defer clean(s, 22, first)?;
        if leaving > 0 { break; }
        i = 1;
        continue;
    }
    assert first == 0;
    return (s[0], 0);
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"defer clean(s, 22, first)?;", b"defer clean(s, 23, first)?;"))

    def test_a_boolean_is_evaluated_before_cleanup(self):
        source = self.STORE + b"""fn empty(s: &mut [u8]) -> bool
    requires s.len() >= 1
    ensures s[0] == 0, result == true ==> old(s[0]) == 0, result == false ==> old(s[0]) != 0
{
    defer store(s, 0, 0);
    return s[0] == 0;
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"return s[0] == 0;", b"return s[0] != 0;"))

    def test_shifts_right(self):
        for k in (1, 8, 32, 62, 63):
            source = f"fn part(x: usize) -> usize ensures result == x / {2**k} {{ return x >> {k}; }}"
            self.session.check(source.encode())

    def test_fixed_part_of_a_slice(self):
        self.session.check(b"""fn mark(s: &mut [u32]) -> usize
            requires s.len() >= 2
            ensures s[0] == 3, forall i in 1..s.len(): s[i] == old(s[i])
        { s[0] = 3; return 0; }
        fn head(s: &mut [u32]) -> usize
            requires s.len() >= 40
            ensures s[4] == 3, forall i in 5..s.len(): s[i] == old(s[i])
        { let r = mark(s[4..20]); return r; }""")

    def test_trace_reader_faults(self):
        source = self.session.choose(example("trace"), "trace_read")
        for old, new in (
            (b"if n > 99999999 ||", b"if n > 429496729 ||"),
            (b"n * 10 + (c - 48)", b"n * 10 + c"),
            (b"k = k * 256 + c;", b"k = k * 128 + c;"),
            (b"if v == BAD || next >= t.len()", b"if v == BAD"),
            (b"if from + (i - at) >= w.len() { return (BAD, i); }", b""),
            (b"if at > NAMES { at = 0; }", b""),
            (b"if t[9] != 10 { return false; }", b""),
            (b"if k == 97 { return 321; }", b"if k == 97 { return 322; }"),
            (b"if t[at] != 10 || p != 0 ||", b"if t[at] != 10 ||"),
            (b"d[o] = c % 64 + m * 64;", b"d[o] = 1 + m * 64;"),
            (b"d[o + 1 + m] = v;", b"d[o + 1 + m] = m;"),
            (b"return (o, k + 2);", b"return (o, k + 1);"),
            (b"w[PLACES + n * 2] = from;", b"w[PLACES] = from;"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1))

    def test_division_by_powers(self):
        for n in (2, 128, 256, 512, 4294967296):
            source = b"fn part(x: usize) -> usize ensures result == x / %d { return x / %d; }"
            self.session.check(source % (n, n))

    def test_trace_reader(self):
        source = self.session.choose(example("trace"), "trace_read")
        clients, sources = {"trace_read": {}}, {"trace_read": source}
        exe = self.link(CORE / "tests/trace.c", "trace", clients, sources=sources)
        words = (
            "a:nn l:nn v:sn c:sn b:nn tv:s ta:s,n begin: seal:nn define:sn deftype:sssnn "
            "theorem:snn lemma:snn REFL:n ASSUME:n BETA:n COMB:nn EQMP:nn TRANS:nn "
            "DEDUCT:nn ABS:nn INST:n,nn INSTTYPE:n,sn SEALED:n NAMED:s DEF:s ABSREP:s "
            "REPABS:s AXIOM:s COMPUTE:n,n SELECT:n INJECT:n ABSURD:nn ETA:n end:"
        )
        rules = [w.split(":") for w in words.split()]
        kinds = {w.encode(): (i, s.split(",")) for i, (w, s) in enumerate(rules, 1)}

        def spelled(kind, count):
            shape, *more = kinds[kind][1]
            while more and len(shape) < count:
                shape += more[0]
            return shape

        def record(line):
            kind, *args = line.split(b" ")
            if kind not in kinds or b"" in args:
                return None
            shape = spelled(kind, len(args))
            if len(shape) != len(args):
                return None
            for s, x in zip(shape, args):
                if s == "n" and not re.fullmatch(rb"0|[1-9][0-9]{0,8}", x):
                    return None
                if any(c <= 32 or c >= 127 for c in x):
                    return None
            rest = (int(x) if s == "n" else x for s, x in zip(shape, args))
            return [kinds[kind][0], *rest]

        def expected(text):
            if not text.startswith(b"pel-hol-4\n"):
                return 1
            *lines, tail = text[10:].split(b"\n")
            out = [record(line) for line in lines]
            if None in out:
                return 2 + out.index(None)
            return 2 + len(lines) if tail else out

        def run(texts, room=1 << 22):
            files = []
            for i, text in enumerate(texts):
                files.append(self.work / f"trace{i}")
                files[-1].write_bytes(text)
            shown = subprocess.check_output([exe, str(room), *files]).splitlines()
            names = [x[5:] for x in shown if x.startswith(b"name ")]
            self.assertEqual(len(names), len(set(names)))
            order = {i: k for k, (i, _) in kinds.items()}
            out = []
            for row in shown[: len(shown) - len(names)]:
                first, *rest = row.split()
                if first == b"file":
                    out.append([] if int(rest[0]) else int(rest[1]))
                    continue
                shape = spelled(order[int(first)], len(rest))
                args = [
                    names[int(x)] if s == "s" else int(x) for s, x in zip(shape, rest)
                ]
                out[-1].append([int(first), *args])
            return out

        logic = (EXAMPLES / "checker/logic.trace").read_bytes()
        rng = random.Random(7)
        junk = (
            [bytes([c]) for c in b" \n\t\0\r\x7f\xff09aZ"]
            + [b"4294967294", b"4294967295", b"4294967296", b"9" * 30, b"0" * 30 + b"7"]
            + [
                b"INST 1 2\n",
                b"INST 1 2 3\n",
                b"COMPUTE\n",
                b"begin 1\n",
                b"ta x\n",
                b"REFLX 1\n",
            ]
        )
        texts = [logic, logic[:-1], b"", b"pel-hol-4", b"pel-hol-4\n", b"pel-hol-3\n"]
        for i in range(600):
            text = logic[: logic.index(b"\n", rng.randrange(20, 3000)) + 1]
            for _ in range(rng.randrange(3)):
                at = rng.randrange(10, len(text))
                text = text[:at] + rng.choice(junk) + text[at + rng.randrange(2) :]
            texts.append(text)
        verdicts = [expected(t) for t in texts]
        self.assertEqual(run(texts), verdicts)
        refused = sum(type(v) is int for v in verdicts)
        self.assertTrue(200 < refused < 500, refused)
        size = 1 + sum(len(r) for r in expected(logic))
        self.assertIsInstance(run([logic], size)[0], list)
        for room in (1, 2, 100, size - 1):
            self.assertIsInstance(run([logic], room)[0], int)

    def test_linked_scanners(self):
        clients = {}
        sources = {}
        for name, kind in (
            ("recover", "record"),
            ("records", "record"),
            ("journal", "entry"),
        ):
            relation = (EXAMPLES / name / (kind + ".pel")).read_bytes()
            generated = "scan_" + name
            sources[generated] = self.scan(relation)
            clients[generated] = clients[name] = {"prefix": relation}
        exe = self.link(CORE / "tests/scanners.c", "scanners", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=300)
        original = self.work / "linked-journal"
        derived = self.work / "linked-scan_journal"
        self.assertNotEqual(
            (original / "body.bin").read_bytes(), (derived / "body.bin").read_bytes()
        )
        self.assertEqual(
            (original / "policy.thy").read_bytes(),
            (derived / "policy.thy").read_bytes(),
        )

    def test_argument_routes(self):
        minimum = b"""fn smaller(x: usize, y: usize) -> usize
            ensures result <= x, result <= y,
                    x <= y ==> result == x, y < x ==> result == y"""
        select = b"""fn ordered(a: usize, b: usize) -> bool
            ensures result == (a <= b)
            { let m = smaller(b, a); return m == a; }"""
        self.session.check(
            minimum + b"{ if x < y { return x; } return y; }",
            interface=minimum + b";",
            callers=[select],
        )
        first = b"fn first(a: usize, b: usize) -> usize ensures result == a"
        leaf = first + b"{ return a; }"
        either = b"""fn greater(a: usize, b: usize) -> usize
            ensures a < b ==> result == b, b <= a ==> result == a
            {
                if a < b { let x = first(b, a); return x; }
                let y = first(a, b);
                return y;
            }"""
        self.session.check(leaf, interface=first + b";", callers=[either])
        for wrong in (
            either.replace(b"b, a", b"a, b"),
            either.replace(b"a, b", b"b, a"),
        ):
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(leaf, interface=first + b";", callers=[wrong])

    def test_indexed_precondition(self):
        read = b"""fn pick(s: &[u8], i: usize) -> usize
            requires i < s.len(), s[i] < 10
            ensures result == s[i]"""
        leaf = read + b"{ return s[i]; }"
        api = read + b";"
        get = b"""fn get(s: &[u8], i: usize) -> usize
            requires i < 4, 6 <= s.len(), s[i + 2] < 10
            ensures result == s[i + 2] { return pick(s[2..6], i); }"""
        self.session.check(leaf, interface=api, callers=[get])
        for wrong in (
            get.replace(b"s[i + 2] < 10", b"s[i] < 10"),
            get.replace(b"6 <= s.len()", b"5 <= s.len()"),
            get.replace(b"result == s[i + 2]", b"result == s[i]"),
        ):
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(leaf, interface=api, callers=[wrong])
        with self.assertRaises(Rejected):
            self.session.check(leaf.replace(b"s[i] < 10", b"s[i] < 0"))

    def test_argument_projection(self):
        search = example("find_from")
        api = declaration("find_from")
        field = caller("field_end")
        line = caller("next_line")
        for wrong in (
            field.replace(b"input[start..limit]", b"input[start..input.len()]"),
            field.replace(b"start <= limit, ", b""),
            line.replace(b"b'\\n', start", b"b' ', start"),
            line.replace(b"b'\\n', start", b"b'\\n', start + 1"),
        ):
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(search, interface=api, callers=[wrong])
        leaf = b"fn lookup(x:u8)->usize ensures result==x {return x;}"
        contract = b"fn lookup(x:u8)->usize ensures result==x;"
        valid = b"fn get(x:usize)->usize requires x<256 ensures result==x {return lookup(x);}"
        self.session.check(leaf, interface=contract, callers=[valid])
        with self.assertRaises(Rejected):
            self.session.check(
                leaf,
                interface=contract,
                callers=[valid.replace(b"requires x<256", b"")],
            )

    def test_linked_borrowed_arguments(self):
        types = b"""struct Destinations { left: &mut [u8], right: &mut [u8] }
            struct Label { ink: &[u8], out: Destinations }
        """
        policy = types + b"""fn stamp(job: Label) -> usize
            requires job.ink.len() >= 1, job.out.right.len() >= 1
            ensures result == old(job.out.right[0]), job.out.right[0] == job.ink[0]"""
        source = policy + b""" {
            let saved = job.out.right[0];
            job.out.right[0] = job.ink[0];
            return saved;
        }"""
        client = types + b"""fn mark(label: Label) -> usize
            requires label.ink.len() >= 1, label.out.right.len() >= 1
            ensures result == old(label.out.right[0]), label.out.right[0] == label.ink[0]"""
        api, claim = policy + b";", client + b";"
        named = client + b" { return stamp(label); }"
        literal = client + b""" {
            return stamp(Label { out: Destinations {
                right: label.out.right, left: label.out.left
            }, ink: label.ink });
        }"""
        flat = client + b" { return stamp(label.ink, label.out.left, label.out.right); }"
        images = set()
        for i, text in enumerate((flat, named, literal)):
            out = self.work / str(i)
            result = self.session.check(
                source, interface=api, callers=[text], compact=True, output=out
            )
            body = (out / "body.bin").read_bytes()
            images.add(body)
            self.assertEqual(result["Image"], digest(body))
            given = self.session.receive(None, out, interface=api, callers=[claim])
            self.assertEqual(given["Image"], digest(body))
        self.assertEqual(len(images), 1)
        changed = b"right: &mut [u8], left: &mut [u8]"
        order = b"left: &mut [u8], right: &mut [u8]"
        unnested = named.replace(
            types, b"struct Label { ink: &[u8], left: &mut [u8], right: &mut [u8] }\n"
        ).replace(b"label.out.", b"label.")
        for text, reason in (
            (named.replace(order, changed), "declared fields"),
            (unnested, "declared fields"),
            (named.replace(b"left: &mut", b"left: &"), "declared fields"),
            (literal.replace(b"left: label.out.left", b"left: label.out.right"), "forwarded slice"),
            (literal.replace(b"ink: label.ink", b"ink: label.out.right"), "forwarded slice"),
            (named.replace(b"stamp(label)", b"stamp(label.out)"), "declared fields"),
            (named.replace(b"old(label.out.right[0])", b"label.ink[0]"), "declared result"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(Rejected, reason):
                self.session.check(source, interface=api, callers=[text])
        for leaf, outer in (
            (api.replace(order, changed), claim),
            (api.replace(b"left: &mut", b"left: &"), claim),
            (api, claim.replace(order, changed)),
            (api, claim.replace(b"old(label.out.right[0])", b"label.ink[0]")),
        ):
            with self.subTest(leaf=leaf, outer=outer), self.assertRaises(Rejected):
                self.session.receive(None, out, interface=leaf, callers=[outer])
        with self.assertRaises(Rejected):
            self.session.receive(
                None, out, interface=api, callers=[claim], image=bytes([body[0] ^ 1]) + body[1:]
            )

    def test_linked_borrowed_views_between_numbers(self):
        types = b"""struct Interval { lo: usize, hi: usize }
            struct Reader { bytes: &[u8], span: Interval }
        """
        policy = types + b"""fn first(bias: usize, r: Reader, at: usize) -> usize
            requires bias < 100, r.span.lo <= at, at < r.span.hi, r.span.hi <= r.bytes.len()
            ensures result == bias + r.bytes[at]"""
        leaf = policy + b" { return bias + r.bytes[at]; }"
        head = types + b"""fn read(s: &[u8], i: usize) -> usize
            requires s.len() >= 7, i < 5
            ensures result == 9 + s[2 + i]"""
        caller = head + b""" {
            return first(9, Reader { span: Interval { hi: 5, lo: 0 }, bytes: s[2..7] }, i);
        }"""
        api = policy + b";"
        self.session.check(leaf, interface=api, callers=[caller])
        for wrong, reason in (
            (caller.replace(b"hi: 5", b"hi: 4"), "cannot prove"),
            (caller.replace(b"s[2..7]", b"s[1..6]"), "declared result"),
            (caller.replace(b"lo: usize, hi: usize", b"hi: usize, lo: usize"), "declared fields"),
            (caller.replace(b"hi: usize", b"hi: u8"), "declared fields"),
            (caller.replace(b"bytes: &[u8]", b"bytes: &[u16]"), "declared fields"),
        ):
            with self.subTest(text=wrong), self.assertRaisesRegex(Rejected, reason):
                self.session.check(leaf, interface=api, callers=[wrong])

    def test_narrow_arguments(self):
        get = b"""fn get(s: &[u8], i: u32) -> u8
            requires i < s.len()
            ensures result == s[i]
        {
            return s[i];
        }"""
        pick = b"""fn pick(on: bool, a: usize) -> usize
            ensures on == true ==> result == a, on == false ==> result == 0
        {
            if on { return a; }
            return 0;
        }"""
        both = b"""fn both(on: bool, a: u8, n: usize, b: u16, c: u32, d: u8) -> u32
            requires n < 5
            ensures on == true ==> result == c, on == false ==> result == a + b
        {
            if on { return c; }
            return a + b;
        }"""
        kind = b"""enum Kind { Word, Digit, Other }
        fn kind(k: Kind, a: usize) -> usize
            ensures result <= 3, k == Kind::Word ==> result == 1
        {
            if k == Kind::Word { return 1; }
            if k == Kind::Digit { return 2; }
            return 3;
        }"""
        sources = {"get": get, "pick": pick, "both": both, "kind": kind}
        clients = {name: {} for name in sources}
        head = get.split(b"{")[0].strip()
        clients["get"]["interface"] = head + b";"
        clients["fill"] = {"interface": declaration("fill")}
        exe = self.link(CORE / "tests/narrow.c", "narrow", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=300)
        built = self.work / "linked-get" / "body.bin"
        with self.assertRaisesRegex(Rejected, "does not do what the source says, .*\n  it does not reduce its narrow arguments first: the bits above i can hold anything"):
            self.session.check(get, image=built.read_bytes()[4:])
        console = (CORE / f"system/{SYSTEM}.pel").read_bytes()
        say = b"""use system;
        pub fn say(s: &[u8], on: bool) -> usize with io {
            let (n, error) = write(OUTPUT, s);
            if error != 0 { return 1; }
            return n;
        }"""
        with self.assertRaisesRegex(Rejected, "takes its numbers as usize"):
            self.session.check(self.session.choose(say, "say", [console]))

    def test_first_match(self):
        search = b"""fn locate(s: &[u8], x: usize) -> usize
            ensures result == s.find(x)
            { return s.find(x); }"""
        explicit = search.replace(
            b"return s.find(x);",
            b"let mut i = 0; while i < s.len() { if s[i] == x { break; } i = i + 1; } return i;",
        )
        first = self.session.check(search)
        self.assertEqual(self.session.check(explicit)["Image"], first["Image"])
        for invalid in (
            explicit.replace(b"== x", b"!= x"),
            explicit.replace(b"i + 1", b"i + 2"),
            explicit.replace(b"return i", b"return s.len()"),
            search.replace(b"s.find(x);", b"s.find(0);"),
        ):
            with self.subTest(invalid=invalid), self.assertRaises(Rejected):
                self.session.check(invalid)

    def test_constants_on_each_path(self):
        for count in range(1, 6):
            steps = b"".join(
                b"if x > %d { y = y + 2; } " % (3 * i + 1) for i in range(count)
            )
            for word in (b"usize", b"u8"):
                source = b"fn f(x: %s) -> usize ensures result <= %d " % (
                    word,
                    2 * count,
                )
                body = b"{ let mut y = 0; %s return y; }" % steps
                with self.subTest(count=count, word=word):
                    self.session.check(source + body)
                    self.session.check(source.split(b"ensures")[0] + body)
                    with self.assertRaisesRegex(Rejected, "postcondition"):
                        self.session.check(source.replace(b"<=", b"<") + body)
        big = b"18446744073709551615"
        for source, cause in (
            (b"fn f() -> usize { return %s + 1; }" % big, "addition"),
            (b"fn f() -> usize { return %s * 2; }" % big, "multiplication"),
            (b"fn f() -> usize { return 3 - 4; }", "subtraction"),
        ):
            with self.subTest(source=source), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source)

    def test_branches_that_rejoin(self):
        for count in (9, 24):
            steps = b"".join(
                b"if x > %d { y = y + 2; } " % (3 * i + 1) for i in range(count)
            )
            head = b"fn f(x: u8) -> usize ensures result <= %d" % (2 * count)
            source = head + b" { let mut y = 0; %s return y; }" % steps
            with self.subTest(count=count):
                compiled = self.session.check(source, interface=head + b";")
                self.assertLess(compiled["Bytes"], 1 << 20)
                with self.assertRaisesRegex(Rejected, "line 1: cannot prove postcond"):
                    self.session.check(source.replace(b"<=", b"<", 1))
                other = bytes.fromhex("001c4092000080d2c0035fd6")
                external = self.session.check(source, image=other)
                self.assertEqual(external["Mode"], "external")
                self.assertEqual(external["Image"], digest(other))
                with self.assertRaisesRegex(Rejected, "line 1: cannot prove postcond"):
                    self.session.check(source, image=bytes.fromhex("c0035fd6"))

    def test_differences_after_a_loop(self):
        source = b"""fn count(a: &[u8], fuel: usize) -> usize
    ensures result <= fuel
{
    let mut left = fuel;
    let mut at = 0;
    let mut status = 0;
    while left > 0
        invariant left <= fuel, at <= a.len()
    {
        left = left - 1;
        if at == a.len() { status = 1; break; }
        if a[at] == 7 { status = 2; break; }
        at = at + 1;
    }
    if status == 9 { return 0; }
    return left;
}
"""
        self.session.check(source)
        self.refuse(source, source.replace(b"return left;", b"return left + 1;"))

    def test_joined_tests(self):
        source = b"""fn stop(s: &[u8], from: usize) -> usize
    requires from <= s.len()
    ensures result <= s.len(), from <= result,
        result < s.len() ==> s[result] != 101 && (s[result] < 48 || s[result] > 57)
{
    let mut i = from;
    while i < s.len() invariant from <= i, i <= s.len() {
        let c = s[i];
        if c == b' ' || c == 10 || c == 13 || c == 101 { i = i + 1; continue; }
        if c < b'0' || c > b'9' { return i; }
        i = i + 1;
    }
    return s.len();
}
"""
        self.session.check(source)
        for before, after in (
            (b" || c == 101", b""),
            (b"c < b'0'", b"c < b'1'"),
            (b"c > b'9'", b"c > b'8'"),
        ):
            with self.subTest(after=after):
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source.replace(before, after))

    def test_pattern_constants(self):
        source = b"""fn mix(x: usize, y: usize) -> usize
    ensures result == (((x & 1085102592571150095) | 32) ^ 3689348814741910323) || result == 18374686479671623680
{
    if y == 72340172838076673 { return 18374686479671623680; }
    return ((x & 1085102592571150095) | 32) ^ 3689348814741910323;
}
"""
        self.session.check(source)
        for before, after in (
            (
                b"return ((x & 1085102592571150095) | 32)",
                b"return ((x & 1085102592571150095) | 64)",
            ),
            (b"return 18374686479671623680", b"return 18374686479671623679"),
        ):
            with self.subTest(after=after):
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source.replace(before, after))

    def test_skipped_bytes(self):
        source = b"""fn first(s: &mut [u8], from: usize) -> usize
    requires from <= s.len()
    ensures result <= s.len(), from <= result,
        forall j in from..result: old(s[j]) != b'|' && old(s[j]) >= 32,
        result < s.len() ==> s[result] == 0
{
    let mut i = from;
    while i < s.len() && s[i] != b'|' && s[i] >= 32
        invariant from <= i, i <= s.len(),
            forall j in from..i: s[j] != b'|' && s[j] >= 32
    {
        i = i + 1;
    }
    if i < s.len() {
        s[i] = 0;
    }
    return i;
}
"""
        self.session.check(source)
        for before, after in (
            (b"&& s[i] >= 32\n", b"&& s[i] >= 31\n"),
            (b"s[i] != b'|' && ", b""),
            (b"== 0\n", b"== 1\n"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaisesRegex(Rejected, "cannot prove"):
                    self.session.check(source.replace(before, after))

    def test_inline_helpers(self):
        source = b"""inline fn pick(s: &[u8], at: usize) -> usize
    requires at < s.len()
    ensures result <= 255, result == s[at]
{
    if s[at] == 0 { return 0; }
    let x = s[at];
    return x;
}

fn total(s: &[u8], from: usize) -> usize
    requires from <= s.len()
    ensures result <= 25500
{
    let mut t = 0;
    let mut i = 0;
    while i < 100 && i < s.len() - from
        invariant i <= 100, i <= s.len() - from, t <= i * 255
    {
        let x = pick(s[from..s.len()], i);
        t = t + x;
        i = i + 1;
    }
    return t;
}
"""
        image = self.compiled(source)
        self.assertLess(len(image), len(self.compiled(source.replace(b"inline ", b""))))
        self.session.check(source)
        edited = source.replace(b"at] == 0 { return 0; }", b"at] == 9 { return 9; }")
        self.assertNotEqual(image, self.compiled(edited))
        self.session.check(edited)
        for before, after in (
            (b"{ return 0; }", b"{ return 1; }"),
            (b"result == s[at]", b"result == s[0]"),
            (b"requires at < s.len()", b"requires at + 1 < s.len()"),
            (b"i < 100 && i < s.len() - from\n", b"i < 100\n"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))
        weak = source.replace(b"requires at < s.len()", b"requires at <= s.len()")
        self.assertEqual(image, self.compiled(weak))
        self.session.check(weak)
        with self.assertRaises(Rejected):
            self.session.check(weak.replace(b"inline ", b""))
        wide = source.replace(b"inline fn pick(s: &[u8]", b"inline fn pick(s: &[u32]")
        with self.assertRaisesRegex(Rejected, "'s' has another element type"):
            self.compiled(wide)
        counter = b"""inline fn put(n: &mut usize) -> usize { n = 1; return 0; }
fn f(n: &mut usize) -> usize { let x = put(n); return x; }
"""
        with self.assertRaises(Rejected):
            self.compiled(counter)

    def test_returning_an_inline_call(self):
        source = b"""inline fn ordered(a: usize, b: usize) -> (usize, usize)
    ensures result.0 <= result.1
{
    if a <= b { return (a, b); }
    return (b, a);
}

fn pair(a: usize, b: usize) -> (usize, usize)
    ensures result.0 <= result.1,
        result.0 == a || result.0 == b,
        result.1 == a || result.1 == b
{
    if a == 0 { return ordered(a, b); }
    return ordered(b, a);
}
"""
        named = source
        for call in (b"ordered(a, b)", b"ordered(b, a)"):
            named = named.replace(b"return " + call, b"let (x, y) = " + call + b"; return (x, y)")
        self.assertEqual(self.compiled(source), self.compiled(named))
        self.session.check(source)
        self.refuse(source, source.replace(b"return (b, a);", b"return (a, b);"))
        single = b"""inline fn first(s: &[u8]) -> usize
    requires s.len() > 0
    ensures result == s[0]
{
    return s[0];
}

fn get(s: &[u8]) -> usize
    requires s.len() > 0
    ensures result == s[0]
{
    return first(s);
}
"""
        bound = single.replace(b"return first(s);", b"let x = first(s); return x;")
        self.assertEqual(self.compiled(single), self.compiled(bound))
        self.session.check(single)
        self.refuse(single, single.replace(b"return s[0];", b"return 0;"))

    def test_inline_helpers_with_tables(self):
        source = b"""const T: [u32; 4] = [1, 2, 3, 5];
const U: [u8; 3] = [7, 8, 9];
inline fn at(i: usize) -> usize
    requires i < 4
    ensures result == T[i], result <= 5
{
    let x = T[i];
    return x;
}
inline fn both(s: &[u8], i: usize) -> usize
    requires i < 3, s.len() >= 3
    ensures result == T[i] + U[i] + s[i]
{
    let a = at(i);
    let b = U[i];
    return a + b + s[i];
}
fn tab(s: &[u8], i: usize, j: usize) -> usize
    requires i < 3, j < 4, s.len() >= 3
    ensures result == T[i] + U[i] + s[i] + T[j]
{
    let a = both(s, i);
    let b = at(j);
    return a + b;
}
"""
        self.session.check(source)
        code = [w for (w,) in struct.iter_unpack("<I", self.compiled(source))]
        self.assertFalse(any(w & 0xFC000000 == 0x94000000 for w in code[:10]))
        for old, new in (
            (b"+ s[i] + T[j]", b"+ s[i] + T[i]"),
            (b"i < 3, j < 4", b"i < 3, j < 5"),
            (b"[1, 2, 3, 5]", b"[1, 2, 3, 6]"),
            (b"let b = U[i];", b"let b = U[0];"),
        ):
            with self.subTest(new=new):
                self.assertIn(old, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(old, new))

    def test_inline_helpers_that_write(self):
        turn = b"""inline fn swap(d: &mut [u8], a: usize, b: usize) -> usize
    requires a < d.len(), b < d.len()
    ensures result == old(d[a]), d[a] == old(d[b]), d[b] == old(d[a])
{
    let x = d[a];
    d[a] = d[b];
    d[b] = x;
    return x;
}

fn turn(s: &mut [u8], from: usize) -> usize
    requires from <= s.len(), s.len() - from >= 4
    ensures result == old(s[from]), s[from] == old(s[from + 1]),
        s[from + 1] == old(s[from + 2]), s[from + 2] == old(s[from])
{
    let x = swap(s[from..s.len()], 0, 1);
    let y = swap(s[from..from + 4], 1, 2);
    return y;
}
"""
        fill = b"""inline fn put(d: &mut [u8], at: usize, v: usize) -> usize
    requires at < d.len(), v < 256
    ensures d[at] == v, forall j in 0..at: d[j] == old(d[j])
{
    d[at] = v as u8;
    return 0;
}

fn fill(d: &mut [u8], v: usize) -> usize
    requires v < 256
    ensures forall j in 0..d.len(): d[j] == v
{
    let mut i = 0;
    while i < d.len()
        invariant i <= d.len(), forall j in 0..i: d[j] == v
    {
        put(d, i, v);
        i = i + 1;
    }
    return 0;
}
"""
        both = b"""inline fn both(a: &mut [u8], b: &[u8]) -> usize
    requires a.len() > 0, b.len() > 0
    ensures result == old(b[0])
{
    a[0] = 1;
    return b[0];
}

fn f(s: &mut [u8]) -> usize
    requires s.len() > 7
{
    let x = both(s[0..4], s[4..8]);
    return x;
}
"""
        for source in (turn, fill, both):
            self.session.check(source)
        for source in (fill, both):
            self.session.check(source.replace(b"inline ", b""))
        for source, before, after in (
            (turn, b"d[b] = x;", b"d[b] = d[a];"),
            (turn, b"s[from + 2] == old(s[from])", b"s[from + 2] == s[from]"),
            (turn, b"s[from..from + 4], 1, 2", b"s[from..from + 2], 1, 2"),
            (fill, b"d[at] = v as u8;", b"d[0] = v as u8;"),
            (both, b"s[4..8]", b"s[3..8]"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))
        shared = both.replace(
            b"s: &mut [u8]) -> usize\n    requires s",
            b"s: &[u8]) -> usize\n    requires s",
        )
        with self.assertRaisesRegex(Rejected, "'a' needs a writable slice"):
            self.compiled(shared)

    def test_inline_views_stop_at_the_parameter_boundary(self):
        source = b"""inline fn put(a: &mut [u8]) -> usize {
            a[0] = 7;
            return 0;
        }
        fn change(b: &mut [u8]) -> usize
            requires b.len() >= 2
            ensures b[0] == 7
        {
            let r = put(b[0..1]);
            return r + 1;
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "not a writable range"):
            self.session.check(source.replace(b"a: &mut", b"a: &"))
        with self.assertRaisesRegex(Rejected, "range|bound|index|cannot prove"):
            self.session.check(source.replace(b"[0] ==", b"[1] ==").replace(b"a[0]", b"a[1]"))
        read = source.replace(b"a[0] = 7;", b"let x = a[1];").replace(b"ensures b[0] == 7", b"")
        with self.assertRaisesRegex(Rejected, "range|bound|index|cannot prove"):
            self.session.check(read)

    def test_inline_exits_evaluate_the_left_operand_first(self):
        source = b"""fn inner[T](s: &[T]) -> &[T]
            requires s.len() >= 3
            ensures result is s[1..3]
        {
            return s[1..3];
        }
        inline fn zero() -> usize { return 0; }
        fn check(s: &[u16; 5]) -> usize
            ensures result == 6
        {
            let v = inner[u16](s);
            let x = zero();
            if v[1] == 3 || x == 0 { return 6; }
            return x;
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove access"):
            self.session.check(source.replace(b"v[1]", b"v[2]"))
        self.session.check(b"""fn mark(s: &mut [u8; 1]) -> bool
            ensures s[0] == 7
        {
            s[0] = 7;
            return false;
        }
        inline fn zero() -> usize { return 0; }
        fn run(s: &mut [u8; 1]) -> usize
            ensures result == 6, s[0] == 7
        {
            let x = zero();
            if mark(s) || x == 0 { return 6; }
            return x;
        }""")

    def test_inline_views_keep_their_extent_in_nested_helpers(self):
        source = b"""inline fn set(n: usize, r: &mut [u16; n], x: u16) -> u16
            requires n > 0
            ensures r[0] == x, result == old(r[0])
        {
            let previous = r[0];
            r[0] = x;
            return previous;
        }
        inline fn replace(s: &mut [u16], x: u16) -> u16
            requires s.len() >= 3
            ensures s[1] == x, result == old(s[1])
        {
            let mut mid = s[1..3];
            snapshot earlier = mid;
            let r = set(2, mid, x);
            assert r == earlier[0];
            return r;
        }
        fn edit(t: &mut [u16], x: u16) -> u16
            requires t.len() >= 5
            ensures t[3] == x, t[2] == old(t[2]), result == old(t[3])
        {
            let was = replace(t[2..5], x);
            return was;
        }"""
        self.session.check(source)
        for before, after in (
            (b"set(2,", b"set(3,"),
            (b"earlier[0]", b"earlier[1]"),
            (b"mid = s[1..3]", b"mid = s[1..4]"),
        ):
            with self.subTest(after=after):
                self.refuse(source, source.replace(before, after))

    def test_copy_of_a_loop_per_state(self):
        source = b"""fn pairs(s: &[u8]) -> usize
    ensures result <= s.len()
{
    let mut i = 0;
    let mut state = 0;
    let mut pairs = 0;
    while i < s.len() per state
        invariant i <= s.len(), pairs <= i, state <= 2
    {
        let c = s[i];
        i = i + 1;
        if state == 0 {
            if c < b'a' || c > b'z' { return pairs; }
            state = 1;
            continue;
        }
        if state == 1 {
            if c == b':' { state = 2; }
            continue;
        }
        if c == b',' { pairs = pairs + 1; state = 0; continue; }
        state = c & 1;
    }
    return pairs;
}
"""
        plain = source.replace(b" per state", b"")
        self.assertLess(len(self.compiled(plain)), len(self.compiled(source)))
        self.session.check(source)
        for before, after in (
            (b"pairs <= i,", b"pairs < i,"),
            (b"state = 2;", b"state = 3;"),
            (b"i = i + 1;", b"i = i + 0;"),
            (b"s[i]", b"s[i + 1]"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))
        with self.assertRaisesRegex(Rejected, "expected a mutable variable"):
            self.compiled(source.replace(b"per state", b"per other"))

    def test_two_neighbouring_stores(self):
        source = b"""fn move(out: &mut [u8], at: usize, src: &[u8], from: usize) -> usize
    requires at <= out.len(), out.len() - at >= 16, from <= src.len(), src.len() - from >= 16
    ensures result == 0,
        forall j in 0..8: out[at + j] == old(src[from + j]),
        forall j in 0..8: out[at + 8 + j] == old(src[from + 8 + j])
{
    out.write_u64_le(at, src.read_u64_le(from));
    out.write_u64_le(at + 8, src.read_u64_le(from + 8));
    return 0;
}
"""
        apart = source.replace(b"at + 8, src", b"at + 7, src")
        self.assertLess(len(self.compiled(source)), len(self.compiled(apart)))
        self.session.check(source)
        self.session.check(source.replace(b"-> usize\n", b"-> usize stack 64\n"))
        for before, after in (
            (b"at >= 16, from", b"at >= 15, from"),
            (b"src.read_u64_le(from + 8)", b"src.read_u64_le(from)"),
            (b"at + 8, src", b"at + 7, src"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))
        exe = self.overlap()
        subprocess.run([exe], check=True, timeout=300)

    def overlap(self):
        source = b"""fn slide(s: &mut [u8], to: usize, from: usize) -> usize
    requires s.len() >= 40, to <= 24, from <= 24
    ensures result == 0, forall j in 40..40: s[j] == 0
{
    s.write_u64_le(to, s.read_u64_le(from));
    s.write_u64_le(to + 8, s.read_u64_le(from + 8));
    return 0;
}
"""
        driver = self.work / "slide.c"
        driver.write_text("""#include <stdint.h>
#include <string.h>
extern uint64_t slide(uint8_t *, uint64_t, uint64_t, uint64_t);
int main(void) {
  for (int a = 0; a <= 24; a++)
    for (int b = 0; b <= 24; b++) {
      uint8_t s[40], w[40];
      for (int i = 0; i < 40; i++) s[i] = w[i] = (uint8_t)(i * 7 + 1);
      uint64_t x;
      memcpy(&x, w + b, 8), memcpy(w + a, &x, 8);
      memcpy(&x, w + b + 8, 8), memcpy(w + a + 8, &x, 8);
      if (slide(s, 40, a, b) || memcmp(s, w, 40)) return 1;
    }
  return 0;
}
""")
        return self.link(driver, "slide", {"slide": {}}, sources={"slide": source})

    def test_values_kept_through_a_rare_loop(self):
        def crowded(count):
            names = [f"a{i}" for i in range(count)]
            first = "".join(
                f"    let mut {x} = s[{i}] & 7;\n" for i, x in enumerate(names)
            )
            kept = "".join(f", {x} <= 255" for x in names)
            turns = zip(names, names[1:] + names[:1])
            step = "".join(f"        {x} = ({x} ^ c & {y}) & 255;\n" for x, y in turns)
            return f"""fn f(s: &[u8], d: &mut [u8], k: usize) -> usize
    requires s.len() >= 64, d.len() >= 64
    ensures result < 256
{{
{first}    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(){kept}
    {{
        let c = s[i];
{step}        if c == 7 && a0 == 3 {{
            let mut j = 0;
            while j < 46
                invariant j <= 48
            {{
                let u = s[j];
                let v = s[j + 1];
                let w = d[j + 2];
                d[j] = (u ^ v ^ w) & 255;
                d[j + 1] = u & v;
                d[j + 2] = (u ^ k) & 255;
                j = j + 3;
            }}
        }}
        i = i + 1;
    }}
    return ({" ^ ".join(names)}) & 255;
}}
""".encode()

        for count in (7, 9, 13):
            source = crowded(count)
            self.session.check(source)
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(source))]
            moves = [w >> 16 in (0x9E66, 0x9E67) for w in words]
            groups = sum(b and not a for a, b in zip([False, *moves], moves))
            if count < 10:
                self.assertEqual(groups, 2)

    def test_patterns_in_larger_functions(self):
        source = b"""fn option(s: &[u8], at: usize) -> usize
    requires s.len() < 1000, at < 1000
    ensures result == 1 ==> s.len() >= 19 && s[0] == 45 && s[8] == 109 && s[18] == 109,
        result == 3 ==> at + 3 <= s.len() && s[at] == 97 && s[at + 1] == 98 && s[at + 2] == 99,
        result == 0 && at + 3 <= s.len() && s[at] == 97 && s[at + 1] == 98 ==> s[at + 2] != 99,
        result == 5 ==> at & 7 == 3
{
    if s.starts_with(b"--no-frame-checksum") { return 1; }
    let mut ok = s.matches_at(at, b"abc");
    if ok { return 3; }
    if !s.matches_at(at, b"--best") && at & 7 == 3 { return 5; }
    ok = s.starts_with(b"");
    if ok { return 0; }
    return 9;
}
"""
        self.session.check(source)
        for before, after in (
            (b"s[at + 2] == 99", b"s[at + 2] == 98"),
            (b"s[18] == 109", b"s[18] == 110"),
            (b"s.len() >= 19", b"s.len() >= 20"),
            (b's.matches_at(at, b"abc")', b's.matches_at(at, b"abd")'),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))

    def test_condition_kept_in_a_flag(self):
        source = b"""fn f(s: &[u8], at: usize) -> usize
    requires s.len() < 1000, at < 1000
    ensures result == 3 ==> at + 3 <= s.len()
{
    let mut ok = 0;
    if at + 3 <= s.len() { ok = 1; }
    if ok == 1 { return 3; }
    return at & 1;
}
"""
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"if at + 3", b"if at + 2"))

    def test_crowded_calls_name_their_places(self):
        def keep(k):
            call = f"keep{k - 1}(a)" if k else "tick(a)"
            lines = [f"    let x{i} = tick(a ^ {i});" for i in range(14)]
            total = " ^ ".join(f"x{i}" for i in range(14))
            lines.append(f"    let r = {call};\n    return r ^ {total};")
            return f"fn keep{k}(a: usize) -> usize\n{{\n" + "\n".join(lines) + "\n}\n"

        tick = "fn tick(a: usize) -> usize\n{\n    return a.wrapping_mul(12345) ^ a >> 7;\n}\n"
        source = tick + "".join(keep(k) for k in range(5))
        with self.assertRaisesRegex(
            Rejected, r"line \d+: keep4: register pressure .* of 48 places: 'keep3' \d+, 'keep2' \d+"
        ):
            self.compiled(source.encode())
        bound = source.replace("fn keep4(a: usize) -> usize\n", "fn keep4(a: usize) -> usize\n    stack 64\n")
        with self.assertRaisesRegex(Rejected, r"needs \d+ bytes of stack, but the bound is 64"):
            self.compiled(bound.encode())

    def test_fast_loops_with_a_stack(self):
        plain = b"""fn find_byte(xs: &[u8], target: usize) -> usize
    stack 64
    ensures result <= xs.len(),
        result < xs.len() ==> xs[result] == target,
        forall j in 0..result: xs[j] != target
{
    for i in 0..xs.len() {
        if xs[i] == target {
            return i;
        }
    }
    return xs.len();
}
"""
        local = b"""fn tick(a: usize) -> usize
{
    return a.wrapping_mul(12345) ^ a >> 7;
}
fn count(xs: &[u8], target: usize) -> usize
    stack 256
    ensures result <= 2
{
    let mut room: [u8; 32];
    let k = tick(target);
    room[target & 31] = k & 255;
    for i in 0..xs.len() {
        if xs[i] == target {
            if room[target & 31] == xs[i] { return 1; }
            return 0;
        }
    }
    return 2;
}
"""
        self.assertEqual(
            len(self.compiled(plain)), len(self.compiled(plain.replace(b"    stack 64\n", b"")))
        )
        inner = b"""fn lines(xs: &[u8]) -> usize
    stack 64
    ensures result <= xs.len()
{
    let mut i = 0;
    let mut n = 0;
    while i < xs.len()
        invariant i <= xs.len(), n <= i
    {
        while i < xs.len() && xs[i] != 10
            invariant i <= xs.len(), n <= i
        {
            i = i + 1;
        }
        if i < xs.len() {
            i = i + 1;
            n = n + 1;
        }
    }
    return n;
}
"""
        shared = b"""fn lines(xs: &[u8]) -> usize
    stack 256
    ensures result <= xs.len()
{
    let mut room: [u8; 32];
    let mut i = 0;
    let mut n = 0;
    while i < xs.len()
        invariant i <= xs.len(), n <= i
    {
        while i < xs.len() && xs[i] != 10
            invariant i <= xs.len(), n <= i
        {
            i = i + 1;
        }
        if i < xs.len() {
            room[i % 32] = xs[i];
            i = i + 1;
            n = n + 1;
        }
    }
    return n;
}
"""
        for source in (plain, local, inner, shared, inner.replace(b"    stack 64\n", b"")):
            self.session.check(source)
        for wrong in (
            plain.replace(b"return i;", b"return i + 1;"),
            local.replace(b"return 2;", b"return 3;"),
        ):
            with self.assertRaises(Rejected):
                self.session.check(wrong)

    def test_values_before_a_loop(self):
        found = b"""fn found(s: &[u8], c: usize) -> usize
    ensures result <= s.len()
{
    let v = (c & 255).wrapping_mul(72340172838076673);
    let mut i = 0;
    let mut n = 0;
    while i < s.len()
        invariant i <= s.len(), n <= i
    {
        let w = s[i] ^ v;
        if w & 9187201950435737471 == 77 { n = n + 1; }
        i = i + 1;
    }
    return n;
}
"""
        mixed = b"""fn mixed(s: &[u8], a: usize, b: usize) -> usize
    ensures result <= s.len()
{
    let v = a.wrapping_mul(72340172838076673);
    let u = (b ^ 1000000007).wrapping_mul(12345678901);
    let mut n = 0;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), n <= i
    {
        let mut k = 0;
        let mut h = u;
        while k < 8
            invariant k <= 8
        {
            h = (h ^ s[i]).wrapping_mul(1099511628211) ^ v;
            k = k + 1;
        }
        if h & 1311768467463790320 == 0 { n = n + 1; }
        i = i + 1;
    }
    return n;
}
"""
        filled = b"""fn filled(s: &[u8], t: &mut [u8], a: usize) -> usize
    requires s.len() <= t.len(), s.len() > 0
    ensures result <= 255
{
    let first = s[0];
    let v = first + 3;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len()
    {
        t[i] = (s[i] ^ v) & 255;
        i = i + 1;
    }
    let half = s.len() / 2;
    let gap = s.len() - half;
    let mut k = 0;
    while k < half
        invariant k <= half
    {
        t[k + gap] = (s[k].wrapping_mul(a)) & 255;
        k = k + 1;
    }
    return first;
}
"""
        code = self.compiled(found)
        code = struct.unpack(f"<{len(code) // 4}I", code)
        times = [i for i, w in enumerate(code) if w & 0xFFE0FC00 == 0x9B007C00]
        back = [
            i + (w & 0x3FFFFFF) - 0x4000000
            for i, w in enumerate(code)
            if w >> 26 == 5 and w & 0x2000000
        ]
        self.assertEqual((len(times), len(back)), (1, 1))
        self.assertLess(times[0], back[0])
        for source in (found, mixed, filled):
            self.session.check(source)
        wrong = filled.replace(b"let v = first + 3;", b"let v = first - 3;")
        with self.assertRaises(Rejected):
            self.session.check(wrong)

    def test_short_values_keep_registers(self):
        loads = "".join(f"    let a{i} = a[{i}];\n    let b{i} = b[{i}];\n" for i in range(9))
        sums = "".join(
            f"    let s{k} = "
            + " ^ ".join(f"a{i}.wrapping_mul(b{(k + i) % 9})" for i in range(9))
            + ";\n"
            for k in range(6)
        )
        total = " ^ ".join(f"s{k} >> {k + 1}" for k in range(6))
        source = f"""fn mixed(a: &[u64], b: &[u64]) -> usize
    stack 512
    requires a.len() == 9, b.len() == 9
{{
{loads}{sums}    return {total};
}}
""".encode()
        code = self.compiled(source)
        words = struct.unpack(f"<{len(code) // 4}I", code)
        stored = [w for w in words if w & 0xFFC003E0 == 0xF90003E0]
        self.assertLessEqual(len(stored), 8)
        self.session.check(source)

    def test_loop_variables_keep_registers(self):
        def step(o, x, y, w):
            sums = (("s", x, w), ("t", y, w), ("u", x, f"{w} >> 32"), ("v", y, f"{w} >> 32"))
            loads = f"        let {x} = a[k{o}];\n        let {y} = b[k{o}];\n        let {w} = p[k{o}];\n"
            return loads + "".join(
                f"        {s} = {s}.wrapping_add({q}.wrapping_mul({f}));\n" for s, q, f in sums
            )

        steps = step("", "x", "y", "w") + step(" + 1", "c", "d", "e")
        rest = step("", "x", "y", "w")
        source = f"""fn sums(a: &[u32], b: &[u32], p: &[u64], n: usize) -> (usize, usize)
    requires n <= a.len(), n <= b.len(), n <= p.len()
{{
    let mut s = 0;
    let mut t = 0;
    let mut u = 0;
    let mut v = 0;
    let mut k = 0;
    while n - k >= 2
        invariant k <= n
    {{
{steps}        k = k + 2;
    }}
    while k < n
        invariant k <= n
    {{
{rest}        k = k + 1;
    }}
    return (s ^ t, u ^ v);
}}
fn total(a: &[u32], b: &[u32], p: &[u64]) -> usize
    requires a.len() == b.len(), a.len() == p.len()
{{
    let (x, y) = sums(a, b, p, a.len());
    return x ^ y;
}}
""".encode()
        code = struct.unpack(f"<{len(self.compiled(source)) // 4}I", self.compiled(source))
        out = [w for w in code if w & 0xFFFFFC00 == 0x9E670000]
        self.assertLessEqual(len(out), 2)
        self.session.check(source)

    def test_high_half_of_a_product(self):
        source = b"""fn high(a: usize, b: usize) -> usize
    ensures result == a.mul_high(b), result <= a, result <= b
{
    return a.mul_high(b);
}
"""
        place = b"""fn place(s: &[u8], n: usize) -> usize
    requires s.len() > 0
    ensures result <= 255
{
    let x = n.wrapping_mul(11400714819323198485);
    let at = x.mul_high(s.len());
    let c = s[0].mul_high(x.wrapping_mul(s.len()));
    if at < s.len() { return s[at]; }
    return c;
}
"""
        self.assertEqual(len(self.compiled(source)), 8)
        self.session.check(source)
        self.session.check(place)
        for wrong in (
            source.replace(b"return a.mul_high(b)", b"return a.wrapping_mul(b)"),
            source.replace(b"result <= a,", b"result < a,"),
            place.replace(b"if at < s.len() { return s[at]; }", b"return s[at];"),
        ):
            with self.assertRaises(Rejected):
                self.session.check(wrong)
        driver = self.work / "high.c"
        driver.write_text("""#include <stdint.h>
extern uint64_t high(uint64_t, uint64_t);
int main(void) {
  uint64_t x = 88172645463325252u, last = 1;
  for (int i = 0; i < 1000000; i++) {
    x ^= x << 13, x ^= x >> 7, x ^= x << 17;
    uint64_t a = i % 7 ? x >> i % 64 : UINT64_MAX - i % 3, b = last;
    last = i % 5 ? x : UINT64_MAX;
    if (high(a, b) != (uint64_t)((unsigned __int128)a * b >> 64)) return 1;
  }
  return 0;
}
""")
        exe = self.link(driver, "high", {"high": {}}, sources={"high": source})
        subprocess.run([exe], check=True, timeout=300)

    def test_random_functions(self):
        if platform.machine() not in ("arm64", "aarch64"):
            self.skipTest("native AArch64 required")
        chosen = os.environ.get("PEL_RANDOM", "0,12,1000")
        if chosen == "new":
            chosen = f"{int(time.time())},12,1000"
            print(f"PEL_RANDOM={chosen}", flush=True)
        first, seeds, count = map(int, chosen.split(","))
        with ThreadPoolExecutor(4) as pool:
            runs = {
                seed: pool.submit(expressions.compare, self.work / f"random{seed}", seed, count, 1000)
                for seed in range(first, first + seeds)
            }
        for seed, run in runs.items():
            with self.subTest(seed=seed):
                run.result()

    def test_search_stops_at_large_numbers(self):
        source = b"""fn far(t: &mut [u64], w: &mut [u16], a: usize, b: usize, c: usize) -> usize
    stack 512
    requires b <= 70368744177663, t.len() == 80, w.len() == 4200
{
    let mut v1 = (c & 549755813760);
    let mut v2 = 11895;
    let v3 = (w[(c.wrapping_add(v2) & 4095)] >> ((b - (b & c)) & 63));
    let v4 = ((((c % 944) & 255) >> 50)) as u32;
    let v5 = (((v2 >> ((w[v4 + 3] | t[((v4 & 2305807824841605120) & 63)]) & 63)) - ((v2 >> ((w[v4 + 3] | t[((v4 & 2305807824841605120) & 63)]) & 63)) & (t[((v3 % 549755813888) & 63)] >> 7))) << 8);
    let v7 = ((v4 + v3).mul_high(c) / (((v5 << 31) & 255) + 2));
    if (v7 << 48) != (v7 + w[3]) {
        w[10] = (((w[8] << 32) + (v3 >> 56)) & 65535) as u16;
        t[12] = ((v1 << 32) / ((b.wrapping_add(t[v4 + 7]) & 255) + 4));
    }
    return v1;
}
"""
        file = self.work / "far.pel"
        file.write_bytes(source)
        subprocess.run([BIN / "pel-core", "compile", file, self.work / "far"], check=True)

    def test_rotation_of_32_bits(self):
        turned = b"""fn turned(x: usize) -> usize
    ensures result == x.rotate_left_u32(7), result < 4294967296,
        result == x % 4294967296 * 128 % 4294967296 + x % 4294967296 / 33554432
{
    return x.rotate_left_u32(7);
}
"""
        place = b"""fn place(s: &[u8], a: usize, b: usize) -> usize
    requires s.len() == 4294967296
    ensures result <= 255
{
    let x = (a.wrapping_add(b) ^ a).rotate_left_u32(16);
    let y = x.wrapping_add(a).rotate_left_u32(31);
    let c = s[y];
    return s[(y ^ b).rotate_left_u32(1)] & c;
}
"""
        self.assertEqual(len(self.compiled(turned)), 8)
        self.session.check(turned)
        self.session.check(place)
        fixed = b"fn fixed() -> usize ensures result == 3 { return %s.rotate_left_u32(1); }"
        self.session.check(fixed % b"2147483649")
        self.session.check(fixed % b"6442450945")
        for wrong in (
            turned.replace(b"return x.rotate_left_u32(7)", b"return x.rotate_left_u32(8)"),
            turned.replace(b"/ 33554432", b"/ 16777216"),
            turned.replace(b"result < 4294967296", b"result < 4294967295"),
            turned.replace(b"return x.rotate_left_u32(7)", b"return x << 7 | x >> 25"),
            place.replace(b"== 4294967296", b"== 4294967295"),
            fixed % b"2147483648",
        ):
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                self.session.check(wrong)
        for distance in (b"0", b"32", b"64", b"x"):
            with self.subTest(distance=distance), self.assertRaisesRegex(
                Exception, "constant from 1 to 31"
            ):
                self.compiled(turned.replace(b"return x.rotate_left_u32(7)", b"return x.rotate_left_u32(" + distance + b")"))
        sources = {
            f"turn{n}": b"fn turn%d(x: usize) -> usize { return x.rotate_left_u32(%d); }" % (n, n)
            for n in range(1, 32)
        }
        driver = self.work / "turns.c"
        heads = "".join(f"uint64_t turn{n}(uint64_t);\n" for n in range(1, 32))
        table = ", ".join(f"turn{n}" for n in range(1, 32))
        driver.write_text(f"""#include <stdint.h>
{heads}
int main(void) {{
  uint64_t (*all[])(uint64_t) = {{{table}}};
  uint64_t x = 88172645463325252u;
  for (int i = 0; i < 100000; i++) {{
    x ^= x << 13, x ^= x >> 7, x ^= x << 17;
    uint32_t w = (uint32_t)x;
    for (int n = 1; n < 32; n++)
      if (all[n - 1](x) != (uint32_t)(w << n | w >> (32 - n))) return n;
  }}
  return 0;
}}
""")
        subprocess.run([self.natives(driver, sources)], check=True, timeout=60)

    def merged(self, name):
        return self.session.choose((CORE / "tests/merged.pel").read_bytes(), name)

    def altered(self, source, at, word, old, new):
        generate = self.session.generate

        def wrong(text, image, folder):
            _, *rest = generate(text, image, folder)
            script = folder / "candidate.thy"
            proof = script.read_text()
            self.assertIn(old, proof)
            script.write_text(proof.replace(old, new))
            code = bytearray((folder / "body.bin").read_bytes())
            code[4 * at : 4 * at + 4] = word.to_bytes(4, "little")
            (folder / "body.bin").write_bytes(code)
            return lambda message: False, *rest

        with mock.patch.object(self.session, "generate", wrong):
            return self.session.check(source)

    def test_merged_instructions(self):
        sizes = {
            "part": 2,
            "parts": 5,
            "near": 9,
            "half": 6,
            "blend": 6,
            "mix": 5,
            "narrow": 7,
            "one": 3,
            "put": 6,
            "duo": 9,
            "twice": 4,
            "top": 3,
            "pick": 10,
            "step": 11,
            "late": 16,
            "spun": 11,
            "spin": 7,
        }
        for name, size in sizes.items():
            with self.subTest(name=name):
                source = self.merged(name)
                self.assertEqual(len(self.compiled(source)), 4 * size)
                self.session.check(source)

    def test_merged_instructions_faults(self):
        for name, at, words, old, new in (
            ("part", 0, (0xD3483800, 0xD3483400), "0 0 8 14)", "0 0 8 13)"),
            ("near", 0, (0xF9400001, 0xF9400401), "1 1 0 0 0)", "1 1 0 0 8)"),
            ("near", 2, (0xF9001C03, 0xF9002003), "0 3 0 0 56)", "0 3 0 0 64)"),
            ("near", 4, (0xA90F0402, 0xA90F0801), "2 1 0 0 240", "1 2 0 0 240"),
            ("twice", 1, (0xA9400400, 0xA9400001), "2 1 0 1 0 0 0", "2 1 1 0 0 0 0"),
            ("blend", 0, (0x8B010C02, 0x8B011002), "0 2 0 1 3)", "0 2 0 1 4)"),
            ("blend", 1, (0xCA400C42, 0xCA000C42), "0 1 2 2 0 3)", "0 0 2 2 0 3)"),
            ("step", 6, (0x9A831463, 0x9A831063), "1 0 1 3 3 3 1", "1 0 0 3 3 3 1"),
            ("pick", 3, (0x9A8203E4, 0x9A8213E4), "1 0 0 4 31 2 0", "1 0 0 4 31 2 1"),
            ("narrow", 5, (0x9AC724C0, 0x9AC720C0), "1 9 0 6 7", "1 8 0 6 7"),
        ):
            source = self.merged(name)
            right, wrong = words
            with self.subTest(name=name, new=new):
                self.altered(source, at, right, old, old)
                with self.assertRaises(Rejected) as refused:
                    self.altered(source, at, wrong, old, new)
                self.assertNotIn("parse", str(refused.exception))
        for name, old, new in (
            ("part", b"x / 256 % 128", b"x / 256 % 64"),
            ("narrow", b"c[k] == x / 2 % 256", b"c[k] == x / 2"),
            ("narrow", b"x >> (k & 63)", b"x >> (k & 31)"),
            ("one", b"result == 1 << (k & 63)", b"result == 1 << (k & 31)"),
            ("put", b"((x & 255) << 8)", b"((x & 255) << 9)"),
            ("duo", b"s.read_u64_le(i + 8))", b"s.read_u64_le(i))"),
            ("late", b"if b < 1000", b"if b < 9223372036854775808"),
            ("spun", b"let y = b + (a.rotate_left_u32(9) >> 8", b"let y = b + (a.rotate_left_u32(9) >> 7"),
            ("spin", b"let y = b.rotate_left_u32(12) << 3", b"let y = b.rotate_left_u32(12) << 4"),
            ("pick", b"choose(a < b, 1, 0)", b"choose(a < b, 0, 1)"),
            ("top", b"mul_high(b) & 255", b"wrapping_mul(b) & 255"),
        ):
            source = self.merged(name)
            self.assertIn(old, source)
            with self.subTest(name=name, new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_choice_without_a_branch(self):
        least = b"""fn least(a: usize, b: usize) -> usize
    ensures result <= a, result <= b, a <= b ==> result == a, b <= a ==> result == b
{
    let x = choose(a <= b, a, b);
    return x;
}
"""
        most = b"""fn most(s: &[u8]) -> usize
    ensures result <= 255, forall j in 0..s.len(): s[j] <= result
{
    let mut m = 0;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), m <= 255, forall j in 0..i: s[j] <= m
    {
        let c = s[i];
        m = choose(m < c, c, m);
        i = i + 1;
    }
    return m;
}
"""
        count = b"""inline fn one(t: &[u32], c: usize, x: usize) -> usize
    requires c < t.len()
    ensures result <= 1
{
    let step = choose(t[c] == x, 1, 0);
    return step;
}

fn count(s: &[u8], t: &[u32], x: usize) -> usize
    requires t.len() >= 256, s.len() < 1000000
    ensures result <= s.len()
{
    let mut n = 0;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), n <= i
    {
        let c = s[i];
        let step = one(t, c, x);
        n = choose(c != 7, n + step, n);
        i = i + 1;
    }
    return n;
}
"""

        def selects(source):
            words = struct.iter_unpack("<I", self.compiled(source))
            return sum(w & 0xFFE00800 == 0x9A800000 for (w,) in words)

        for source, number in ((least, 1), (most, 1), (count, 2)):
            self.assertEqual(selects(source), number)
            self.session.check(source)
        self.assertEqual(len(self.compiled(least)), 12)
        for op in (b"<", b">", b">=", b"==", b"!="):
            source = least.replace(b"a <= b, a, b)", b"a " + op + b" b, a, b)")
            self.assertEqual(selects(source), 1)
            with self.subTest(op=op):
                if op == b"<":
                    self.session.check(source)
                else:
                    with self.assertRaises(Rejected):
                        self.session.check(source)
        for source, before, after in (
            (most, b"m < c, c, m", b"m < c, m, c"),
            (most, b"m < c, c, m", b"m < 7, c, m"),
            (count, b"n + step, n)", b"n + 2, n)"),
            (least, b"a, b);", b"a, a - b);"),
        ):
            with self.subTest(after=after):
                self.assertIn(before, source)
                with self.assertRaises(Rejected):
                    self.session.check(source.replace(before, after))

    def test_choice_never_branches(self):
        def branches(source):
            words = [w for (w,) in struct.iter_unpack("<I", self.compiled(source))]
            tests = [w & 0x7C000000 == 0x34000000 for w in words]
            return sum(w & 0xFF000000 == 0x54000000 or t for w, t in zip(words, tests))

        head = b"""inline fn either(bit: usize, x: usize, y: usize) -> usize
    ensures bit == 1 ==> result == x, bit != 1 ==> result == y
{
    let r = choose(bit == 1, x, y);
    return r;
}

fn f(k: &[u64], a: usize, b: usize) -> usize
    requires k.len() >= 4, a < 1000, b < 1000
    ensures %s
{
    %s
}
"""
        plain = (
            (b"result == a", b"let r = choose(k[0] == 0, a, a); return r;"),
            (b"result == a", b"let r = choose(k[0] < 9, a, b); return a;"),
            (b"result == a", b"let r = choose(k[0] == 1, a + 0, a); return r;"),
            (b"result == 0", b"let x = a & 0; let r = choose(k[0] == 1, x, 0); return r;"),
            (b"result == a", b"let r = either(k[0] as usize, a, a); return r;"),
            (b"a < 1000", b"let r = either(k[0] as usize, a, b); return r;"),
            (
                b"a < 1000",
                b"let r = choose(k[0] == 1, a, b); let s = choose(k[1] == 1, r, a);"
                b" let t = choose(k[2] < k[3], s, r); return t;",
            ),
            (
                b"k[0] == 1 ==> result == b",
                b"let r = choose(k[0] == 1, a, b); let s = choose(k[0] == 1, b, a);"
                b" let u = choose(r < s, a, a); return s;",
            ),
        )
        for claim, body in plain:
            source = head % (claim, body)
            with self.subTest(body=body):
                self.assertEqual(branches(source), 0)
                self.session.check(source)
        inside = b"""let mut n = 0;
    for i in 0..4
        invariant a < 1000
    {
        let s = either(k[i] as usize, %s);
        let unused = choose(k[i] == 5, a, b);
        n = n.wrapping_add(s);
    }
    return n;"""
        rounds = [head % (b"a < 1000", inside % x) for x in (b"a, a", b"a, b")]
        none = head % (b"a < 1000", inside.replace(b"either(k[i] as usize, %s)", b"a"))
        none = none.replace(b"let unused = choose(k[i] == 5, a, b);", b"")
        for source in rounds:
            self.assertEqual(branches(source), branches(none))
            self.session.check(source)
        wrong = head % (b"result == b", plain[0][1])
        with self.assertRaises(Rejected):
            self.session.check(wrong)
        outside = head % (b"result == a", b"let r = choose(k[a] == 0, a, a); return r;")
        with self.assertRaises(Rejected):
            self.session.check(outside)

    def test_search_for_a_given_byte(self):
        loop = b"""fn locate(s: &[u8], x: usize) -> usize
    ensures result <= s.len(), result < s.len() ==> s[result] == x,
        forall j in 0..result: s[j] != x
{
    for i in 0..s.len() {
        if s[i] == x { return i; }
    }
    return s.len();
}
"""
        short = loop.replace(
            b"result <= s.len(), result < s.len() ==> s[result] == x,", b""
        )
        short = short.replace(
            b"\n        forall j in 0..result: s[j] != x", b"result == s.find(x)"
        )
        narrow = loop.replace(b"x: usize", b"x: u8")
        for source in (loop, short, narrow):
            with self.subTest(source=source):
                scalar = self.compiled(source, "compile-scalar")
                self.assertNotEqual(scalar, self.compiled(source))
                self.session.check(source)
        plain = [self.session.compiler.render(("body.bin",), "--without", "vectors", "compile", s, OUTPUT)[0] for s in (narrow, loop)]
        self.assertLess(*map(len, plain))
        for before, after in (
            (b"== x {", b"!= x {"),
            (b"return i;", b"return 0;"),
            (b"s[j] != x\n", b"s[j] == x\n"),
        ):
            with self.subTest(after=after), self.assertRaises(Rejected):
                self.session.check(loop.replace(before, after))

    def test_loops_in_sequence_and_nested(self):
        head = b"fn f(s: &[u8], x: u8) -> usize ensures result <= 9"
        step = b"if s[%s] == x { if n < 9 { n = n + 1; } } "
        inner = b"for j in 0..s.len() { %s} "
        bodies = {
            "nested": b"for i in 0..s.len() { %s%s} "
            % (step % b"i", inner % (step % b"j")),
            "sequence": b"for i in 0..s.len() { %s} " % (step % b"i")
            + inner % (step % b"j"),
            "leaving": b"for i in 0..s.len() { %s} "
            % (
                inner
                % (b"if s[j] == x { break; } if s[j] < x { continue; } " + step % b"i")
            ),
            "while": b"let mut a = 0; while a < s.len() { let mut b = a; "
            b"while b < s.len() { %sb = b + 2; } a = a + 1; } " % (step % b"b"),
        }
        for name, body in bodies.items():
            source = head + b" { let mut n = 0; " + body + b"return n; }"
            if name == "while":
                source = source.replace(
                    b" ensures", b" requires s.len() < 1000 ensures"
                )
            with self.subTest(name=name):
                self.session.check(source)
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source.replace(b"<= 9", b"<= 8"))
                with self.assertRaisesRegex(Rejected, "cannot prove access"):
                    self.session.check(
                        source.replace(b"0..s.len()", b"0..s.len() + 1")
                        if name != "while"
                        else source.replace(b"b < s.len()", b"b <= s.len()")
                    )
        endless = b"{ let mut n = 0; for i in 0..3 { let mut b = 0; while b < 9 { n = 1; } } return n; }"
        with self.assertRaisesRegex(Rejected, "cannot prove progress"):
            self.session.check(b"fn f() -> usize " + endless)

    def test_specification_functions(self):
        def reject(source, cause):
            with self.subTest(cause=cause), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source)

        def swap(text, old, new):
            self.assertIn(old, text)
            return text.replace(old, new, 1)

        for name in ("checksum", "quoted"):
            source = example(name)
            body = source.index(b"\n{\n", source.index(b"\nfn "))
            with self.subTest(name=name):
                self.session.check(source, interface=source[:body] + b";")
        source = example("checksum")
        body = source.index(b"\n{\n", source.index(b"\nfn "))
        weaker = swap(source[:body], b"0 } else", b"1 } else") + b";"
        with self.assertRaisesRegex(Rejected, "selected contract"):
            self.session.check(source, interface=weaker)
        reject(swap(source, b"n + s[i]", b"n + s[0]"), "line 9: cannot prove invariant")
        found = swap(source, b"n == total(s, i), ", b"")
        self.session.check(found)
        reject(swap(found, b"n + s[i]", b"n + s[0]"), "line 12: cannot prove postcond")
        reject(swap(source, b"return n;", b"return total(s, 0);"), "no machine code")
        reject(swap(source, b"total(s, n - 1)", b"total(s, n)"), "line 1: .* n - 1")
        reject(swap(source, b"total(s, n - 1)", b"total(s)"), "takes 2 arguments")
        quoted = example("quoted")
        reject(
            swap(quoted, b"m = Mode::Escaped", b"m = Mode::Inside"), "prove invariant"
        )

    def test_specifications_survive_writes_elsewhere(self):
        header = b"""spec fn digit(c: usize) -> bool { c >= 48 && c <= 57 }
        spec fn extent(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else {
                if extent(s, n - 1) == n - 1 && digit(s[n - 1]) == true { n }
                else { extent(s, n - 1) }
            }
        }
        spec fn amount(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { amount(s, n - 1) * 10 + (s[n - 1] - 48) }
        }
        spec fn tail(s: &[u8], p: usize) -> usize {
            p + 2 + extent(s[p + 1..s.len()], s.len() - (p + 1))
                + amount(s[p + 1..s.len()], extent(s[p + 1..s.len()], s.len() - (p + 1)))
        }
        spec fn framed(s: &[u8], p: usize) -> bool {
            p < s.len() && s[p] == 36 && tail(s, p) < s.len() && s[tail(s, p)] == 13
        }
        """
        source = (
            header
            + b"""fn check(s: &[u8], p: usize) -> usize
            requires s.len() <= 4294967296
            ensures result == 1 ==> framed(s, p) == true
        {
            return 0;
        }
        fn twice(d: &mut [u8], s: &[u8], p: usize) -> usize
            requires d.len() >= 1, s.len() <= 4294967296
            ensures result == 1 ==> framed(s, p) == true
        {
            d[0] = 7;
            return check(s, p);
        }"""
        )
        self.session.check(source)
        own = source.replace(
            b"d[0] = 7;\n            return check(s, p);",
            b"let r = check(s, p); d[0] = 7; return r;",
        )
        self.session.check(own)
        same = (
            own.replace(
                b"framed(s, p) == true\n        {\n            let",
                b"framed(d, p) == true\n        {\n            let",
            )
            .replace(
                b"requires d.len() >= 1,",
                b"requires d.len() >= 1, d.len() <= 4294967296,",
            )
            .replace(b"let r = check(s, p)", b"let r = check(d, p)")
        )
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(same)
        offset = b"""spec fn digits(s: &[u8], at: usize, n: usize) -> bool {
            if n == 0 { true } else { digits(s, at, n - 1) && s[at + n - 1] >= 48 }
        }
        fn check(s: &[u8], at: usize) -> usize
            requires at <= s.len(), s.len() - at >= 4
            ensures result == 1 ==> digits(s, at, 4) == true
        { return 0; }
        fn twice(d: &mut [u8], s: &[u8]) -> usize
            requires d.len() >= 1, s.len() >= 9
            ensures result == 1 ==> digits(s, 5, 4) == true
        { d[0] = 7; return check(s, 5); }"""
        self.session.check(offset)
        loose = header.replace(b"p < s.len() && ", b"").replace(
            b"s[p] == 36 && ", b"s[s[p]] == 36 && "
        )
        with self.assertRaisesRegex(Rejected, "'framed' may read outside its slice"):
            self.session.check(source.replace(header, loose))
        cases = b"".join(b"(p == %d ==> s.len() == 9) && " % k for k in range(6))
        many = loose.replace(b"s[s[p]] == 36", cases + b"s[s[p]] == 36")
        with self.assertRaisesRegex(Rejected, r"'framed' has \d+ cases, .* for up to 64"):
            self.session.check(source.replace(header, many))

    def test_shared_key_after_a_write(self):
        source = b"""spec fn agree(a: &[u8], b: &[u8], n: usize) -> bool {
            if n == 0 { true } else { agree(a, b, n - 1) && a[n - 1] == b[n - 1] }
        }

        spec fn found(m: &[u8], key: &[u8], n: usize) -> bool {
            if n == 0 { false } else {
                if m.read_u32_le(m[n - 1] * 8) == key.len() && agree(m[m[n - 1] * 8 + 4..m.len()], key, key.len()) == true { true } else {
                    found(m, key, n - 1)
                }
            }
        }

        fn put(m: &mut [u8], key: &[u8]) -> bool
            requires m.len() >= 64, key.len() == 1
            ensures result == true ==> found(m, key, 1) == true
        {
            m[0] = 1;
            m.write_u32_le(8, 1);
            m[12] = key[0];
            if m[0] != 1 { return false; }
            return m[8] == 1;
        }

        fn mv(d: &mut [u8], m: &mut [u8], key: &[u8]) -> bool
            requires d.len() >= 1, m.len() >= 64, key.len() == 1
            ensures result == true ==> found(m, key, 1) == true
        {
            d[0] = 1;
            return put(m, key);
        }"""
        self.session.check(source)
        wrong = source.replace(b"m[12] = key[0];", b"m[12] = 7;")
        with self.assertRaises(Rejected):
            self.session.check(wrong)
        late = b"let r = put(m, key); m[12] = 7; return r;"
        written = source.replace(
            b"m: &mut [u8], key: &[u8]) -> bool\n            requires d",
            b"m: &mut [u8], key: &mut [u8]) -> bool\n            requires d",
        )
        self.assertNotEqual(written, source)
        for name, wrong in (
            ("callee", source.replace(b"m[12] = key[0];", b"m[12] = 7;")),
            ("table", source.replace(b"return put(m, key);", late)),
            (
                "key",
                written.replace(
                    b"return put(m, key);", late.replace(b"m[12]", b"key[0]")
                ),
            ),
        ):
            with self.subTest(name=name), self.assertRaises(Rejected):
                self.session.check(wrong)

    def test_base_case_after_a_write(self):
        source = b"""spec fn mark(s: &[u8], n: usize) -> usize {
            if n == 0 { if s.len() > 2 { s[2] + 0 } else { 0 } } else { mark(s, n - 1) + 1 }
        }
        fn look(s: &[u8]) -> usize
            requires s.len() >= 3
            ensures result == 1 ==> mark(s, 5) == 12
        { return 0; }
        fn after(d: &mut [u8], s: &[u8]) -> usize
            requires d.len() >= 3, s.len() >= 3
            ensures result == 1 ==> mark(s, 5) == 12
        { d[2] = 7; return look(s); }"""
        self.session.check(source)
        wrong = source.replace(
            b"mark(s, 5) == 12\n        { d[2] = 7; return look(s); }",
            b"mark(d, 5) == 12\n        { let r = look(d); d[2] = 8; return r; }",
        )
        self.assertNotEqual(wrong, source)
        with self.assertRaises(Rejected):
            self.session.check(wrong)

    def test_guarded_need_for_every_index(self):
        source = b"""spec fn small(x: usize) -> bool { x < 9 }
        lemma pass(s: &[u8], j: usize, on: usize)
            requires j < s.len(), on == 1 && small(j) == true ==> s[j] == 3
            ensures on == 1 && small(j) == true ==> s[j] <= 3
        {}
        fn every(s: &[u8], on: usize) -> usize
            requires s.len() >= 9, forall j in 0..9: on == 1 && small(j) == true ==> s[j] == 3
            ensures forall j in 0..9: on == 1 && small(j) == true ==> s[j] <= 3
        {
            forall j in 0..9: pass(s, j, on);
            return 0;
        }"""
        self.session.check(source)
        for old, new in (
            (
                b"forall j in 0..9: on == 1 && small(j) == true ==> s[j] == 3",
                b"forall j in 0..8: on == 1 && small(j) == true ==> s[j] == 3",
            ),
            (
                b"forall j in 0..9: on == 1 && small(j) == true ==> s[j] == 3",
                b"forall j in 0..9: on == 2 && small(j) == true ==> s[j] == 3",
            ),
        ):
            wrong = source.replace(old, new)
            self.assertNotEqual(wrong, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(wrong)

    def test_sign_bit_and_stored_bytes(self):
        sign = b"""fn sign(x: usize) -> usize
            ensures result == x / 9223372036854775808
        { return x >> 63; }"""
        self.session.check(sign)
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(
                sign.replace(b"/ 9223372036854775808", b"/ 4611686018427387904")
            )
        tag = b"""fn tag(d: &mut [u8], at: usize, v: u32) -> usize
            requires at <= d.len(), d.len() - at >= 16
            ensures d[at] == 45, d[at + 3] == 82, d[at + 7] == 33,
                d[at + 8] == v % 256, d[at + 11] == v / 16777216,
                forall j in 0..at: d[j] == old(d[j])
        {
            d.write(at, b"-ERR !!!");
            d.write_u32_le(at + 8, v);
            return 0;
        }"""
        self.session.check(tag)
        for old, new in (
            (b"at + 3] == 82", b"at + 3] == 83"),
            (b"v % 256", b"v / 256"),
        ):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(tag.replace(old, new))

    def test_equalities_between_places(self):
        after = b"""fn copy(d: &mut [u8], at: usize, s: &[u8]) -> usize
            requires at + s.len() <= d.len()
            ensures result == at + s.len(), forall j in 0..at: d[j] == old(d[j])
        {
            let mut i = 0;
            while i < s.len()
                invariant i <= s.len(), forall j in 0..at: d[j] == old(d[j])
            { d[at + i] = s[i]; i = i + 1; }
            return at + i;
        }
        fn close(d: &mut [u8], s: &[u8]) -> usize
            requires d.len() >= 1024, s.len() <= 1000
            ensures result == s.len() + 11, d[s.len() + 9] == 13
        {
            d.write(0, b"-ERR key ");
            let at = copy(d, 9, s);
            d.write(at, b"\\r\\n");
            return at + 2;
        }"""
        self.session.check(after)
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(after.replace(b"9] == 13", b"9] == 10"))
        names = [f"x{i}" for i in range(17)]
        starts = " ".join(f"let mut {x} = s[{i}];" for i, x in enumerate(names))
        limits = ", ".join(f"{x} <= 255" for x in names)
        turns = " ".join(
            f"{x} = {y} & 127;" for x, y in zip(names, names[1:] + names[:1])
        )
        kept = f"""spec fn slot(s: &[u8], k: usize) -> usize {{ s[k] * 4 }}
        fn mix(s: &[u8], k: usize, n: usize) -> usize
            requires s.len() >= 64, n <= 1000000, k < 16
            ensures result == slot(s, k)
        {{
            {starts}
            let mut q = s[k];
            let mut p = q * 4;
            let mut i = 0;
            while i < n
                invariant i <= n, q == p / 4, p == slot(s, k), {limits}
            {{
                {turns}
                p = s[k] * 4;
                assert p == slot(s, k);
                assert slot(s, k) == p;
                assert p / 4 == s[k];
                assert s[k] == p / 4;
                q = p / 4;
                i = i + 1;
            }}
            if {" ^ ".join(names)} == 1 {{ return q * 4; }}
            return p;
        }}"""
        self.session.check(kept.encode())

    def test_predicates_survive_a_store_beside_them(self):
        source = b"""spec fn clean(d: &[u8], lo: usize, n: usize) -> bool {
            if n == 0 { true } else { d[lo + n - 1] <= 9 && clean(d, lo, n - 1) == true }
        }
        spec fn calm(d: &[u8], lo: usize, n: usize) -> bool {
            if n == 0 { true } else { d[lo] <= 9 && calm(d, lo + 1, n - 1) == true }
        }
        spec fn row(d: &[u8], at: usize, n: usize) -> usize {
            if n == 0 { 0 } else { row(d, at, n - 1) + d[at + n - 1] }
        }
        fn mark(d: &mut [u8], lo: usize, n: usize, k: usize) -> usize
            requires k < d.len(), lo <= d.len(), n <= d.len() - lo, k < lo || lo + n <= k,
                clean(d, lo, n) == true, calm(d, lo, n) == true
            ensures clean(d, lo, n) == true, calm(d, lo, n) == true, result == k
        { d[k] = 77; return k; }
        fn rows(d: &mut [u8], n: usize, k: usize) -> usize
            requires n <= 1000, d.len() == 16000, k < n,
                forall j in 0..n: j != k ==> row(d, j * 16, 16) == 7
            ensures forall j in 0..n: j != k ==> row(d, j * 16, 16) == 7, result == k
        { d[k * 16 + 3] = 77; return k; }"""
        self.session.check(source)
        for old, new in (
            (b"lo + n <= k,", b"lo + n <= k + 1,"),
            (b"d[k * 16 + 3] = 77;", b"if k > 0 { d[k * 16 - 1] = 77; }"),
        ):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(source.replace(old, new))
        nodes = b"""spec fn node(t: &[u64], i: usize) -> bool { t[i * 4] <= i && t[i * 4 + 1] <= 5 }
        spec fn nodes(t: &[u64], n: usize) -> bool {
            if n == 0 { true } else { node(t, n - 1) == true && nodes(t, n - 1) == true }
        }
        fn mark(t: &mut [u64], n: usize, k: usize) -> usize
            requires n <= k, k < 1000, t.len() == 4000, nodes(t, n) == true
            ensures nodes(t, n) == true, result == k
        { t[k * 4 + 1] = 77; return k; }
        fn start(t: &mut [u64]) -> usize
            requires t.len() == 4000
            ensures result == 1
        { let k = mark(t, 0, 1); return k; }"""
        self.session.check(nodes)
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(nodes.replace(b"n <= k,", b"n <= k + 1,"))

    def test_failed_goals_are_explained_in_source_terms(self):
        source = b"""spec fn total(d: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(d, n - 1) + d[n - 1] }
        }
        fn put(d: &mut [u8], at: usize, v: u8) -> usize
            requires at < d.len()
            ensures d[at] == v
        { d[at] = v; return at; }
        fn fill(d: &mut [u8], n: usize) -> usize
            requires n < d.len()
            ensures total(d, n) == n, result == n
        {
            let mut i = 0;
            while i < n
                invariant i <= n, total(d, i) == i
            {
                let x = put(d, i, 1);
                i = i + 1;
            }
            return n;
        }"""
        with self.assertRaises(Rejected) as caught:
            self.session.check(source)
        goal, known, *notes = str(caught.exception).splitlines()
        self.assertEqual(
            goal, "line 14: cannot prove invariant (total(d, i + 1) == i + 1)"
        )
        self.assertEqual(known, "  known:")
        self.assertIn("    total(d@13, i) == i", notes)
        self.assertIn("    d[i] == 1", notes)
        hint = next(note for note in notes if note.startswith("  hint: "))
        self.assertIn("'put', called on line 16, must say", hint)
        kept = source.replace(
            b"ensures d[at] == v",
            b"ensures d[at] == v, forall j in 0..at: d[j] == old(d[j])",
        )
        self.session.check(kept)

    def test_operators_on_constants(self):
        """Each operator on two constants is the constant of its result."""
        top = (1 << 64) - 1
        work = {
            "+": lambda a, b: a + b,
            "-": lambda a, b: a - b,
            "*": lambda a, b: a * b,
            "/": lambda a, b: a // b if b else None,
            "%": lambda a, b: a % b if b else None,
            "&": lambda a, b: a & b,
            "|": lambda a, b: a | b,
            "^": lambda a, b: a ^ b,
            "<<": lambda a, b: (a << b) & top if b < 64 else None,
            ">>": lambda a, b: a >> b if b < 64 else None,
        }
        method = {
            "wrapping_add": lambda a, b: (a + b) & top,
            "wrapping_sub": lambda a, b: (a - b) & top,
            "wrapping_mul": lambda a, b: a * b & top,
            "mul_high": lambda a, b: a * b >> 64,
            "add_high": lambda a, b: a + b >> 64,
        }
        values = 0, 1, 3, 10, 64, 1 << 63, top
        lines, wrong = [], []
        for name, run in method.items():
            for a in values:
                lines += ((f"({a}).{name}({b})", run(a, b)) for b in values)
        for name, run in work.items():
            for a in values:
                for b in values:
                    found = run(a, b)
                    if found is not None and 0 <= found <= top:
                        lines.append((f"{a} {name} {b}", found))
                    else:
                        wrong.append(f"{a} {name} {b}")
        self.assertGreater(len(lines), 300)
        for start in range(0, len(lines), 40):
            part = lines[start : start + 40]
            text = "".join(f"    if d > {e} {{ return {e}; }}\n" for e, _ in part)
            claims = [f"result <= {max(n for _, n in part)}"]
            claims += [f"{e} == {n}" for e, n in part]
            source = (
                f"fn f(d: usize) -> usize\n    ensures {', '.join(claims)}\n"
                f"{{\n{text}    return 0;\n}}"
            )
            self.session.check(source.encode())
        for text in wrong[::7]:
            source = f"fn f(d: usize) -> bool\n{{\n    return d > {text};\n}}"
            with self.subTest(text=text), self.assertRaises(Rejected) as caught:
                self.session.check(source.encode())
            self.assertRegex(str(caught.exception), "line 3: ")

    def test_messages_keep_the_inner_step_apart(self):
        source = b"fn f(s: &[u8], i: usize) -> u8\n{\n    return s[i];\n}"
        with self.assertRaises(Rejected) as caught:
            self.session.check(source)
        text = "line 3: cannot prove access (i < s.len())"
        self.assertEqual(str(caught.exception), text)
        self.assertRegex(caught.exception.inner, r"checked_\d+")
        path = self.work / "f.pel"
        path.write_bytes(b"pub " + source)
        command = [sys.executable, "-IB", CORE / "verify.py", path, "--bin", BIN]
        for more, inner in ([], False), (["--verbose"], True):
            run = subprocess.run([*command, *more], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertTrue(run.stderr.startswith(text), run.stderr)
            self.assertEqual("checked_" in run.stderr, inner)

    def test_place_of_a_refused_step(self):
        """Every theorem of a proof leads to a line of the program."""
        source = b"""spec fn half(x: usize) -> usize { x / 2 }
        lemma small(x: usize) ensures half(x) <= x {}
        fn low(s: &[u8], x: usize) -> usize
            requires x < s.len()
            ensures result == half(x)
        {
            small(x);
            let mut i = 0;
            while i < half_of(x) invariant i <= x / 2 { i = i + 1; }
            return i;
        }""".replace(b"half_of(x)", b"x / 2")
        source += b"\nfn top(s: &[u8]) -> usize\n{\n    if s.len() == 0 { return 0; }\n"
        source += b"    let r = low(s, 0);\n    return r;\n}"
        folder = self.work / "made"
        folder.mkdir()
        self.session.propose(source, None, folder)
        reasons = (folder / "reasons.txt").read_text()
        text = (folder / "candidate.thy").read_text()
        text += (folder / "pieces.thy").read_text()
        names = re.findall(r"^theorem (\w+)", text, re.M)
        self.assertGreater(len(names), 20)
        lines = {}
        for name in names:
            told = verify.placed(f"/x/candidate0.thy: line 5: {name}: no", reasons)
            line = re.match(r"line (\d+): (?:internal error, please report: )?the proof ", told)
            self.assertTrue(line, told)
            lines[name] = int(line[1])
        self.assertEqual({lines[n] for n in names if n.startswith("spec_half")}, {1})
        inside = {lines[n] for n in names if re.match(r"(go|step|pick)1_", n)}
        self.assertTrue(inside and inside <= set(range(3, 12)), inside)

    def test_faults_of_the_tool_are_not_faults_of_the_program(self):
        reasons = "go2_4\x1f7\x1ff\x1f`x = 1;`\nfn2\x1f5\x1ff\x1f`fn f`\nfn\x1f9\x1fg\x1f`fn g`"
        step = "/x/candidate0.thy: line 5: {}: line 6: {}\n  h1: no"
        for name, why, line, internal in (
            ("cross2_4", "apply: cannot match types 'a and num", 7, True),
            ("go2_4", "close: false when v1 = 0", 7, False),
            ("unit2", "no assumption matches", 5, False),
            ("exact_image", "unknown theorem unit2", 9, True),
        ):
            text = verify.placed(step.format(name, why), reasons)
            with self.subTest(name=name):
                self.assertTrue(text.startswith(f"line {line}: "), text)
                self.assertEqual(Rejected(text).internal, internal)
        for name, why in (
            ("stable_rank", "unknown theorem abc"),
            ("stable_result", "apply: cannot match types 'a and num"),
            ("another", "assumption: no assumption matches"),
        ):
            with self.subTest(name=name), self.assertRaises(Rejected) as failed:
                cause = verify.Unplaced(step.format(name, why) + "\n  |- x = y")
                raise verify.explain(cause, "", given=True) from cause
            self.assertTrue(failed.exception.internal)
            self.assertIsNone(verify.filter_issue(failed.exception, None))

    def test_results_and_updates_as_in_rust(self):
        """`k += 1`, a last expression as the result, and `if` inside a specification."""
        for source in (
            "pub fn f(s: &mut [u32], n: usize) -> usize requires s.len() > 3, n < 100 { let mut k = n; k += 2 * 3 + n; k -= 1; k *= 3 - 1; k /= 3; k %= 100; k <<= 2; k >>= 1; k |= 8; k &= 255; k ^= 1; s[n % 3] += 0; k }",
            "pub fn f(n: usize) -> usize requires n < 100 ensures result == (n + 5) * 2 { let mut k = n; k += 5; k *= 1 + 1; k }",
            "pub fn f(n: usize) -> usize requires n >= 9 ensures result == n - 3 { let mut k = n; k -= 5 - 2; k }",
            "pub fn f(n: usize) -> usize ensures n < 5 ==> result == 1, n >= 9 ==> result == n { if n < 5 { 1 } else if n < 9 { 2 } else { n } }",
            "pub fn f(n: usize) -> usize ensures n < 5 ==> result == 1 { if n < 5 { return 1; } n }",
            "fn g(n: usize) -> bool ensures result == (n < 5) { n < 5 }\npub fn f(n: usize) -> usize ensures n < 5 ==> result == 1 { if g(n) { 1 } else { 0 } }",
            "fn g(n: usize) -> (usize, usize) ensures result.0 == n, result.1 == 3 { (n, 3) }\npub fn f(n: usize) -> usize ensures result == n { let (a, b) = g(n); a }",
            "struct P { x: usize, y: usize }\nfn g(n: usize) -> P ensures result.x == n { P { x: n, y: 1 } }\npub fn f(n: usize) -> usize ensures result == n { let mut p = g(n); p.y += 0; p.x }",
            "fn g(n: usize) -> usize ensures result == n { n }\npub fn f(n: usize) -> usize ensures result == n { g(n) }",
            "spec fn h(n: usize, a: usize) -> usize { a + if n < 3 { 1 } else if n < 5 { 2 } else { 3 } * 2 }\npub fn f(n: usize) -> usize ensures n < 3 ==> result == h(n, 5), h(4, 1) == 5, h(9, 1) == 7 { 7 }",
        ):
            with self.subTest(source=source):
                self.session.check(self.session.choose(source.encode(), "f"))
        for source, reason in (
            ("fn g(s: &mut [u8]) -> usize requires s.len() > 0 ensures result == 0 { s[0] = 1; 0 }\npub fn f(s: &mut [u8]) -> usize requires s.len() > 3 { s[g(s)] += 0; 1 }", "'\\+=' needs a place without a call"),
            ("pub fn f(n: usize) -> usize { for i in 0..n { i } }", "expected '='"),
            ("pub fn f(n: usize) -> usize { for i in 0..n { if i == 3 { i } } 1 }", "expected '='"),
            ("pub fn f(n: usize) -> usize { if n < 5 { 1 } n }", "expected a name"),
            ("pub fn f(n: usize) -> usize { let mut k = n; k = 3 }", "expected ';'"),
            ("spec fn h(n: usize) -> usize { 1 + if n < 3 { 1 } }\npub fn f(n: usize) -> usize ensures result >= h(n) { 7 }", "expected `if"),
            ("pub fn f(n: usize) -> usize { let mut k = n; k += 1; k }", "cannot prove addition"),
            ("pub fn f(n: usize) -> usize { let mut k = 1; k + = 1; k }", "expected '='"),
        ):
            with self.subTest(source=source), self.assertRaisesRegex(Rejected, reason):
                self.session.check(self.session.choose(source.encode(), "f"))

    def test_message_lists_what_else_is_open(self):
        source = b"""fn g(s: &[u8], i: usize) -> usize ensures result == 5 { let x = s[i]; return x + 1; }
pub fn f(s: &[u8], a: usize, b: usize) -> usize
    ensures result < 10
{
    assert b > 3;
    let t = g(s, a);
    return b - 1;
}"""
        with self.assertRaises(Rejected) as told:
            self.session.check(self.session.choose(source, "f"))
        text = str(told.exception)
        self.assertRegex(text, r"^line 1: cannot prove access \(i < s\.len\(\)\)\n(?s:.*)  no proof found either for:\n")
        rest = text.split("no proof found either for:\n")[1].splitlines()
        self.assertEqual([row.split(": ")[0].strip() for row in rest], ["line 1", "line 7", "line 5"])
        self.assertIn("line 7: postcondition (b - 1 < 10)", text)

    def refusal(self, source, name=None):
        with self.assertRaises(Rejected) as told:
            self.session.check(self.session.choose(source.encode(), name) if name else source.encode())
        return str(told.exception)

    def test_a_state_goes_on_over_the_next_part(self):
        """A checksum and a count of fields over parts of an input need no lemma; with a wrong start they are refused."""
        source = Path(__file__).with_name("resumed.pel").read_bytes()
        for name in ("in_two_parts", "in_blocks", "fields"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name))
        for name, right, other in (
            ("in_two_parts", b"add(s[cut..s.len()], sum)", b"add(s[cut..s.len()], 1)"),
            ("in_blocks", b"sum = add(s[at..next], sum)", b"sum = add(s[at..next], 1)"),
            ("fields", b"count(s[cut..s.len()], q)", b"count(s[cut..s.len()], Quote { open: false, escaped: false })"),
        ):
            with self.subTest(wrong=name), self.assertRaisesRegex(Rejected, "cannot prove (postcondition|invariant)"):
                self.assertEqual(source.count(right), 1)
                self.session.check(self.session.choose(source.replace(right, other), name))

    def test_a_definition_inside_another_one_under_forall(self):
        """What a place holds may be said with a definition of the state there, without a name for both."""
        source = Path(__file__).with_name("inner.pel").read_bytes()
        for name in ("sound", "outline"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name))
        for name, right, other in (("sound", b"t.row >= 2 { return", b"t.row >= 1 { return"), ("outline", b"deep > 0 { deep", b"deep > 1 { deep")):
            with self.subTest(wrong=name), self.assertRaisesRegex(Rejected, "cannot prove (postcondition|invariant)"):
                self.assertEqual(source.count(right), 1)
                self.session.check(self.session.choose(source.replace(right, other), name))

    def test_an_open_claim_is_checked_first(self):
        """A wrong program is refused by its open claim alone; a claim that the prover accepts after all refuses nothing."""
        source = b"""spec fn small(s: &[u8], n: usize) -> bool { if n == 0 { true } else { s[n - 1] < 10 && small(s, n - 1) == true } }
pub fn f(s: &[u8]) -> usize
    ensures result == 1 ==> small(s, s.len()) == true
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), small(s, i) == true
    {
        if s[i] > LIMIT { return 0; }
        i = i + 1;
    }
    return 1;
}"""
        wrong, right = source.replace(b"LIMIT", b"10"), source.replace(b"LIMIT", b"9")
        whole = self.session.candidate.build

        def build(name, *args, **kwargs):
            self.assertEqual(name, "doubt")
            return whole(name, *args, **kwargs)

        with (
            mock.patch.object(self.session.candidate, "build", build),
            mock.patch.object(self.session, "divide", side_effect=AssertionError("the pieces were built")),
            self.assertRaisesRegex(Rejected, r"^line 7: cannot prove invariant \(small\(s, i \+ 1\) == true\)"),
        ):
            self.session.check(self.session.choose(wrong, "f"))
        generate = self.session.generate

        def open_(source, image, destination):
            made = generate(source, image, destination)
            path = destination / "reasons.txt"
            numbers = re.findall(r"^theorem checked_(\d+):", (destination / "candidate.thy").read_text(), re.M)
            path.write_text(path.read_text() + "".join(f"{n}\x1fdoubted\x1fopen\n" for n in numbers))
            return made

        with mock.patch.object(self.session, "generate", open_):
            self.session.check(self.session.choose(right, "f"))

    def test_message_names_the_part_that_fails(self):
        commas = "spec fn commas(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { if s[n - 1] == 44 { commas(s, n - 1) + 1 } else { commas(s, n - 1) } } }\n"
        source = commas + """spec fn stands(place: usize, mark: usize, s: &[u8], n: usize) -> bool {
    place == n && mark == commas(s, n) && mark <= n
}
pub fn walk(s: &[u8]) -> usize {
    let mut place = 0;
    let mut mark = 0;
    for i in 0..s.len()
        invariant stands(place, mark, s, i) == true
    {
        place = place + 1;
        if s[i] == 45 { mark = mark + 1; }
    }
    return mark;
}"""
        text = self.refusal(source, "walk")
        self.assertRegex(text, r"^line 9: cannot prove invariant")
        self.assertIn("hint: not shown of 'stands': `mark + 1 == commas(s, i + 1)`", text)
        self.assertTrue(self.session.check(self.session.choose(source.replace("== 45", "== 44").encode(), "walk"))["OK"])

    def test_message_names_the_case_of_a_lemma(self):
        source = """spec fn mode(p: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { if mode(p, n - 1) == 0 { 250 } else { mode(p, n - 1) - 1 } }
}
lemma small(p: &[u8], n: usize)
    ensures mode(p, n) <= 200
{
    induction n;
}
pub fn use_it(p: &[u8]) -> usize { small(p, p.len()); return 1; }"""
        text = self.refusal(source, "use_it")
        self.assertRegex(text, r"^line 4: cannot prove lemma")
        self.assertIn("hint: `mode(p, n + 1) <= 200` is open", text)
        self.assertIn("hint: only the case with `mode(p, n) == 0` is open", text)
        self.assertTrue(self.session.check(self.session.choose(source.replace("200", "250").encode(), "use_it"))["OK"])

    def test_message_shows_which_part_of_a_slice(self):
        source = """spec fn count(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { count(s, n - 1) + s[s.len() - n] } }
pub fn f(s: &[u8], n: usize) -> usize
    requires n <= s.len(), count(s[0..n], n) == 7
    ensures count(s, n) == 7
{
    return n;
}"""
        text = self.refusal(source, "f")
        self.assertIn("cannot prove postcondition (count(s, n) == 7)", text)
        self.assertIn("\n    count(s[0..n], n) == 7\n", text)

    def test_message_names_what_a_promise_needs(self):
        source = """spec fn even(c: usize) -> bool { c % 2 == 0 }
fn mark(out: &mut [u8], s: &[u8]) -> usize
    requires out.len() > 0
    ensures forall j in 0..result: s[j] == 7 || even(s[j]) == true
{
    out[0] = 1;
    return 0;
}
pub fn both(out: &mut [u8], s: &[u8]) -> usize
    requires out.len() > 0
    ensures forall j in 0..result: s[j] == 7 || even(s[j]) == true
{
    out[0] = 3;
    let r = mark(out, s);
    return r;
}"""
        text = self.refusal(source, "both")
        self.assertRegex(text, r"^line 14: the called function promises `forall j in 0\.\.result: ")
        self.assertIn("\n  it needs `forall j in 0..r: j < s.len()` too", text)
        good = source.replace("ensures forall", "ensures result <= s.len(), forall", 1)
        self.assertTrue(self.session.check(self.session.choose(good.encode(), "both"))["OK"])

    def test_message_at_a_gap_names_the_condition(self):
        script = b"theorem go3: x\nproof\n  have need7 \"a\" { b }\n  have learned \"c\" { d }\ntheorem cross4: x\nproof\n  have raw2 \"a\" { b }"
        origins = "7\t12\tPrecondition\tx\ncross4.2\t30\tCall\tresult < 9\x1f\ncross4.3\t30\tCall\ta\x1fb"
        reasons = "7\x1fs[i] != 0\x1fopen\nfn\x1f1\x1ff\x1fx"
        for lemma, line, want in (
            ("go3", 4, "line 12: `s[i] != 0` is shown (precondition)"),
            ("cross4", 7, "line 30: the called function promises `result < 9`"),
        ):
            error = verify.Unplaced(f"/a/candidate0.thy: line 1: {lemma}: line {line}: simp: nothing to simplify")
            error.scripts = {"candidate0.thy": script}
            with self.subTest(lemma=lemma):
                text = str(verify.explain(error, origins, reasons))
                self.assertIn(want, text)
                self.assertIn("a gap in the prover", text)

    def test_a_lemma_about_nonzero_bytes_of_a_part(self):
        source = """spec fn plain(s: &[u8], n: usize) -> bool { if n == 0 { true } else { plain(s, n - 1) == true && s[n - 1] != 0 } }
lemma inside(s: &[u8], word: &[u8], from: usize, n: usize)
    requires plain(s, from) == true, forall j in 0..word.len(): word[j] == s[from + j], forall j in 0..word.len(): word[j] != 0
    ensures n <= word.len() ==> plain(s, from + n) == true
{
    induction n;
}
pub fn part(s: &[u8], from: usize, to: usize) -> usize
    requires from <= to, to <= s.len(), plain(s, from) == true, forall j in from..to: s[j] != 0
    ensures plain(s, to) == true
{
    inside(s, s[from..to], from, to - from);
    return from;
}"""
        self.assertTrue(self.session.check(self.session.choose(source.encode(), "part"))["OK"])
        wrong = source.replace("s[j] != 0\n    ensures plain(s, to)", "s[j] != 1\n    ensures plain(s, to)")
        self.assertRegex(self.refusal(wrong, "part"), "cannot prove precondition")

    def test_a_lemma_with_forall_about_a_part(self):
        source = """spec fn low(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { if low(s, n - 1) < n - 1 { low(s, n - 1) } else { if s[n - 1] == 0 { n } else { n - 1 } } } }
lemma zeros(s: &[u8], n: usize)
    requires n <= s.len()
    ensures low(s, n) <= n, forall j in 0..n: j < low(s, n) ==> s[j] == 0
{
    induction n;
}
pub fn head(s: &[u8], p: usize, n: usize) -> usize
    requires n > 0, p + n < s.len(), low(s[p..p + n], n) == n
    ensures result == 0
{
    zeros(s[p..p + n], n);
    return s[p];
}"""
        self.assertTrue(self.session.check(self.session.choose(source.encode(), "head"))["OK"])
        wrong = source.replace("== n\n", "== n - 1\n")
        self.assertRegex(self.refusal(wrong, "head"), "cannot prove")

    def test_slices_can_be_compared_in_contracts(self):
        first = """pub fn first(s: &[u8], key: &[u8]) -> bool
    ensures result == true ==> key.len() <= s.len() && s[0..key.len()] == key,
        result == false ==> key.len() > s.len() || s[0..key.len()] != key
{
    if key.len() > s.len() { return false; }
    for i in 0..key.len()
        invariant forall j in 0..i: s[j] == key[j]
    {
        if s[i] != key[i] { return false; }
    }
    return true;
}"""
        put = """pub fn put(out: &mut [u8], s: &[u8]) -> usize
    requires s.len() <= out.len()
    ensures out[0..s.len()] == s
{
    for i in 0..s.len()
        invariant out[0..i] == s[0..i]
    { out[i] = s[i]; }
    return s.len();
}"""
        keep = """pub fn keep(out: &mut [u8], s: &[u8], n: usize) -> usize
    requires n < out.len(), out[0..n] == s
    ensures out[0..n] == s, out[0..n] == old(out[0..n])
{ out[n] = 7; return n; }"""
        both = """lemma both(a: &[u8], b: &[u8], c: &[u8])
    requires a == b, b == c
    ensures a == c
{}
pub fn go(a: &[u8], b: &[u8], c: &[u8], j: usize) -> usize
    requires a == b, b == c, j < a.len()
    ensures result == c[j], a == c
{ both(a, b, c); return a[j]; }"""
        find = """fn same(a: &[u8], b: &[u8]) -> bool
    ensures result == (a == b)
{
    if a.len() != b.len() { return false; }
    for i in 0..a.len()
        invariant forall j in 0..i: a[j] == b[j]
    { if a[i] != b[i] { return false; } }
    return true;
}
spec fn stands(s: &[u8], p: usize, key: &[u8]) -> bool { p + key.len() <= s.len() && s[p..p + key.len()] == key }
pub fn find(s: &[u8], key: &[u8]) -> usize
    ensures result <= s.len(), result < s.len() ==> stands(s, result, key) == true,
        forall p in 0..result: p + key.len() <= s.len() ==> s[p..p + key.len()] != key
{
    let mut p = 0;
    while p < s.len()
        invariant forall q in 0..p: q + key.len() <= s.len() ==> s[q..q + key.len()] != key
    {
        if key.len() <= s.len() - p && same(s[p..p + key.len()], key) { return p; }
        p = p + 1;
    }
    return s.len();
}"""
        chain = "requires a == b, b == c\n    ensures a == c"
        for name, source, right, wrong in (
            ("first", first, "s[i] != key[i]", "s[i] > key[i]"),
            ("put", put, "ensures out[0..s.len()] == s", "ensures out == s"),
            ("keep", keep, "out[n] = 7", "out[0] = 7"),
            ("go", both, chain, chain.replace("b == c", "b != c")),
            ("find", find, "if a.len() != b.len()", "if a.len() > b.len()"),
            ("find", find, "{ return p; }", "{ return p + 1; }"),
        ):
            with self.subTest(name=name, wrong=wrong):
                self.assertEqual(source.count(right), 1)
                self.assertTrue(self.session.check(self.session.choose(source.encode(), name))["OK"])
                text = self.refusal(source.replace(right, wrong), name)
                self.assertRegex(text, "cannot prove (postcondition|precondition|lemma|invariant)")
                self.assertNotRegex(text, "equal_slices|first_difference|same_bytes")
        wrong = put.replace("out[0..s.len()] == s", "out == s")
        self.assertIn("(out == s)", self.refusal(wrong, "put"))
        for source, text in (
            ("pub fn f(a: &[u64], b: &[u64]) -> usize ensures a == b { return 1; }", "only slices of bytes can be"),
            ("pub fn f(a: &[u8], b: &[u8]) -> usize { if a == b { return 1; } return 0; }", "call 'same(a, b)'"),
            (
                "spec fn equal_slices(a: &[u8]) -> bool { a.len() == 0 }\n"
                "pub fn f(a: &[u8], b: &[u8]) -> usize ensures a == b, equal_slices(a) == true { return 1; }",
                "choose another one",
            ),
        ):
            with self.subTest(text=text):
                self.assertIn(text, self.refusal(source, "f"))

    def test_message_names_the_way_after_break(self):
        source = """spec fn odd(s: &[u8], j: usize) -> bool { s[j] != 7 }
fn seen(s: &[u8]) -> bool
    ensures result == true ==> forall j in 0..s.len(): odd(s, j) == true
{ false }
pub fn f(s: &[u8], n: usize) -> usize
    ensures result == 1 ==> forall j in 0..s.len(): odd(s, j) == true
{
    for i in 0..n {
        if seen(s) {
            assert forall j in 0..s.len(): odd(s, j) == true;
            break;
        }
        if i + 1 == n { return 0; }
    }
    if n == 0 { return 0; }
    1
}
"""
        hint = r"hint: the `break` in line 11 leads here too"
        with self.assertRaisesRegex(Rejected, hint):
            self.session.check(self.session.choose(source.encode(), "f"))

    def test_assert_in_a_lemma(self):
        """A step stated in the body of a lemma is proved there and known behind it."""
        for source in (
            "lemma a(n: usize) requires n > 2 ensures n * 3 > 8 { assert n >= 3; assert n * 3 >= 9; }\npub fn f(n: usize) -> usize requires n > 2, n < 1000 ensures result > 8 { a(n); n * 3 }",
            "spec fn z(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { z(s, n - 1) + s[n - 1] } }\nlemma none(s: &[u8], n: usize) requires n <= s.len(), forall j in 0..n: s[j] == 0 ensures z(s, n) == 0 { induction n; if n != 0 { assert forall j in 0..n - 1: s[j] == 0; assert s[n - 1] == 0; } }\npub fn f(s: &[u8]) -> usize requires forall j in 0..s.len(): s[j] == 0 ensures z(s, s.len()) == 0 { none(s, s.len()); 1 }",
            "spec fn z(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { z(s, n - 1) + s[n - 1] } }\nlemma none(s: &[u8], n: usize) requires n <= s.len(), forall j in 0..n: s[j] == 0 ensures z(s, n) == 0 { induction n; if n != 0 { none(s, n - 1); assert z(s, n - 1) == 0; } }\npub fn f(s: &[u8]) -> usize requires forall j in 0..s.len(): s[j] == 0 ensures z(s, s.len()) == 0 { none(s, s.len()); 1 }",
            "lemma a(n: usize, m: usize) requires n > 2 ensures n * 3 > 8, m + n > m { if m == 0 { assert m + n == n; } else { assert m + n >= n; } }\npub fn f(n: usize) -> usize requires n > 2, n < 1000 ensures result > 8 { a(n, n); n * 3 }",
        ):
            with self.subTest(source=source):
                self.session.check(self.session.choose(source.encode(), "f"))
        for source, reason in (
            ("lemma a(n: usize)\n requires n > 2\n ensures n > 1\n{\n assert n > 1;\n assert n > 5;\n}\npub fn f(n: usize) -> usize requires n > 2 ensures result > 1 { a(n); n }", "line 6: cannot prove assertion \\(n > 5\\)"),
            ("lemma a(n: usize)\n requires n > 2\n ensures n > 4\n{\n assert n > 1;\n}\npub fn f(n: usize) -> usize requires n > 2 ensures result > 1 { a(n); n }", "line 1: cannot prove lemma \\(n > 4\\)"),
            ("lemma a(n: usize)\n ensures n > 4\n{\n assert n > 4;\n}\npub fn f(n: usize) -> usize ensures result > 4 { a(n); n }", "line 4: cannot prove assertion \\(n > 4\\)"),
            ("lemma a(s: &[u8], n: usize)\n ensures n * 2 == n + n\n{\n induction n;\n assert n < 9;\n}\npub fn f(s: &[u8], n: usize) -> usize requires n < 100 { a(s, n); n }", "line 5: cannot prove assertion \\(n \\+ 1 < 9\\)"),
            ("lemma a(n: usize)\n ensures n + 1 > n\n{\n if n == 3 { assert n == 3; } else { assert n == 4; }\n}\npub fn f(n: usize) -> usize { a(n); n }", "line 4: cannot prove assertion \\(n == 4\\)"),
            ("lemma a(n: usize) ensures n + 1 > n { assert n + 1; }\npub fn f(n: usize) -> usize { a(n); n }", "incompatible types"),
            ("lemma a(n: usize) ensures n + 1 > n { forall j in 0..n: assert j < n; }\npub fn f(n: usize) -> usize { a(n); n }", "with 'assert' first"),
        ):
            with self.subTest(source=source), self.assertRaisesRegex(Rejected, reason):
                self.session.check(self.session.choose(source.encode(), "f"))

    def test_answers_after_a_refusal(self):
        """A check after a refused one does not read the answer to a preparation that is still open."""
        good = b"fn f(n: usize) -> usize requires n < 9 ensures result == n + 1 { return n + 1; }"
        wrong = b"fn g(n: usize) -> usize requires n < 7 ensures result == n + 2 { return n + 1; }"
        with Session(BIN, ROOT / "prover/theories") as session:
            session.check(good)
            worker = session.receiver
            plain = worker.request
            refused = threading.Event()

            def slow(request, prefix=b""):
                if not prefix:
                    return plain(request)
                worker.process.stdin.write(prefix + json.dumps(request).encode() + b"\n")
                worker.process.stdin.flush()
                refused.wait(60)
                return json.loads(worker.process.stdout.readline())

            with mock.patch.object(worker, "request", slow):
                with self.assertRaises(Rejected):
                    session.check(wrong)
                self.assertFalse(worker.last.done())
                refused.set()
                session.check(good)

    def test_a_bound_name_differs_from_the_variables(self):
        """A message does not call the bound variable j if the program has a variable j."""
        source = b"""pub fn zeros(b: &mut [u8]) -> usize
    ensures result == b.len(), forall r in 0..result: b[r] == 1
{
    let mut j = 0;
    while j < b.len()
        invariant j <= b.len(), forall r in 0..j: b[r] == 1
    { b[j] = 0; j = j + 1; }
    return j;
}
"""
        for text, name in ((source, "k"), (source.replace(b"j", b"i"), "j")):
            with self.assertRaises(Rejected) as told:
                self.session.check(self.session.choose(text, "zeros"))
            self.assertIn(f"forall {name} in 0..", str(told.exception))
            self.assertIn(f"b[{name}] == 1", str(told.exception))

    def test_both_lanes_of_a_pair(self):
        """The bytes that take a lane of a u64x2 are those of the proved instruction."""
        for k in (0, 1):
            source = f"pub fn f(s: &[u64]) -> u64 requires s.len() >= 2 ensures result == s[{k}] {{ let v = s.read_u64x2(0); return v[{k}]; }}"
            with self.subTest(lane=k):
                self.assertTrue(self.session.check(self.session.choose(source.encode(), "f"))["OK"])

    def test_words_of_messages(self):
        """What newcomers wrote or did not understand."""
        start = "pub fn f(s: &mut [u8], a: usize) -> usize requires s.len() > 3 {\n"
        two = "fn two(s: &mut [u8]) -> usize requires s.len() > 3 { s[0] = 1; return s.len(); }\n"
        for source, reason in (
            ("struct P { x: usize }\nimpl P { fn g(a: usize) -> usize { return a; } }\n" + start + "return 1; }", "line 2: expected a declaration, found 'impl'"),
            (start + "return 1;\n/* no */ }", "line 3: a comment begins with '//'"),
            (start + "assert!(a == a); return 1; }", "line 2: 'assert' is written without '!'"),
            (two + start + "let k = two(s) + a % 7; return k; }", r"two@3 .*\n(?s:.*)hint: two@3 means what 'two' returned on line 3"),
            (two + start + "s[1] = 4; let k = two(s); assert s[1] == 4; return k; }", r"hint: 's|s\[1\]"),
            ("spec fn g(" + ", ".join(f"a{k}: usize" for k in range(40)) + ") -> usize { a0 }\n" + start.replace("> 3", "> g(" + ", ".join("a" * 40) + ")") + "return 1; }", r"line 1: too many specification parameters: 40 instead of at most \d+"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(Rejected, reason):
                self.session.check(self.session.choose(source.encode(), "f"))

    def test_streams_that_nothing_speaks_of(self):
        """Two writes in and behind a loop, without a word about io.got and io.ended."""
        source = b"""use files;
use system;
pub fn r(args: &[u8], room: &mut [u8]) -> usize with io
    requires room.len() == 4096
{
    loop {
        if write_all(OUTPUT, room[0..10]) != 0 { return 1; }
        let (n, error) = read_some(INPUT, room);
        if error != 0 || n == 0 {
            if write_all(ERRORS, b"end") != 0 { return 1; }
            return 0;
        }
    }
}"""
        path = self.work / "r.pel"
        path.write_bytes(source)
        self.session.check(self.session.choose(source, "r", imports(path)))

    def test_large_rooms_of_zeros(self):
        source = """spec fn free(t: &[u64], j: usize) -> bool { t[j] % 4294967296 == 0 }
        pub fn z(args: &[u8], t: &mut [u64]) -> usize with io
            requires t.len() == 1048576, CLAIM
        { return t[3]; }"""
        for claim, reason in (
            ("forall j in 0..t.len(): t[j] == 0", None),
            ("forall j in 0..t.len(): free(t, j) == true", None),
            ("forall j in 0..t.len() - 1: j > 5 ==> t[j + 1] <= j", None),
            ("forall j in 0..t.len(): t[j] == 1", "does not hold"),
            ("t[1048576] == 0", "does not hold"),
            ("forall j in 0..t.len(): t[j] + j == j", "over 1048576 elements; above 16384"),
        ):
            path = self.work / "z.pel"
            path.write_text(source.replace("CLAIM", claim))
            command = [sys.executable, "-IB", CORE / "program.py", path, "z"]
            command += ["--out", self.work / "z"]
            run = subprocess.run(command, capture_output=True, text=True)
            with self.subTest(claim=claim):
                if reason is None:
                    self.assertEqual(run.returncode, 0, run.stderr)
                else:
                    self.assertRegex(run.stderr, "line 3: the 'requires' .*" + reason)

    def test_streams_without_a_call(self):
        """A function speaks of io.got and makes no system call, neither do its callers."""
        quiet = "fn g(a: usize) -> usize with io ensures io.got == old(io.got){} {{ return a; }}\n"
        caller = "pub fn h(a: usize) -> usize with io ensures result == a { return g(a); }\n"
        path = self.work / "quiet.pel"
        for text, name, reason in (
            (quiet.format(""), "g", None),
            ("pub " + quiet.format(""), "g", None),
            (quiet.format(", result == a") + caller, "h", None),
            (quiet.format("") + caller, "h", r"line 3: cannot prove postcondition \(g@3 == a\)"),
            (quiet.format("").replace("old(io.got)", "old(io.got) + 1"), "g", "line 2: cannot prove postcondition"),
        ):
            path.write_text("use system;\n" + text)
            source = self.session.choose(path.read_bytes(), name, imports(path))
            with self.subTest(text=text):
                if reason is None:
                    self.assertTrue(self.session.check(source)["OK"])
                else:
                    with self.assertRaisesRegex(Rejected, reason):
                        self.session.check(source)

    def test_private_function_alone(self):
        source = b"""fn parts(s: &[u8], x: usize) -> (usize, usize, usize)
            ensures result.0 <= s.len()
        {
            if x < s.len() { return (x, 1, 2); }
            return (0, 1, 2);
        }
        fn down(n: usize) -> usize decreases n
            ensures result == n
        {
            if n == 0 { return 0; }
            let r = down(n - 1);
            return r + 1;
        }
        inline fn one(x: usize) -> usize { return x; }
        pub fn first(x: usize) -> usize { let y = one(x); return y; }"""
        for name, old, new in (
            ("parts", b"return (x, 1", b"return (x + 2, 1"),
            ("down", b"return r + 1;", b"return r;"),
        ):
            self.session.check(self.session.choose(source, name))
            wrong = self.session.choose(source.replace(old, new), name)
            with self.subTest(name=name), self.assertRaisesRegex(Rejected, UNPROVED):
                self.session.check(wrong)
        with self.assertRaisesRegex(Rejected, "line 14: the inline function 'one'"):
            self.session.choose(source, "one")
        with self.assertRaisesRegex(Rejected, "there is no function or lemma 'two'"):
            self.session.choose(source, "two")
        self.assertEqual(verify.only(source), "first")
        with self.assertRaisesRegex(Rejected, "--function: first, again"):
            verify.only(source + b"\n  pub fn again(x: usize) -> usize { return x; }")

    def test_tables_and_threads_alone(self):
        source = b"""const DIGITS: [u8; 4] = [48, 49, 50, 51];
        const WIDE: [u64; 3] = [7, 8, 9];
        fn digit(i: usize) -> u8 requires i < 4 ensures result == 48 + i { return DIGITS[i]; }
        fn both(i: usize) -> u64 requires i < 3 ensures result == 55 + 2 * i
        { let d = digit(i); let w = WIDE[i]; return w + d; }
        fn put(own: &mut [u64], x: usize) -> u64 requires own.len() > 0 { own[0] = x; return x; }
        fn pass(a: &mut [u64], threads: &mut Threads) -> usize requires a.len() >= 8
        {
            together i in 0..8 { put(a[i..i + 1], i); } stack 4096;
            return 0;
        }"""
        for name in ("digit", "both", "pass"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name))
        for name, old, new in (
            ("digit", b"50, 51]", b"50, 52]"),
            ("both", b"7, 8, 9", b"7, 8, 8"),
            ("pass", b"a.len() >= 8", b"a.len() >= 7"),
        ):
            with self.subTest(wrong=name), self.assertRaisesRegex(Rejected, UNPROVED):
                self.session.check(self.session.choose(source.replace(old, new), name))
        path = self.work / "show.pel"
        path.write_text("""use system;
        const DIGITS: [u8; 4] = [48, 49, 50, 51];
        const WIDE: [u64; 3] = [7, 8, 9];
        fn digit(i: usize) -> u8 requires i < 4 ensures result == 48 + i { return DIGITS[i]; }
        fn show(i: usize, out: &mut [u8]) -> usize with io requires i < 3, out.len() > 0
        { out[0] = digit(i); let (n, e) = write(1, out[0..1]); if e != 0 { return 0; } return WIDE[i] - 7; }""")
        text, used = path.read_bytes(), imports(path)
        self.session.check(self.session.choose(text, "show", used))
        with self.assertRaisesRegex(Rejected, UNPROVED):
            self.session.check(self.session.choose(text.replace(b"i < 3", b"i < 4"), "show", used))

    def test_private_functions_of_the_examples_alone(self):
        for full in ALONE.split():
            path, name = full.split(".")
            path = EXAMPLES / f"{path}.pel"
            with self.subTest(name=full):
                self.session.check(self.session.choose(path.read_bytes(), name, imports(path)))

    def test_comma_after_the_last_clause(self):
        source = b"""lemma same(n: usize) requires n < 9, ensures n < 10, {}
        spec fn one(n: usize) -> usize { 1 }
        fn f(n: usize) -> usize
            requires n > 0, n < 9,
            ensures result == n,
        {
            same(n);
            let mut i = 0;
            while i < n invariant i <= n, one(i) == 1, { i = i + 1; }
            return i;
        }"""
        self.session.check(source)
        for old, new in ((b"n < 9,\n", b"n < 9,,\n"), (b"== n,\n", b"== n + 1,\n")):
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_condition_before_forall(self):
        source = b"""fn fill(s: &mut [u8], a: bool, j: usize) -> usize
            ensures a == true ==> j == 1 ==> forall k in 0..s.len(): s[k] == 7
        {
            if a == false { return 0; }
            let mut i = 0;
            while i < s.len()
                invariant i <= s.len(), forall k in 0..i: s[k] == 7
            { s[i] = 7; i = i + 1; }
            return 0;
        }"""
        self.session.check(source)
        weaker = source.replace(b"0..i: s[k] == 7", b"0..i: s[k] > 6")
        self.session.check(weaker)
        with self.assertRaisesRegex(Rejected, "line 9: cannot prove postcondition"):
            self.session.check(weaker.replace(b"s[i] = 7", b"s[i] = 8"))
        same = source.replace(b"forall k in 0..s.len(): s[k]", b"forall j in 0..s.len(): s[j]")
        self.session.check(same)
        for old, new, reason in (
            (b"==> forall k", b"&& forall k", "first or after `==>`"),
            (b"ensures a", b"ensures forall i in 0..1: a", "one 'forall'"),
        ):
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, reason):
                self.session.check(source.replace(old, new))

    def test_bits_of_small_words_stay_small(self):
        source = b"""fn join(a: usize, b: usize) -> usize
            requires a <= 255, b <= 255
            ensures result <= 255
        { return a | b; }
        fn two(s: &[u8], x: usize) -> usize
            requires s.len() >= 9
            ensures result <= 1023
        {
            let a = join(s[0], s[1]);
            let b = s[2] | (x & 512);
            let c = s[3] ^ a;
            if c > 255 { return 5000; }
            return b;
        }"""
        self.session.check(source)
        for old, new in (
            (b"result <= 255", b"result <= 254"),
            (b"c > 255", b"c > 254"),
            (b"result <= 1023", b"result <= 766"),
        ):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(source.replace(old, new))

    def test_preconditions_on_wide_values(self):
        source = b"""spec fn near(s: &[u64], at: usize) -> bool {
            s[at] >= 4195328 && s[at] < 8000000
        }
        fn pick(s: &[u64], t: &[u32]) -> usize
            requires s.len() >= 300, near(s, 31), near(s, 200), t.len() == 50, t[40] >= 70000, t[40] <= 70001
            ensures result >= 4195328
        { let x = s[200]; return x; }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "no entry witness"):
            self.session.check(source.replace(b"t[40] <= 70001", b"t[40] < 70000"))

    def test_recursive_preconditions(self):
        source = b"""spec fn total(d: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(d, n - 1) + d[n - 1] }
        }
        spec fn ordered(t: &[u32], n: usize) -> bool {
            if n == 0 { true } else { ordered(t, n - 1) && (n == 1 || t[n - 2] < t[n - 1]) }
        }
        fn go(d: &[u8], t: &[u32]) -> usize
            requires d.len() == 5, total(d, 5) == 9, t.len() == 4, ordered(t, 4)
            ensures result == total(d, 5), ordered(t, 4)
        { return 9; }"""
        head = source[: source.rindex(b"{")].rstrip() + b";"
        self.assertTrue(self.session.check(source, interface=head)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(
                source, interface=head.replace(b"total(d, 5) == 9", b"total(d, 5) == 8")
            )
        with self.assertRaisesRegex(Rejected, "no entry witness"):
            self.session.check(
                source.replace(
                    b"total(d, 5) == 9", b"total(d, 5) == 9, total(d, 4) > 9"
                )
            )

    def test_a_precondition_bounds_its_own_sum(self):
        step = b"""fn step(d: &mut [u8], at: usize) -> usize
            requires at + 11 <= d.len()
            ensures result == at + 11, d[at + 10] == 7
        { d[at + 10] = 7; return at + 11; }"""
        self.session.check(step)
        head = step[: step.rindex(b"{")].rstrip() + b";"
        self.assertTrue(self.session.check(step, interface=head)["OK"])
        for old, new, cause in (
            (b"at + 11 <= d.len()", b"at + 10 <= d.len()", "access"),
            (b"at + 11 <= d.len()", b"at < d.len(), at + 11 > at", "access|addition"),
            (b"at + 11 <= d.len()", b"at + 1 == 0", "witness"),
        ):
            with self.assertRaisesRegex(Rejected, cause):
                self.session.check(step.replace(old, new))
        with self.assertRaisesRegex(Rejected, "addition"):
            self.session.check(b"""fn up(x: usize) -> usize
                ensures result == x + 1
            { return x + 1; }""")

    def test_a_guarded_read_after_a_write(self):
        source = b"""spec fn near(s: &[u8], q: usize) -> usize { if q >= 3 { s[q - 3] } else { 0 } }
            spec fn total(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { total(s, n - 1) + near(s, n - 1) } }
            fn callee(out: &mut [u8], s: &[u8], p: usize, q: usize) -> usize
                requires p < q, q < s.len(), out.len() > 0
                ensures result == near(s, q), total(s, q) == total(s, q)
            {
                out[0] = 0;
                if q < 3 { return 0; }
                return s[q - 3];
            }
            fn frame(tape: &mut [u64], out: &mut [u8], s: &[u8], at: usize) -> usize
                requires tape.len() > 0, out.len() > 0, s.len() > 2, 0 < at, at < s.len()
                ensures result == near(s, at)
            {
                tape[0] = 1;
                callee(out, s, 0, 1);
                tape[0] = 2;
                let x = callee(out, s, 0, at);
                tape[0] = 3;
                return x;
            }"""
        self.session.check(source)
        read = b"{ if q >= 3 { s[q - 3] } else { 0 } }"
        for old, new, why in (
            (read, b"{ s[q - 3] }", "may read outside its slice"),
            (read, read.replace(b">= 3", b">= 2"), "may read outside its slice"),
            (b"return s[q - 3];", b"return s[q - 2];", "cannot prove"),
            (b"return x;", b"return x + 1;", "cannot prove"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, why):
                self.session.check(source.replace(old, new))

    def test_differences_below_zero_are_explained(self):
        source = b"""spec fn before(half: usize) -> usize { half - 1 }
            lemma fits(half: usize)
                ensures before(half) < half
            {}
            fn go(n: usize) -> usize
                requires n < 1000
                ensures before(n) < n
            { fits(n); return 0; }"""
        with self.assertRaisesRegex(Rejected, r"hint: 'before' \(line 1\) has a difference"):
            self.session.check(source)
        source = source.replace(b"before(half) < half", b"half - 1 < half")
        with self.assertRaisesRegex(Rejected, "hint: `half - 1` counts as 0 if 1 is larger"):
            self.session.check(source)

    def test_borrow_a_range(self):
        source = b"""fn peek(data: &[u32], start: usize, end: usize, i: usize) -> u32
            requires start < end, end <= data.len(), i < end - start
            ensures result == data[start + i]
        {
            let chunk = data[start..end];
            return chunk[i];
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove access|may read outside"):
            self.session.check(source.replace(b"chunk[i]", b"chunk[chunk.len()]"))
        with self.assertRaisesRegex(Rejected, "range"):
            self.session.check(source.replace(b"start..end", b"end..start"))

    def test_a_borrow_keeps_its_source(self):
        text = b"""fn sub[T](data: &[T], start: usize, end: usize) -> &[T] from data
            requires start <= end, end <= data.len()
            ensures result is data[start..end], result.len() == end - start
        {
            return data[start..end];
        }

        fn peek(data: &[u32], start: usize, end: usize, i: usize) -> u32
            requires start < end, end <= data.len(), i < end - start
            ensures result == data[start + i]
        {
            let chunk = sub[u32](data, start, end);
            return chunk[i];
        }"""
        self.session.check(text)
        with self.assertRaisesRegex(Rejected, "cannot prove access|may read outside"):
            self.session.check(text.replace(b"chunk[i]", b"chunk[chunk.len()]"))
        with self.assertRaisesRegex(Rejected, "postcondition|cannot prove"):
            self.session.check(text.replace(b"return data[start..end]", b"return data[start..start]"))
        with self.assertRaisesRegex(Rejected, "range"):
            self.session.check(text.replace(b"return data[start..end]", b"return data[end..start]"))

    def test_a_borrow_across_calls(self):
        source = b"""fn tail[T](s: &[T]) -> &[T]
            requires s.len() > 0
            ensures result is s[1..]
        {
            return s[1..];
        }
        fn first[T](s: &[T]) -> T
            requires s.len() > 0
            ensures result == s[0]
        {
            return s[0];
        }
        fn read(s: &[u32]) -> u32
            requires s.len() >= 5
            ensures result == s[4]
        {
            let left = s[..5];
            let right = tail[u32](left[2..]);
            return first[u32](tail[u32](right));
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition|cannot prove"):
            self.session.check(source.replace(b"left[2..]", b"left[1..]"))
        with self.assertRaisesRegex(Rejected, "range"):
            self.session.check(source.replace(b"left[2..]", b"left[2..6]"))

    def test_replace_one_element_through_a_returned_slice(self):
        source = b"""fn part[T](s: &mut [T], lo: usize, hi: usize) -> &mut [T]
            requires lo <= hi, hi <= s.len()
            ensures result is s[lo..hi],
                forall j in 0..s.len(): s[j] == old(s[j])
        {
            return s[lo..hi];
        }

        fn set(s: &mut [u32], n: usize, x: u32) -> u32
            requires n < s.len()
            ensures result == old(s[n]), s[n] == x,
                forall j in 0..n: s[j] == old(s[j]),
                forall j in n + 1..s.len(): s[j] == old(s[j])
        {
            let mut view = part[u32](s, n, n + 1);
            let before = view[0];
            view[0] = x;
            return before;
        }"""
        self.session.check(source)
        for old, new in (
            (b"view[0] = x", b"view[1] = x"),
            (b"view[0] = x", b"view[0] = 0"),
            (b"return before", b"return view[0]"),
        ):
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new))

    def test_mutable_siblings_are_disjoint(self):
        source = b"""fn write(s: &mut [u16], n: usize, x: u16, y: u16) -> u16
            requires 0 < n, n < s.len()
            ensures s[0] == x, s[n] == y, result == x,
                forall i in 1..n: s[i] == old(s[i]),
                forall i in n + 1..s.len(): s[i] == old(s[i])
        {
            let mut left = s[..n];
            let mut right = s[n..];
            left[0] = x;
            right[0] = y;
            return left[0];
        }"""
        self.session.check(source)
        for old, new in (
            (b"s[..n]", b"s[..n + 1]"),
            (b"right[0] = y", b"s[n] = y; right[0] = y"),
            (b"left[0] = x", b"s[0] = x; left[0] = x"),
            (b"right[0] = y", b"right[0] = x"),
        ):
            with self.subTest(new=new):
                with self.assertRaisesRegex(Rejected, "overlap|disjoint|postcondition|cannot prove"):
                    self.session.check(source.replace(old, new))

    def test_a_snapshot_observes_the_range_at_that_point(self):
        source = b"""fn edit(s: &mut [u16; 4]) -> usize
            ensures s[1] == 9, result == 2
        {
            let mut v = s[1..3];
            v[0] = 3;
            snapshot before = v;
            s[1] = 9;
            snapshot after = v;
            assert before[0] == 3;
            assert after[0] == 9;
            return v.len();
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "assert|cannot prove"):
            self.session.check(source.replace(b"after[0] == 9", b"after[0] == 3"))
        with self.assertRaisesRegex(Rejected, "overlaps the live borrow"):
            self.session.check(source.replace(b"return v.len()", b"return v[0]"))

    def test_a_snapshot_keeps_the_offset_of_a_borrow(self):
        source = b"""inline fn put(s: &mut [u32], x: u32) -> u32
            requires s.len() > 0
            ensures result == old(s[0]), s[0] == x
        {
            let saved = s[0];
            s[0] = x;
            return saved;
        }

        fn edit(s: &mut [u32], n: usize, x: u32) -> u32
            requires 0 < n, n < s.len()
            ensures result == old(s[n]), s[n] == x, s[0] == old(s[0])
        {
            let mut part = s[n..];
            snapshot before = part;
            let was = put(part, x);
            assert was == before[0];
            return was;
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "assert|cannot prove"):
            self.session.check(source.replace(b"was == before[0]", b"x == before[0]"))
        with self.assertRaisesRegex(Rejected, "postcondition|cannot prove"):
            self.session.check(source.replace(b"old(s[n])", b"old(s[0])"))

    def test_a_slice_comparison_at_a_rebased_offset(self):
        text = b"""use bytes;
        spec fn end(s: &[u8]) -> usize { 5 + s[2] }
        spec fn matches(s: &[u8], part: &[u8]) -> bool { s[5..end(s)] == part }
        pub fn header(s: &[u8], part: &[u8]) -> bool
            requires 5 <= s.len(), end(s) <= s.len()
            ensures result == matches(s, part)
        {
            let n = s[2];
            return same(s[5..5 + n], part);
        }"""
        source = self.session.choose(text, "header", [(CORE / "lib/bytes.pel").read_bytes()])
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition|cannot prove"):
            self.session.check(source.replace(b"s[5..5 + n]", b"s[4..5 + n]"))

    def test_a_guarded_index_uses_the_capacity_in_a_nested_predicate(self):
        tags = b", ".join(b"tagged(p, %d) == true" % (4 + 3 * i) for i in range(7))
        text = b"""spec fn tagged(p: &[u8], i: usize) -> bool {
                p[i] == 0 || p[i + 1] != 0
            }
            spec fn colors(p: &[u8]) -> usize { p.read_u16_le(0) }
            spec fn packed(p: &[u8]) -> bool {
                4 + 3 * colors(p) <= p.read_u16_le(2) && p.read_u16_le(2) <= 64
            }
            spec fn palette(p: &[u8]) -> bool {
                packed(p) == true && colors(p) > 0
            }
            fn locate(p: &[u8], x: usize) -> (usize, bool)
                requires p.len() == 64
                ensures result.0 <= colors(p), result.1 == true ==> result.0 < colors(p)
            {
                let n = p.read_u16_le(0);
                if x < n { return (x, true); }
                return (n, false);
            }
            inline fn red(p: &[u8], i: usize) -> usize
                requires p.len() == 64, i < 20
            { return p[4 + 3 * i]; }

            pub fn sample(p: &[u8], x: usize) -> usize
                requires p.len() == 64, palette(p) == true, TAGS
                example p.len() == 64, x == 20, p[0] == 20, p[1] == 0, p[2] == 64, p[3] == 0
            {
                let (i, hit) = locate(p, x);
                if hit == false {
                    assert p.read_u16_le(0) <= 20;
                    return 0;
                }
                return red(p, i);
            }"""
        source = self.session.choose(text.replace(b"TAGS", tags), "sample")
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove precondition.*i < 20"):
            self.session.check(source.replace(b"if hit == false", b"if hit == true"))
        with self.assertRaisesRegex(Rejected, "cannot prove assertion"):
            self.session.check(source.replace(b"<= 20", b"< 20"))

    def test_a_guarded_read_uses_the_definition_of_its_bound(self):
        source = b"""spec fn extent(s: &[u8], at: usize) -> usize { s[at] + 2 }
            spec fn tag(s: &[u8], at: usize) -> usize {
                if at >= s.len() { 0 } else {
                    if at + extent(s, at) > s.len() { 0 } else { s[at + s[at] + 1] }
                }
            }
            fn lookup(s: &[u8], at: usize) -> usize
                requires at <= s.len()
                ensures result == tag(s, at)
            {
                if at == s.len() { return 0; }
                let n = s[at];
                if at + n + 2 > s.len() { return 0; }
                return s[at + n + 1];
            }
            fn save(dst: &mut [u8], s: &[u8], at: usize) -> usize
                requires dst.len() > 0, at <= s.len()
                ensures result == tag(s, at)
            {
                dst[0] = 1;
                return lookup(s, at);
            }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "may read outside"):
            self.session.check(source.replace(b"s[at] + 2 }", b"s[at] + 1 }"))

    def test_a_nested_specification_after_a_write(self):
        source = b"""spec fn last(s: &[u8], n: usize, d: usize) -> usize {
                if n == 0 { 0 } else if s[n - 1] == d { n - 1 } else { last(s, n - 1, d) }
            }

            spec fn ones(s: &[u8], n: usize) -> usize {
                if n == 0 { 0 } else if s[n - 1] == 1 { ones(s, n - 1) + 1 } else { ones(s, n - 1) }
            }

            spec fn outer(s: &[u8], i: usize, d: usize) -> usize { if d == 0 { 0 } else { ones(s, last(s, i, d)) } }

            fn look(s: &[u8], i: usize, d: usize) -> usize
                requires i <= s.len(), s.len() < 1152921504606846976
                ensures result == 1 ==> outer(s, i, d) == 12
            { return 0; }

            fn after(m: &mut [u8], s: &[u8], i: usize, d: usize) -> usize
                requires m.len() >= 3, i <= s.len(), s.len() < 1152921504606846976
                ensures result == 1 ==> outer(s, i, d) == 12
            { m[2] = 7; return look(s, i, d); }"""
        self.session.check(source)
        call = b"ones(s, last(s, i, d))"
        end = b"m[2] = 7; return look(s, i, d);"
        for old, new, why in (
            (call, b"ones(s, last(s, i, d) + 1)", "may read outside its slice"),
            (end, b"m[2] = 7; look(s, i, d); return 1;", "cannot prove"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, why):
                self.session.check(source.replace(old, new))

    def test_a_part_of_computed_length_after_a_write(self):
        source = b"""spec fn same(a: &[u8], b: &[u8], n: usize) -> bool {
                if n == 0 { true } else { same(a, b, n - 1) && a[n - 1] == b[n - 1] }
            }

            spec fn long(s: &[u8], p: usize) -> usize { s[p] }

            spec fn alike(s: &[u8], p: usize, t: &[u8], q: usize) -> bool {
                long(s, p) == long(t, q) && same(s[p + 1 + long(s, p)..s.len()], t[q + 1 + long(s, p)..t.len()], 1) == true
            }

            fn look(s: &[u8], p: usize, t: &[u8], q: usize) -> usize
                requires p + 2 + long(s, p) <= s.len(), q + 2 + long(s, p) <= t.len(), p < 5000, q < 5000, s[p] <= 255
                ensures result == 1 ==> alike(s, p, t, q) == true
            { return 0; }

            fn after(m: &mut [u8], s: &[u8], p: usize, t: &[u8], q: usize) -> usize
                requires m.len() >= 3, p + 2 + long(s, p) <= s.len(), q + 2 + long(s, p) <= t.len(), p < 5000, q < 5000, s[p] <= 255
                ensures result == 1 ==> alike(s, p, t, q) == true
            { m[2] = 7; return look(s, p, t, q); }"""
        self.session.check(source)
        old = b"requires m.len() >= 3, p + 2 + long(s, p) <= s.len()"
        new = b"requires m.len() >= 3, p + 1 + long(s, p) <= s.len()"
        self.assertIn(old, source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(old, new))

    def test_a_read_at_a_fixed_place_after_a_write(self):
        source = b"""spec fn fresh(s: &[u8], i: usize, n: usize) -> bool {
                if n == 0 { true } else { fresh(s, i, n - 1) && (s[n - 1] != s[i] || n - 1 == i) }
            }

            fn look(s: &[u8], i: usize, n: usize) -> usize
                requires n <= s.len(), i < s.len()
                ensures result == 1 ==> fresh(s, i, n) == true
            { return 0; }

            fn after(m: &mut [u8], s: &[u8], i: usize, n: usize) -> usize
                requires m.len() >= 3, n <= s.len(), i < s.len()
                ensures result == 1 ==> fresh(s, i, n) == true
            { m[2] = 7; return look(s, i, n); }"""
        self.session.check(source)
        old = b"requires m.len() >= 3, n <= s.len(), i < s.len()"
        self.assertIn(old, source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(old, old[:-13]))

    def test_a_value_with_conditions_after_a_write(self):
        """What a value reads may follow only from its own definitions, such as a place `x % cap`."""
        text = b"""spec fn hash(s: &[u8], n: usize) -> usize {
    if n == 0 { 7 } else { (hash(s, n - 1) ^ s[n - 1]).wrapping_mul(31) }
}
spec fn inside(slot: usize, used: usize) -> bool { (slot >> 32) + (slot & 4294967295) <= used }
spec fn length(slot: usize) -> usize { if (slot & 4294967295) == 0 { 0 } else { (slot & 4294967295) - 1 } }
spec fn home(text: &[u8], slot: usize, cap: usize) -> usize {
    hash(text[slot >> 32..text.len()], length(slot)) % cap
}
spec fn spot(cap: usize, from: usize, d: usize) -> usize { if from + d < cap { from + d } else { from + d - cap } }
spec fn gap(cap: usize, from: usize, j: usize) -> usize { if from <= j { j - from } else { j + cap - from } }
spec fn full(t: &[u64], from: usize, n: usize) -> bool {
    if n == 0 { true } else { full(t, from, n - 1) && t[spot(t.len(), from, n - 1)] != 0 }
}
spec fn settled(t: &[u64], text: &[u8], used: usize, j: usize) -> bool {
    if t[j] == 0 { true } else {
        inside(t[j], used) == true
            && full(t, home(text, t[j], t.len()), gap(t.len(), home(text, t[j], t.len()), j)) == true
    }
}
fn put(room: &mut [u8]) -> usize requires room.len() > 3 ensures result == 3 { room[3] = 1; return 3; }
pub fn keep(table: &mut [u64], text: &mut [u8], room: &mut [u8], used: usize) -> usize
    requires used <= text.len(), room.len() > 9, table.len() > 0,
        forall j in 0..table.len(): settled(table, text, used, j) == true
    ensures forall j in 0..table.len(): settled(table, text, used, j) == true
{
    let a = put(room[2..room.len()]);
    let mut i = 0;
    while i < room.len()
        invariant forall j in 0..table.len(): settled(table, text, used, j) == true
    { room[i] = 1; i = i + 1; }
    return 0;
}"""
        source = self.session.choose(text, "keep")
        self.session.check(source)
        wrong = (
            (b"room[i] = 1;", b"text[0] = 1;"),
            (b"room[i] = 1;", b"table[0] = 1;"),
            (b"requires used <= text.len(), room", b"requires text.len() > 0, room"),
        )
        for old, new in wrong:
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_known_places_give_a_short_range(self):
        """Values at `i`, `i + 1`, .. hold for every place of that range."""
        put = ", ".join(f"to[{j}] == v" for j in range(8))
        text = f"""lemma eight(v: usize)
    requires v < 256
    ensures {", ".join(f"v * 72340172838076673 / {256 ** k} % 256 == v" for k in range(8))}
{{}}
fn put(to: &mut [u8], v: u8) -> usize
    requires to.len() >= 8
    ensures result == 8, {put}, forall j in 8..to.len(): to[j] == old(to[j])
{{ {"".join(f"to[{j}] = v; " for j in range(8))}return 8; }}
pub fn fill(to: &mut [u8], v: u8) -> usize
    ensures result <= to.len(), forall j in 0..result: to[j] == v
{{
    let mut i = 0;
    let word = v * 72340172838076673;
    eight(v);
    while to.len() - i >= 24
        invariant i <= to.len(), forall j in 0..i: to[j] == v
    {{
        i = i + put(to[i..to.len()], v);
        to.write_u64_le(i, word);
        to.write_u64_le(i + 8, word);
        i = i + 16;
    }}
    return i;
}}""".encode()
        source = self.session.choose(text, "fill")
        self.session.check(source)
        for old, new in ((b"i = i + 16", b"i = i + 17"), (b"(i + 8, word)", b"(i + 8, word + 1)")):
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_two_results_of_a_call_in_a_condition(self):
        """Each clause behind the result keeps its own name in the proof of the machine code."""
        text = b"""fn eq(a: &[u8], b: &[u8]) -> bool
    ensures result == true ==> a.len() == b.len(), result == true ==> a.len() < b.len() + 1,
        result == false ==> a.len() != b.len()
{ return a.len() == b.len(); }
pub fn neither(a: &[u8]) -> usize
    ensures result == 1 ==> a.len() != 4, result == 1 ==> a.len() != 6
{
    let one = eq(a, b"pack");
    if one == false && eq(a, b"unpack") == false { return 1; }
    return 0;
}"""
        source = self.session.choose(text, "neither")
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"a.len() != 6", b"a.len() != 5"))

    def test_a_guarded_read_past_the_place(self):
        """A test inside the definition keeps every read in the slice, so no caller has to."""
        text = b"""spec fn triple(s: &[u8], i: usize) -> bool {
    if i + 2 < s.len() { s[i] == s[i + 1] && s[i] == s[i + 2] } else { false }
}
fn next(s: &[u8], i: usize) -> usize
    requires i < s.len()
    ensures i < result, result <= s.len(), result < s.len() ==> triple(s, result) == true
{
    let mut n = i + 1;
    while n < s.len()
        invariant i < n, n <= s.len()
    {
        if s.len() - n > 2 && s[n] == s[n + 1] && s[n] == s[n + 2] { return n; }
        n = n + 1;
    }
    return n;
}
pub fn first(out: &mut [u8], s: &mut [u8]) -> usize
    requires 0 < out.len()
    ensures result <= s.len()
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), i == 0 || i == s.len() || triple(s, i) == true
    {
        i = next(s, i);
        out[0] = 1;
    }
    return i;
}"""
        source = self.session.choose(text, "first")
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"out[0] = 1;", b"if i < s.len() { s[i] = 1; }"))
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"if i + 2 < s.len()", b"if i < s.len()"))

    def test_a_loop_keeps_the_names_of_an_enum(self):
        """A variable of an enum holds one of its names after a loop, also from a parameter."""
        for kind, first, other in ((b"Mode", b"Mode::One", b"Mode::Two"), (b"bool", b"false", b"true")):
            text = b"""enum Mode { One, Two, Three }
struct State { mode: KIND, n: usize }
fn step(s: &[u8], t: KIND) -> KIND {
    let mut m = t;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len()
    {
        if s[i] == 3 { m = OTHER; }
        i = i + 1;
    }
    return m;
}
fn both(s: &[u8], t: State) -> State {
    let mut t = t;
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len()
    {
        if s[i] == 4 { t.mode = OTHER; }
        i = i + 1;
    }
    return t;
}
pub fn run(s: &[u8]) -> KIND {
    let m = step(s, FIRST);
    let t = both(s, State { mode: m, n: 0 });
    return t.mode;
}""".replace(b"KIND", kind).replace(b"FIRST", first).replace(b"OTHER", other)
            with self.subTest(kind=kind):
                self.session.check(self.session.choose(text, "run"))

    def test_a_difference_after_branches_join(self):
        """Where branches join, a value `left - 1` still tells that `1 <= left`."""
        text = b"""spec fn some(left: usize) -> bool { 1 <= left && left < 9 }
spec fn count(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { count(s, n - 1) + s[n - 1] % 2 } }
spec fn good(s: &[u8], n: usize, left: usize) -> bool { some(left) == true && (count(s, n) + left) % 3 < 3 }
lemma next(s: &[u8], n: usize, left: usize)
    requires n < s.len(), good(s, n, left) == true
    ensures 1 < left ==> good(s, n + 1, left - 1) == true, left == 1 ==> good(s, n + 1, 8) == true
{}
pub fn run(s: &[u8]) -> usize
{
    let mut left = 3;
    let mut n = 0;
    while n < s.len()
        invariant n <= s.len(), good(s, n, left) == true
    {
        next(s, n, left);
        if left == 1 { left = 8; } else { left = left - 1; }
        n = n + 1;
    }
    return left;
}"""
        source = self.session.choose(text, "run")
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"left = 8", b"left = 9"))

    def test_a_lemma_clause_may_leave_out_an_argument(self):
        """Of several clauses in one lemma each may name other arguments."""
        text = b"""spec fn small(s: &[u8], from: usize, n: usize) -> bool {
    if n == 0 { true } else { n <= from || small(s, from, n - 1) == true && s[n - 1] < 9 }
}
spec fn sum(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { sum(s, n - 1) + s[n - 1] } }
lemma keeps(a: &[u8], b: &[u8], from: usize, n: usize)
    requires n <= a.len(), n <= b.len(), forall j in 0..n: a[j] == b[j]
    ensures small(a, from, n) == true ==> small(b, from, n) == true, sum(a, n) == sum(b, n), sum(b, n) == sum(a, n)
{
    induction n;
}
pub fn f(a: &mut [u8], b: &[u8]) -> usize
    requires a.len() == b.len(), 0 < a.len(), forall j in 0..a.len(): a[j] == b[j], small(b, 3, b.len()) == true
    ensures small(a, 3, a.len()) == true, sum(a, a.len()) == sum(b, a.len())
{
    keeps(b, a, 3, a.len());
    return 0;
}"""
        source = self.session.choose(text, "f")
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"sum(b, n) == sum(a, n)", b"sum(b, n) == from"))

    def test_a_range_in_two_halves(self):
        """What an `assert` for each half would show is found without it."""
        path = CORE / "tests/runs.pel"
        source = self.session.choose(path.read_bytes(), "pack", verify.imports(path))
        self.session.check(source)
        self.assertNotIn("\x1fopen", self.session.places)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"out[w] = k - 1", b"out[w] = k"))

    def test_a_lemma_about_what_never_holds(self):
        """A clause `forall ..: a != b` keeps its variable, also by induction."""
        text = b"""spec fn odd(s: &[u8], n: usize) -> usize { if n == 0 { 1 } else { odd(s, n - 1) } }
lemma one(s: &[u8], n: usize)
    requires n <= s.len(), forall j in 0..n: s[j] != 9
    ensures forall j in 0..n: s[j] + 1 != 10
{}
lemma two(s: &[u8], n: usize)
    requires n <= s.len(), forall j in 0..s.len(): s[j] != 9
    ensures forall j in 0..n: s[j] + 1 != 10
{ induction n; }
lemma three(s: &[u8], n: usize)
    requires n <= s.len(), forall j in 0..s.len(): s[j] != 9
    ensures forall j in 0..n: s[j] + 1 != 10, odd(s, n) == 1, odd(s, n) != 0
{ induction n; }
pub fn f(s: &[u8]) -> usize
    requires forall j in 0..s.len(): s[j] != 9
    ensures forall j in 0..s.len(): s[j] + 1 != 10, result == 1
{
    one(s, s.len());
    two(s, s.len());
    three(s, s.len());
    return 1;
}"""
        source = self.session.choose(text, "f")
        self.session.check(source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(b"s[j] + 1 != 10", b"s[j] + 1 != 11"))

    def found_in(self, text, session=None):
        session = session or self.session
        name = re.search(rb"pub fn (\w+)", text)[1].decode()
        session.check(session.choose(text, name))
        return [row[2] for row in session.found]

    def test_a_claim_by_induction_from_a_known_place(self):
        """What holds up to a place and for every later element holds to the end, without a lemma."""
        start = b"""spec fn digit(c: usize) -> bool { b'0' <= c && c <= b'9' }
spec fn plain(s: &[u8], n: usize) -> bool {
    if n == 0 { true } else { plain(s, n - 1) == true && digit(s[n - 1]) == true }
}
spec fn size(p: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { size(p, n - 1) + p[n - 1] }
}
"""
        whole = b"""pub fn whole(s: &[u8], from: usize) -> usize
    requires from <= s.len(), plain(s, from) == true, forall j in from..s.len(): digit(s[j]) == true
    ensures plain(s, s.len()) == true
{
    return 0;
}
"""
        bad = b"""pub fn bad(s: &[u8], from: usize) -> usize
    requires from < s.len(), s[from] == b'x'
    ensures plain(s, s.len()) == false
{
    return 0;
}
"""
        room = b"""pub fn room(p: &[u8], i: usize, most: usize) -> usize
    requires i <= p.len(), size(p, i) > most
    ensures size(p, p.len()) > most
{
    return 0;
}
"""
        claims = ("plain(s, s.len()) == true", "plain(s, s.len()) == false", "size(p, p.len()) > most")
        for text, claim in zip((whole, bad, room), claims):
            self.assertEqual(self.found_in(start + text), [f"induction for {claim}"])
        for text, old, new in (
            (whole, b"in from..s.len()", b"in from + 1..s.len()"),
            (whole, b"plain(s, from) == true, ", b""),
            (bad, b"== b'x'", b"== b'7'"),
            (room, b"size(p, i) > most", b"size(p, i) >= most"),
        ):
            with self.subTest(new), self.assertRaises(Rejected):
                self.found_in(start + text.replace(old, new, 1))

    def test_a_state_with_several_statements(self):
        """Each statement of a definition is proved alone, and what all branches agree on is kept."""
        path = ROOT / "core/tests/state.pel"
        source = self.session.choose(path.read_bytes(), "read", verify.imports(path))
        self.session.check(source)
        for old, new in (
            (b"t.mode = 0; continue;", b"t.mode = 2; continue;"),
            (b"value: c - b'0', ..t }", b"value: c, ..t }"),
            (b"t.value * 10 + (c", b"t.value * 9 + (c"),
            (b"else { mode == 0 && count == last + 1 }", b"else { count == last + 1 }"),
        ):
            with self.subTest(new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_one_step_of_a_definition(self):
        """A definition is opened once where the goal names it, also over a write and behind a test."""
        path = ROOT / "core/tests/steps.pel"
        text = path.read_bytes()
        for name, old, new in (
            ("count", b"else { n = n + 1; }\n        }\n        last = i;\n    }\n    return n;", b"else { n = n + 2; }\n        }\n        last = i;\n    }\n    return n;"),
            ("seen", b"if s[i] != b'/' { continue; }\n        if i > last + 1", b"if s[i] != b'/' { continue; }\n        if i > last"),
            ("put_digit", b"out[at] = b'0' + d;", b"out[at] = b'1' + d;"),
            ("put_two", b"v < 100, begun(out, at) == false", b"v < 100"),
            ("put_octet", b"put_digit(out, at, tens / 10);", b"put_digit(out, at, tens / 11);"),
        ):
            with self.subTest(name):
                self.session.check(self.session.choose(text, name, verify.imports(path)))
                self.assertIn(old, text)
                wrong = self.session.choose(text.replace(old, new, 1), name, verify.imports(path))
                with self.assertRaises(Rejected):
                    self.session.check(wrong)

    def test_a_definition_returns_a_struct(self):
        """The fields are defined together, and the claim is the one that a field number written by hand gives."""
        path = ROOT / "core/tests/fields.pel"
        text = path.read_bytes()
        for name, old, new in (
            ("count", b"t.count = t.count + 1;", b"t.count = t.count + 2;"),
            ("inside", b"t.open = !t.open;", b"t.open = true;"),
            ("inner", b"t.mode = Mode::Take;", b"t.mode = Mode::Skip;"),
            ("j1", b"{ e = 2 * c - 9; } o", b"{ e = 2 * c - 8; } o"),
        ):
            with self.subTest(name):
                self.session.check(self.session.choose(text, name, verify.imports(path)))
                self.assertIn(old, text)
                wrong = self.session.choose(text.replace(old, new, 1), name, verify.imports(path))
                with self.assertRaises(Rejected):
                    self.session.check(wrong)
        state = b"struct State { run: usize, count: usize, last: usize }\n"
        digit = b"spec fn digit(c: usize) -> bool { b'0' <= c && c <= b'9' }\n"
        start = text.index(b"spec fn after")
        after = text[start : text.index(b"pub fn count")]
        claim = b"fn count(s: &[u8]) -> usize requires s.len() < 1000000 ensures result == after(s, s.len()"
        hand = b"""spec fn after(s: &[u8], n: usize, k: usize) -> usize {
    if n == 0 { if k == 0 { 0 } else if k == 1 { 0 } else { 0 } }
    else if digit(s[n - 1]) && after(s, n - 1, 1) < 9 {
        if k == 0 { after(s, n - 1, 0) + 1 } else if k == 1 { after(s, n - 1, 1) }
        else { if after(s, n - 1, 0) >= 3 { s[n - 1] } else { after(s, n - 1, 2) } }
    }
    else {
        if k == 0 { 0 }
        else if k == 1 { if digit(s[n - 1]) == false && after(s, n - 1, 0) >= 3 { after(s, n - 1, 1) + 1 } else { after(s, n - 1, 1) } }
        else { if after(s, n - 1, 0) >= 3 { s[n - 1] } else { after(s, n - 1, 2) } }
    }
}
"""
        swapped = state.replace(b"run: usize, count: usize", b"count: usize, run: usize")
        fields, numbers, other = (
            self.session.compiler.render(("policy.thy",), "interface", source, OUTPUT)[0]
            for source in (
                state + digit + after + claim + b").count;",
                digit + hand + claim + b", 1);",
                swapped + digit + after + claim + b").count;",
            )
        )
        self.assertEqual(fields, numbers)
        self.assertNotEqual(fields, other)

    def test_what_a_definition_may_return(self):
        """A field without a limit is a usize, and each field gets a value of its own type."""
        end = b"\nfn g(x: usize) -> usize requires x < 5 ensures result == f(x).a { return x; }"
        wide = b"needs usize for its field 'a'"
        for body, reason in (
            (b"struct T { a: u8 } spec fn f(x: usize) -> T { T { a: x } }", wide),
            (b"struct T { a: i64 } spec fn f(x: usize) -> T { T { a: x } }", wide),
            (b"struct T { a: usize, b: [usize; 2] } spec fn f(x: usize) -> T { T { a: x, b: [1, 2] } }", b"cannot return an array"),
            (b"struct T { a: usize, b: bool } spec fn f(x: usize) -> T { T { a: x, b: 1 } }", b"incorrect type for the field 'b'"),
            (b"struct T { a: usize, b: bool } spec fn f(x: usize) -> T { T { a: x } }", b"missing field in 'T'"),
            (b"struct T { a: usize, b: bool } spec fn f(x: usize) -> T { x }", b"expected the struct 'T'"),
            (b"struct T { a: usize } spec fn f(x: usize) -> u8 { x * 4 }", b"the result of 'f' must be usize"),
        ):
            with self.subTest(reason), self.assertRaisesRegex(Rejected, reason.decode()):
                self.session.check(body + end)
        for count, fits in ((31, True), (32, False)):
            body = b"T { a: 0, b: 0 }"
            for k in range(count):
                body = b"if x == %d { T { a: 1, b: x } } else { %s }" % (k, body)
            source = b"struct T { a: usize, b: usize } spec fn f(x: usize) -> T { " + body + b" }\n"
            source += b"fn g(x: usize) -> usize ensures x == 90 ==> result == f(x).a { return 0; }"
            with self.subTest(count):
                if fits:
                    self.session.check(source)
                    continue
                with self.assertRaisesRegex(Rejected, "at most 64 cases"):
                    self.session.check(source)

    def test_two_definitions_agree(self):
        """The program follows the state, and a lemma about both definitions gives the reader the plain rule."""
        path = ROOT / "core/tests/digits.pel"
        source = self.session.choose(path.read_bytes(), "hide", verify.imports(path))
        self.session.check(source)
        for old, new in (
            (b"in n - r.size..n - 4\n", b"in n - r.size..n - 3\n"),
            (b"r.sum % 10 == 0 {\n", b"r.other % 10 == 0 {\n"),
            (b"            cover(out, s, n, r);\n", b""),
        ):
            with self.subTest(new), self.assertRaises(Rejected):
                self.assertIn(old, source)
                self.session.check(source.replace(old, new, 1))

    def test_a_value_survives_a_write_elsewhere(self):
        """The compiler derives from a definition which elements it reads, and proves that as a lemma."""
        start = b"""spec fn start(sizes: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { start(sizes, n - 1) + sizes[n - 1] + 1 }
}
spec fn marked(sizes: &[u8], n: usize, out: &[u8]) -> bool {
    if n == 0 { true } else { marked(sizes, n - 1, out) == true && out[start(sizes, n - 1)] == 255 }
}
"""
        lay = start + b"""pub fn lay(out: &mut [u8], sizes: &[u8]) -> bool
    ensures result == true ==> marked(sizes, sizes.len(), out) == true
{
    let mut at = 0;
    for i in 0..sizes.len()
        invariant at == start(sizes, i), marked(sizes, i, out) == true
    {
        if at >= out.len() { return false; }
        out[at] = 255;
        at = at + sizes[i] + 1;
    }
    return true;
}
"""
        lemma = "lemma marked_keeps_out: requires forall i in 0..m: out[i] == out2[i] ensures start(sizes, n) <= m ==> marked(sizes, n, out) == marked(sizes, n, out2)"
        self.assertEqual(self.found_in(lay), [lemma])
        move = start + b"""pub fn shift(out: &mut [u8], from: &[u8], sizes: &[u8]) -> usize
    requires marked(sizes, sizes.len(), from) == true, start(sizes, sizes.len()) <= from.len(), from.len() < out.len()
    ensures marked(sizes, sizes.len(), out) == true
{
    for i in 0..from.len()
        invariant forall j in 0..i: out[j] == from[j]
    {
        out[i] = from[i];
    }
    out[from.len()] = 0;
    return from.len();
}
"""
        self.assertEqual(self.found_in(move), [lemma])
        for wrong in (lay.replace(b"out[start(sizes, n - 1)] ==", b"out[sizes[n - 1]] =="), lay.replace(b"out[at] = 255", b"out[at] = 254")):
            with self.assertRaises(Rejected):
                self.found_in(wrong)

    def test_a_search_states_what_it_passed(self):
        source = (
            b"fn seek(s: &[u8]) -> usize\n    ensures result <= s.len(), forall j in 0..result: s[j] != 10\n"
            b"{\n    let mut i = 0;\n    while i < s.len() && s[i] != 10 { i = i + 1; }\n    return i;\n}\n"
        )
        with mock.patch.dict(os.environ, PEL_FIND="0"), Session(BIN, ROOT / "prover/theories") as session:
            (image,) = session.compiler.render(("body.bin",), "compile", source, OUTPUT)
            words = struct.iter_unpack("<I", image)
            self.assertTrue(any(w & 0xFFE0FC00 == 0x6E208C00 for (w,) in words))
            self.assertEqual(session.check(source)["Image"], digest(image))
            with self.assertRaisesRegex(Rejected, r"cannot prove postcondition .*s\[j\] != 11"):
                session.check(source.replace(b"s[j] != 10", b"s[j] != 11"))

    def test_loops_without_invariants_in_blocks(self):
        """The contract alone decides on vectors, and the compiler finds the invariants."""
        copy = b"""pub fn copy_until(out: &mut [u8], s: &[u8], x: u8) -> usize
    requires out.len() == s.len()
    ensures result <= s.len(), forall j in 0..result: out[j] == s[j],
        forall j in 0..s.len(): j + 1 < result ==> s[j] != x,
        result < s.len() ==> result > 0 && s[result - 1] == x
{
    for i in 0..s.len() {
        out[i] = s[i];
        if s[i] == x { return i + 1; }
    }
    return s.len();
}
"""
        fold = b"""spec fn low(c: usize) -> usize { if b'A' <= c && c <= b'Z' { c + 32 } else { c } }
spec fn same(a: &[u8], b: &[u8], n: usize) -> bool {
    if n == 0 { true } else { same(a, b, n - 1) && low(a[n - 1]) == low(b[n - 1]) }
}
fn lower(c: usize) -> usize
    requires c < 256
    ensures result == low(c)
{
    if b'A' <= c && c <= b'Z' { return c + 32; }
    return c;
}
pub fn equal_fold(a: &[u8], b: &[u8]) -> bool
    requires a.len() == b.len()
    ensures result == same(a, b, a.len())
{
    for i in 0..a.len() {
        if lower(a[i]) != lower(b[i]) { return false; }
    }
    return true;
}
"""
        equal = b"""spec fn same(a: &[u8], b: &[u8], n: usize) -> bool {
    if n == 0 { true } else { same(a, b, n - 1) && a[n - 1] == b[n - 1] }
}
pub fn equal(a: &[u8], b: &[u8]) -> bool
    requires a.len() == b.len()
    ensures result == same(a, b, a.len())
{
    for i in 0..a.len() {
        if a[i] != b[i] { return false; }
    }
    return true;
}
"""
        for source, wrong in (
            (copy, ((b"return i + 1", b"return i"), (b"out[i] = s[i]", b"out[i] = x"))),
            (fold, ((b"c + 32; }", b"c + 33; }"), (b"return true", b"return false"))),
            (equal, ((b"a[i] != b[i]", b"a[i] > b[i]"),)),
        ):
            with self.subTest(source=source):
                self.assertTrue(self.found_in(source))
                self.assertEqual(self.session.weakened, [])
                name = re.search(rb"pub fn (\w+)", source)[1].decode()
                code = self.compiled(self.session.choose(source, name))
                words = [w for (w,) in struct.iter_unpack("<I", code)]
                wide = (w & 0xFFC00000 == 0x3DC00000 or w & 0xFFE0FC00 == 0x3CE06800 for w in words)
                self.assertTrue(any(wide))
                for old, new in wrong:
                    self.assertIn(old, source)
                    with self.assertRaises(Rejected):
                        self.found_in(source.replace(old, new))

    def test_a_sum_without_invariants(self):
        """The largest step that the types allow bounds a sum, so no addition overflows."""
        plain = b"""spec fn total(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
}
pub fn sum(s: &[u8]) -> usize
    requires s.len() < 1099511627776
    ensures result == total(s, s.len())
{
    let mut sum = 0;
    for i in 0..s.len() { sum += s[i]; }
    return sum;
}
"""
        self.assertEqual(
            self.found_in(plain),
            ["sum == total(s, i)", "s.len() < 1099511627776", "i < 1099511627776", "total(s, i) <= i * 255"],
        )
        priced = b"""spec fn cost(a: &[u32], b: &[u16], n: usize) -> usize {
    if n == 0 { 9 } else { let before = cost(a, b, n - 1); before + a[n - 1] % 1000 + b[n - 1] / 2 }
}
pub fn price(a: &[u32], b: &[u16]) -> usize
    requires a.len() == b.len(), a.len() < 1048576
    ensures result == cost(a, b, a.len())
{
    let mut sum = 9;
    let mut i = 0;
    while i < a.len() { sum += a[i] % 1000 + b[i] / 2; i += 1; }
    return sum;
}
"""
        self.assertIn("cost(a, b, i) <= i * 33766 + 9", self.found_in(priced))
        signed = b"""spec fn gain(v: &[i32], n: usize) -> usize {
    if n == 0 { 0 } else { gain(v, n - 1) + if v[n - 1] >= 0 { v[n - 1] as u64 } else { 0 } }
}
spec fn loss(v: &[i32], n: usize) -> usize {
    if n == 0 { 0 } else { loss(v, n - 1) + if v[n - 1] < 0 { (!v[n - 1]) as u64 + 1 } else { 0 } }
}
pub fn sum(v: &[i32]) -> i64
    requires v.len() < 2147483648
    ensures result >= 0 ==> gain(v, v.len()) == loss(v, v.len()) + result as u64,
        result < 0 ==> loss(v, v.len()) == gain(v, v.len()) + (!result) as u64 + 1
{
    let mut sum: i64 = 0;
    for i in 0..v.len() { sum = sum + v[i]; }
    return sum;
}
"""
        found = self.found_in(signed)
        self.assertIn("loss(v, i) <= i * 2147483648", found)
        self.assertIn("sum < 0 ==> loss(v, i) == gain(v, i) + (!sum) as u64 + 1", found)
        for source, *wrong in (
            (plain, (b"1099511627776", b"18446744073709551615"), (b"sum += s[i]", b"sum += s[0]")),
            (priced, (b"sum = 9", b"sum = 8"), (b"b[i] / 2;", b"b[i];")),
            (signed, (b"v.len() < 2147483648", b"v.len() < 4294967298"), (b"sum + v[i]", b"sum - v[i]")),
        ):
            for old, new in wrong:
                with self.subTest(new=new):
                    self.assertIn(old, source)
                    with self.assertRaises(Rejected):
                        self.found_in(source.replace(old, new))
    def test_masked_results_in_blocks(self):
        """A result of which only the low bits count is computed in lanes of that width."""
        source = """fn step(out: &mut [KIND], a: &[KIND], b: &[KIND]) -> usize
    requires out.len() == a.len(), b.len() == a.len()
    ensures forall i in 0..a.len(): out[i] == FORM
{
    for i in 0..a.len() { out[i] = (FORM) as KIND; }
    return 0;
}
"""
        forms = (
            ("u32", "(a[i] + b[i]) & 4294967295", ("a[i] - b[i]", "(a[i] + b[i]) & 65535")),
            ("u32", "(a[i] + b[i]) % 4294967296", ("(a[i] + b[i]) % 4294967295",)),
            ("u8", "(a[i] * 31 + b[i]) & 255", ("(a[i] * 30 + b[i]) & 255",)),
            ("u8", "(a[i] + 256 - b[i]) % 256", ("(a[i] + 255 - b[i]) % 256",)),
            ("u16", "((a[i] ^ b[i]) + b[i]) & 1023", ("(a[i] ^ b[i]) + b[i]",)),
        )
        for kind, form, others in forms:
            with self.subTest(kind=kind, form=form):
                text = source.replace("KIND", kind).replace("FORM", form).encode()
                self.accept(text)
                words = [w for (w,) in struct.iter_unpack("<I", self.compiled(text))]
                self.assertTrue(any(w & 0xFFE0EC00 == 0x3CE06800 for w in words))
                self.assertEqual(self.session.weakened, [])
                for other in others:
                    wrong = text.replace(f"= ({form})".encode(), f"= ({other})".encode())
                    self.assertNotEqual(wrong, text)
                    with self.assertRaises(Rejected):
                        self.session.check(wrong)

    def test_a_sorted_input_without_a_lemma(self):
        """Neighbours in order put any two elements in order, in every form of the contract."""
        search = b"""pub fn place(v: &[u32], n: usize, x: u32) -> usize
    requires n <= v.len(), ORDER
    ensures result <= n, forall i in 0..result: v[i] < x, forall i in result..n: v[i] >= x
{
    let mut low = 0;
    let mut high = n;
    while low < high {
        let middle = low + (high - low) / 2;
        if v[middle] < x { low = middle + 1; } else { high = middle; }
    }
    return low;
}
"""
        rising = (
            b"forall k in 0..n: k == 0 || v[k - 1] <= v[k]",
            b"forall k in 1..n: v[k] >= v[k - 1]",
            b"forall k in 0..n: k + 1 < n ==> v[k] <= v[k + 1]",
            b"forall k in 0..v.len(): k + 1 < v.len() ==> v[k] < v[k + 1]",
        )
        for order in rising:
            with self.subTest(order=order):
                found = self.found_in(search.replace(b"ORDER", order))
                self.assertIn("for any two: ", found[0])
        falling = search.replace(b"v[i] < x", b"v[i] > x").replace(b"v[i] >= x", b"v[i] <= x")
        falling = falling.replace(b"v[middle] < x", b"v[middle] > x")
        self.found_in(falling.replace(b"ORDER", b"forall k in 1..n: v[k - 1] >= v[k]"))
        signed = search.replace(b"u32", b"i32").replace(b"ORDER", rising[0])
        self.found_in(signed)
        self.assertLessEqual(len(self.session.weakened), 1)
        self.session.weakened.clear()
        first = b"""pub fn first(v: &[u16], x: usize) -> usize
    requires forall i in 0..v.len(): i == 0 || v[i - 1] <= v[i]
    ensures result <= v.len(), forall i in 0..result: v[i] < x, forall i in result..v.len(): v[i] >= x
{
    for i in 0..v.len() {
        if v[i] >= x { return i; }
    }
    return v.len();
}
"""
        self.found_in(first)
        good = search.replace(b"ORDER", rising[0])
        for old, new in (
            (b"k == 0 ||", b"k < 2 ||"),
            (b"v[k - 1] <= v[k]", b"v[k - 1] >= v[k]"),
            (b"v[k - 1] <= v[k]", b"v[k - 1] != v[k]"),
            (b"0..n: k", b"0..n / 2: k"),
            (b"v[middle] < x", b"v[middle] <= x"),
            (b"return low", b"return low / 2"),
        ):
            with self.subTest(new=new):
                self.assertIn(old, good)
                with self.assertRaises(Rejected):
                    self.found_in(good.replace(old, new))
        written = good.replace(b"&[u32]", b"&mut [u32]").replace(b"        if v[middle]", b"        v[low] = 0;\n        if v[middle]")
        with self.assertRaises(Rejected):
            self.found_in(written)

    def test_sums_of_several_values_in_blocks(self):
        """One turn may add several values; values that fit a lane are added there first."""
        both = b"""spec fn far(a: &[u8], b: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { far(a, b, n - 1) + a[n - 1] + b[n - 1] }
}
pub fn both(a: &[u8], b: &[u8]) -> usize
    requires a.len() == b.len(), a.len() < 4294967296
    ensures result == far(a, b, a.len())
{
    let mut n = 0;
    for i in 0..a.len() { n = n + a[i] + b[i]; }
    return n;
}
"""
        ends = b"""spec fn seen(a: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else {
        seen(a, n - 1) + (if a[n - 1] == 10 { 1 } else { 0 }) + (if a[n - 1] == 13 { 1 } else { 0 })
    }
}
pub fn ends(a: &[u8]) -> usize
    ensures result == seen(a, a.len())
{
    let mut n = 0;
    for i in 0..a.len() {
        if a[i] == 10 { n += 1; }
        if a[i] == 13 { n += 1; }
    }
    return n;
}
"""
        for source, old, new in (
            (both, b"n + a[i] + b[i]", b"n + a[i] + a[i]"),
            (ends, b"a[i] == 13 { n", b"a[i] == 12 { n"),
        ):
            with self.subTest(source=source):
                name = re.search(rb"pub fn (\w+)", source)[1].decode()
                self.assertTrue(self.found_in(source))
                self.assertEqual(self.session.weakened, [])
                code = self.compiled(self.session.choose(source, name))
                words = [w for (w,) in struct.iter_unpack("<I", code)]
                self.assertTrue(any(w & 0xFFE0EC00 == 0x3CE06800 for w in words))
                with self.assertRaises(Rejected):
                    self.found_in(source.replace(old, new))

    def test_invariants_from_the_contract(self):
        """The compiler finds what the author would write, and shows only what is needed."""
        count = b"""spec fn chars(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { chars(s, n - 1) + if s[n - 1] & 192 != 128 { 1 } else { 0 } }
}
pub fn count(s: &[u8]) -> usize
    ensures result == chars(s, s.len())
{
    let mut n = 0;
    let mut i = 0;
    while i < s.len() {
        if s[i] & 192 != 128 { n = n.wrapping_add(1); }
        i = i + 1;
    }
    return n;
}
"""
        self.assertEqual(self.found_in(count), ["n == chars(s, i)", "n <= i"])
        with self.assertRaisesRegex(Rejected, "no invariant that follows from the contract helps"):
            self.found_in(count.replace(b"wrapping_add(1)", b"wrapping_add(2)"))
        written = count.replace(b"i < s.len() {", b"i < s.len()\n        invariant n == chars(s, i), n <= i\n    {")
        self.assertEqual(self.found_in(written), [])
        with mock.patch.dict(os.environ, PEL_FIND="0"), Session(BIN, ROOT / "prover/theories") as session:
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.found_in(count, session)
            self.found_in(written, session)
        copy = b"""pub fn copy_until(out: &mut [u8], s: &[u8], x: usize) -> usize
    requires out.len() == s.len(), x < 256
    ensures result <= s.len(), forall j in 0..result: out[j] == s[j],
        forall j in 0..result: j + 1 < result ==> s[j] != x,
        result < s.len() ==> result > 0 && s[result - 1] == x
{
    let mut i = 0;
    while i < s.len() {
        out[i] = s[i];
        if s[i] == x { return i + 1; }
        i = i + 1;
    }
    return i;
}
"""
        half = copy.replace(b"i < s.len() {", b"i < s.len()\n        invariant forall j in 0..i: out[j] == s[j]\n    {")
        found = self.found_in(half)
        self.assertEqual(len(found), 1)
        self.assertIn("s[j] != x", found[0])
        for wrong in ((b"out[i] = s[i];", b"out[0] = s[i];"), (b"return i + 1", b"return i")):
            with self.assertRaises(Rejected):
                self.found_in(half.replace(*wrong))
        bound = b"""lemma sorted(v: &[u32], i: usize, n: usize)
    requires forall k in 0..v.len(): k == 0 || v[k - 1] <= v[k]
    ensures i <= n && n < v.len() ==> v[i] <= v[n]
{
    induction n;
}
pub fn lower_bound(v: &[u32], x: u32) -> usize
    requires forall i in 0..v.len(): i == 0 || v[i - 1] <= v[i]
    ensures result <= v.len(), forall i in 0..result: v[i] < x, forall i in result..v.len(): v[i] >= x
{
    let mut low = 0;
    let mut high = v.len();
    while low < high {
        let middle = low + (high - low) / 2;
        forall i in 0..middle: sorted(v, i, middle);
        forall i in middle..v.len(): sorted(v, middle, i);
        if v[middle] < x { low = middle + 1; } else { high = middle; }
    }
    return low;
}
"""
        fill = b"""pub fn fill(bytes: &mut [u8], value: u8) -> usize
    ensures result == bytes.len(), forall i in 0..result: bytes[i] == value
{
    for i in 0..bytes.len() { bytes[i] = value; }
    return bytes.len();
}
"""
        self.assertEqual(self.found_in(fill), ["forall j in 0..i: bytes[j] == value"])
        blocks = half.replace(b"        if s[i] == x { return i + 1; }\n", b"").replace(b"\n        invariant forall j in 0..i: out[j] == s[j]\n    ", b"")
        blocks = blocks[: blocks.index(b",\n        forall")] + blocks[blocks.index(b"\n{") :]
        (listing,) = self.session.compiler.render(("body.txt",), "compile", self.session.choose(blocks, "copy_until"), verify.OUTPUT)
        self.assertIn(b"Vldr", listing)
        two = b"""fn lost(s: &[u8]) -> usize
    ensures result <= s.len(), forall j in 0..result: s[j] == 7
{
    let mut i = 0;
    while i < s.len() && s[i] != 9 { i = i + 1; }
    return i;
}
""" + half.replace(b"pub fn", b"fn")
        two += b"""pub fn both(s: &[u8], out: &mut [u8]) -> usize
    requires out.len() == s.len()
    ensures result <= 2 * s.len()
{
    let a = lost(s);
    return a + copy_until(out, s, 3);
}
"""
        with self.assertRaises(Rejected) as told:
            self.found_in(two)
        self.assertIn("s[j] == 7", str(told.exception))
        self.assertNotIn("s[j] != ", str(told.exception))
        twice = b"""pub fn skip(s: &[u8], out: &mut [u8]) -> usize
    requires s.len() <= out.len(), s.len() < 1000
    ensures result <= 3000
{
    let mut k = 0;
    let mut n = 0;
    while k < s.len() && s[k] < 10
        invariant n <= 3 * k
    {
        n = n + 3;
        k = k + 1;
    }
    while k < s.len() {
        n = n + 2;
        k = k + 1;
    }
    return n;
}
"""
        self.assertEqual(self.found_in(twice), ["n <= 3 * k"])
        called = fill.replace(b"pub fn fill(", b"fn fill(") + b"""pub fn whole(bytes: &mut [u8]) -> usize
    ensures result == bytes.len(), forall i in 0..result: bytes[i] == 7
{
    return fill(bytes, 7);
}
"""
        self.assertEqual(self.found_in(called), ["forall j in 0..i: bytes[j] == value"])
        found = self.found_in(bound)
        self.assertEqual(found, ["forall i in 0..low: v[i] < x", "forall i in high..v.len(): v[i] >= x"])

    def test_early_word_of_a_refusal(self):
        """The compiler names an open condition before its long search, and says nothing if the first try proves all."""
        text = b"""pub fn last(s: &[u8]) -> usize
    ensures result <= s.len(), forall j in 0..result: s[j] != 10
{
    let mut i = 0;
    while i < s.len() && s[i] != LIMIT { i = i + 1; }
    return i;
}
"""
        every = b", forall j in 0..result: s[j] != 10"
        for limit, open_ in ((b"10", False), (b"11", True)):
            said = []
            with Session(BIN, ROOT / "prover/theories") as session:
                session.compiler.early = lambda *row: said.append(row)
                source = text.replace(b"LIMIT", limit)
                source = source if open_ else source.replace(every, b"")
                if open_:
                    with self.assertRaisesRegex(Rejected, "line 6: cannot prove postcondition"):
                        self.found_in(source, session)
                else:
                    self.found_in(source, session)
            self.assertEqual(bool(said), open_)
            for line, reason, goal in said:
                self.assertEqual((line, reason), ("6", "Postcondition"))
                self.assertIn("s[j] != 10", goal)

    def test_early_word_names_the_first_condition(self):
        """With any number of threads the early word names the open condition that stands first."""
        every = ", ".join(f"forall j in 0..result: s[j] != {k}" for k in range(3, 24))
        source = f"""pub fn first(s: &[u8], x: usize) -> usize
    ensures result <= s.len(), {every}
{{
    let mut i = 0;
    while i < s.len() && s[i] != x {{ i = i + 1; }}
    return i;
}}
""".encode()
        words = []
        for workers in ("1", "2", "8", "8", "8"):
            with mock.patch.dict(os.environ, PEL_WORKERS=workers), Session(BIN, ROOT / "prover/theories") as session:
                session.compiler.early = lambda *row: words.append(row)
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    session.check(session.choose(source, "first"))
        self.assertGreater(len(words), 4)
        self.assertEqual({goal.rsplit(" ", 1)[1] for _, _, goal in words}, {"3"})

    def test_no_invariant_contradicts_itself(self):
        """A found difference stands only with the proof that it is one, so the open assertion is named."""
        source = b"""lemma ordered(a: usize, b: usize, c: usize)
    requires a <= b
    ensures a * c <= b * c
{}

pub fn pack(panel: &mut [u32], b: &[u32], stride: usize, n: usize, w: usize) -> usize
    requires n <= 56, panel.len() >= 16 * n, w <= 16, w <= stride, stride <= 1000000000,
        n == 0 || (n - 1) * stride + w <= b.len()
    ensures forall t in 0..16 * n: t % 16 < w ==> panel[t] == b[t / 16 * stride + t % 16]
{
    let mut k = 0;
    let mut at = 0;
    while k < n
        invariant k <= n, at == k * stride,
            forall t in 0..16 * k: t % 16 < w ==> panel[t] == b[t / 16 * stride + t % 16]
    {
        ordered(k, n - 1, stride);
        let to = 16 * k;
        let mut j = 0;
        while j < 16
            invariant j <= 16, forall c in 0..j: c < w ==> panel[to + c] == b[at + c],
                forall t in 0..16 * k: t % 16 < w ==> panel[t] == b[t / 16 * stride + t % 16]
        {
            if j < w { panel[to + j] = b[at + j]; } else { panel[to + j] = 0; }
            j = j + 1;
        }
        assert forall c in 0..16: c < w ==> panel[to + c] == b[at + c];
        assert forall t in 16 * k..16 * k + 16: t % 16 < w ==> panel[t] == b[at + t % 16];
        assert forall t in 16 * k..16 * k + 16: t / 16 * stride == at;
        at = at + stride;
        k = k + 1;
    }
    return 0;
}
"""
        right, wrong = b"t / 16 * stride == at;", b"t / 16 * stride == at + 1;"
        self.assertEqual(source.count(right), 1)
        with Session(BIN, ROOT / "prover/theories") as session:
            session.check(session.choose(source, "pack"))
            with self.assertRaisesRegex(Rejected, "line 29: cannot prove assertion"):
                session.check(session.choose(source.replace(right, wrong), "pack"))

    def test_a_range_shown_before_a_break(self):
        """What an `assert` shows right before `break` is known after the loop."""
        text = b"""const NONE: usize = 0;
spec fn entry(s: &[u8], j: usize) -> bool { j + 1 < s.len() && s[j] == 61 && s[j + 1] != 10 }
fn next(s: &[u8], from: usize) -> usize
    requires from <= s.len()
    ensures from <= result, result <= s.len(), result < s.len() ==> s[result] == 61, forall j in from..result: s[j] != 61
{
    let mut i = from;
    while i < s.len() && s[i] != 61
        invariant from <= i, i <= s.len(), forall j in from..i: s[j] != 61
    { i = i + 1; }
    return i;
}
pub fn find(s: &[u8]) -> usize
    ensures result == NONE ==> forall_none(s, s.len()) == true
{
    let mut at = 0;
    while at < s.len()
        invariant at <= s.len(), forall j in 0..at: entry(s, j) == false
    {
        let end = next(s, at);
        if end == s.len() {
            assert forall j in 0..s.len(): entry(s, j) == false;
            break;
        }
        if end + 1 == s.len() { return 1; }
        if s[end + 1] != 10 { return end + 1; }
        at = end + 1;
    }
    none(s, s.len());
    return NONE;
}
spec fn forall_none(s: &[u8], n: usize) -> bool { if n == 0 { true } else { forall_none(s, n - 1) == true && entry(s, n - 1) == false } }
lemma none(s: &[u8], n: usize)
    requires n <= s.len(), forall j in 0..s.len(): entry(s, j) == false
    ensures forall_none(s, n) == true
{ induction n; }"""
        source = self.session.choose(text, "find")
        self.session.check(source)
        shown = b"assert forall j in 0..s.len(): entry(s, j) == false;"
        for new in (b"", b"assert forall j in 1..s.len(): entry(s, j) == false;"):
            self.assertEqual(source.count(shown), 1)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(shown, new))

    def test_bits_of_known_numbers(self):
        """A specification may combine the bits of two numbers that are known only here."""
        text = b"""spec fn mix(h: usize) -> usize { h ^ (h >> 32) }
spec fn join(h: usize) -> usize { (h | (h >> 32)) & (h >> 1) }
pub fn f(x: usize) -> usize
    requires x == 14695981039346656037
    ensures mix(x) == 14695981038468906945, join(x) == 4751311214440616320
{ return x; }"""
        source = self.session.choose(text, "f")
        self.session.check(source)
        for old, new in ((b"906945", b"906944"), (b"616320", b"616321")):
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_a_frame_can_use_equality_after_a_failed_comparison(self):
        source = b"""spec fn last(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else if s[n - 1] == 0 { n } else { last(s, n - 1) }
}

spec fn marked(s: &[u8], end: usize) -> bool {
    if last(s, s.len()) != end { false } else if last(s, end) != end { false } else { true }
}

fn same(s: &[u8], end: usize) -> usize
    requires marked(s, end) == true
    ensures result == last(s, s.len())
{
    return end;
}
"""
        with Session(BIN, ROOT / "prover/theories", frames=True) as session:
            session.propose(source, None, self.work)
            proof = (self.work / "candidate.thy").read_bytes()
            self.assertIn(b"theorem spec_marked_whole:", proof)
            session.check(source)
            self.assertEqual(session.weakened, [])
        self.refuse(source, source.replace(b"return end;", b"return 0;"))

    def test_a_conditional_indirect_read_after_a_write(self):
        source = b"""spec fn follows(s: &[u8], i: usize) -> bool { s[s[i]] == 36 }

            fn look(s: &[u8], i: usize) -> usize
                ensures result <= 1, result == 1 ==> follows(s, i) == true
            {
                if i < s.len() && s[i] < s.len() && s[s[i]] == 36 { return 1; }
                return 0;
            }

            fn read(out: &mut [u8], s: &[u8], i: usize) -> usize
                requires out.len() >= 1
                ensures result <= 1, out[0] == 7
            { out[0] = 7; return look(s, i); }"""
        self.session.check(source)
        used = source.replace(b"out[0] == 7", b"result == 1 ==> follows(s, i) == true")
        self.session.check(used)
        self.session.check(used.replace(b"&[u8]", b"&[u32]"))
        for old, new, why in (
            (b"out[0] = 7", b"out[0] = 8", "cannot prove postcondition"),
            (b"s[s[i]] == 36 {", b"s[s[i]] == 37 {", "cannot prove postcondition"),
            (b"i < s.len() && ", b"", "cannot prove access"),
            (b"s[i] < s.len() && ", b"", "cannot prove access"),
            (b"look(s, i)", b"look(s[0..s.len() + 1], i)", "cannot prove range"),
            (
                b"ensures result <= 1, result",
                b"requires i < s.len() ensures result <= 1, result",
                "cannot prove precondition",
            ),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old), self.assertRaisesRegex(Rejected, why):
                self.session.check(source.replace(old, new))
        stale = (
            used.replace(b"], s: &[u8]", b"], s: &mut [u8]")
            .replace(b"requires out.len() >= 1", b"requires out.len() >= 1, s.len() >= 1")
            .replace(b"return look(s, i);", b"let r = look(s, i); s[0] = 0; return r;")
        )
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(stale)

    def test_independent_conditions_on_returned_reads(self):
        source = b"""spec fn follows(s: &[u8], i: usize) -> bool { s[s[i]] == 36 }

            fn look(s: &[u8], i: usize) -> usize
                ensures result == 2 ==> follows(s, i + 1) == true,
                    result == 1 ==> follows(s, i) == true
            {
                if i < s.len() && s[i] < s.len() && s[s[i]] == 36 { return 1; }
                return 0;
            }

            fn read(out: &mut [u8], s: &[u8], i: usize) -> usize
                requires out.len() >= 1
                ensures out[0] == 7, result == 1 ==> follows(s, i) == true
            { out[0] = 7; return look(s, i); }"""
        self.session.check(source)
        unused = source.replace(b"out[0] == 7, result == 1 ==> follows(s, i) == true", b"out[0] == 7")
        self.session.check(unused)
        missing = unused.replace(b"out[0] == 7", b"result == 2 ==> follows(s, i + 1) == true")
        with self.assertRaisesRegex(Rejected, "'follows' may read outside its slice"):
            self.session.check(missing)

    def test_a_refused_frame_is_left_out(self):
        source = b"""spec fn fresh(s: &[u8], i: usize, n: usize) -> bool {
                if n == 0 { true } else { fresh(s, i, n - 1) && (s[n - 1] != s[i] || n - 1 == i) }
            }

            fn look(s: &[u8], i: usize, n: usize) -> usize
                requires n <= s.len(), i < s.len()
                ensures result == 1 ==> fresh(s, i, n) == true
            { return 0; }

            fn after(m: &mut [u8], s: &[u8], i: usize, n: usize) -> usize
                requires m.len() >= 3, n <= s.len(), i < s.len()
                ensures result == 1 ==> fresh(s, i, n) == true
            { m[2] = 7; return look(s, i, n); }"""
        with tempfile.TemporaryDirectory() as name:
            self.session.propose(source, None, Path(name))
            text = (Path(name) / "candidate.thy").read_bytes()
            self.assertIn(b"theorem spec_fresh_same:", text)
            again = ("spec_fresh_same",) * 2
            self.session.propose(source, None, Path(name), *again)
            self.assertNotIn(b"spec_fresh_same", (Path(name) / "candidate.thy").read_bytes())
        caller = source.rindex(b"ensures")
        other = source[:caller] + b"ensures m[2] == 7 " + source[source.index(b"{", caller):]
        with mock.patch.object(self.session, "asked", again):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition .*fresh"):
                self.session.check(source)
            self.session.check(other)
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(other.replace(b"m[2] = 7", b"m[2] = 6"))

    def test_records_with_equal_remainders(self):
        source = b"""spec fn right(t: &[u64], c: usize) -> bool { t[c + 7] <= t[c + 8] }
            lemma others(a: &[u64], t: &[u64], b: usize, c: usize, x: usize)
                requires a.len() == t.len(), c % 80 == b % 80, x % 80 == b % 80,
                    c + 80 <= t.len(), x + 80 <= t.len(),
                    forall j in 0..t.len(): j < c || c + 80 <= j ==> t[j] == a[j]
                ensures c < x ==> c + 80 <= x, x != c && right(a, x) == true ==> right(t, x) == true
            {}
            fn go(a: &[u64], t: &[u64], b: usize, c: usize, x: usize) -> usize
                requires a.len() == t.len(), c % 80 == b % 80, x % 80 == b % 80,
                    c + 80 <= t.len(), x + 80 <= t.len(), x != c, right(a, x) == true,
                    forall j in 0..t.len(): j < c || c + 80 <= j ==> t[j] == a[j]
                ensures result <= t[x + 8]
            { others(a, t, b, c, x); return t[x + 7]; }"""
        self.session.check(source)
        for old, new in (
            (b"x % 80 == b % 80,\n                    c", b"x % 40 == b % 40,\n                    c"),
            (b"c < x ==> c + 80 <= x", b"c < x ==> c + 81 <= x"),
            (b"t.len(), x != c, right", b"t.len(), right"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_a_difference_with_a_conditional_reason(self):
        source = b"""spec fn before(n: usize) -> usize { n - 1 }
            lemma left(n: usize) ensures n - 1 == before(n) {}
            fn count(k: usize) -> (usize, usize)
                ensures result.0 == 0 ==> result.1 > 0
            { if k == 0 { return (1, 0); } return (0, k); }
            fn go(k: usize) -> (usize, usize)
                ensures result.0 == 0 ==> result.1 > 0
            {
                let (lost, n) = count(k);
                if lost != 0 { return (1, 0); }
                left(n);
                return (0, n);
            }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(b"result.1 > 0", b"result.1 >= 0", 1))

    def test_a_requirement_beside_a_local_array(self):
        source = b"""spec fn low(t: &[u64], n: usize) -> bool { t[0] <= n }
            lemma kept(t: &[u64], e: usize) requires t.len() >= 1, e < t[0] ensures low(t, t[0]) == true {}
            fn go(t: &[u64], e: usize) -> usize
                requires t.len() >= 1, e < t[0], low(t, 9) == true
                ensures result < t[0]
            {
                let mut d: [u8; 21];
                d[e % 21] = 7;
                kept(t, e);
                if d[3] == 7 { return 0; }
                return e;
            }
            fn top(t: &[u64], e: usize) -> usize
                stack 512
                ensures result <= 9
            {
                if t.len() < 1 || t[0] > 9 || e >= t[0] { return 0; }
                return go(t, e);
            }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(b"e < t[0], low", b"e <= t[0], low"))

    def test_a_truth_value_that_is_neither(self):
        source = b"""spec fn mode(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else if s[n - 1] == 65 { (mode(s, n - 1) + 1) % 4 } else { mode(s, n - 1) } }
            spec fn flat(s: &[u8], n: usize) -> bool { if n == 0 { true } else if s[n - 1] == 65 && mode(s, n - 1) == 2 { false } else if s[n - 1] == 66 { flat(s, n - 1) && s[n - 1] < 9 } else { flat(s, n - 1) } }
            lemma third(s: &[u8], n: usize, x: usize)
                requires flat(s, n) != true
                ensures flat(s, n) != false ==> x == 5
            {}
            fn go(s: &[u8], n: usize) -> usize
                requires flat(s, n) != true
                ensures flat(s, n) != false ==> result == 5
            { third(s, n, 4); return 4; }"""
        self.session.check(source)
        for old, new in ((b"requires flat(s, n) != true", b"requires n > 0"), (b"!= false ==> x", b"== false ==> x")):
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new, 1))

    def test_remainders_of_sums_from_a_table(self):
        source = b"""fn once(h: &[u64], w: usize, a: usize, m: usize) -> usize
                requires h.len() == 2048, forall j in 0..2048: h[j] >> 58 <= 11 && (h[j] >> 40 & 262143) <= 4, a < 1000000000000, (a & 262143) + 20 <= m, m <= 131072
            {
                let e = h[w >> 53];
                let c = a + (e >> 40);
                return m - (c & 262143);
            }
            fn twice(h: &[u64], w: usize, a: usize, m: usize) -> usize
                requires h.len() == 2048, forall j in 0..2048: h[j] >> 58 <= 11 && (h[j] >> 40 & 262143) <= 4, a < 1000000000000, (a & 262143) + 20 <= m, m <= 131072
            {
                let e = h[w >> 53];
                let c = a + (e >> 40);
                let f = h[(w << (e >> 58)) >> 53];
                let d = c + (f >> 40);
                return m - (d & 262143);
            }"""
        self.session.check(source)
        for old, new in ((b"262143) + 20 <= m", b"262143) + 3 <= m"), (b"262143) <= 4", b"262143) <= 21")):
            self.assertEqual(source.count(old), 2)
            with self.assertRaisesRegex(Rejected, "cannot prove subtraction"):
                self.session.check(source.replace(old, new, 1))

    def test_one_fact_among_many(self):
        given = [f"a[{k}] == 1" for k in range(90)]
        given += [f"a[{k}] == 1 ==> b[{k}] < {k + 3}" for k in range(90)]
        source = f"""fn go(a: &[u8], b: &[u8], x: usize, y: usize, z: usize) -> usize
            requires a.len() == 90, b.len() == 90, {", ".join(given)}, x == 7 ==> z == 2 ==> y == 5
            ensures x == 7 ==> a.len() >= 9 ==> z == 2 ==> result == 5
        {{ return y; }}""".encode()
        self.session.check(source)
        files = ("candidate.thy", "pieces.thy")
        found = self.session.compiler.render(files, "whole", source, OUTPUT)
        self.assertIn(b'have fact92 "((r 5) = 5)" { apply rule91', b"".join(found))

    def test_remainders_of_moved_places(self):
        source = b"""fn order(t: &[u64], i: usize, x: usize, y: usize) -> usize
                requires i < 1000, x < 1000, y < 1000, i % 2 == 0, x % 2 == 0, y % 2 == 0, (i + 2) % 2 == 0, i < x, i + 2 < y
                ensures i + 2 <= x, i + 4 <= y
            { return 0; }
            fn either(i: usize, y: usize) -> usize
                requires i < 1000, y < 1000, i % 2 == 0, y % 2 == 0, (i + 2) % 2 == 0, i + 2 != y
                ensures i + 2 < y ==> i + 4 <= y, y < i + 2 ==> y <= i
            { return 0; }"""
        self.session.check(source)
        for old, new in ((b"i + 4 <= y", b"i + 5 <= y"), (b"==> y <= i", b"==> y < i")):
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_remainders_in_a_contradiction(self):
        source = b"""spec fn late(c: usize) -> bool { c >= 48 }
            spec fn tagged(k: usize, c: usize) -> usize {
                if c == 34 { k * 128 + 32 }
                else if c == 45 { k * 128 + 18 }
                else if late(c) { k * 128 + 20 }
                else { 36 }
            }
            spec fn high(q: usize) -> bool { q >= 18 }
            lemma parts(k: usize, m: usize)
                requires m < 128
                ensures (k * 128 + m) % 128 == m, (k * 128 + m) / 128 == k
            {
            }
            lemma tag(n: usize, k: usize, c: usize)
                requires n == tagged(k, c), c == 45 || late(c)
                ensures c == 45 ==> n % 128 == 18, c != 45 ==> n % 128 == 19 || n % 128 == 20, high(n % 128) == true
            {
                parts(k, 19);
                parts(k, 20);
            }
            fn drive(k: usize) -> usize
            {
                return 0;
            }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(b"n % 128 == 20", b"n % 128 == 21"))

    def test_open_a_large_condition(self):
        fields = " && ".join(f"t[c + {k}] <= {k} * t[6]" for k in range(1, 26))
        source = """spec fn frame(t: &[u64]) -> bool {
                t[21] == 513 + t[20] && t[20] < 65536 && t[21] + t[10] * 80 <= t.len() && t[10] <= 65536
            }
            spec fn slot(b: usize, c: usize, n: usize) -> bool { b <= c && c + 80 <= b + n * 80 && c % 80 == b % 80 }
            spec fn large(t: &[u64], c: usize) -> bool { FIELDS }
            spec fn cell(t: &[u64], x: usize) -> bool {
                if x < 512 { true } else { if x < t[21] { slot(t[21], t[x], t[10]) } else {
                    slot(t[21], x, t[10]) == false || slot(t[21], t[x + 2], t[10]) == true && large(t, x) == true
                } }
            }
            lemma opens(t: &[u64], x: usize)
                requires frame(t) == true, slot(t[21], x, t[10]) == true, cell(t, x) == true
                ensures large(t, x) == true
            {}
            lemma every(t: &[u64], x: usize)
                ensures frame(t) == true && slot(t[21], x, t[10]) == true && cell(t, x) == true ==> large(t, x) == true
            {
                if frame(t) == true && slot(t[21], x, t[10]) == true && cell(t, x) == true { opens(t, x); }
            }
            fn go(t: &[u64], x: usize) -> usize ensures result == 0 { every(t, x); return 0; }"""
        source = source.replace("FIELDS", fields).encode()
        self.session.check(source)
        wrong = source.replace(b"t[21] == 513 + t[20]", b"t[21] == 500 + t[20]")
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(wrong)

    def test_examples_with_large_memory(self):
        source = b"""spec fn light(e: usize) -> bool { e >> 58 <= 11 && (e >> 40 & 262143) <= 4 }
            fn go(a: &[u64], t: &mut [u64], x: usize) -> usize
                requires a.len() == 5000, t.len() >= 8704, x >= 9, x < 20, t[x] >= 5, a[250] == 9,
                    forall j in 0..300: t[j] == a[j],
                    forall j in 2080..4128: light(t[j]) == true
                ensures result >= 5
            { return a[x]; }"""
        self.session.check(source)
        for old, new in (
            (b"t[x] >= 5", b"t[x] >= 5, forall j in 0..30: t[j] <= 4"),
            (b"in 2080..4128: light(t[j]) == true", b"in 2080..4128: light(t[j]) == true, t[3000] == 1 << 63"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "no entry witness"):
                self.session.check(source.replace(old, new))
        many = b"""spec fn sound(t: &[u64], size: usize) -> bool {
                t.len() >= 8704 && t[0] <= size && t[5] <= t[0] && t[6] <= t[0] && t[5] <= t[6] && t[4] <= 131072 && t[2] <= 3 && t[15] <= t[0]
            }

            fn book(t: &mut [u64], out: &mut [u8], book: &[u8]) -> usize
                requires sound(t, out.len()) == true, t[0] == 0, t[2] == 0, book.len() < 281474976710656
            {
                return 0;
            }"""
        self.session.check(many)
        idle = b"spec fn light(e: usize) -> bool { e >> 58 <= 11 && (e >> 40 & 262143) <= 4 }"
        self.session.check(idle + many)

    def test_a_lemma_over_a_range_about_one_value(self):
        source = b"""spec fn good(t: &[u64], y: usize) -> bool { t[y] == 7 }

            lemma shifts(t: &[u64], n: usize, y: usize, verb: usize)
                requires y != 0, verb == 3 && good(t, y) == true && t[y] + 32 <= 100 ==> n != 0
                ensures verb == 3 && good(t, y) == true && t[y] + 32 <= 100 ==> n != 0
            {}

            fn inner(t: &mut [u64], verb: usize) -> usize
                requires t.len() >= 50
                ensures forall y in 8..40: verb == 3 && old(good(t, y)) == true && old(t[y]) + 32 <= 100 ==> result != 0, forall y in 0..t.len(): t[y] == old(t[y])
            {
                return 5;
            }

            fn outer(t: &mut [u64], verb: usize) -> usize
                requires t.len() >= 50
                ensures forall y in 8..40: verb == 3 && old(good(t, y)) == true && old(t[y]) + 32 <= 100 ==> result != 0
            {
                snapshot u = t;
                let made = inner(t, verb);
                forall y in 8..40: shifts(u, made, y, verb);
                return made;
            }"""
        self.session.check(source)
        wrong = source.replace(b"forall y in 8..40: shifts", b"forall y in 9..40: shifts")
        wrong = wrong.replace(b"let made = inner(t, verb);", b"let made = inner(t, verb) - 5;")
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(wrong)

    def test_an_inline_function_of_an_idle_one(self):
        self.session.check(b"""inline fn put(t: &mut [u64], x: usize) -> bool
                requires t.len() >= 4
                ensures result == true
            { t[1] = x; return true; }

            fn idle(t: &mut [u64], x: usize) -> bool
                requires t.len() >= 4
            {
                if x == 0 { return false; }
                return put(t, x);
            }

            fn main(x: usize) -> usize
                ensures result == x
            {
                return x;
            }""")

    def test_a_call_with_a_constant_shift(self):
        source = b"""fn need(t: &mut [u64], at: usize, bits: usize) -> usize
                requires bits <= 9, at + (1 << bits) <= t.len()
                ensures result == 0
            { return 0; }
            fn go(t: &mut [u64]) -> usize
                requires t.len() >= 1568
                ensures result == 0
            { let a = need(t, 1000, 0); return need(t, 1536, 5); }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(b"1536", b"1537"))

    def test_call_preserves_read_only_arguments_of_a_recursive_predicate(self):
        body = b"""
spec fn follows(a: &[u8], key: &[u8], p: usize, n: usize) -> bool {
    if n == 0 { false } else {
        if key.len() == 0 { false } else {
            if a[p] == key[0] { true } else { follows(a, key, a[p], n - 1) }
        }
    }
}
fn touch(d: &mut [u8]) -> usize
    requires d.len() > 0
    ensures d[0] == 43
{
    d[0] = 43;
    return 0;
}
fn insert(a: &mut [u8], key: &[u8], n: usize) -> bool
    requires a.len() > 0, key.len() > 0, n > 0
    ensures result == true ==> follows(a, key, 0, n) == true
{
    a[0] = key[0];
    return true;
}
fn publish(a: &mut [u8], key: &[u8], d: &mut [u8], n: usize) -> usize
    requires a.len() > 0, key.len() > 1, d.len() > 0, n > 0
    ensures result == 1 ==> follows(a, key, 0, n) == true
{
    let ignored = touch(d);
    let done = insert(a, key, n);
    if done == false { return 0; }
    return 1;
}
"""
        self.assertTrue(self.session.check(body)["OK"])
        changed = body.replace(b"insert(a, key, n)", b"insert(a, key[1..key.len()], n)")
        with self.assertRaisesRegex(Rejected, r"cannot prove postcondition .*follows\(a, key, 0, n\)"):
            self.session.check(changed)

    def test_a_condition_that_reads_memory_before_a_call(self):
        source = b"""fn look(s: &[u8], d: &[u32], o: usize) -> usize
                requires s.len() > 0, s[0] == 32 ==> o < d.len()
            { if s[0] == 32 { return d[o]; } return 0; }

            fn after(m: &mut [u8], s: &[u8], d: &[u32], o: usize) -> usize
                requires m.len() >= 3, s.len() > 0, s[0] == 32 ==> o < d.len()
            { m[2] = 7; return look(s, d, o); }"""
        self.session.check(source)
        old = b"requires m.len() >= 3, s.len() > 0, s[0] == 32 ==>"
        self.assertIn(old, source)
        with self.assertRaisesRegex(Rejected, "cannot prove precondition"):
            self.session.check(source.replace(old, old.replace(b"32", b"33")))

    def test_a_choice_with_a_difference(self):
        dates = b"""fn days(y: usize, m: usize, d: usize) -> usize
                requires m < 12, y < 10000, d < 32
                ensures result < 10000000
            { return y * 365 + m * 31 + d; }

            fn date(y: usize, month: usize, d: usize) -> usize
                requires 1 <= month, month <= 12, y < 10000, d < 32
                ensures result < 10000000
            {
                let mut m = month + 9;
                if month > 2 { m = month - 3; }
                return days(y, m, d);
            }"""
        places = b"""fn take(a: &[u8], n: usize) -> usize
                requires n <= a.len()
                ensures result <= n
            { return n; }

            fn scaled(a: &[u8], n: usize, places: usize) -> usize
                requires n >= 1, a.len() < 1000000, n <= a.len(), places >= 1, places <= 18
            {
                let mut left = places;
                let mut at = 0;
                while at < n
                    invariant at <= n, left <= places
                {
                    let point = a[at] == 46;
                    if point { if left == 0 { return 0; } left = left - 1; }
                    at = at + 1;
                }
                let k = take(a, at);
                return k + left;
            }"""
        for source, old, new in (
            (dates, b"if month > 2 {", b"if month > 1 {"),
            (places, b"if left == 0 { return 0; } ", b""),
        ):
            with self.subTest(source=source[:12]):
                self.session.check(source)
                self.assertIn(old, source)
                with self.assertRaisesRegex(Rejected, "cannot prove"):
                    self.session.check(source.replace(old, new))

    def test_two_branches_with_differences(self):
        source = b"""fn use_it(x: usize) -> usize requires x <= 1000 ensures result == x { return x; }

            fn add(x: usize, by: usize) -> usize
                requires x <= 400, x >= 100, by <= 200
                ensures result <= 1000
            {
                let mut y = x;
                if by >= 100 { y = y + (by - 100); } else { y = y - (100 - by); }
                return use_it(y);
            }"""
        self.session.check(source)
        for old, new in ((b"x >= 100", b"x >= 99"), (b"by <= 200", b"by <= 701")):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))
    def test_a_search_without_end_is_explained(self):
        many = b" + ".join(b"bit(s, %d)" % i for i in range(10))
        source = b"""spec fn bit(s: &[u8], x: usize) -> usize {
                if s[x] % 7 < 3 { 1 } else if s[x] % 11 < 5 { 2 } else { 3 }
            }
            lemma many(s: &[u8])
                requires s.len() > 20
                ensures MANY <= 29
            {}
            fn go(s: &[u8]) -> usize
                requires s.len() > 20
                ensures result == 0
            { many(s); return 0; }""".replace(b"MANY", many)
        with self.assertRaisesRegex(Rejected, "hint: the search used all its steps here"):
            self.session.check(source)
        small = {"PEL_MEMORY_GB": "0.02", "PEL_WORKERS": "1"}
        told = r"line 4: cannot prove lemma .*\n  the search needs more than 0.02 GB of memory here and was stopped; PEL_MEMORY_GB sets another limit$"
        with mock.patch.dict(os.environ, small), tempfile.TemporaryDirectory() as out:
            chosen, done = Path(out) / "chosen.pel", Path(out) / "done"
            chosen.write_bytes(source)
            command = [BIN / "pel-core", "whole", chosen, done]
            subprocess.run(command, check=True, env=verify.environment(BIN))
            reasons = (done / "reasons.txt").read_text()
            origins = (done / "origins.tsv").read_text()
            self.assertRegex(str(verify.explain(verify.Unplaced("checked_0:"), origins, reasons)), told)
            tiny = verify.environment(BIN) | {"PEL_MEMORY_GB": "0.001"}
            ended = subprocess.run(command, env=tiny, capture_output=True, text=True)
            self.assertEqual(ended.returncode, 86)
            self.assertIn("this needs more than 0.001 GB of memory; PEL_MEMORY_GB sets another limit", ended.stderr)

    def test_a_prover_without_memory_is_explained(self):
        source = (CORE / "examples/lz4.pel").read_bytes()
        with mock.patch.dict(os.environ, {"PEL_MODEL": "1"}):
            Session(BIN, ROOT / "prover/theories").close()
        small = {"PEL_MODEL": "1", "PEL_MEMORY_GB": "0.05"}
        with mock.patch.dict(os.environ, small), Session(BIN, ROOT / "prover/theories") as session:
            chosen = session.choose(source, "lz4_block", imports(CORE / "examples/lz4.pel"))
            with self.assertRaisesRegex(Rejected, r"line \d+: this needs more than 0.05 GB of memory"):
                session.check(chosen)

    def test_a_lemma_with_too_many_ways(self):
        def source(n):
            ways = "".join(f"    if s[{i}] == {i} {{ here(s, {i}); }}\n" for i in range(n))
            return f"""lemma here(s: &[u8], i: usize)
    requires i < s.len()
    ensures s[i] <= 255
{{ }}
lemma ways(s: &[u8])
    requires s.len() >= 30
    ensures s[0] <= 255
{{
{ways}}}
fn one(s: &[u8]) -> usize
    requires s.len() >= 30
    ensures result == 1
{{ ways(s); return 1; }}""".encode()

        self.session.check(source(5))
        with self.assertRaisesRegex(Rejected, "line 5: the lemma 'ways' has more than 4096 ways through its `if`s"):
            self.session.check(source(26))

    def test_bytes_in_lemmas(self):
        source = b"""spec fn worth(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { worth(s, n - 1) * 2 + s[n - 1] } }
            lemma small(s: &[u8], i: usize)
                requires i < s.len()
                ensures s[i] <= 255
            {}
            lemma two(s: &[u8])
                requires s.len() >= 2
                ensures worth(s, 2) <= 765, s[0] + s[1] <= 510
            { small(s, 0); }
            fn go(s: &[u8]) -> usize
                requires s.len() >= 9, s.len() < 1000
                ensures result <= 765
            { two(s[1..5]); let x = s[1]; let y = s[2]; return x * 2 + y; }"""
        self.session.check(source)
        for old, new in (
            (b"ensures s[i] <= 255", b"ensures s[i] <= 254"),
            (b"worth(s, 2) <= 765", b"worth(s, 2) <= 764"),
            (b"s[0] + s[1] <= 510", b"s[0] + s[1] <= 509"),
            (b"requires i < s.len()", b"requires i <= s.len()"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_clauses_share_the_induction(self):
        source = b"""spec fn last(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else if s[n - 1] == 0 { n - 1 } else { last(s, n - 1) }
        }
        spec fn zeros(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else if s[n - 1] == 0 { zeros(s, n - 1) + 1 } else { zeros(s, n - 1) }
        }
        lemma here(s: &[u8], n: usize)
            requires s[n] == 0
            ensures last(s, n + 1) < n + 1, s[last(s, n + 1)] == 0
        {
        }
        lemma still(s: &[u8], n: usize)
            requires s[n] != 0, last(s, n) < n, s[last(s, n)] == 0
            ensures last(s, n + 1) < n + 1, s[last(s, n + 1)] == 0
        {
        }
        lemma found(s: &[u8], n: usize)
            ensures zeros(s, n) > 0 ==> last(s, n) < n, zeros(s, n) > 0 ==> s[last(s, n)] == 0
        {
            induction n;
            if zeros(s, n) > 0 {
                if s[n - 1] == 0 { here(s, n - 1); } else { still(s, n - 1); }
            }
        }
        spec fn up(n: usize, k: usize) -> usize { if n == 0 { k } else { up(n - 1, k) + 1 } }
        spec fn small(s: &[u8], n: usize) -> bool { if n == 0 { true } else { small(s, n - 1) == true && s[n - 1] < 9 } }
        lemma grows(s: &[u8], n: usize, k: usize)
            requires k < 100, small(s, n) == true
            ensures up(n, k) == n + k, 1 <= n ==> up(n, k) > k, forall j in 0..n: s[j] < 9
        { induction n; }
        fn clauses(s: &[u8]) -> usize
            requires s.len() < 1152921504606846976
            ensures result == s.len()
        {
            found(s, s.len());
            return s.len();
        }"""
        self.session.check(source)
        for old, new in (
            (b"up(n, k) > k,", b"up(n, k) > k + 1,"),
            (b"forall j in 0..n: s[j] < 9", b"forall j in 0..n: s[j] < 8"),
            (b"{ n - 1 } else { last(s, n - 1) }", b"{ n } else { last(s, n - 1) }"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_known_places_after_a_call(self):
        fixed = b"""spec fn code(s: &[u8], seed: usize) -> usize { s[0] + seed }
        fn bump(t: &mut [u64]) -> usize
            requires t.len() >= 32, t[5] < 100
            ensures forall i in 0..32: i != 5 ==> t[i] == old(t[i])
        { t[5] = 7; return 0; }
        fn need(t: &mut [u64], key: &[u8], h: usize) -> usize
            requires t.len() >= 32, 1 <= key.len(), h == code(key, t[13])
            ensures result == h
        { return h; }
        fn go(t: &mut [u64], key: &[u8], h: usize) -> usize
            requires t.len() >= 32, 1 <= key.len(), t[5] < 100, h == code(key, t[13])
            ensures result == h
        { bump(t); return need(t, key, h); }"""
        moved = b"""lemma low(m: &[u8], key: &[u8], p: usize)
            requires p + 32 + key.len() <= m.len(), forall j in 0..key.len(): m[p + 32 + j] == key[j]
            ensures 1 <= key.len() ==> m[p + 32] == key[0]
        {}
        fn write(m: &mut [u8], key: &[u8]) -> usize
            requires m.len() >= 40, 1 <= key.len(), key.len() <= 8
            ensures forall j in 0..key.len(): m[j + 32] == key[j]
        {
            let mut i = 0;
            while i < key.len()
                invariant i <= key.len(), forall j in 0..i: m[j + 32] == key[j]
            { m[32 + i] = key[i]; i = i + 1; }
            return 0;
        }
        fn go(m: &mut [u8], key: &[u8]) -> usize
            requires m.len() >= 40, 1 <= key.len(), key.len() <= 8
            ensures m[32] == key[0]
        { write(m, key); low(m, key, 0); return 0; }"""
        guarded = b"""spec fn known(t: &[u64], m: &[u8], y: usize) -> bool { t[0] <= y && m.read_u32_le(t[1] + y) != 0 }
        spec fn serves(t: &[u64], m: &[u8], y: usize) -> bool { if known(t, m, y) == true { m.read_u32_le(t[1] + y) < 9 } else { true } }
        lemma low(t: &[u64], u: &[u64])
            requires forall i in 0..4: u[i] == t[i]
            ensures u[0] == t[0], u[1] == t[1]
        {}
        lemma relayed(t: &[u64], u: &[u64], m: &[u8], w: &[u8], y: usize)
            requires u[1] == t[1], u[0] == t[0], known(u, w, y) == true ==> w.read_u32_le(u[1] + y) == m.read_u32_le(t[1] + y)
            ensures serves(t, m, y) == true && known(u, w, y) == true ==> serves(u, w, y) == true
        {}
        fn go(t: &mut [u64], m: &mut [u8]) -> usize
            requires t.len() >= 4, m.len() >= 100, t[1] == 32, forall y in 0..20: serves(t, m, y) == true
            ensures forall y in 0..20: known(t, m, y) == true ==> serves(t, m, y) == true
        {
            snapshot u = t; snapshot w = m;
            m[1] = 5;
            low(u, t);
            forall y in 0..20: relayed(u, t, w, m, y);
            return 0;
        }
        fn top(t: &mut [u64], m: &mut [u8]) -> usize
            requires t.len() >= 4, m.len() >= 100
        { return 0; }"""
        self.session.check(fixed)
        self.session.check(moved)
        self.session.check(guarded)
        for source, old, new in (
            (fixed, b"i != 5 ==>", b"i != 5 && i != 13 ==>"),
            (guarded, b"m[1] = 5;", b"m[40] = 5;"),
            (moved, b"forall j in 0..key.len(): m[j + 32]", b"forall j in 1..key.len(): m[j + 32]"),
        ):
            self.assertIn(old, source)
            with self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_words_of_known_bytes(self):
        source = b"""fn word(s: &[u8], a: usize, b: usize) -> usize
            requires a + 8 <= s.len(), a < b, b <= a + 8
            ensures b == a + 3 && s[a] | 32 == 103 && s[a + 1] | 32 == 101 && s[a + 2] | 32 == 116 ==> result == 7628135
        {
            let n = b - a;
            return (s.read_u64_le(a) | 2314885530818453536) & 18446744073709551615 >> 64 - n * 8;
        }
        fn go(s: &[u8], a: usize) -> usize
            requires a + 8 <= s.len(), s[a] | 32 == 103, s[a + 1] | 32 == 101, s[a + 2] | 32 == 116
            ensures result == 7628135
        { return word(s, a, a + 3); }"""
        self.session.check(source)
        for old, new in (
            (b"s[a + 2] | 32 == 116 ==>", b"s[a + 2] | 32 == 117 ==>"),
            (b"&& s[a + 1] | 32 == 101 ", b""),
            (b"b == a + 3 &&", b"b == a + 4 &&"),
            (b"2314885530818453536", b"2314885530818453504"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_reads_after_a_store(self):
        direct = b"""fn write(a: &mut [u32], at: usize, x: u32) -> usize
            requires at + 3 <= a.len()
            ensures a[at] == x, a[at + 1] == x, a[at + 2] == 9, result == x
        {
            a[at + 1] = x;
            a[at] = a[at + 1];
            a[at + 2] = 9;
            return a[at + 1];
        }"""
        copied = b"""fn copy(a: &mut [u8; 12], at: usize) -> usize
            requires at + 8 <= a.len()
            ensures result == old(a.read_u32_le(at)), a.read_u32_le(at + 4) == result
        {
            let x = a.read_u32_le(at);
            a.write_u32_le(at + 4, x);
            return a.read_u32_le(at);
        }"""
        for source, saved in (
            (direct, direct.replace(b"= a[at + 1];", b"= x;").replace(b"return a[at + 1]", b"return x")),
            (copied, copied.replace(b"return a.read_u32_le(at)", b"return x")),
        ):
            with self.subTest(source=source):
                self.assertEqual(self.compiled(source), self.compiled(saved))
                self.session.check(source)
        for source, old, new in (
            (direct, b"a[at + 2] = 9;", b"a[at + 1] = 9;"),
            (direct, b"at + 3 <=", b"at + 2 <="),
            (direct, b"x: u32", b"x: usize"),
            (copied, b"at + 4", b"at + 3"),
        ):
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new))

    def test_a_store_may_alias_a_later_read(self):
        source = b"""fn edit(a: &mut [u64], i: usize, j: usize, x: usize) -> usize
            requires i < a.len(), j < a.len()
            ensures i == j ==> result == 0, i != j ==> result == x
        {
            a[i] = x;
            a[j] = 0;
            return a[i];
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(source.replace(b"return a[i]", b"return x"))

    def test_a_guard_orders_the_stored_and_read_elements(self):
        same = b"""fn set(a: &mut [u32], i: usize, j: usize, x: u32) -> usize
            requires i < a.len(), j < a.len()
            ensures i == j ==> result == x, i != j ==> result == 0
        {
            if i == j { a[i] = x; return a[j]; }
            return 0;
        }"""
        away = b"""fn edit(a: &mut [u32], i: usize, j: usize, x: u32) -> usize
            requires i < a.len(), j < a.len()
            ensures j < i ==> result == x, j >= i ==> result == 0
        {
            if j < i { a[j] = x; a[i] = 0; return a[j]; }
            return 0;
        }"""
        byte = away.replace(b"[u32]", b"[u8; 16]").replace(b"x: u32", b"x: u8")
        byte = byte.replace(b"j < i", b"j != i").replace(b"j >= i", b"j == i")
        for source in (same, away, byte):
            with self.subTest(source=source):
                saved = source.replace(b"return a[j]", b"return x")
                self.assertEqual(self.compiled(source), self.compiled(saved))
                self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(away.replace(b"j < i", b"j <= i").replace(b"j >= i", b"j > i"))

    def test_a_call_can_replace_a_stored_value(self):
        source = b"""fn change(a: &mut [u32]) -> usize
            requires a.len() > 0
            ensures result == old(a[0]), a[0] == 7
        {
            let before = a[0];
            a[0] = 7;
            return before;
        }
        fn edit(a: &mut [u32], x: u32) -> usize
            requires a.len() > 0
            ensures result == 7
        {
            a[0] = x;
            let saved = change(a);
            assert saved == x;
            return a[0];
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(source.replace(b"return a[0]", b"return x"))

    def test_bytes_of_stored_words(self):
        source = b"""const X: usize = b"get-";
        fn put(d: &mut [u8], at: usize, x: u32) -> usize
            requires at + 8 <= d.len()
            ensures d[at + 3] == 45, d[at] == 103, d[at + 5] == x / 256 % 256, result == 8
        {
            d.write_u32_le(at, X);
            d.write_u32_le(at + 4, x);
            return 8;
        }"""
        self.session.check(source)
        for old, new in ((b"== 45", b"== 46"), (b"/ 256 %", b"/ 65536 %")):
            with self.assertRaisesRegex(Rejected, "postcondition"):
                self.session.check(source.replace(old, new))

    def test_simple_functions_are_explained_in_source_terms(self):
        source = b"""fn count(d: &[u8], limit: usize, c: u8) -> usize
            requires limit < d.len(), d.len() < 1000
            ensures result <= limit
        {
            let mut n = 0;
            for i in 0..limit { if d[i] == c { n = n + 1; } }
            return n;
        }"""
        self.session.check(source)
        for old, new, goal, fact in (
            (
                b"result <= limit",
                b"result < limit",
                "postcondition (n < limit)",
                "n <= limit",
            ),
            (
                b"d[i] ==",
                b"d[i + 1000] ==",
                "access (i + 1000 < d.len())",
                "d.len() < 1000",
            ),
        ):
            with self.assertRaises(Rejected) as caught:
                self.session.check(source.replace(old, new))
            told, _, _ = str(caught.exception).partition("/")
            self.assertIn(f"cannot prove {goal}", told)
            self.assertIn(f"\n    {fact}\n", told + "\n")

    def test_reads_through_an_index_survive_calls(self):
        source = b"""spec fn cell(g: &[u32], k: usize) -> usize { g[k] }
        spec fn told(a: &[u64], g: &[u32], n: usize) -> usize {
            if n == 0 { 0 } else { told(a, g, n - 1) + a[cell(g, n - 1) * 8] % 256 }
        }
        fn next(out: &mut [u8], a: &[u64], g: &[u32], n: usize, t: usize) -> usize
            requires n < g.len(), n < out.len(), n < 1000, t == told(a, g, n), t <= n * 255,
                forall j in 0..g.len(): cell(g, j) * 8 < a.len()
            ensures result == told(a, g, n + 1), result <= (n + 1) * 255
        { out[n] = 1; return t + a[g[n] * 8] % 256; }
        fn one(a: &[u64], g: &[u32], n: usize) -> usize
            requires n < g.len(), g[n] * 8 < a.len()
            ensures result == a[cell(g, n) * 8] % 256
        { return a[g[n] * 8] % 256; }
        fn go(out: &mut [u8], a: &[u64], g: &[u32], n: usize) -> usize
            requires n <= g.len(), n <= out.len(), n <= 1000,
                forall j in 0..g.len(): cell(g, j) * 8 < a.len()
            ensures result == told(a, g, n)
        {
            let mut i = 0;
            let mut t = 0;
            while i < n
                invariant i <= n, t == told(a, g, i), t <= i * 255
            {
                if i == 7 { let x = one(a, g, i); out[i] = 2; t = t + x; }
                else { t = next(out, a, g, i, t); }
                i = i + 1;
            }
            return t;
        }"""
        self.session.check(source)
        for old, new in (
            (
                b"<= 1000,\n                forall j in 0..g",
                b"<= 1000,\n                forall j in 1..g",
            ),
            (b"g[n] * 8 < a.len()", b"g[n] * 8 <= a.len()"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_predicates_open_without_lemmas(self):
        source = b"""spec fn low(t: &[u64], x: usize) -> bool { t[0] <= x && x < t[1] }
        spec fn fit(t: &[u64], x: usize) -> bool {
            if low(t, x) == true { t[2] <= x && t[3] == x } else { true }
        }
        spec fn odd(t: &[u64], x: usize) -> bool {
            if low(t, x) == false { true } else { x < t[4] && fit(t, x) == true }
        }
        spec fn same(t: &[u64], u: &[u64]) -> bool {
            u[0] == t[0] && u[1] == t[1] && u[2] == t[2] && u[3] == t[3] && u[4] == t[4]
        }
        lemma deeper(t: &[u64], x: usize)
            requires odd(t, x) == true, low(t, x) == true
            ensures t[3] == x, x < t[4]
        {}
        lemma every(t: &[u64], x: usize)
            requires forall y in 0..9: odd(t, y) == true, x < 9, low(t, x) == true
            ensures fit(t, x) == true, t[3] == x
        {}
        lemma changed(t: &[u64], u: &[u64], x: usize)
            requires odd(t, x) == true, same(t, u) == true
            ensures odd(u, x) == true
        {}
        fn go(t: &[u64], u: &[u64], x: usize) -> usize
            requires t.len() == 8, u.len() == 8
            ensures odd(t, x) == true && low(t, x) == true ==> t[3] == x,
                same(t, u) == true && fit(t, x) == true ==> fit(u, x) == true
        { if x == 1 { return 1; } return 0; }"""
        self.session.check(source)
        for old, new in (
            (b"requires odd(t, x) == true, low(t, x) == true", b"requires odd(t, x) == true"),
            (b"in 0..9: odd", b"in 0..8: odd"),
            (b" && u[4] == t[4]", b""),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_masks_of_known_powers(self):
        source = b"""spec fn raised(k: usize) -> usize { if k == 0 { 1 } else { raised(k - 1) * 2 } }
        spec fn drawer(count: usize, half: usize, h: usize) -> usize {
            if h & half * 2 - 1 >= count { (h & half * 2 - 1) - half } else { h & half * 2 - 1 }
        }
        lemma most(k: usize)
            requires k <= 31
            ensures raised(k) <= 2147483648
        {}
        lemma same(h: usize, half: usize, k: usize)
            requires 1 <= half, k < 6, half == raised(k)
            ensures drawer(half * 2, half * 2, h) == drawer(half * 2, half, h)
        {}
        lemma folded(h: usize, half: usize)
            requires half == 32
            ensures h & half * 2 - 1 == h % 64, h / (half * 2) == h / 64, h % (half * 2) == h % 64
        {}
        fn go(h: usize, k: usize) -> usize
            requires k <= 31
            ensures raised(k) <= 2147483648
        { return h; }"""
        self.session.check(source)
        for old, new in (
            (b"<= 2147483648\n        {}", b"<= 2147483647\n        {}"),
            (b"half == raised(k)", b"half == raised(k) + 1"),
            (b"half == 32", b"half == 33"),
        ):
            self.assertIn(old, source)
            with self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(old, new))

    def test_predicates_are_true_or_false(self):
        source = b"""spec fn low(d: &[u8], n: usize) -> bool {
            if n == 0 { true } else { low(d, n - 1) && d[n - 1] < 9 }
        }
        lemma stays(d: &[u8], n: usize)
            requires n <= d.len(), low(d, n) != true
            ensures low(d, n) == false
        { }
        fn go(d: &[u8]) -> usize
            requires d.len() >= 1
            ensures result == 1 ==> low(d, 1) == false, result == 0 ==> low(d, 1) == true
        {
            if d[0] < 9 { return 0; }
            stays(d, 1);
            return 1;
        }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(source.replace(b"return 0;", b"return 1;"))

    def test_contracts_survive_where_paths_meet(self):
        source = b"""spec fn total(d: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(d, n - 1) + d[n - 1] }
        }
        fn put(d: &mut [u8], at: usize, v: u8) -> usize
            requires at < d.len()
            ensures d[at] == v, forall j in 0..at: d[j] == old(d[j]), result == at + 1
        { d[at] = v; return at + 1; }
        fn choose(d: &mut [u8], n: usize, k: usize) -> usize
            requires n < d.len(), 4 < n, n <= 1000
            ensures d[2] == old(d[2]), total(d, 4) == old(total(d, 4)), n <= result, result <= n + 1
        {
            let mut at = n;
            if k > 3 { at = put(d, n, 9); }
            let mut i = 0;
            let mut t = at;
            while i < 3
                invariant i <= 3, t == at + i
            { t = t + 1; i = i + 1; }
            return t - 3;
        }
        fn search(d: &mut [u8], n: usize, k: usize) -> usize
            requires n < d.len(), 4 < n, d[2] == 5
            ensures d[2] == 5, result <= 10
        {
            let mut i = 0;
            while i < 10
                invariant i <= 10, d[2] == 5
            {
                if k == i { let x = put(d, n, 9); break; }
                i = i + 1;
            }
            return i;
        }
        fn both(d: &mut [u8], k: usize) -> usize
            requires d.len() == 9, d[2] == 5
            ensures d[2] == 5, result <= 20
        { let a = choose(d, 6, k); let b = search(d, 7, k); return a + b; }"""
        self.session.check(source)
        for old, new in (
            (
                b"put(d, n, 9); }\n            let mut i",
                b"put(d, 1, 9); }\n            let mut i",
            ),
            (b"put(d, n, 9); break", b"put(d, 2, 9); break"),
        ):
            with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(source.replace(old, new))

    def test_lemmas_and_joins(self):
        grows = b"""const LIMIT: usize = 200;
        spec fn total(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
        }
        lemma grows(s: &[u8], i: usize, n: usize)
            requires i <= n
            ensures total(s, i) <= total(s, n)
        { induction n; }
        lemma twice(s: &[u8], i: usize, j: usize, n: usize)
            requires i <= j, j <= n
            ensures total(s, i) <= total(s, n)
        { grows(s, i, j); grows(s, j, n); }
        fn over(s: &[u8], k: usize) -> bool
            requires k <= s.len(), s.len() < 65536
            ensures result == true ==> total(s, s.len()) > LIMIT
        {
            let mut sum = 0;
            let mut i = 0;
            while i < k && sum <= LIMIT
                invariant i <= k, sum == total(s, i), sum <= i * 255
            { sum = sum + s[i]; i = i + 1; }
            twice(s, i, k, s.len());
            return sum > LIMIT;
        }"""
        self.session.check(grows)
        for old in (b"induction n; ", b"twice(s, i, k, s.len());"):
            self.assertIn(old, grows)
            self.session.check(grows.replace(old, b""))
        for old, new, cause in (
            (b"requires i <= n\n", b"requires n <= i\n", "lemma"),
            (b"twice(s, i, k, s.len());", b"twice(s, k, i, s.len());", "precondition"),
            (b"sum <= i * 255\n", b"sum <= i * 254\n", "invariant"),
            (b"return sum > LIMIT;", b"return sum >= LIMIT;", "postcondition"),
        ):
            self.assertIn(old, grows)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(grows.replace(old, new))
        joined = b"""spec fn square(n: usize) -> usize {
            if n == 0 { 0 } else { square(n - 1) + n + n - 1 }
        }
        fn f(n: usize) -> usize
            requires n < 1000
            ensures result == square(n)
        {
            let mut sum = 0;
            let mut i = 0;
            if n > 3 {
                while i < n - 1 && i < 900
                    invariant i <= n, sum == square(i), sum <= i * 2000
                { sum = sum + i + i + 1; i = i + 1; }
            }
            assert sum == square(i);
            assert sum <= i * 2000;
            while i < n
                invariant i <= n, sum == square(i), sum <= i * 2000
            { sum = sum + i + i + 1; i = i + 1; }
            return sum;
        }"""
        self.session.check(joined)
        wrong = joined.replace(b"assert sum <= i * 2000", b"assert sum <= i")
        with self.assertRaisesRegex(Rejected, "assertion"):
            self.session.check(wrong)
        for source, cause in (
            (
                b"lemma a() ensures 1 == 1 { a(); } fn f() -> usize { return 0; }",
                "needs an induction",
            ),
            (
                b"lemma a() ensures 1 == 1 { b(); } fn f() -> usize { return 0; }",
                "unknown",
            ),
            (
                b"const A: usize = 1; const A: usize = 2; fn f() { return 0; }",
                "duplicate",
            ),
        ):
            with self.assertRaisesRegex(Rejected, cause):
                self.session.check(source)

    def test_json_validator(self):
        source = example("json")
        exe = self.link(
            CORE / "tests/json.c",
            "json",
            {"validate": {}},
            sources={"validate": source},
        )
        texts = json_texts()
        data = b"".join(struct.pack("=I", len(t)) + t for t in texts)
        answers = subprocess.run(
            [exe], input=data, capture_output=True, check=True, timeout=10
        ).stdout
        self.assertEqual(
            answers, b"".join(b"0" if json_valid(t) else b"1" for t in texts)
        )
        self.assertGreater(answers.count(b"0"), 5000)

    def test_json_mutants(self):
        source = example("json")
        for old, new, cause in (
            (
                b"c == 13 || c == 9 {\n            continue",
                b"c == 13 || c == 8 {\n            continue",
                "invariant",
            ),
            (b"if b < 32 {", b"if b < 31 {", "invariant"),
            (b"stack = stack / 2;", b"stack = stack / 4;", "invariant"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1), cause)

    def test_a_page_leaves_the_code_open(self):
        """One contract without a word about tables or stack accepts every code that keeps it."""
        rule = b"n: usize) -> usize requires n < 4 ensures result == T[n]"
        table = b"const T: [u8; 4] = [1, 2, 3, 4]; "
        down = b"fn down(n: usize) -> usize decreases n ensures result == n { if n == 0 { return 0; } let a = down(n - 1); return a + 1; } "
        page = table + b"fn f(" + rule + b";"
        body = b" { let mut t: [u8; 16]; t[0] = 1; t[n] = 1; return n + t[n] as usize; }"
        codes = (
            table + b"fn f(" + rule + b" { return T[n]; }",
            table + b"fn f(" + rule + b" { return n + 1; }",
            table + b"fn f(" + rule.replace(b"usize requires", b"usize stack 32 requires") + body,
            table + down + b"fn f(" + rule.replace(b"usize requires", b"usize stack 4096 requires") + b" { let a = down(n); return a + 1; }",
        )
        images = set()
        for i, source in enumerate(codes):
            out = self.work / f"open{i}"
            with self.subTest(source=source):
                self.session.check(source, output=out, interface=page, compact=True)
                self.assertTrue(self.session.receive(None, out, interface=page)["OK"])
                images.add((out / "body.bin").read_bytes())
                for wrong in (page.replace(b"== T[n]", b"== T[n] + 1"), page.replace(b"n < 4", b"n < 5"), page.replace(b"3, 4]", b"3, 5]")):
                    with self.assertRaises(Rejected):
                        self.session.receive(None, out, interface=wrong)
                    with self.assertRaisesRegex(Rejected, r"^line 1: the (source does not establish|contract)"):
                        self.session.check(source, interface=wrong)
        self.assertEqual(len(images), len(codes))
        deep = codes[3].replace(b"stack 4096", b"stack 8192")
        with self.assertRaisesRegex(Rejected, "the source uses up to 8192 bytes of stack, the contract allows 4096: write 'stack 8192' there"):
            self.session.check(deep, interface=page)
        with self.assertRaisesRegex(Rejected, "^line 1: .*a function with 'cleared' cannot keep a contract file yet"):
            self.session.check(codes[2].replace(b"stack 32", b"stack 32 cleared"), interface=page)
        self.session.check(deep, interface=page.replace(b"usize requires", b"usize stack 8192 requires"))
        self.assertIn(f"STACK: u64 = {contract.STACK};", (CORE / "src/contract/page.rs").read_text())
        with self.assertRaisesRegex(Rejected, "a contract file cannot say what a program does with 'io'"):
            self.session.receive(None, self.work / "open0", interface=b"fn f() -> usize with io;")

    def test_a_page_without_a_stack(self):
        head = b"fn f(n: usize) -> usize%s ensures result == n"
        page = head % b" stack 0" + b";"
        self.session.check(head % b"" + b" { return n; }", interface=page)
        source = head % b" stack 16" + b" { let mut t: [u8; 16]; t[0] = 1; return n; }"
        with self.assertRaisesRegex(Rejected, "^line 1: the source uses up to 16 bytes of stack, the contract allows 0"):
            self.session.check(source, interface=page)
        for law, body, more in (
            (b"fn f(n: usize) -> (usize, usize) stack 0 requires n < 9 ensures result.0 == n, result.1 == n + 1", b"return (n, n + 1);", b""),
            (b"fn f(n: u8) -> u8 stack 0 requires n < 9 ensures result == n + 1", b"return n + 1;", b""),
            (b"fn f(a: &mut [u8], i: usize) -> usize stack 0 requires i < a.len() ensures result == old(a[i]) as usize, a[i] == 0", b"let b = a[i] as usize; a[i] = 0; return b;", b""),
            (b"fn f(n: usize) -> u8 stack 0 requires n < 4 ensures result == T[n]", b"return T[n];", b"const T: [u8; 4] = [7, 9, 2, 5]; "),
        ):
            with self.subTest(law=law):
                out = self.work / f"still-{digest(law)[:8]}"
                self.session.check(more + law.replace(b" stack 0", b"") + b" { " + body + b" }", output=out, interface=more + law + b";", compact=True)
                self.assertTrue(self.session.receive(None, out, interface=more + law + b";")["OK"])
        law = b"const T: [u32; 2] = [1, 2433745919]; fn f(n: usize) -> u32 stack 0 requires n < 2 ensures result == T[n]"
        with self.assertRaisesRegex(Rejected, "a word of the machine code or of its tables would move the stack pointer"):
            self.session.check(law.replace(b" stack 0", b"") + b" { return T[n]; }", interface=law + b";")
        with self.assertRaisesRegex(Rejected, "^line 1: .*'stack 0' is for contract files"):
            self.session.check(head % b" stack 0" + b" { return n; }")

    def test_a_mask_of_high_bits_is_a_quotient(self):
        head = b"fn f(b: %s) -> bool ensures result == (b as usize / %d == %d) { return b & %d == %d; }"
        for width, step, part, mask, value in ((b"u8", 64, 2, 192, 128), (b"u8", 128, 1, 128, 128), (b"u8", 32, 6, 224, 192), (b"u32", 1 << 30, 3, 3 << 30, 3 << 30)):
            with self.subTest(mask=mask):
                self.session.check(head % (width, step, part, mask, value))
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(head % (width, step, part - 1, mask, value))

    def test_preimages_of_a_word_with_one_cleared_bit(self):
        pair = b"""fn pick(x: usize) -> usize
    ensures x == 17 ==> result == 7, x == 25 ==> result == 7,
        x != 17 && x != 25 ==> result == 5"""
        equality = "9280010d 8a0d0000 f100441f d28000ec d28000ad 9a8d0180 d65f03c0"
        ranges = b"""fn classify(b: &[u8], i: usize) -> usize
    ensures i >= b.len() ==> result == 0,
        i < b.len() && b[i] < 2 ==> result == 0,
        i < b.len() && b[i] >= 2 && b[i] <= 9 ==> result == 1,
        i < b.len() && b[i] > 9 && b[i] < 18 ==> result == 0,
        i < b.len() && b[i] >= 18 && b[i] <= 25 ==> result == 1,
        i < b.len() && b[i] > 25 ==> result == 0"""
        interval = "eb01005f 54000063 d2800000 d65f03c0 38626800 9280020d"
        interval += " 8a0d0000 d1000800 f1001c1f 9a9f87e0 d65f03c0"
        immediate = interval.replace("9280020d 8a0d0000", "927bf800")
        choose = b" { if x == 17 || x == 25 { return 7; } return 5; }"
        classify = b""" {
    if i >= b.len() { return 0; }
    let x = b[i];
    if x >= 2 && x <= 9 || x >= 18 && x <= 25 { return 1; }
    return 0;
}"""
        for law, body, words, changes in (
            (pair, choose, equality, ((0, 0x9280008D), (2, 0xF1004C1F))),
            (ranges, classify, interval, ((5, 0x9280010D), (8, 0xF100201F))),
            (ranges, classify, immediate, ((5, 0x927AF800), (7, 0xF100201F))),
        ):
            page = law + b";"
            source = law + body
            image = forms.image(words)
            out = self.work / digest(law + image)
            with self.subTest(law=law, words=words):
                self.session.check(source, image, output=out, interface=page, compact=True)
                self.assertTrue(self.session.receive(None, out, interface=page)["OK"])
            for index, op in changes:
                changed = forms.image(forms.changed(words, index, op))
                with self.subTest(op=hex(op)), self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source, changed, interface=page)

    def foreign(self, source, name, right, wrong, same):
        source = self.session.choose(source, name, ())
        code = [int(word, 16) for word in right.split()]
        with self.subTest(right=name):
            image = b"".join(word.to_bytes(4, "little") for word in code)
            out = self.work / f"foreign-{digest(source + image)[:12]}"
            self.assertEqual(self.session.check(source, image, output=out)["Bytes"], 4 * len(code))
            self.assertTrue(self.session.receive(source, out)["OK"])
        for i, word in same:
            with self.subTest(same=(i, hex(word))):
                changed = code[:i] + [word] + code[i + 1 :]
                self.session.check(source, b"".join(word.to_bytes(4, "little") for word in changed))
        for i, word in wrong:
            with self.subTest(wrong=(i, hex(word))), self.assertRaisesRegex(Rejected, "^line [0-9]+: "):
                changed = code[:i] + [word] + code[i + 1 :]
                self.session.check(source, b"".join(word.to_bytes(4, "little") for word in changed))

    def test_a_counting_loop_of_another_compiler(self):
        source = b"""spec fn chars(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { chars(s, n - 1) + if s[n - 1] / 64 == 2 { 0 } else { 1 } }
}
pub fn count_chars(s: &[u8]) -> usize
    ensures result == chars(s, s.len())
{
    let mut count = 0;
    for i in 0..s.len()
        invariant count == chars(s, i), count <= i
    {
        if s[i] >> 6 != 2 { count += 1; }
    }
    return count;
}
"""
        right = "d2800008 b40000e1 38401409 121a0529 7102013f 9a880508 f1000421 54ffff61 aa0803e0 d65f03c0"
        wrong = ((0, 0xD2800028), (1, 0xB40000C1), (2, 0x38402409), (3, 0x121B0929), (4, 0x7102053F), (5, 0x9A881508))
        wrong += ((6, 0xF1000821), (7, 0x54FFFF81), (7, 0x54FFFF60), (8, 0xAA0103E0), (9, 0xD503201F))
        self.foreign(source, "count_chars", right, wrong, ((4, 0xF102013F),))
        source = source.replace(b"let mut count = 0;\n    for i in 0..s.len()", b"let mut count = 0;\n    let mut i = 0;\n    while i < s.len()")
        source = source.replace(b"invariant count == chars(s, i),", b"invariant i <= s.len(), count == chars(s, i),").replace(b"count += 1; }\n", b"count += 1; }\n        i += 1;\n")
        self.foreign(source, "count_chars", right, (), ())
        other = "b4000161 aa0003e3 8b010001 d2800000 38401462 121a0442 7102005f 9a800400 eb01007f 54ffff61 d65f03c0 d2800000 d65f03c0"
        wrong = ((2, 0x8B000001), (3, 0xD2800020), (7, 0x9A801400), (8, 0xEB00007F), (9, 0x54FFFF81), (11, 0xD2800020))
        self.foreign(source, "count_chars", other, wrong, ())

    def test_a_copying_loop_of_another_compiler(self):
        source = b"""pub fn copy_until(out: &mut [u8], s: &[u8], x: usize) -> usize
    requires out.len() == s.len()
    ensures result <= s.len(), forall j in 0..result: out[j] == s[j],
        forall j in 0..s.len(): j + 1 < result ==> s[j] != x % 256,
        result < s.len() ==> result > 0 && s[result - 1] == x % 256
{
    let n = s.len();
    let mut a = 0;
    while a < n
        invariant a <= n, forall j in 0..a: out[j] == s[j], forall j in 0..a: s[j] != x % 256
    {
        let b = s[a];
        out[a] = b;
        a += 1;
        if b == x & 255 { return a; }
    }
    return n;
}
"""
        right = "aa0003e8 d2800000 12001c89 eb00007f 540000e0 3860684a 3820690a"
        right += " 91000400 6b09015f 54ffff41 d65f03c0 aa0303e0 d65f03c0"
        wrong = ((1, 0xD2800020), (2, 0x12001889), (3, 0xEB08007F), (5, 0x3860690A), (6, 0x3820684A), (6, 0x38206909))
        wrong += ((7, 0x91000800), (8, 0x6B04015F), (9, 0x54FFFF81), (11, 0xAA0903E0))
        self.foreign(source, "copy_until", right, wrong, ((4, 0x540000C0),))
        other = "aa0003e6 aa0303e0 b4000183 12001c84 d2800001 14000003 eb01001f 540000e0"
        other += " 38616845 382168c5 91000421 6b05009f 54ffff41 aa0103e0 d65f03c0"
        wrong = ((1, 0xAA0203E0), (4, 0xD2800021), (5, 0x14000004), (6, 0xEB01003F), (10, 0x91000821), (12, 0x54FFFF61), (13, 0xAA0303E0))
        self.foreign(source, "copy_until", other, wrong, ((1, 0xAA0103E0),))

    def test_unsigned_division_and_multiply_subtract(self):
        source = b"pub fn residue(a: usize, b: usize) -> usize requires b > 0 ensures result == a % b { return a % b; }"
        wrong = ((0, 0x9AC10828), (1, 0x9B008100), (1, 0x9B018500), (1, 0x9B010100))
        wrong += ((0, 0x9AC10C08), (0, 0x1AC10808), (1, 0x1B018100), (1, 0xD4200000))
        self.foreign(source, "residue", "9ac10808 9b088020 d65f03c0", wrong, ((1, 0x9B018100),))
        self.foreign(source, "residue", "9ac10808 aa0803e2 9b018040 d65f03c0", ((1, 0xAA0103E2),), ())
        narrow = source.replace(b"usize", b"u32")
        self.foreign(narrow, "residue", "1ac10808 1b018100 d65f03c0", (), ((1, 0x1B088020),))
        bounded = source.replace(b"b > 0", b"b > 0, a <= 4294967295, b <= 4294967295")
        self.foreign(bounded, "residue", "1ac10808 9ba18100 d65f03c0", (), ((1, 0x9BA88020),))

    def test_vector_sum_reduces_to_the_selected_lane_size(self):
        for bits, words in ((8, "4e31ba10 0e013e00"), (16, "4e71ba10 0e023e00"), (32, "4eb1ba10 0e043e00")):
            name = f"sum{bits}"
            n = 128 // bits
            expr = " + ".join(f"data[{i}]" for i in range(n))
            value = f"({expr}) % {1 << bits}"
            source = f"""pub fn {name}(data: &[u{bits}]) -> usize
    requires data.len() >= {n}
    ensures result == {value}
{{
    return {value};
}}
"""
            self.foreign(source.encode(), name, f"3dc00010 {words} d65f03c0", ((2, 0x0E053E00),), ())

    def test_widening_vector_sums_keep_the_high_bits(self):
        for bits, words in ((8, "6e303a10 0e023e00"), (16, "6e703a10 0e043e00"), (32, "6eb03a10 4e083e00")):
            name = f"total{bits}"
            n = 128 // bits
            expr = " + ".join(f"data[{i}]" for i in range(n))
            source = f"pub fn {name}(data: &[u{bits}; {n}]) -> usize ensures result == {expr} {{ return {expr}; }}"
            wrong = ((1, 0x4E31BA10), (2, 0x0E013E00), (2, 0x0E063E00)) if bits == 8 else ()
            self.foreign(source.encode(), name, f"3dc00010 {words} d65f03c0", wrong, ())

    def test_vector_pairwise_add_writes_both_halves(self):
        for bits, pair, store in (
            (8, 0x4E31BE10, "3d800030"),
            (16, 0x4E71BE11, "3d800031"),
            (32, 0x4EB1BE12, "3d800032"),
            (64, 0x4EF1BE1F, "3d80003f"),
        ):
            n = 128 // bits
            value = f"(data[2 * i] + data[2 * i + 1]) % {1 << bits}" if bits < 64 else "data[2 * i].wrapping_add(data[2 * i + 1])"
            law = f"""fn pairs(data: &[u{bits}; {2 * n}], out: &mut [u{bits}; {n}]) -> usize
    ensures result == 0, forall i in 0..{n}: out[i] == {value}"""
            source = (law + f" {{ for i in 0..{n} {{ out[i] = {value}; }} return 0; }}").encode()
            page = (law + ";").encode()
            words = f"3dc00010 3dc00411 {pair:08x} {store} d2800000 d65f03c0"
            code = forms.image(words)
            out = self.work / f"pairs{bits}"
            with self.subTest(bits=bits):
                self.session.check(source, code, interface=page, output=out, compact=True)
                received = self.session.receive(None, out, image=code, interface=page)
                self.assertEqual(received["Image"], digest(code))
                self.assertEqual(received["Interface"], digest(page))
                with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                    self.session.receive(None, out, interface=page.replace(b"2 * i + 1", b"2 * i"))
                bad = forms.image(forms.changed(words, 2, pair ^ 0x10000))
                with self.assertRaisesRegex(Rejected, "differ from the proved image"):
                    self.session.receive(None, out, image=bad, interface=page)
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source, bad, interface=page)
            if bits == 8:
                for op, reason in (
                    (0x4E30BE30, "cannot prove postcondition"),
                    (0x4E71BE10, "cannot prove postcondition"),
                    (0x4E318610, "cannot prove postcondition"),
                    (0x4E3FBE10, "reads register v31"),
                    (0x4E31BFF0, "reads register v31"),
                    (0x0E31BE10, "word 0e31be10"),
                    (0x6E31BE10, "word 6e31be10"),
                ):
                    with self.subTest(op=hex(op)), self.assertRaisesRegex(Rejected, reason):
                        self.session.check(source, forms.image(forms.changed(words, 2, op)), interface=page)

    def test_vector_pairwise_add_in_place(self):
        value = "(" + " + ".join(f"data[{i}]" for i in range(8)) + ") % 256"
        source = f"pub fn eight(data: &[u8; 16]) -> usize ensures result == {value} {{ return {value}; }}"
        words = "3dc00010 4e30be10 4e30be10 4e30be10 0e013e00 d65f03c0"
        self.foreign(source.encode(), "eight", words, ((3, 0x4E308610),), ())

    def test_vector_counts_and_immediates(self):
        count = "data[0] % 2" + "".join(f" + data[0] / {1 << bit} % 2" for bit in range(1, 8))
        for name, value, words, wrong in (
            ("count", count, "4e205885 0e013ca0", ((1, 0x4E2058A5), (2, 0x0E033CA0))),
            ("mark", "data[1] | 16", "4f00b604 0e033c80", ((1, 0x4F00B624), (1, 0x4F00A604), (1, 0x0F00B604))),
        ):
            source = f"pub fn {name}(data: &[u8; 16]) -> usize ensures result == {value} {{ return {value}; }}"
            self.foreign(source.encode(), name, f"3dc00004 {words} d65f03c0", wrong, ())

    def test_vector_widening_shift(self):
        for index, words, other in (
            (0, "2f12a4b2 0e043e40", 0x6F12A4B2),
            (4, "6f12a4b3 0e043e60", 0x2F12A4B3),
        ):
            value = f"data[{index}] * 4"
            source = f"pub fn grow(data: &[u16; 8]) -> usize ensures result == {value} {{ return {value}; }}"
            wrong = ((1, other), (1, other ^ 0x40010000))
            self.foreign(source.encode(), "grow", f"3dc00005 {words} d65f03c0", wrong, ())

    def test_vector_shift_uses_signed_low_byte(self):
        words = "3dc00004 3dc00412 6eb24484 0e043c80 d65f03c0"
        for amount, value in (
            (258, "(data[0] * 4) % 4294967296"),
            (511, "data[0] / 2"),
            (32, "0"),
            (224, "0"),
            (128, "0"),
        ):
            law = f"fn shift(data: &[u32; 8]) -> usize requires data[4] == {amount} ensures result == {value}"
            page = (law + ";").encode()
            source = (law + " { return " + value + "; }").encode()
            code = forms.image(words)
            out = self.work / f"shift{amount}"
            with self.subTest(amount=amount):
                self.session.check(source, code, interface=page, output=out, compact=True)
                received = self.session.receive(None, out, image=code, interface=page)
                self.assertEqual(received["Image"], digest(code))
                with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                    self.session.receive(None, out, interface=page.replace(f"== {amount} ".encode(), b"== 0 "))
                bad = forms.image(forms.changed(words, 2, 0x6EA44484))
                with self.assertRaisesRegex(Rejected, "differ from the proved image"):
                    self.session.receive(None, out, image=bad, interface=page)
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source, bad, interface=page)

    def test_consecutive_vector_tables_read_the_last_byte(self):
        for end, words, shorter in (
            (32, "3dc0001e 3dc0041f 4f00e7f8 4e1823de 0e013fc0", 0x4E1803DE),
            (48, "3dc0001d 3dc0041e 3dc0081f 4f01e5f8 4e1843bd 0e013fa0", 0x4E1823BD),
            (64, "3dc0001c 3dc0041d 3dc0081e 3dc00c1f 4f01e7f8 4e18639c 0e013f80", 0x4E18439C),
        ):
            name = f"last{end}"
            expr = f"data[{end - 1}]"
            source = f"pub fn {name}(data: &[u8; {end}]) -> usize ensures result == {expr} {{ return {expr}; }}"
            self.foreign(source.encode(), name, f"{words} d65f03c0", ((end // 16 + 1, shorter),), ())

    def test_consecutive_vector_tables_stop_at_48_bytes(self):
        source = b"pub fn past(data: &[u8; 48]) -> usize ensures result == 0 { return 0; }"
        words = "3dc0001d 3dc0041e 3dc0081f 4f01e618 4e1843bd 0e013fa0 d65f03c0"
        self.foreign(source, "past", words, ((3, 0x4F01E5F8),), ())
        wrapped = forms.image(forms.changed(words, 4, 0x4E1843DD))
        with self.assertRaisesRegex(Rejected, "wraps from v31 to v0"):
            self.session.check(self.session.choose(source, "past"), wrapped)

    def test_vector_mov_word_clears_the_upper_register(self):
        source = b"""pub fn low(data: &[u64; 2]) -> usize
    ensures result == data[0] % 4294967296
{ return data[0] % 4294967296; }"""
        self.foreign(source, "low", "3dc00012 1e260240 d65f03c0", ((1, 0x9E660240), (1, 0x1E270240)), ())

    def test_vector_store_lane_advances_after_writing(self):
        law = b"""fn advance(x: &[u64; 2], y: &mut [u64; 1], stride: usize) -> usize
    requires stride <= 8
    ensures result == stride, y[0] == x[1]"""
        source = law + b" { y[0] = x[1]; return stride; }"
        page = law + b";"
        words = "3dc00003 aa0103e3 4d828463 cb010060 d65f03c0"
        code = forms.image(words)
        out = self.work / "advance"
        self.session.check(source, code, interface=page, output=out, compact=True)
        self.assertEqual(self.session.receive(None, out, image=code, interface=page)["Image"], digest(code))
        with self.assertRaisesRegex(Rejected, "does not prove this contract"):
            self.session.receive(None, out, interface=page.replace(b"x[1]", b"x[0]"))
        for op in (0x0D828463, 0x4D9F8463, 0x4D828C63):
            bad = forms.image(forms.changed(words, 2, op))
            with self.subTest(op=hex(op)):
                with self.assertRaisesRegex(Rejected, "differ from the proved image"):
                    self.session.receive(None, out, image=bad, interface=page)
                with self.assertRaisesRegex(Rejected, "^line [0-9]+: "):
                    self.session.check(source, bad, interface=page)

    def test_vector_store_lane_updates_the_next_address(self):
        source = b"""pub fn copy_pair(x: &[u64; 2], y: &mut [u64; 2]) -> usize
    ensures result == 0, y[0] == x[0], y[1] == x[1]
{ y[0] = x[0]; y[1] = x[1]; return 0; }"""
        words = "3dc00000 aa0103e3 d280010a 0d8a8460 d280010b 4d8b8460 d2800000 d65f03c0"
        self.foreign(source, "copy_pair", words, ((2, 0xD280020A), (5, 0x0D8B8460)), ((3, 0x0D9F8460),))

    def test_vector_negation_extracts_a_modular_lane(self):
        for bits, value, words in (
            (8, "(256 - data[11]) % 256", "6e20ba10 0e173e00"),
            (16, "(65536 - data[5]) % 65536", "6e60ba11 0e163e20"),
            (32, "(4294967296 - data[3]) % 4294967296", "6ea0ba14 0e1c3e80"),
            (64, "0.wrapping_sub(data[1])", "6ee0ba15 4e183ea0"),
        ):
            name = f"neg{bits}"
            source = f"pub fn {name}(data: &[u{bits}]) -> usize requires data.len() >= {128 // bits} ensures result == {value} {{ return {value}; }}"
            wrong = ((1, 0x4E20BA10), (1, 0x6E205A10), (2, 0x0E153E00)) if bits == 8 else ()
            self.foreign(source.encode(), name, f"3dc00010 {words} d65f03c0", wrong, ())

    def test_vector_negation_counts_comparison_masks(self):
        source = b"""spec fn hit(v: usize) -> usize { if v == 10 { 1 } else { 0 } }
pub fn column4(data: &[u8]) -> usize
    requires data.len() >= 64
    ensures result == hit(data[11]) + hit(data[27]) + hit(data[43]) + hit(data[59])
{
    let mut n = 0;
    if data[11] == 10 { n += 1; }
    if data[27] == 10 { n += 1; }
    if data[43] == 10 { n += 1; }
    if data[59] == 10 { n += 1; }
    return n;
}
"""
        loads = "3dc00010 3dc00411 3dc00812 3dc00c13"
        masks = "4f00e554 6e348e10 6e348e31 6e348e52 6e348e73"
        count = "4e318610 4e338652 4e328610 6e20ba10 0e173e00 d65f03c0"
        self.foreign(source, "column4", f"{loads} {masks} {count}", ((12, 0x6E205A10),), ())

    def test_scalar_forms_of_another_compiler(self):
        for name, source, right in (
            ("sub1", "pub fn sub1(a: usize, b: usize) -> usize requires b <= a ensures result == a - b { return a - b; }", "cb010000 d65f03c0"),
            ("msub1", "pub fn msub1(a: usize, b: usize) -> usize requires b > 0 ensures result == a % b { return a % b; }", "9ac10808 9b018100 d65f03c0"),
            ("div1", "pub fn div1(a: usize, b: usize) -> usize requires b > 0 ensures result == a / b { return a / b; }", "9ac10800 d65f03c0"),
            ("and1", "pub fn and1(a: usize) -> usize ensures result == a & 65280 { return a & 65280; }", "92781c00 d65f03c0"),
            ("or1", "pub fn or1(a: usize, b: usize) -> usize ensures result == a | b { return a | b; }", "aa000020 d65f03c0"),
            ("xor1", "pub fn xor1(a: usize, b: usize) -> usize ensures result == a ^ b { return a ^ b; }", "ca000020 d65f03c0"),
            ("orshift", "pub fn orshift(a: usize, b: usize) -> usize requires b < 256 ensures result == a | b * 256 { return a | b * 256; }", "aa012000 d65f03c0"),
            ("bic1", "pub fn bic1(a: usize, b: usize) -> usize ensures result == a & !b { return a & !b; }", "8a210000 d65f03c0"),
            ("mvn1", "pub fn mvn1(a: usize) -> usize ensures result == !a { return !a; }", "aa2003e0 d65f03c0"),
            ("neg1", "pub fn neg1(a: usize) -> usize ensures result == 0.wrapping_sub(a) { return 0.wrapping_sub(a); }", "cb0003e0 d65f03c0"),
            ("wrapadd", "pub fn wrapadd(a: usize, b: usize) -> usize ensures result == a.wrapping_add(b) { return a.wrapping_add(b); }", "8b000020 d65f03c0"),
            ("ubfx1", "pub fn ubfx1(a: usize) -> usize ensures result == a / 256 % 16 { return a / 256 % 16; }", "d3482c00 d65f03c0"),
            ("ubfiz1", "pub fn ubfiz1(a: usize) -> usize ensures result == a % 256 * 16 { return a % 256 * 16; }", "d37c1c00 d65f03c0"),
            ("lsr1", "pub fn lsr1(a: usize) -> usize ensures result == a / 4096 { return a / 4096; }", "d34cfc00 d65f03c0"),
            ("lslv", "pub fn lslv(a: usize, b: usize) -> usize requires b < 64 ensures result == a << b { return a << b; }", "9ac12000 d65f03c0"),
            ("lsrv", "pub fn lsrv(a: usize, b: usize) -> usize requires b < 64 ensures result == a >> b { return a >> b; }", "9ac12400 d65f03c0"),
            ("asr1", "pub fn asr1(a: i64) -> i64 ensures result == a >> 3 { return a >> 3; }", "9343fc00 d65f03c0"),
            ("big", "pub fn big(a: usize) -> usize ensures result == a ^ 1311768467463790320 { return a ^ 1311768467463790320; }", "d29bde08 f2b35788 f2cacf08 f2e24688 ca080000 d65f03c0"),
            ("load8", "pub fn load8(s: &[u8], i: usize) -> usize requires i < s.len() ensures result == s[i] { return s[i]; }", "38626800 d65f03c0"),
            ("load16", "pub fn load16(s: &[u16], i: usize) -> usize requires i < s.len() ensures result == s[i] { return s[i]; }", "78627800 d65f03c0"),
            ("load32", "pub fn load32(s: &[u32], i: usize) -> usize requires i < s.len() ensures result == s[i] { return s[i]; }", "b8627800 d65f03c0"),
            ("load64", "pub fn load64(s: &[u64], i: usize) -> usize requires i < s.len() ensures result == s[i] { return s[i]; }", "f8627800 d65f03c0"),
            ("loadk", "pub fn loadk(s: &[u32]) -> usize requires s.len() > 3 ensures result == s[3] { return s[3]; }", "b9400c00 d65f03c0"),
            ("loads", "pub fn loads(s: &[i32], i: usize) -> i64 requires i < s.len() ensures result == s[i] { return s[i]; }", "b8a27800 d65f03c0"),
            ("store64", "pub fn store64(s: &mut [u64], i: usize, v: u64) -> usize requires i < s.len() ensures s[i] == v { s[i] = v; return 0; }", "f8227803 d2800000 d65f03c0"),
            ("cut8", "pub fn cut8(s: &mut [u8], v: usize) -> usize requires s.len() > 3 ensures s[3] == v % 256 { s[3] = v % 256; return 0; }", "39000c02 d2800000 d65f03c0"),
            ("total", "pub fn total(s: &[u32]) -> usize requires s.len() < 1000000 { let mut t = 0; for i in 0..s.len() { t = t.wrapping_add(s[i]); } return t; }", "d2800008 b40000a1 b8404409 8b090108 f1000421 54ffffa1 aa0803e0 d65f03c0"),
        ):
            code = [int(word, 16) for word in right.split()]
            wrong = ((0, code[0] ^ 1), (0, code[0] ^ 1 << 5), (0, code[0] ^ 1 << 16))
            self.foreign(source.encode(), name, right, wrong, ())

    def test_a_choice_of_another_compiler(self):
        source = b"""spec fn pick(a: usize, b: usize) -> usize { if a < b { b } else { a } }
pub fn most(a: usize, b: usize) -> usize
    ensures result == pick(a, b)
{
    if a < b { return b; }
    return a;
}
"""
        wrong = ((0, 0x6B01001F), (0, 0xEB02001F), (1, 0x9A813000), (1, 0x9A81B000), (1, 0x9A818400), (1, 0x1A818000), (1, 0x9A818020))
        self.foreign(source, "most", "eb01001f 9a818000 d65f03c0", wrong, ((1, 0x9A812000), (1, 0x9A803020)))
        source = b"""spec fn step(a: usize, b: usize) -> usize { if b == 7 { a + 1 } else { a } }
pub fn stepped(a: usize, b: usize) -> usize
    requires a < 1000
    ensures result == step(a, b)
{
    let mut m = a;
    if b == 7 { m = a + 1; }
    return m;
}
"""
        wrong = ((0, 0xF100203F), (1, 0x9A800400), (1, 0x9A801000), (1, 0xDA801400))
        self.foreign(source, "stepped", "f1001c3f 9a801400 d65f03c0", wrong, ())

    def test_a_range_test_of_another_compiler(self):
        source = b"""spec fn low(c: usize) -> usize { if 65 <= c && c <= 90 { c + 32 } else { c } }
pub fn folded(s: &[u8], i: usize) -> usize
    requires i < s.len()
    ensures result == low(s[i])
{
    let c = s[i];
    let mut r = c;
    if 65 <= c && c <= 90 { r = c + 32; }
    return r;
}
"""
        right = "38626808 51010509 1100810a 7100693f 1a883140 d65f03c0"
        wrong = ((0, 0x38616808), (1, 0x51010109), (2, 0x1100810B), (3, 0x7100653F), (4, 0x1A889140), (4, 0x1A883540), (4, 0x1A8A3100))
        self.foreign(source, "folded", right, wrong, ((4, 0x9A883140),))
        source = b"""spec fn low(c: usize) -> usize { if b'A' <= c && c <= b'Z' { c + 32 } else { c } }

spec fn same(a: &[u8], b: &[u8], n: usize) -> bool {
    if n == 0 { true } else { same(a, b, n - 1) && low(a[n - 1]) == low(b[n - 1]) }
}

fn lower(c: usize) -> usize
    requires c < 256
    ensures result == low(c)
{
    if b'A' <= c && c <= b'Z' { return c + 32; }
    return c;
}

lemma differs(a: &[u8], b: &[u8], i: usize, n: usize)
    requires i < n, low(a[i]) != low(b[i])
    ensures same(a, b, n) == false
{
    induction n;
}

pub fn equal_fold(a: &[u8], b: &[u8]) -> bool
    requires a.len() == b.len()
    ensures result == same(a, b, a.len())
{
    for i in 0..a.len()
        invariant same(a, b, i) == true
    {
        if lower(a[i]) != lower(b[i]) {
            differs(a, b, i, a.len());
            return false;
        }
    }
    return true;
}
"""
        right = "b4000301 d2800005 14000003 eb05003f 54000280 38656803 38656844 910004a5 51010466 11008068 12001cc6 51010487 710068df"
        right += " 12001d08 11008086 12001ce7 1a833103 12001cc6 710068ff 1a8430c4 6b03009f 54fffdc0 52800000 d65f03c0 52800020 d65f03c0"
        wrong = ((3, 0xEB05005F), (9, 0x1100806A), (12, 0x710064DF), (19, 0x1A849084), (21, 0x54FFFDC1), (22, 0x52800020))
        self.foreign(source, "equal_fold", right, wrong, ())

    def test_a_literal_shared_by_vector_and_scalar_search(self):
        source = b"""fn position(data: &[u8], start: usize) -> usize
    ensures result <= data.len(),
        result < data.len() ==> data[result] == 16,
        start <= data.len() ==> start <= result,
        data.len() <= start ==> result == data.len(),
        forall j in start..result: data[j] != 16
{
    for i in start..data.len() {
        if data[i] == 16 { return i; }
    }
    return data.len();
}
"""
        code = "aa0103e3 aa0003e1 eb03005f 54000342 cb020060 f100401f 540003c3 d1004064 aa0203e0 8b000022"
        code += " %08x 4e010db4 3dc00050 6e348e10 0f0c8610 9e660202 b50001e2 91004000 eb04001f 54000048"
        code += " 17fffff5 eb03001f 540000e2 38606822 %08x 54000041 d65f03c0 91000400 17fffff9 aa0303e0"
        code += " d65f03c0 dac00042 dac01042 d342fc42 8b020000 17fffff2 aa0203e0 17fffff0"

        def image(vector, scalar):
            return forms.image(code % (0xD280000D | vector << 5, 0xF100005F | scalar << 10))

        saved = []
        for marker in (16, 255):
            claim = source.replace(b"16", str(marker).encode())
            body = image(marker, marker)
            out = self.work / f"search-{marker}"
            proof = self.session.check(claim, body, output=out)
            self.assertEqual(proof["Image"], digest(body))
            self.assertTrue(self.session.receive(claim, out, image=body)["OK"])
            script = (out / "candidate.thy").read_text()
            start = script.index("define search_agreed ")
            end = script.index("theorem unit0:")
            decoder = script[script.index("theorem decode_group:"):script.index("theorem decode_image:")]
            saved.append((script[start:end], decoder))
        self.assertEqual(*saved)
        more = source.replace(b"== 16,", b"== 16, result < data.len() ==> data[result] <= 16,")
        self.assertTrue(self.session.check(more, image(16, 16))["OK"])
        with self.assertRaises(Rejected):
            self.session.check(more.replace(b"<= 16,", b"< 16,"), image(16, 16))
        opposite = forms.image((code % (0xD280020D, 0xF100405F)).replace("54000041", "54000040"))
        with self.assertRaises(Rejected) as refused:
            self.session.check(source, opposite)
        self.assertNotIn("a0", str(refused.exception))
        self.assertNotIn("16 < 256", str(refused.exception))
        for v, s in ((16, 255), (255, 16), (255, 255), (272, 272)):
            with self.subTest(vector=v, scalar=s), self.assertRaises(Rejected):
                self.session.check(source, image(v, s))
        with self.assertRaises(Rejected):
            self.session.receive(source, self.work / "search-16", image=image(255, 255))

    def test_a_search_of_another_compiler(self):
        source = b"""lemma sorted(v: &[u32], i: usize, n: usize)
    requires forall k in 0..v.len(): k == 0 || v[k - 1] <= v[k]
    ensures i <= n && n < v.len() ==> v[i] <= v[n]
{
    induction n;
}

pub fn lower_bound(v: &[u32], x: usize) -> usize
    requires x < 4294967296, forall i in 0..v.len(): i == 0 || v[i - 1] <= v[i]
    ensures result <= v.len(), forall i in 0..result: v[i] < x, forall i in result..v.len(): v[i] >= x
{
    let mut low = 0;
    let mut high = v.len();
    while low < high
        invariant x < 4294967296, low <= high, high <= v.len(), forall i in 0..low: v[i] < x, forall i in high..v.len(): v[i] >= x
    {
        let middle = low + (high - low) / 2;
        forall i in 0..middle: sorted(v, i, middle);
        forall i in middle..v.len(): sorted(v, middle, i);
        if v[middle] < x { low = middle + 1; } else { high = middle; }
    }
    return low;
}
"""
        right = "aa0003e5 d2800000 14000006 8b430403 b86378a4 6b02009f 540000a3 aa0303e1"
        right += " eb000023 54ffff48 d65f03c0 91000460 17fffffc"
        wrong = ((1, 0xD2800020), (3, 0x8B430003), (4, 0xB8637884), (5, 0x6B02005F), (6, 0x540000A8), (8, 0xEB00003F), (9, 0x54FFFF42), (11, 0x91000860))
        self.foreign(source, "lower_bound", right, wrong, ())
        right = "aa1f03e8 b4000121 cb080029 8b490509 b869780a 6b02015f 9a893021 9a892508"
        right += " eb01011f 54ffff23 aa0803e0 d65f03c0"
        wrong = ((3, 0x8B490909), (6, 0x9A892021), (7, 0x9A893508), (7, 0x9A892108), (8, 0xEB08003F), (9, 0x54FFFF29), (10, 0xAA0903E0))
        self.foreign(source, "lower_bound", right, wrong, ((0, 0xD2800008),))
        right = "aa1f03e8 b4000181 aa0103ea cb080149 8b490509 eb01013f 54000122 b869780b"
        right += " 6b02017f 9a89314a 9a892508 eb0a011f 54fffee3 aa0803e0 d65f03c0"
        wrong = ((5, 0xEB01015F), (5, 0xEB09003F), (6, 0x54000123), (6, 0x54000121), (6, 0x540000E2), (9, 0x9A892140), (12, 0x54FFFF03))
        self.foreign(source, "lower_bound", right, wrong, ((5, 0xEB0A013F),))

    def test_narrow_arguments_of_another_compiler(self):
        source = b"""lemma sorted(v: &[u32], i: usize, n: usize)
    requires forall k in 0..v.len(): k == 0 || v[k - 1] <= v[k]
    ensures i <= n && n < v.len() ==> v[i] <= v[n]
{
    induction n;
}

pub fn lower_bound(v: &[u32], x: u32) -> usize
    requires forall i in 0..v.len(): i == 0 || v[i - 1] <= v[i]
    ensures result <= v.len(), forall i in 0..result: v[i] < x, forall i in result..v.len(): v[i] >= x
{
    let mut low = 0;
    let mut high = v.len();
    while low < high
        invariant low <= high, high <= v.len(), forall i in 0..low: v[i] < x, forall i in high..v.len(): v[i] >= x
    {
        let middle = low + (high - low) / 2;
        forall i in 0..middle: sorted(v, i, middle);
        forall i in middle..v.len(): sorted(v, middle, i);
        if v[middle] < x { low = middle + 1; } else { high = middle; }
    }
    return low;
}
"""
        words = "aa1f03e8 b4000121 cb080029 8b490509 b869780a 6b02015f 9a893021 9a892508"
        words += " eb01011f 54ffff23 aa0803e0 d65f03c0"
        wrong = ((5, 0xEB02015F), (4, 0xF869780A), (6, 0x9A892021))
        self.foreign(source, "lower_bound", words, wrong, ())
        source = b"""pub fn copy_until(out: &mut [u8], s: &[u8], x: u8) -> usize
    requires out.len() == s.len()
    ensures result <= s.len(), forall j in 0..result: out[j] == s[j],
        forall j in 0..s.len(): j + 1 < result ==> s[j] != x,
        result < s.len() ==> result > 0 && s[result - 1] == x
{
    for i in 0..s.len()
        invariant forall j in 0..i: out[j] == s[j], forall j in 0..i: s[j] != x
    {
        out[i] = s[i];
        if s[i] == x { return i + 1; }
    }
    return s.len();
}
"""
        words = "aa0003e5 aa0303e0 b4000183 12001c83 d2800001 14000003 eb01001f"
        words += " 540000e0 38616844 382168a4 91000421 6b04007f 54ffff41 aa0103e0 d65f03c0"
        self.foreign(source, "copy_until", words, ((3, 0xAA0403E3), (3, 0x12003C83), (12, 0x54FFFF40)), ((11, 0xEB04007F),))
        forms.adopted(self.session, self.work, source, words)

    def unread(self, *args, **more):
        with self.assertRaises((Rejected, forms.tool().Told)):
            forms.adopted(self.session, self.work, *args, **more)

    def test_forms_of_other_compilers(self):
        for k, (source, words, wrong) in enumerate(forms.FORMS):
            out = self.work / f"form-{k}"
            with self.subTest(words=words):
                _, text, _ = forms.adopted(self.session, self.work, source, words, None, out=out)
                self.assertTrue(self.session.receive(None, out, interface=text)["OK"])
            for at, word in wrong:
                with self.subTest(words=words, at=at, word=hex(word)):
                    self.unread(source, forms.changed(words, at, word), None)

    def test_narrow_arguments_on_macos(self):
        for source, said, words, wrong in forms.NARROW:
            with self.subTest(words=words):
                receipt, _, told = forms.adopted(self.session, self.work, source, words, said, apple=True)
                self.assertEqual(", ".join(told.macos), said)
                self.assertEqual("for macOS only: the caller has extended" in told.told(), bool(said))
                if said:
                    self.unread(source, words, said, apple=False)
                    self.unread(source, words, "", apple=True)
            for at, word in wrong:
                with self.subTest(words=words, at=at, word=hex(word)):
                    self.unread(source, forms.changed(words, at, word), said, apple=True)
        source, _, words, _ = forms.NARROW[3]
        for said in ("a: char, b: char", "a: unsigned char, b: char"):
            with self.subTest(said=said):
                self.unread(source, words, said, apple=True)
        for source, said, words, _ in forms.NARROW:
            if said:
                with self.subTest(guessed=said):
                    _, _, told = forms.adopted(self.session, self.work, source, words, None, apple=True)
                    self.assertEqual(", ".join(told.macos), said)
                    self.unread(source, words, None, apple=False)

    def test_a_proof_for_macos_is_told_apart(self):
        source, _, words, _ = forms.NARROW[1]
        row = functions(source.decode())["either"]
        kinds = [{}, {"c": "char"}, {"c": "unsigned char"}]
        pages = [row.page(kind).encode() for kind in kinds]
        for own in (1, 2):
            out = self.work / f"apart-{own}"
            forms.adopted(self.session, self.work, source, words, f"c: {kinds[own]['c']}", out=out, apple=True)
            for k, text in enumerate(pages):
                with self.subTest(own=own, page=k):
                    if k == own:
                        self.assertTrue(self.session.receive(None, out, interface=text)["OK"])
                    else:
                        with self.assertRaises(Rejected):
                            self.session.receive(None, out, interface=text)
        head = b"fn f(c: u8, n: usize) -> usize macos "
        for said, words in (
            (b"c: int", "'macos' names the C type of an argument"),
            (b"n: char", "'n: char' is none"),
            (b"c: short", "'c: short' is none"),
            (b"c: unsigned bool", "'macos' names the C type of an argument"),
            (b"c: char, c: char", "'macos' names 'c' twice"),
        ):
            with self.subTest(said=said), self.assertRaisesRegex(Rejected, f"^line [0-9]+: .*{words}"):
                self.session.check(head + said + b" { return n; }")

    def test_a_known_length_of_another_compiler(self):
        source = b"""pub fn last(key: &[u8; 32]) -> usize ensures result == key[31] { return key[31]; }
"""
        words = "39407c00 d65f03c0"
        wrong = ((0, 0x39408000), (0, 0x39407800), (0, 0x38616800))
        self.foreign(source, "last", words, wrong, ())
        loose = b"""pub fn last(key: &[u8]) -> usize requires key.len() == 32 ensures result == key[31] { return key[31]; }
"""
        self.foreign(source.replace(b"32]", b"33]"), "last", words, wrong[1:], ())
        code = b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())
        self.session.check(self.session.choose(loose, "last", ()), image=code)
        with self.assertRaises(Rejected):
            self.session.check(self.session.choose(source.replace(b"32]", b"31]"), "last", ()), image=code)
        source = b"""pub fn plus(key: &[u8; 4], n: usize) -> usize
    requires n < 9
    ensures result == key[0] + n
{
    return key[0] + n;
}
"""
        self.foreign(source, "plus", "39400002 8b010040 d65f03c0", ((1, 0x8B020040), (0, 0x39400402)), ())
        source = b"""struct Window { base: u64, low: u32, high: u32 }
pub fn given(w: &[Window; 1]) -> usize
    ensures result == w[0].base
{
    return w[0].base;
}
"""
        self.foreign(source, "given", "f9400000 d65f03c0", ((0, 0xF9400400), (0, 0xB9400000)), ())
        for words in ("f9400000 f9400000 d65f03c0", "f9400001 b9400800 38606820 d65f03c0"):
            code = b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())
            with self.subTest(words=words), self.assertRaisesRegex(Rejected, "the code follows 'w.0..base' as a pointer, and here it is a number"):
                self.session.check(self.session.choose(source, "given", ()), image=code)

    def test_code_without_a_result(self):
        source = b"""pub fn wipe(s: &mut [u8]) -> usize
    ensures forall i in 0..s.len(): s[i] == 7
{
    for i in 0..s.len()
        invariant forall j in 0..i: s[j] == 7
    {
        s[i] = 7;
    }
    return 0;
}
"""
        words = "b40000c1 8b010001 528000e2 38001402 eb01001f 54ffffc1 d65f03c0"
        self.foreign(source, "wipe", words, ((2, 0x52800102), (3, 0x38002402), (1, 0xCB010001)), ())
        code = b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())
        said = source.replace(b"s[i] == 7\n{", b"s[i] == 7, result == 0\n{", 1)
        self.assertNotEqual(said, source)
        with self.assertRaises(Rejected):
            self.session.check(self.session.choose(said, "wipe", ()), image=code)

    def test_a_named_length_of_another_compiler(self):
        """One number for two pointers, as in C, and pages that mean another number."""
        source = b"""pub fn copy(dst: &mut [u8; n], src: &[u8; n], n: usize) -> usize
    ensures result == n, forall i in 0..n: dst[i] == src[i]
{
    for i in 0..n
        invariant forall j in 0..i: dst[j] == src[j]
    {
        dst[i] = src[i];
    }
    return n;
}
"""
        words = "b40000c2 aa0203e8 38401429 38001409 f1000508 54ffffa1 aa0203e0 d65f03c0"
        wrong = ((1, 0x91000448), (2, 0x38402429), (4, 0xF1000908), (6, 0xAA0103E0), (0, 0xB40000C1))
        self.foreign(source, "copy", words, wrong, ())
        code = b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())
        others = (
            source.replace(b"src: &[u8; n], n: usize", b"src: &[u8; m], n: usize, m: usize"),
            source.replace(b"dst: &mut [u8; n], src: &[u8; n], n: usize", b"n: usize, dst: &mut [u8; n], src: &[u8; n]"),
            source.replace(b"[u8; n]", b"[u8]").replace(b"    ensures", b"    requires dst.len() == n, src.len() == n\n    ensures"),
        )
        for other in others:
            with self.subTest(other=other[:90]), self.assertRaises(Rejected):
                self.session.check(self.session.choose(other, "copy", ()), image=code)
        source = b"""pub fn first(n: usize, s: &[u32; n]) -> usize
    requires n > 0
    ensures result == s[0]
{
    return s[0];
}
"""
        self.foreign(source, "first", "b9400020 d65f03c0", ((0, 0xF9400020), (0, 0xB9400420), (0, 0xB9400000)), ())
        source = b"pub fn size(s: &[u8; n], n: u32) -> usize ensures result == n { return n; }"
        code = b"".join(int(word, 16).to_bytes(4, "little") for word in ("aa0103e0", "d65f03c0"))
        with self.assertRaisesRegex(Rejected, "the bits above n can hold anything"):
            self.session.check(self.session.choose(source, "size", ()), image=code)

    def test_a_formula_as_a_length(self):
        """Twice as many elements, or one more, in own code, in calls and in code of another compiler."""
        source = b"""pub fn double(dst: &mut [u8; 2 * n], src: &[u8; n], n: usize) -> usize
    ensures result == 2 * n, forall i in 0..n: dst[2 * i] == src[i]
{
    for i in 0..n
        invariant forall j in 0..i: dst[2 * j] == src[j]
    {
        dst[2 * i] = src[i];
        dst[2 * i + 1] = 0;
    }
    return dst.len();
}

pub fn close(text: &mut [u16; n + 1], n: usize) -> usize
    ensures result == n, text[n] == 0, forall i in 0..n: text[i] == old(text[i])
{
    text[n] = 0;
    return n;
}

pub fn odd(n: usize, a: &[u32; n * 2 + 1]) -> usize
    ensures result == a[2 * n]
{
    return a[2 * n];
}

pub fn fixed(d: &mut [u8], s: &[u8]) -> usize
    requires d.len() == 8, s.len() == 4
    ensures result == 8, d[6] == s[3]
{
    return double(d, s, 4);
}

pub fn parts(d: &mut [u8], s: &[u8], k: usize, w: &mut [u16]) -> usize
    requires d.len() >= 20 + 2 * k, s.len() >= k + 3, k < 1000, w.len() > k
    ensures result == 2 * k, w[k] == 0
{
    let a = double(d[20..20 + 2 * k], s[3..3 + k], k);
    close(w[0..k + 1], k);
    return a;
}
"""
        for name in ("double", "close", "odd", "fixed", "parts"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name, ()))
        for name, old, new in (
            ("double", b"[u8; 2 * n]", b"[u8; n]"),
            ("close", b"[u16; n + 1]", b"[u16; n]"),
            ("odd", b"n * 2 + 1", b"n * 2"),
            ("fixed", b"d.len() == 8", b"d.len() == 9"),
            ("parts", b"w[0..k + 1], k", b"w[0..k + 1], k + 1"),
        ):
            self.assertEqual(source.count(old), 1)
            with self.subTest(name=name, new=new), self.assertRaisesRegex(Rejected, "cannot prove (access|length)|is a slice of"):
                self.session.check(self.session.choose(source.replace(old, new), name, ()))
        given = {
            "double": "b4000102 91000408 aa0203e9 3840142a 381ff10a 3800251f f1000529 54ffff81 d37ff840 d65f03c0",
            "close": "7821781f aa0103e0 d65f03c0",
            "odd": "d37df008 b8686820 d65f03c0",
        }
        for name, words in given.items():
            code = b"".join(int(word, 16).to_bytes(4, "little") for word in words.split())
            with self.subTest(given=name):
                self.session.check(self.session.choose(source, name, ()), image=code)
        for name, old, new in (
            ("double", "381ff10a", "3800010a"),
            ("double", "3800251f", "3800351f"),
            ("double", "d37ff840", "aa0203e0"),
            ("close", "7821781f", "7821581f"),
            ("close", "7821781f", "b821781f"),
            ("odd", "d37df008", "d37ef008"),
            ("odd", "b8686820", "f8686820"),
        ):
            self.assertIn(old, given[name])
            code = b"".join(int(word, 16).to_bytes(4, "little") for word in given[name].replace(old, new).split())
            with self.subTest(name=name, new=new), self.assertRaises(Rejected):
                self.session.check(self.session.choose(source, name, ()), image=code)

    def test_a_length_named_in_the_type(self):
        copy = b"""fn copy(dst: &mut [T; n], src: &[T; n], n: usize) -> usize
    ensures result == n, forall i in 0..n: dst[i] == src[i]
{
    for i in 0..dst.len()
        invariant forall j in 0..i: dst[j] == src[j]
    {
        dst[i] = src[i];
    }
    return src.len();
}
"""
        for cell in (b"u8", b"u16", b"u32", b"u64"):
            with self.subTest(cell=cell):
                self.session.check(self.session.choose(b"pub " + copy.replace(b"T;", cell + b";"), "copy", ()))
        copy = copy.replace(b"T;", b"u8;")
        calls = copy + b"""pub fn calls(d: &mut [u8], s: &[u8], k: usize) -> usize
    requires k + 4 <= s.len(), d.len() == s.len()
    ensures result == k + 4, forall i in 4..k + 4: d[i] == s[i]
{
    let a = copy(d[4..4 + k], s[4..4 + k], k);
    return a + copy(d[0..4], s[0..4], 4);
}
"""
        mixed = b"""pub fn mixed(n: u16, wide: &[u32; n], m: usize, small: &mut [u8; n], more: &[u8; m]) -> usize
    requires n >= 2, m >= 1
    ensures result == wide[1] + more[0], small[1] == more[0], small[0] == old(small[0])
{
    small[1] = more[0];
    return wide[1] + more[0];
}
"""
        for name, source in (("calls", calls), ("mixed", mixed)):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name, ()))
        plain = "pub fn f({}) -> usize {{ return {}; }}"
        for source, words in (
            (calls.replace(b"s[4..4 + k], k)", b"s[4..5 + k], k)"), "line 15: "),
            (calls.replace(b"s[4..4 + k], k)", b"s[4..4 + k], k + 1)"), "line 15: cannot prove length"),
            (calls.replace(b"copy(d[0..4], s[0..4], 4)", b"copy(d[0..4], d[0..4], 4)"), "two slices of (a|this) call overlap"),
            (plain.format("s: &[u8; n], n: usize", "s[n]"), "cannot prove access"),
            (plain.format("s: &[u8; n], n: usize", "s[0]"), "cannot prove access"),
            (plain.format("s: &[u8; n], n: usize, m: usize", "s[m]"), "cannot prove access"),
            (plain.format("s: &[u8; m], t: &[u8; n], n: usize, m: usize", "if m > 0 { t[0] } else { 0 }"), "."),
            (plain.format("s: &[u8; n], n: i64", "0"), "the length of 's' is a usize, u8, u16, u32 or u64, and 'n' has another type"),
            (plain.format("s: &[u8; n], n: bool", "0"), "the length of 's' is a usize, u8, u16, u32 or u64, and 'n' has another type"),
            (plain.format("s: &[u8; n], ghost n: usize", "0"), "the length of 's' has to be passed, and 'n' is a ghost"),
            (plain.format("s: &[u8; n], n: &[u8]", "0"), "the length of 's' is a number, and 'n' is a slice"),
            (plain.format("s: &[u16; 4611686018427387903 * n + 1], n: usize", "0"), "the length of 's' would be too large for memory if 'n' is 1"),
            (plain.format("s: &[u8; k], n: usize", "0"), "the length of 's' names 'k', and that is no constant and no number among the parameters"),
            (plain.format("s: &[u8; 2 * n], n: usize", "s[2 * n]"), "cannot prove access"),
            (plain.format("s: &[u8; n + 1], n: usize", "s[n + 1]"), "cannot prove access"),
            (plain.format("s: &[u8; 2 * n + m], n: usize, m: usize", "0"), "a formula such as '2 [*] n [+] 1' with one parameter, not '2 [*] n [+] m'"),
            (plain.format("s: &[u8; n * n], n: usize", "0"), "with one parameter, not 'n [*] n'"),
            (plain.format("s: &[u8; n - 1], n: usize", "0"), "with one parameter, not 'n - 1'"),
            (plain.format("s: &[u8; 0 * n], n: usize", "0"), "with one parameter, not '0 [*] n'"),
            (plain.format("s: &[u8; 2 * k], n: usize", "0"), "the length of 's' names 'k'"),
            ("const n: usize = 4; " + plain.format("s: &[u8; n], n: usize", "0"), "'n' is a constant, choose another name"),
        ):
            source = source if isinstance(source, bytes) else source.encode()
            name = re.findall(rb"pub fn (\w+)", source)[-1].decode()
            with self.subTest(words=words, source=source[-120:]), self.assertRaisesRegex(Rejected, words):
                self.session.check(self.session.choose(source, name, ()))

    def test_a_length_in_the_type(self):
        first = b"""fn first(key: &[u8; 4], n: u8) -> usize
    ensures result == key[0] + n
{
    return key[0] + n;
}
"""
        inside = b"""pub fn inside(s: &[u8], key: &[u8; 4]) -> usize
    requires s.len() >= 9
    ensures result == s[5] + key[0] + 3
{
    let a = first(s[5..9], 1);
    return a + first(key, 2);
}
"""
        both = b"""fn both(a: &mut [u8; 4], b: &mut [u8; 4]) -> usize
    ensures a[0] == 1, b[0] == 2
{
    a[0] = 1;
    b[0] = 2;
    return 0;
}
pub fn apart(s: &mut [u8]) -> usize
    requires s.len() >= 8
    ensures s[0] == 1, s[4] == 2
{
    return both(s[0..4], s[4..8]);
}
"""
        room = b"""fn fill(out: &mut [u8; 16], x: u8) -> usize
    ensures forall i in 0..out.len(): out[i] == x
{
    for i in 0..out.len()
        invariant forall j in 0..i: out[j] == x
    {
        out[i] = x;
    }
    return 0;
}
pub fn room(out: &mut [u8; 16], x: u8) -> usize
    stack 64
    ensures result == x, out[3] == x
{
    let mut own: [u8; 16];
    fill(own, x);
    fill(out, x);
    return own[7];
}
"""
        sum = b"""spec fn total(s: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
}
pub fn sum(key: &[u8; 16]) -> usize
    ensures result == total(key, 16), result == total(key, key.len())
{
    let mut t = 0;
    for i in 0..16
        invariant t == total(key, i), t <= 255 * i
    {
        t = t + key[i];
    }
    return t;
}
"""
        find = b"""pub fn find(key: &[u8; 64], x: u8) -> usize
    ensures result <= 64, forall i in 0..result: key[i] != x, result < 64 ==> key[result] == x
{
    for i in 0..key.len()
        invariant forall j in 0..i: key[j] != x
    {
        if key[i] == x { return i; }
    }
    return 64;
}
"""
        for name, source in (("inside", first + inside), ("apart", both), ("room", room), ("sum", sum), ("find", find)):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name, ()))
        plain = "pub fn f(key: &[u8; {}]) -> usize {{ return {}; }}"
        for source, words in (
            (first + inside.replace(b"5..9", b"5..8"), "line 10: 'key' is a slice of 4 elements and gets 3"),
            (first + inside.replace(b"s[5..9]", b"s"), r"line 10: cannot prove length \(s.len\(\) == 4\)"),
            (both.replace(b"4..8]", b"3..7]"), "line 12: two slices of this call overlap"),
            (plain.format(4, "key[4]").encode(), r"line 1: cannot prove access \(4 < 4\)"),
            (plain.format(0, "1").encode(), "line 1: a slice with its length in the type has at least one element"),
            (plain.format(1 << 63, "1").encode(), "line 1: a slice has less than 2.63 bytes"),
            (b"pub fn f(key: &[u8; 4]) -> usize { key[0] = 1; return 0; }", "line 1: 'key' is not a writable range"),
            (b"spec fn g(s: &[u8; 4]) -> usize { s[0] } pub fn f(a: usize) -> usize { return a; }", "line 1: "),
        ):
            name = re.findall(rb"pub fn (\w+)", source)[-1].decode()
            with self.subTest(words=words), self.assertRaisesRegex(Rejected, words):
                self.session.check(self.session.choose(source, name, ()))

    def test_a_first_turn_of_another_compiler(self):
        source = b"""spec fn same(a: &[u8], b: &[u8], n: usize) -> bool { if n == 0 { true } else { same(a, b, n - 1) && a[n - 1] == b[n - 1] } }

lemma differs(a: &[u8], b: &[u8], i: usize, n: usize)
    requires i < n, a[i] != b[i]
    ensures same(a, b, n) == false
{
    induction n;
}

pub fn equal(a: &[u8], b: &[u8]) -> bool
    requires a.len() == b.len()
    ensures result == same(a, b, a.len())
{
    for i in 0..a.len()
        invariant same(a, b, i)
    {
        if a[i] != b[i] {
            differs(a, b, i, a.len());
            return false;
        }
    }
    return true;
}
"""
        right = "b4000221 39400008 39400049 6b09011f 540001e1 52800029 aa0903e8 eb09003f 540000c0 3868680a 3868684b"
        right += " 91000509 6b0b015f 54ffff20 eb01011f 1a9f37e0 d65f03c0 52800020 d65f03c0 52800000 d65f03c0"
        wrong = ((1, 0x39400408), (4, 0x540001E0), (5, 0x52800049), (5, 0x52800009), (7, 0xEB02003F), (9, 0x3868684A), (11, 0x91000909))
        wrong += ((13, 0x54FFFF21), (15, 0x1A9F27E0), (17, 0x52800000), (19, 0x52800020))
        self.foreign(source, "equal", right, wrong, ((7, 0xEB08003F),))
        tested = "eb03003f 54000281 " + right
        self.foreign(source, "equal", tested, ((0, 0xEB02003F), (1, 0x54000280), (1, 0x54000289)), ((1, 0x54000283), (1, 0x54000288)))

    def test_the_page_about_a_c_function(self):
        source = (ROOT / "docs/c.md").read_text().split("```pel\n")[1].split("```")[0].encode()
        words = "b4000161 aa0003e8 d2800000 38606909 7100bd3f 540000a0 91000400"
        words += " eb00003f 54ffff61 aa0103e0 d65f03c0 d2800000 d65f03c0"
        wrong = ((3, 0x38616909), (4, 0x7100B93F), (6, 0x91000800), (8, 0x54FFFF69), (11, 0xD2800020))
        self.foreign(source, "name_end", words, wrong, ((9, 0xAA0003E0),))

    def test_a_pointer_of_another_compiler(self):
        source = b"""pub fn gray(out: &mut [u8], s: &[u8]) -> usize
    requires s.len() % 4 == 0, out.len() == s.len() / 4
    ensures result == out.len(),
        forall j in 0..out.len(): out[j] == (77 * s[4 * j] + 150 * s[4 * j + 1] + 29 * s[4 * j + 2] + 128) / 256
{
    for i in 0..out.len()
        ensures out[i] == (77 * s[4 * i] + 150 * s[4 * i + 1] + 29 * s[4 * i + 2] + 128) / 256
    {
        out[i] = 77 * s[4 * i] + 150 * s[4 * i + 1] + 29 * s[4 * i + 2] + 128 >> 8;
    }
    return out.len();
}
"""
        right = "aa0003e6 d342fc60 b4000220 8b00084a 528009a9 528012c8 528003a7 39400445"
        right += " 91001042 385fc044 385fe041 1b087ca5 1b091484 1b071021 11020021 13087c21 380014c1 eb02015f 54fffea1 d65f03c0"
        wrong = ((1, 0xD343FC60), (2, 0xB4000200), (4, 0x528009C9), (7, 0x39400845), (8, 0x91001442), (9, 0x385FC045), (12, 0x1B081484), (14, 0x11020421), (15, 0x13087C22), (16, 0x380024C1), (15, 0x17087C21), (18, 0x54FFFEC1))
        self.foreign(source, "gray", right, wrong, ())
        right = "aa0003e5 d342fc60 b4000240 8b000849 528009a8 528012c7 528003a6 d503201f"
        right += " 39400441 91001042 385fc044 1b077c21 1b080484 385fe041 1b061021 11020021 13087c21 380014a1 eb02013f 54fffea1 d65f03c0"
        wrong = ((7, 0x14000002), (18, 0x380024A1))
        self.foreign(source, "gray", right, wrong, ())

    def test_a_contract_with_a_stack_covers_signals(self):
        half = b"fn half(a: usize) -> usize ensures result == a / 2 { return a / 2; } "
        table = b"const T: [u8; 4] = [1, 2, 3, 4]; "
        nine = b", ".join(b"%c: usize" % k for k in b"abcdefghi")
        for source in (
            b"fn f(a: usize) -> usize stack 64 ensures result == a / 4 { let x = half(a); return half(x); }",
            b"fn f(a: usize) -> (usize, usize) stack 64 ensures result.0 == a / 2 { let x = half(a); let y = half(x); return (x, y); }",
            b"fn f(a: u8) -> u8 stack 64 ensures result as usize <= a as usize { let x = half(a as usize); return x as u8; }",
            b"fn f(" + nine + b") -> usize stack 64 ensures result == i / 4 { let x = half(i); return half(x); }",
            b"fn f(a: usize) -> usize stack 64 requires a < 4 ensures result == T[a] / 2 { return half(T[a] as usize); }",
            b"fn f(a: usize, ghost g: usize) -> usize stack 64 ensures g == a ==> result == g / 2 { return half(a); }",
        ):
            with self.subTest(source=source):
                source = table + half + b"\n" + source
                self.session.check(source)
                claim = self.session.compiler.render(("reference.thy",), "reference", source, OUTPUT)[0].decode()
                self.assertRegex(claim, r"define request image = .*\bcovered 16 ")
                self.assertNotIn("conforms", claim.split("define request ")[1])
                self.assertIn("the same holds if signal handlers run", contract.functions(source.decode())["f"].told())
        for source in (
            b"fn f(a: usize) -> usize stack 64 cleared { return a; }",
            b"fn f(a: usize) -> usize with io stack 64 { return a; }",
        ):
            told = contract.functions(source.decode())["f"].told()
            self.assertNotIn("signal handlers run", told)
            self.assertIn("what happens if a signal handler runs on this stack during the call", told)

    def test_no_name_of_a_page_hides_another(self):
        head = b"fn f(n: usize) -> usize requires n < 4 ensures "
        source = head + b"result == 0 { return 0; }"
        for text, cause in (
            (b"const result: usize = 7; " + head + b"result > n;", "'result' is what a function returns"),
            (b"const n: usize = 3; " + head + b"result == n;", "'n' is a constant"),
            (b"const k: usize = 3; spec fn g(k: usize) -> usize { k + 1 } " + head + b"result == g(n);", "'k' is a constant"),
            (b"const j: usize = 3; " + head + b"forall j in 0..n: result <= j;", "'j' is a constant"),
            (b"const n: [u8; 2] = [1, 2]; " + head + b"result == n;", "repeated binding 'n'"),
            (b"fn f(n: usize) -> (usize, usize, usize) ensures result.0 == n;", "at most two results"),
            (b"fn f(n: usize) -> (usize, usize) requires n < 4 ensures result.0 == 0;", "different numbers of results"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(Rejected, "^line 1: .*" + cause):
                self.session.check(source, interface=text)

    def test_a_page_names_every_result(self):
        for kind, word in ((b"usize", b"a"), (b"u8", b"a as usize")):
            head = b"fn f(a: " + kind + b") -> (usize, usize) requires a < 100 ensures result.0 == " + word + b", result.1 == " + word + b" + 1"
            source = head + b" { return (" + word + b", " + word + b" + 1); }"
            with self.subTest(kind=kind):
                out = self.work / f"pair-{kind.decode()}"
                self.session.check(source, output=out, interface=head + b";", compact=True)
                self.assertTrue(self.session.receive(None, out, interface=head + b";")["OK"])
                for old, new in ((b" + 1", b" + 2"), (b"result.0 ==", b"result.0 + 1 =="), (b"result.1", b"result.0")):
                    wrong = head.replace(old, new) + b";"
                    with self.assertRaisesRegex(Rejected, "the source does not establish the selected contract"):
                        self.session.check(source, interface=wrong)
                    with self.assertRaises(Rejected):
                        self.session.receive(None, out, interface=wrong)
        spec = b"spec fn gain(v: &[i32], n: usize) -> usize { if n == 0 { 0 } else { gain(v, n - 1) + if v[n - 1] >= 0 { 1 } else { 0 } } } "
        head = b"fn f(v: &[i32]) -> i64 requires v.len() > 0 ensures result == v[0] as i64, gain(v, 0) == 0"
        source = spec + head + b" { return v[0] as i64; }"
        self.session.check(source, interface=spec + head + b";")
        with self.assertRaisesRegex(Rejected, "the source does not establish the selected contract"):
            self.session.check(source, interface=spec.replace(b">= 0", b"> 0") + head + b";")

    def test_general_preconditions(self):
        low = b"""spec fn low(c: u8) -> bool { c < 128 && c >= 5 }
        fn top(s: &[u8], n: usize) -> usize
            requires forall j in 0..s.len(): low(s[j]) == true, n + 2 < s.len()
            ensures result < 128, result == s[n]
        {
            return s[n];
        }"""
        self.session.check(low)
        pick = b"""spec fn total(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
        }
        fn pick(s: &[u8], n: usize) -> usize
            requires n < s.len() || n == 7 && s.len() == 3
            ensures n < s.len() ==> total(s, n + 1) == total(s, n) + result
        {
            if n < s.len() { return s[n]; }
            return 0;
        }"""
        self.session.check(pick)
        self.session.check(pick.replace(b"&& s.len() == 3", b"&& total(s, n) == 3"))
        self.session.check(
            pick.replace(b"|| n == 7 && s.len() == 3", b", total(s, n) == 3")
        )
        calls = b"""spec fn total(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
        }

        fn add(s: &[u8], from: usize, to: usize, start: usize) -> usize
            requires from <= to, to <= s.len(), start == total(s, from), s.len() < 100000, start <= from * 255
            ensures result <= to * 255, result == total(s, to), forall j in from..to: s[j] <= 255, from < s.len() ==> s[from] <= 255
        {
            let mut n = start;
            let mut i = from;
            while i < to
                invariant from <= i, i <= to, n == total(s, i), n <= i * 255
            {
                n = n + s[i];
                i = i + 1;
            }
            return n;
        }

        fn both(out: &mut [u8], s: &[u8]) -> usize
            requires s.len() < 100000, out.len() >= 8, s.len() > 10
            ensures result == total(s, s.len()), out.read_u32_le(0) == 7
        {
            out.write_u32_le(0, 7);
            let a = add(s, 0, 10, 0);
            let b = add(s, 10, s.len(), a);
            return b;
        }"""
        self.session.check(calls)
        for source, old, new, cause in (
            (low, b"n + 2 < s.len()", b"n < s.len() || n > 3", "access"),
            (low, b"c < 128 &&", b"c < 129 &&", "postcondition"),
            (low, b"n + 2 < s.len()", b"n < s.len() && n > s.len()", "witness"),
            (
                pick,
                b"|| n == 7 && s.len() == 3",
                b", total(s, n) == 3, total(s, n) == 4",
                "witness",
            ),
            (
                calls,
                b"let a = add(s, 0, 10, 0)",
                b"let a = add(s, 0, 10, 1)",
                "precond",
            ),
            (calls, b"add(s, 10, s.len(), a)", b"add(s, 11, s.len(), a)", "precond"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new, 1))

    def test_json_tape(self):
        source = example("tape")
        exe = self.link(
            CORE / "tests/tape.c", "tape", {"parse": {}}, sources={"parse": source}
        )
        texts = json_texts()
        data = b"".join(struct.pack("=I", len(t)) + t for t in texts)
        out = subprocess.run(
            [exe], input=data, capture_output=True, check=True, timeout=20
        ).stdout
        token = re.compile(rb'"(?:[^"\\]|\\.)*"|[{}\[\]]|[^\s{}\[\],:"]+', re.DOTALL)
        wanted = []
        for text in texts:
            if json_valid(text):
                found = [m.start() for m in token.finditer(text)]
                wanted.append(struct.pack(f"=Q{len(found)}I", len(found), *found))
            else:
                wanted.append(struct.pack("=Q", 2**64 - 1))
        self.assertEqual(out, b"".join(wanted))

    def test_json_tape_mutants(self):
        source = example("tape")
        for old, new, cause in (
            (b"tape[n] = at", b"tape[n] = i", "inv"),
            (
                b"i = quoted(s, i, stack, KTEXT)",
                b"i = quoted(s, i, stack, TEXT)",
                "precondition",
            ),
            (b"requires s.len() < 4294967296, ", b"requires ", "narrowing"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1), cause)

    def test_hash_table(self):
        sources = {name: example(name) for name in ("probe", "insert")}
        exe = self.link(
            CORE / "tests/table.c", "table", dict.fromkeys(sources, {}), sources=sources
        )
        rng = random.Random(7)
        for mask in (0, 1, 2, 7, 12, 63):
            known, ops, wanted = {}, [], []
            keys = [rng.randrange(1, 2**64) for _ in range(mask + 3)]
            keys += [1, 2**64 - 1, 2**32]
            for _ in range(4000):
                key, value = rng.choice(keys), rng.getrandbits(64)
                write = rng.random() < 0.3
                ops.append(struct.pack("=3Q", write, key, value))
                if not write:
                    wanted.append((key in known, known.get(key, 0)))
                    continue
                fits = key in known or len(known) <= mask
                if fits:
                    known[key] = value
                wanted.append((fits, 0))
            data = struct.pack("=Q", mask) + b"".join(ops)
            out = subprocess.run(
                [exe], input=data, capture_output=True, check=True, timeout=20
            ).stdout
            self.assertEqual(out, b"".join(struct.pack("=2Q", *w) for w in wanted))

    def test_hash_table_mutants(self):
        for name, old, new, cause in (
            ("probe", b"if i > mask { i = 0; }", b"", "invariant"),
            ("probe", b"if found == 0 {", b"if found == 1 {", "cannot prove"),
            (
                "insert",
                b"t[i * 2] = k;",
                b"t[i * 2] = v;",
                "cannot prove",
            ),
            (
                "insert",
                b"t[result * 2 + 1] == v",
                b"t[result * 2] == v",
                "postcondition",
            ),
            ("insert", b"if found == 0 {", b"if found < 2 {", "cannot prove"),
        ):
            source = example(name)
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1), cause)

    def test_typed_slices(self):
        names = ("order", "total32", "copy64", "split32")
        sources = {n: (CORE / f"tests/typed/{n}.pel").read_bytes() for n in names}
        exe = self.link(
            CORE / "tests/typed.c", "typed", dict.fromkeys(names, {}), sources=sources
        )
        subprocess.run([exe], check=True, timeout=300)
        read = b"""fn get(t: &[u64], i: usize) -> usize
            requires i < t.len()
            ensures result == t[i]
        {
            return t[i];
        }"""
        write = b"""fn put(t: &mut [u16], x: usize) -> usize
            requires 1 < t.len(), x < 65536
            ensures result == 0, t[1] == x
        {
            t[1] = x;
            return 0;
        }"""
        self.session.check(read)
        self.session.check(write)
        for source, old, new, cause in (
            (read, b"i < t.len()", b"i <= t.len()", "access"),
            (read, b"== t[i]", b"== t.read_u32_le(i)", "by index"),
            (write, b", x < 65536", b"", "narrowing"),
            (write, b"t[1] == x", b"t[0] == x", "postcondition"),
            (sources["total32"], b"s: &[u32]) ->", b"s: &[u64]) ->", "element type"),
            (sources["total32"], b"&[u32]", b"&[u64]", "addition"),
            (
                sources["split32"],
                b"fill(out: &mut [u32]",
                b"fill(out: &mut [u16]",
                "element type",
            ),
            (
                sources["copy64"],
                b"d.len() >= s.len()",
                b"d.len() >= s.len() / 2",
                "access",
            ),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new))

    def test_spilled_values(self):
        names = ("sum20", "mirror", "mixes")
        sources = {n: (CORE / f"tests/spill/{n}.pel").read_bytes() for n in names}
        exe = self.link(
            CORE / "tests/spill.c", "spill", dict.fromkeys(names, {}), sources=sources
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new in (
            ("sum20", b"+ x0 + b + a;", b"+ x1 + b + a;"),
            ("mirror", b"out[3] = x10;", b"out[3] = x11;"),
            ("mixes", b"mix(x0, x1)", b"mix(x1, x0)"),
        ):
            self.assertIn(old, sources[name])
            with (
                self.subTest(new=new),
                self.assertRaisesRegex(Rejected, "postcondition"),
            ):
                self.session.check(sources[name].replace(old, new))

    def test_shared_nodes(self):
        exe = self.link(
            CORE / "tests/nodes.c",
            "nodes",
            {"intern": {}},
            sources={"intern": example("nodes")},
        )
        subprocess.run([exe], check=True, timeout=300)
        source = example("nodes")
        for old, new in (
            (b"slot: at }", b"slot: n }"),
            (b"a[n] = Node { key: k,", b"a[n] = Node { key: Key { kind: 0, ..k },"),
            (b"if n >= a.len() { return NONE; }", b""),
            (b"return a[i].key == k;", b"return a[i].key != k;"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_struct_fields(self):
        source = b"""struct Cell { tag: u8, size: u16, at: u64, mark: u32 }
        struct Pair { left: usize, right: usize }
        struct Span { pair: Pair, kind: u8 }
        fn turn(p: Pair) -> Pair ensures result == Pair { left: p.right, right: p.left } {
            let mut q = p;
            q = Pair { left: q.right, right: q.left };
            return q;
        }
        pub fn bump(a: &mut [Cell], i: usize, by: u8) -> bool
            ensures result ==> a[i].size == old(a[i].size) + by && a[i].at == a[i].mark && a[i].tag == 7,
                forall j in 0..a.len(): j != i || result == false ==> a[j] == old(a[j])
        {
            if i >= a.len() { return false; }
            let mut c = a[i];
            if c.size + by > 65535 { return false; }
            c.size = c.size + by;
            a[i] = Cell { tag: 7, at: c.mark, ..c };
            return true;
        }
        pub fn clip(x: usize, by: u8) -> u16
            ensures result == x % 256 + by
        {
            let low = x as u8;
            let mut sum: u16 = low;
            sum = sum + by;
            return sum;
        }
        pub fn cross(p: Pair, q: Pair) -> Pair
            ensures result.left == q.left, result.right == p.left
        {
            let mut s = Span { pair: turn(p), kind: 0 };
            return s.pair;
        }
        """
        source = source.replace(
            b"Span { pair: turn(p), kind: 0 };",
            b"Span { pair: q, kind: 0 };\n s.pair = turn(p);\n s.pair.left = q.left;",
        )
        chosen = {n: self.session.choose(source, n) for n in ("bump", "clip", "cross")}
        self.assertNotIn(b"Span", chosen["bump"])
        clients = {"bump": {}, "clip": {}}
        exe = self.link(CORE / "tests/records.c", "records", clients, sources=chosen)
        subprocess.run([exe], check=True, timeout=300)
        self.session.check(chosen["cross"])
        for name, old, new, cause in (
            ("bump", b"if c.size + by > 65535 { return false; }", b"", "."),
            ("bump", b"at: c.mark,", b"at: c.at,", "postcondition"),
            ("bump", b"tag: 7,", b"tag: 7, tag: 8,", "repeated field"),
            ("bump", b"at: c.mark, ..c", b"at: c.mark", "missing field"),
            ("bump", b"c.size = c.size + by;", b"c.width = 0;", "no field"),
            ("clip", b"x as u8", b"x", "."),
            ("clip", b"sum = sum + by;", b"sum = sum * 256;", "."),
            ("clip", b"let low", b"let low: bool", "."),
            ("cross", b"= turn(p);", b"= p.left;", "expected the struct"),
            ("cross", b"q.left;", b"q;", "expected a scalar"),
            ("cross", b"let mut s", b"let p = 1; let mut s", "."),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(chosen[name].replace(old, new, 1))

    def trapped(self, out, name, source, host, *args):
        file = out / "chosen.pel"
        file.write_bytes(source)
        subprocess.run([BIN / "pel-core", "compile", file, out], check=True)
        body = (out / "body.bin").read_bytes()
        words = [w for (w,) in struct.iter_unpack("<I", body)]
        traps = [w & ~0x1FFFE0 == 0xD4000001 for w in words]
        self.assertIn(True, traps)
        name = "_" * (sys.platform == "darwin") + name
        lines = [f".text\n.p2align 4\n.globl {name}\n{name}:"]
        lines += [f".long {0xD4200000 if t else w:#x}" for w, t in zip(words, traps)]
        (out / "body.s").write_text("\n".join(lines) + "\n")
        flags = ["-Wall", "-Wextra", "-Werror", "-O2"]
        host = CORE / "tests" / host
        command = ["cc", *flags, host, out / "body.s", "-o", out / "fake"]
        subprocess.run(command, check=True)
        return subprocess.run([out / "fake", *args], capture_output=True, timeout=600)

    def test_accepted_model(self):
        accepted = model.ACCEPTED.read_text().split("\n")[:-1]
        advice = "The machine is described differently. Review it, then run python3 core/tests/model.py --accept"
        self.assertEqual(model.meaning(), accepted, advice)
        theories = self.work / "theories"
        shutil.copytree(model.THEORIES, theories)
        for old, new, name in (
            ("define wsize v = if v < 16", "define wsize v = if v < 17", "arm define wsize"),
            ("theorem store_exists: ?g. ", "theorem store_exists: ?g. T /\\ ", "arm specify store_def"),
        ):
            path = theories / "arm.thy"
            text = path.read_text()
            self.assertEqual(text.count(old), 1, old)
            path.write_text(text.replace(old, new))
            changed = set(model.meaning(theories)) ^ set(accepted)
            path.write_text(text)
            self.assertEqual({row.rsplit(" ", 1)[0] for row in changed}, {name})

    @unittest.skipUnless(sys.platform == "darwin", "the samples are taken on macOS")
    def test_model_against_the_processor(self):
        used = []

        def prove(name, *paths):
            save = [] if name.startswith("cpu") else ["--save", self.work / f"{name}.lib"]
            command = [BIN / "pel-prover", *used, *save, *paths, "--export", self.work / f"{name}.holproof"]
            return subprocess.run(command, capture_output=True, text=True)

        folder = ROOT / "prover/theories"
        for name in ("base", "arm", "machine", "decoding"):
            paths = [folder / f"{part}.thy" for part in (verify.BASE if name == "base" else [name])]
            done = prove(name, *paths)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            used += ["--use", self.work / f"{name}.lib"]
        samples = self.work / "samples.thy"
        subprocess.run([BIN / "pel-cpu", "sample", "20", samples], check=True)
        parts = re.split(r"(?=^theorem )", samples.read_text(), flags=re.M)
        rows = [part for part in parts if part.startswith("theorem cpu_")]
        head = "".join(part for part in parts if not part.startswith("theorem cpu_"))
        self.assertGreater(len(rows), 1000)
        pairs = {}
        shifts = {}
        immediates = {}
        widening = {}
        counts = []
        for row in rows:
            word = re.search(r"\bdecode (\d+)", row)
            if not word:
                continue
            word = int(word[1])
            if word & 0xFF20FC00 == 0x4E20BC00:
                pairs[word >> 22 & 3] = row
            if word & 0xFF20FC00 == 0x6E204400:
                shifts[word >> 22 & 3] = row
            if word & 0xFFF81C00 == 0x4F001400 and word >> 12 & 15 < 12:
                immediates[word >> 12 & 15] = row
            if word & 0xBF80FC00 == 0x2F00A400 and 8 <= (word >> 16 & 127) < 64:
                widening[word >> 30 & 1, (word >> 16 & 127).bit_length()] = row
            if word & 0xFFFFFC00 == 0x4E205800:
                counts.append(row)
        self.assertEqual(set(pairs), {0, 1, 2, 3})
        self.assertEqual(set(shifts), {0, 1, 2, 3})
        self.assertEqual(set(immediates), {1, 3, 5, 7, 9, 11})
        self.assertEqual(set(widening), {(q, n) for q in (0, 1) for n in (4, 5, 6)})
        self.assertTrue(counts)
        path = self.work / "cpu.thy"
        for at in range(0, len(rows), 200):
            path.write_text(head + "".join(rows[at : at + 200]))
            done = prove("cpu", path)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)

        def refuse(row, pattern, change):
            right = re.search(pattern, row)
            wrong = row[: right.start(1)] + str(change(int(right[1]))) + row[right.end(1) :]
            path.write_text(head + wrong)
            done = prove("cpu", path)
            self.assertNotEqual(done.returncode, 0)
            self.assertIn("unsolved goal", done.stdout + done.stderr)

        for row in rows[:3]:
            refuse(row, r"\bp = (\d+)", lambda p: p + 4)
        for row in [*pairs.values(), *shifts.values(), *immediates.values(), *widening.values(), counts[0]]:
            refuse(row, r"\bm \d+ = (\d+)", lambda byte: byte ^ 1)

    def test_decoding_is_generated(self):
        made = subprocess.run([sys.executable, "-IB", "hol/mkdecode.py"], cwd=ROOT, check=True, capture_output=True)
        self.assertEqual(made.stdout, (ROOT / "prover/theories/decoding.thy").read_bytes())

    def test_checkers(self):
        hol = ROOT / "hol"
        own = self.work / "checker"
        go = ["go", "test", hol / "check.go", hol / "check_test.go"]
        subprocess.run(go, check=True, capture_output=True, text=True)
        subprocess.run(["go", "build", "-o", own, hol / "check.go"], check=True)
        for chosen in ({}, {"PEL_CHECKER": str(own)}):
            command = [sys.executable, "-IB", hol / "test_check.py"]
            done = subprocess.run(command, env=os.environ | chosen, capture_output=True, text=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("204 attacks rejected", done.stdout)

    def slot_example(self, name, element=b"u32"):
        path = CORE / "tests/slots.pel"
        return self.session.choose(path.read_bytes().replace(b"u32", element), name, imports(path))

    def test_slot_lifetime(self):
        for name in ("issue", "give_back", "use_pair", "use_last"):
            with self.subTest(name=name):
                self.session.check(self.slot_example(name))

    def test_slot_loans(self):
        for element in (b"u8", b"u16", b"u32", b"u64"):
            with self.subTest(element=element):
                self.session.check(self.slot_example("set_first", element))

    def test_slot_faults(self):
        for name, old, new in (
            ("issue", b"let stamp = state[i] + ISSUED;", b"let stamp = ISSUED;"),
            ("give_back", b"state[ticket.slot] = ticket.stamp - RETIRED;", b"state[ticket.slot] = 0;"),
            ("give_back", b"stamp <= LAST && state[slot] == stamp;", b"stamp <= LAST;"),
            ("set_first", b"let start = ticket.slot * width;", b"let start = 0;"),
            ("set_first", b"if !live(state, ticket.slot, ticket.stamp)", b"if ticket.slot >= state.len()"),
        ):
            with self.subTest(name=name, old=old):
                source = self.slot_example(name)
                self.assertEqual(source.count(old), 1)
                self.refuse(source, source.replace(old, new))

    def test_an_owner_cannot_be_discarded(self):
        source = self.slot_example("issue")
        source = source.replace(b"(ticket, code)", b"(_, code)")
        source = source.replace(b"return publish(ticket);", b"return (0, 0);")
        with self.assertRaisesRegex(Rejected, "owner|owned"):
            self.session.check(source)

    def test_slot_transfers(self):
        for name, old, new, reason in (
            ("use_pair", b"defer release(state, second)?;", b"defer release(state, first)?;", "already moved"),
            ("use_last", b"defer release(state, first)?;", b"", "still owned"),
        ):
            with self.subTest(name=name):
                source = self.slot_example(name)
                self.assertEqual(source.count(old), 1)
                with self.assertRaisesRegex(Rejected, reason):
                    self.session.check(source.replace(old, new))
                plain = source
                for mode in (b"own", b"consume", b"borrow"):
                    plain = plain.replace(mode + b" Ticket", b"Ticket")
                self.assertNotEqual(plain, source)
                self.assertEqual(self.session.check(source)["Image"], self.session.check(plain)["Image"])
                self.refuse(plain, plain.replace(old, new))

    def test_slot_native(self):
        names = ("issue", "give_back", "set_first", "use_pair", "use_last")
        objects = self.unproven({name: self.slot_example(name) for name in names}, {})
        library = self.work / "slots.so"
        subprocess.run(["cc", "-shared", *objects, "-o", library], check=True)
        subprocess.run([sys.executable, "-IB", CORE / "tests/slots.py", library], check=True, timeout=30)

    def test_a_reservation_lends_exactly_the_space_it_takes(self):
        lib = (CORE / "lib/arena.pel").read_bytes()
        code = b"""use arena;

pub fn insert(s: &mut [T], n: usize, x: T) -> (usize, error)
    requires n <= s.len()
    ensures n < s.len() ==> result.1 == 0,
        n == s.len() ==> result.1 == 1,
        result.1 == 0 ==> result.0 == n + 1,
        result.1 == 0 ==> s[n] == x,
        result.1 != 0 ==> result.0 == 0,
        forall j in 0..n: s[j] == old(s[j]),
        forall j in n + 1..s.len(): s[j] == old(s[j])
{
    let (mut slot, next) = reserve[T](s, n, 1)?;
    slot[0] = x;
    return (next, 0);
}
"""
        for element in (b"u8", b"u16", b"u32", b"u64"):
            with self.subTest(element=element):
                source = self.session.choose(code.replace(b"T", element), "insert", [lib])
                self.session.check(source)
        for good, bad in (
            (b"slot[0] = x", b"slot[1] = x"),
            (b"return (next, 0)", b"return (n, 0)"),
            (b"used, 1);", b"used, 0);"),
            (b"used..used + count]", b"used..s.len()]"),
        ):
            with self.subTest(bad=bad):
                self.assertIn(good, source)
                self.refuse(source, source.replace(good, bad))

    def test_two_reservations_before_the_first_write(self):
        lib = (CORE / "lib/arena.pel").read_bytes()
        code = b"""use arena;

pub fn pair(s: &mut [u32], a: usize, b: usize, x: u32, y: u32) -> (usize, error)
    requires a > 0, b > 0
    ensures a > s.len() ==> result.1 == 1,
        a <= s.len() && b > s.len() - a ==> result.1 == 1,
        a <= s.len() && b <= s.len() - a ==> result.1 == 0,
        result.1 != 0 ==> result.0 == 0,
        result.1 == 0 ==> result.0 == a + b,
        result.1 == 0 ==> s[0] == x,
        result.1 == 0 ==> s[a] == y,
        forall j in 0..s.len(): result.1 != 0 ==> s[j] == old(s[j]),
        forall j in 0..s.len(): j != 0 && j != a ==> s[j] == old(s[j])
{
    let mut first = take[u32](s, a)?;
    let mut second = take[u32](s[first.len()..], b)?;
    first[0] = x;
    second[0] = y;
    return (first.len() + second.len(), 0);
}
"""
        source = self.session.choose(code, "pair", [lib])
        self.session.check(source)
        for good, bad in (
            (b"s[first.len()..]", b"s[..]"),
            (b"second[0] = y", b"second[0] = x"),
        ):
            with self.subTest(bad=bad):
                self.assertIn(good, source)
                self.refuse(source, source.replace(good, bad))

    def test_passing_on_an_error_returns_an_empty_slice(self):
        lib = (CORE / "lib/arena.pel").read_bytes()
        code = b"""use arena;

fn lead[T](space: &mut [T], n: usize) -> (&mut [T], error)
    ensures n < space.len() ==> result.1 == 0,
        n >= space.len() ==> result.1 == 1,
        result.1 == 0 ==> result.0 is space[1..n + 1],
        result.1 != 0 ==> result.0 is space[..0],
        forall i in 0..space.len(): space[i] == old(space[i])
{
    if space.len() == 0 { return (space[..0], 1); }
    let mut tail = take[T](space[1..], n)?;
    return (tail, 0);
}

pub fn put(s: &mut [u16], x: u16) -> (usize, error)
    ensures s.len() >= 2 ==> result.1 == 0,
        s.len() < 2 ==> result.1 == 1,
        result.1 == 0 ==> s[1] == x,
        forall i in 0..s.len(): i != 1 ==> s[i] == old(s[i])
{
    let (mut rest, code) = lead[u16](s, 1);
    if code != 0 { return (0, code); }
    rest[0] = x;
    return (rest.len(), 0);
}
"""
        source = self.session.choose(code, "put", [lib])
        self.session.check(source)
        self.refuse(source, source.replace(b"space[1..]", b"space[..]"))

    @unproved
    def test_borrowed_results_native(self):
        sources = {
            "measure": (CORE / "tests/borrowed_token.pel").read_bytes(),
            "mark": (CORE / "tests/borrowed_split.pel").read_bytes(),
        }
        exe = self.natives(CORE / "tests/borrowed_results.c", sources)
        subprocess.run([exe], check=True)

    def test_split_returns_disjoint_writable_fields(self):
        text = (CORE / "tests/borrowed_split.pel").read_bytes()
        source = self.session.choose(text, "mark")
        self.session.check(source)
        self.refuse(source, source.replace(b" = 41;", b" = 40;"))
        self.refuse(source, source.replace(b"right: s[at..]", b"right: s[at..at]"))

    def test_a_record_precedes_a_borrowed_result(self):
        source = b"""struct Stats { start: usize, count: usize }

fn tail[T](s: &[T], n: usize) -> (Stats, &[T], error)
    ensures n <= s.len() ==> result.2 == 0,
        n > s.len() ==> result.2 == 1,
        result.2 == 0 ==> result.0.start == n,
        result.2 == 0 ==> result.0.count == s.len() - n,
        result.2 == 0 ==> result.1 is s[n..],
        result.2 != 0 ==> result.1.len() == 0
{
    if n > s.len() {
        return (Stats { start: 0, count: 0 }, s[..0], 1);
    }
    return (Stats { start: n, count: s.len() - n }, s[n..], 0);
}

pub fn count(s: &[u32], n: usize) -> (usize, error)
    ensures n <= s.len() ==> result.1 == 0,
        n > s.len() ==> result.1 == 1,
        result.1 == 0 ==> result.0 == s.len(),
        result.1 != 0 ==> result.0 == 0
{
    let (stats, view) = tail[u32](s, n)?;
    assert stats.count == view.len();
    return (stats.start + view.len(), 0);
}
"""
        chosen = self.session.choose(source, "count", [])
        self.session.check(chosen)
        self.refuse(chosen, chosen.replace(b"start: n,", b"start: 0,"))

    def test_compact_a_partial_buffer(self):
        library = (CORE / "lib/sequence.pel").read_bytes()
        code = b"""
use sequence;

pub fn shift(items: &mut [T], at: usize, end: usize) -> usize
    requires at <= end, end <= items.len()
    ensures result == end - at,
        forall i in 0..result: items[i] == old(items[at + i]),
        forall i in result..items.len(): items[i] == old(items[i])
{
    return compact[T](items, at, end);
}
"""
        for ty in (b"u8", b"u16", b"u32", b"u64"):
            with self.subTest(ty=ty):
                source = self.session.choose(code.replace(b"T", ty), "shift", [library])
                self.session.check(source)
        self.refuse(source, source.replace(b"room[k] = room[from + k];", b"room[k] = room[k];"))

    def test_typed_storage(self):
        library = (CORE / "lib/sequence.pel").read_bytes()
        code = b"""
use sequence;

pub fn change(items: &mut [T], n: usize, x: T) -> T
    requires n > 0, n < items.len()
    ensures result == x, items[n - 1] == x, items[n] == x,
        forall i in 0..n - 1: items[i] == old(items[i]),
        forall i in n + 1..items.len(): items[i] == old(items[i])
{
    let size = push[T](items, n, x);
    let (m, removed) = swap_remove[T](items, size, n - 1);
    let (left, last) = pop[T](items, m);
    return last;
}
"""
        for ty in (b"u8", b"u16", b"u32", b"u64"):
            with self.subTest(ty=ty):
                source = self.session.choose(code.replace(b"T", ty), "change", [library])
                self.session.check(source)
        self.refuse(source, source.replace(b"return last;", b"return removed;"))
        for before, after in (
            (b"items[size] = value;", b"items[size] = 0;"),
            (b"items[at] = items[size - 1];", b"items[at] = value;"),
            (b"items[size - 1]);", b"items[0]);"),
        ):
            with self.subTest(after=after):
                self.refuse(source, source.replace(before, after, 1))

    def test_library(self):
        path = CORE / "tests/library.pel"
        source, used = path.read_bytes(), imports(path)
        for name in re.findall(r"^pub fn (\w+)", source.decode(), re.M):
            with self.subTest(name=name):
                chosen = self.session.choose(source, name, used)
                self.assertTrue(self.session.check(chosen)["OK"])
        wrong = (
            ("numbers", b"d > MOST_LAST", b"d > MOST_LAST + 1", "decoded"),
            ("numbers", b"48 + q % 10;", b"48 + q % 9;", "encoded"),
            ("bytes", b"if a[i] != b[i]", b"if a[i] > b[i]", "equal"),
            ("bytes", b"if s[i] == value", b"if s[i] >= value", "first"),
            ("bytes", b"from.read_u64_le(i + 8)", b"from.read_u64_le(i)", "copied"),
            ("bytes", b"to.write_u64_le(i + 8, word);", b"to.write_u64_le(i + 7, word);", "filled"),
            ("files", b"from = end + 1;", b"from = end;", "chosen"),
            ("numbers", b"few_digits(n, 2); return 2;", b"few_digits(n, 2); return 3;", "encoded"),
            ("args", b"if size < to - from {", b"if size + 1 < to - from {", "picked"),
            ("args", b"if args[i] == 0 {", b"if args[i] <= 1 {", "picked"),
            ("files", b"return (got, error);", b"return (0, error);", "passes"),
        )
        for file, old, new, name in wrong:
            folder = Path(tempfile.mkdtemp(dir=self.work))
            text = (CORE / f"lib/{file}.pel").read_bytes()
            self.assertEqual(text.count(old), 1, old)
            (folder / f"{file}.pel").write_bytes(text.replace(old, new))
            (folder / path.name).write_bytes(source)
            changed = imports(folder / path.name)
            with self.subTest(wrong=name), self.assertRaises(Rejected):
                chosen = self.session.choose(source, name, changed)
                self.session.check(chosen)

    def test_program_rooms(self):
        source = self.work / "five.pel"
        source.write_bytes(
            b"const CELLS: usize = 4096;\n"
            b"const NAME: usize = 64;\n"
            b"pub fn five(args: &[u8], state: &mut [u64], table: &mut [u32], lists: &mut [u16], text: &mut [u8], more: &mut [u64]) -> usize with io\n"
            b"    requires state.len() == 8, table.len() == CELLS, lists.len() == 2 * CELLS, text.len() == NAME, 1 <= more.len()\n"
            b"{\n"
            b"    state[7] = 1;\n"
            b"    table[CELLS - 1] = 2;\n"
            b"    lists[2 * CELLS - 1] = 3;\n"
            b"    text[NAME - 1] = 4;\n"
            b"    more[more.len() - 1] = 5;\n"
            b"    let sum = state[7] + table[CELLS - 1] + lists[2 * CELLS - 1] + text[NAME - 1] + more[more.len() - 1];\n"
            b"    if sum != 15 {\n"
            b"        return 1;\n"
            b"    }\n"
            b"    if more.len() != 512 {\n"
            b"        return 3;\n"
            b"    }\n"
            b"    return 0;\n"
            b"}\n"
        )
        exe = self.work / "five"
        program.build(source, "five", SYSTEM, exe, {"more": 4096})
        self.assertEqual(subprocess.run([exe]).returncode, 0)
        program.build(source, "five", SYSTEM, exe, {"more": 8192})
        self.assertEqual(subprocess.run([exe]).returncode, 3)
        with self.assertRaisesRegex(ValueError, "for these rooms"):
            program.build(source, "five", SYSTEM, exe, {"table": 64})
        chosen = self.session.choose(source.read_bytes(), "five", [])
        self.assertTrue(self.session.check(chosen)["OK"])
        plain = chosen.replace(b" with io", b"")
        self.assertTrue(self.session.check(plain)["OK"])

    def test_system_calls(self):
        path = EXAMPLES / "json_check.pel"
        used = imports(path)
        source = self.session.choose(path.read_bytes(), "json_check", used)
        self.assertTrue(self.session.check(source)["OK"])
        out = self.work / "system"
        out.mkdir()
        file = out / "chosen.pel"
        exe = out / "command"
        program.build(path, "json_check", SYSTEM, exe, {"room": 1 << 16})
        for text, answer, status in (
            (b'{"a":[1,2]}', b"valid\n", 0),
            (b"[1,2", b"invalid\n", 1),
            (b" " * (1 << 16), b"", 2),
        ):
            for stdin in (True, False):
                file.write_bytes(text)
                args = [exe] if stdin else [exe, file]
                run = subprocess.run(args, input=text, capture_output=True, timeout=300)
                self.assertEqual((run.returncode, run.stdout), (status, answer))
                self.assertEqual(bool(run.stderr), status == 2)
        need = out / "need.pel"
        need.write_bytes(
            b"use system;\n\npub fn need(args: &[u8], room: &mut [u8]) -> usize with io\n"
            b"    requires room.len() > 1000000, 3 < args.len()\n{\n"
            b"    let (_, error) = sync(1);\n    return error;\n}\n"
        )
        for more, cause in ((1000, "for these rooms"), (1000001, "on the arguments")):
            with self.subTest(more=more), self.assertRaisesRegex(ValueError, cause):
                program.build(need, "need", SYSTEM, exe, {"room": more})
        lost = source.replace(b"at = at + sent;", b"at = text.len();")
        for text, status in ((source, 0), (lost, 1)):
            run = self.trapped(out, "json_check", text, "system.c")
            self.assertEqual(run.returncode, status, run.stdout)
        for old, new, cause in (
            (
                b"fn argument(",
                b"fn bad(text: &[u8]) -> usize {\n"
                b"let (sent, error) = write(1, text);\nreturn sent + error;\n}\n"
                b"fn argument(",
                "add 'with io'",
            ),
            (b"let (sent, error) = write", b"let (sent, _) = write", "must be handled"),
            (
                b"let (sent, error) = write",
                b"let (sent, ignored) = write",
                "must be handled",
            ),
            (
                b"let lost = write_all(ERRORS",
                b"write_all(ERRORS",
                "must be handled",
            ),
            (
                b"-> (usize, error) with io\n    ensures",
                b"-> (usize, error)\n    ensures",
                "a value and an error",
            ),
        ):
            self.assertIn(old, source)
            changed = source.replace(old, new, 1)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(changed)

    def test_kernel_limits(self):
        path = self.work / "limits.pel"
        starts = {
            "write": b"write(file, area)",
            "write_at": b"write_at(file, area, 0)",
            "send": b"send(file, area)",
        }
        texts = {
            name: (
                b"use system;\n\npub fn limits(file: usize, area: &mut [u8]) -> usize with io\n"
                b"    requires file < 4294967296\n{\n    let (_, error) = "
                + call
                + b";\n"
                b"    if error != 0 { return 1; }\n    return 0;\n}\n",
                (b"4294967296\n{", b"4294967298\n{"),
            )
            for name, call in starts.items()
        }
        texts["accept_from"] = (
            b"use system;\n\npub fn limits(file: usize, area: &mut [u8]) -> usize with io\n"
            b"    requires area.len() == 64\n{\n    area.write_u32_le(16, 16);\n"
            b"    let (_, error) = accept_from(file, area[0..16], area[16..20]);\n"
            b"    if error != 0 { return 1; }\n    return 0;\n}\n",
            (b"area.write_u32_le(16, 16);", b"area.write_u32_le(16, 28);"),
        )
        texts["steady_part"] = (
            b"use system;\n\npub fn limits(file: usize, area: &mut [u8]) -> usize with io\n"
            b"    requires area.len() == 64\n{\n    area.write_u64_le(32, 16);\n"
            b"    let (_, error) = steady_part(area[0..25], area[40..56], area[32..40]);\n"
            b"    if error != 0 { return 1; }\n    return 0;\n}\n",
            (b"area.write_u64_le(32, 16);", b"area.write_u64_le(32, 200);"),
        )
        for kernel in ("linux", "macos"):
            for name, (text, (old, new)) in texts.items():
                if name == "steady_part" and kernel == "linux":
                    continue
                path.write_bytes(text)
                source = self.session.choose(text, "limits", imports(path, kernel))
                self.assertIn(old, source)
                with self.subTest(kernel=kernel, name=name):
                    self.assertTrue(self.session.check(source)["OK"])
                    with self.assertRaisesRegex(Rejected, "cannot prove precondition"):
                        self.session.check(source.replace(old, new))

    def test_system_proofs(self):
        path = self.work / "relay.pel"
        path.write_bytes(
            b"""use system;

const LOWER: [u8; 256] = [for c in 0..256: if c >= 65 && c <= 90 { c + 32 } else { c }];

fn lower(s: &mut [u8]) -> usize
    ensures result == 0, forall j in 0..s.len(): s[j] == LOWER[old(s[j])]
{
    for i in 0..s.len()
        invariant forall j in 0..i: s[j] == LOWER[old(s[j])],
            forall j in i..s.len(): s[j] == old(s[j])
    {
        s[i] = LOWER[s[i]];
    }
    return 0;
}

pub fn relay(room: &mut [u8]) -> usize with io
    requires 0 < room.len()
    ensures result <= 2
{
    loop {
        let (size, error) = read(INPUT, room);
        if error != 0 && error != INTERRUPTED {
            return 1;
        }
        if error == 0 {
            if size == 0 {
                return 0;
            }
            let done = lower(room[0..size]);
            let mut at = done;
            while at < size
                invariant at <= size, size <= room.len()
            {
                let (sent, failure) = write(OUTPUT, room[at..size]);
                if failure != 0 && failure != INTERRUPTED {
                    return 2;
                }
                at = at + sent;
            }
        }
    }
}
"""
        )
        checker = Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py")
        self.addCleanup(checker.close)
        for kernel, number in (("linux", 0xD28007E8), ("macos", 0xD2800070)):
            used = imports(path, kernel)
            source = self.session.choose(path.read_bytes(), "relay", used)
            out = self.work / kernel
            report = checker.check(source, output=out)
            self.assertTrue(report["OK"] and report["Python"])
            body = (out / "body.bin").read_bytes()
            old = number.to_bytes(4, "little")
            new = (number + 32).to_bytes(4, "little")
            self.assertEqual(body.count(old), 1)
            at = body.index(old)
            swapped = body[:at] + new + body[at + 4 :]
            with self.assertRaises(Rejected):
                self.session.check(source, swapped)
            bounded = source.replace(
                b"&mut [u8]) -> usize with io\n    requires 0",
                b"&mut [u8]) -> usize with io stack 512\n    requires 0",
            )
            self.assertNotEqual(bounded, source)
            self.assertTrue(checker.check(bounded)["Python"])
            for old, new, cause in (
                (b"ensures result <= 2", b"ensures result <= 1", "postcondition"),
                (b"at = at + sent;", b"at = at + sent + 1;", "invariant"),
                (
                    b"write(OUTPUT, room[at..size])",
                    b"write(OUTPUT, room[at..at])",
                    None,
                ),
                (b"return 0;\n            }\n", b"continue;\n            }\n", None),
                (
                    b"                return 0;\n",
                    b"                return size + 3;\n",
                    "postcondition",
                ),
            ):
                self.assertIn(old, source)
                changed = source.replace(old, new, 1)
                with self.subTest(kernel=kernel, new=new):
                    if cause is None:
                        self.assertTrue(self.session.check(changed)["OK"])
                        continue
                    with self.assertRaisesRegex(Rejected, cause):
                        self.session.check(changed)

    def test_call_history(self):
        path = EXAMPLES / "json_check.pel"
        source = self.session.choose(path.read_bytes(), "json_check", imports(path))
        for old, new, cause in (
            (b"(OUTPUT, ANSWERS[0..6])", b"(OUTPUT, ANSWERS[6..12])", "postcondition"),
            (b"|| size == room.len()", b"", "postcondition"),
            (b"&& io.sent == 6", b"&& io.sent == 5", "postcondition"),
        ):
            self.assertEqual(source.count(old), 1)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new))
        head = b"io.sent == 0, io.faults == 0"
        self.assertEqual(source.count(head), 1)
        for more in (
            b"io.output.len() == 0",
            b"io.input.len() < 3",
            b"io.output[0] == 1",
            b"io.ended == 1",
            b"io.sent <= room.len()",
            b"0 < room.len() ==> io.ended == 0",
        ):
            with self.subTest(more=more):
                with self.assertRaisesRegex(Rejected, "can only say .* starts at 0"):
                    self.session.check(source.replace(head, head + b", " + more))
        started = source.replace(head, head + b", io.ended == 0")
        self.assertTrue(self.session.check(started)["OK"])
        once = b"""system io {
    output: [u8], sent: usize,
}

system fn once(file: usize, buf: &[u8]) -> (usize, usize) with io
    requires io.sent == 0
    ensures result.0 <= buf.len(), io.sent == old(io.sent) + 1
    = macos 4(file, buf, buf.len());

pub fn twice(args: &[u8], room: &mut [u8]) -> usize with io
{
    let (_, first) = once(1, room);
    let (_, second) = once(1, room);
    if first != 0 || second != 0 { return 1; }
    return 0;
}
"""
        with self.assertRaisesRegex(Rejected, "cannot prove precondition"):
            self.session.check(self.session.choose(once, "twice", []))
        twice = b"    let (_, second) = once(1, room);\n"
        for start, good in (
            (b" with io\n    requires io.sent == 0\n{", True),
            (b" with io\n{", False),
        ):
            changed = once.replace(twice, b"").replace(b" || second != 0", b"")
            changed = changed.replace(b" with io\n{", start)
            changed = self.session.choose(changed, "twice", [])
            with self.subTest(good=good):
                if good:
                    policy, = self.session.compiler.render(("reference.thy",), "reference", changed, OUTPUT)
                    for cell in (b"r 41 = a 41", b"r 50 = a 50", b"r 51 = a 51", b"u 41 = also41"):
                        self.assertIn(cell, policy)
                    self.assertTrue(self.session.check(changed)["OK"])
                    continue
                with self.assertRaisesRegex(Rejected, "cannot prove precondition"):
                    self.session.check(changed)
        (self.work / "files.pel").write_bytes(example("files"))
        path = self.work / "echo.pel"
        path.write_bytes(
            b"""use system;
use files;

fn shout(size: usize) -> usize with io
    ensures io.got == old(io.got), io.sent == old(io.sent), io.ended == old(io.ended)
{
    let mut text: [u8; 8];
    text[0] = b'0' + size % 10;
    text[1] = 10;
    return write_all(ERRORS, text[0..2]);
}

pub fn echo(args: &[u8], room: &mut [u8]) -> usize with io stack 512
    requires io.got == 0, io.sent == 0, io.faults == 0, 0 < args.len(),
        args[args.len() - 1] == 0
    ensures io.sent <= io.got,
        forall j in 0..io.sent: io.output[j] == io.input[j],
        result == 0 ==> io.sent == io.got && io.ended == 1
{
    let (file, missing) = open_input(args);
    if missing != 0 {
        return 1;
    }
    let (size, error) = read_all(file, room);
    if error != 0 || size == room.len() {
        return 1;
    }
    if write_all(OUTPUT, room[0..size]) != 0 || shout(size) != 0 {
        return 1;
    }
    return 0;
}
"""
        )
        checker = Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py")
        self.addCleanup(checker.close)
        for kernel in ("linux", "macos"):
            used = imports(path, kernel)
            source = self.session.choose(path.read_bytes(), "echo", used)
            self.assertTrue(checker.check(source)["Python"])
            for old, new, cause in (
                (b"write_all(ERRORS", b"write_all(OUTPUT", "postcondition"),
                (b"room[0..size]) != 0", b"room[1..size]) != 0", "postcondition"),
                (b"|| size == room.len()", b"", "postcondition"),
                (b"return 0;\n}\n", b"return io.got;\n}\n", "only a contract"),
                (b"io.sent <= io.got", b"io.sent <= io.lost", "has no 'io.lost'"),
            ):
                at = source.rindex(old)
                changed = source[:at] + new + source[at + len(old) :]
                with self.subTest(kernel=kernel, new=new):
                    with self.assertRaisesRegex(Rejected, cause):
                        self.session.check(changed)

    def test_a_filter_keeps_a_state(self):
        """A filter that remembers something between two buffers is proved for its whole input."""
        path = EXAMPLES / "uncomment.pel"
        source, used = path.read_bytes(), imports(path)
        self.session.check(self.session.choose(source, "uncomment", used))
        for old, new, cause in (
            (b"inside = after;", b"inside = false;", "invariant"),
            (b"if s[i] == b'\\n' { inside = false; }", b"", "invariant"),
            (b"text[0..size]) != 0 { return 2; }", b"text[0..size]) != 0 { return 0; }", "postcondition"),
        ):
            with self.subTest(new=new):
                self.assertEqual(source.count(old), 1)
                wrong = self.session.choose(source.replace(old, new), "uncomment", used)
                with self.assertRaisesRegex(Rejected, f"cannot prove {cause}"):
                    self.session.check(wrong)
        out = self.work / "uncomment"
        program.build(path, "uncomment", SYSTEM, out, {})
        rng = random.Random(5)
        for size in (0, 1, 50, 65535, 65536, 65537, 200000):
            text = bytes(rng.choices(b"ab#\n\0", (40, 40, 1, 1, 1), k=size))
            run = subprocess.run([out], input=text, capture_output=True, check=True)
            self.assertEqual(run.stdout, re.sub(rb"#[^\n]*", b"", text))

    def test_record_boundaries(self):
        path = CORE / "lib/delimited.pel"
        for name, edits in (
            ("next_record", [(b"records[from..end + 1]", b"records[from..end]")]),
            ("read_records", [
                (b"room[at - 1] == stop", b"room[at - 1] != stop"),
                (b"room[..at], ReadAhead", b"room[..at - 1], ReadAhead"),
                (b"end = end + n;", b"end = end + n - 1;"),
            ]),
        ):
            for system in (("macos", "linux") if name == "read_records" else (SYSTEM,)):
                with self.subTest(name=name, system=system):
                    source = self.session.choose(path.read_bytes(), name, imports(path, system))
                    self.session.check(source)
                    for before, after in edits:
                        self.assertEqual(source.count(before), 1)
                        self.refuse(source, source.replace(before, after), place=name)

    def test_read_records(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        path = CORE / "tests/scan.pel"
        source = self.session.choose(path.read_bytes(), "scan", imports(path, SYSTEM))
        run = self.trapped(self.work, "scan", source, "scan.c")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn(b"1820 histories", run.stdout)

    def page_source(self, system):
        path = CORE / "tests/paging.pel"
        return self.session.choose(path.read_bytes(), "fresh", imports(path, system))

    def test_page_calls(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        run = self.trapped(self.work, "fresh", self.page_source(SYSTEM), "paging.c")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn(b"612 page histories", run.stdout)

    def test_page_frame_calls(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        path = CORE / "tests/page_frame.pel"
        source = self.session.choose(path.read_bytes(), "page_frame", imports(path, SYSTEM))
        run = self.trapped(self.work, "page_frame", source, "page_frame.c")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(run.stdout, b"946 frame histories\n")

    @unproved
    def test_page_frame_buffers(self):
        exe = self.work / "page_frame"
        program.build(CORE / "tests/page_frame.pel", "page_frame", SYSTEM, exe, {})
        for n in (0, 1, 37, 4097):
            data = bytes(35 + i * 137 % 211 for i in range(n))
            run = subprocess.run([exe, data], capture_output=True, timeout=10)
            expected = bytes(a ^ b for a, b in zip(data, reversed(data)))
            self.assertEqual((run.returncode, run.stdout, run.stderr), (0, expected, b""))
        run = subprocess.run([exe, b"!"], capture_output=True, timeout=10)
        self.assertEqual((run.returncode, run.stdout, run.stderr), (12, b"", b""))

    def test_page_frame_limits(self):
        def source(words, mappings, stack=4096):
            params = ", ".join(f"x{i}: usize" for i in range(words))
            args = ", ".join(str(i + 1) for i in range(words))
            lines = [f"fn fill({params}) -> error with io stack {stack} {{"]
            for i in range(mappings):
                count = f"x{(words - 1 - i) % words}" if words else "1"
                lines.append(f"let mut p{i}: [u8] = pages({count})?;")
            for i in range(mappings):
                lines.append(f"p{i}[0] = {i + 1};")
            for i in range(mappings):
                lines.append(f"if p{i}[0] != {i + 1} {{ return {i + 1}; }}")
            lines.extend(("return 0;", "}", "pub fn many(args: &[u8]) -> usize with io stack 8192 {"))
            lines.extend((f"return fill({args});", "}"))
            return "\n".join(lines).encode()

        path = self.work / "many.pel"
        exe = self.work / "many"
        for words in (0, 12, 13, 20, 21, 41):
            with self.subTest(words=words):
                path.write_bytes(source(words, 20))
                program.build(path, "many", SYSTEM, exe, {})
                run = subprocess.run([exe], capture_output=True, timeout=10)
                self.assertEqual((run.returncode, run.stdout, run.stderr), (0, b"", b""))

        def compile_frame(text):
            chosen = self.session.choose(text, "many")
            return self.session.compiler.render(("body.bin",), "compile", chosen, OUTPUT, "--system", SYSTEM)[0]

        self.assertTrue(compile_frame(source(20, 20, 352)))
        for text, why in (
            (source(20, 20, 336), "bytes of stack"),
            (source(257, 1), "too many input words"),
            (source(0, 21), "at most 20 pages allocations"),
            (source(20, 21), "at most 20 pages allocations"),
        ):
            with self.subTest(why=why), self.assertRaisesRegex(Rejected, why):
                compile_frame(text)

    @unproved
    def test_page_buffers(self):
        exe = self.work / "fresh"
        program.build(CORE / "tests/paging.pel", "fresh", SYSTEM, exe, {})
        for n in (0, 1, 15, 4097, 20003):
            data = bytes(33 + (i * 75) % 91 for i in range(n))
            run = subprocess.run([exe, data], capture_output=True, timeout=10)
            self.assertEqual((run.returncode, run.stdout, run.stderr), (0, data[::-1], b""))

    @unproved
    def test_pages_as_the_only_system_call(self):
        exe = self.work / "silent"
        program.build(CORE / "tests/zero_pages.pel", "silent", SYSTEM, exe, {})
        run = subprocess.run([exe], capture_output=True, timeout=10)
        self.assertEqual((run.returncode, run.stdout, run.stderr), (0, b"", b""))

    def test_pages_need_the_program_target(self):
        source = (CORE / "tests/zero_pages.pel").read_bytes()
        chosen = self.session.choose(source, "silent")

        def build(text, system):
            return self.session.compiler.render(("body.bin",), "compile", text, OUTPUT, "--system", system)[0]

        with self.assertRaisesRegex(Rejected, "pages needs a target system"):
            self.compiled(chosen)
        with self.assertRaisesRegex(Rejected, "unknown target system"):
            build(chosen, "unknown")
        with self.assertRaisesRegex(Rejected, "pages has no machine-code proof"):
            self.session.check(chosen)
        linux = build(chosen, "linux")
        macos = build(chosen, "macos")
        self.assertNotEqual(linux, macos)
        self.assertEqual(linux, build(chosen, "linux"))
        for system, other in (("linux", "macos"), ("macos", "linux")):
            page = self.page_source(system)
            self.assertEqual(build(page, system), self.compiled(page))
            with self.assertRaisesRegex(Rejected, "pages needs one target system"):
                build(page, other)
        for old, new, why in (
            (b"stack 1024", b"", "a stack bound"),
            (b"stack 1024", b"stack 16", "bytes of stack"),
            (b"error) with io {", b"error) with io stack 16 {", "bytes of stack"),
            (b"pages(n)?;", b"pages(n);", "expected '\\?'"),
            (b"cell(n: usize)", b"cell(n: u32)", "an unsigned word count"),
            (b"(usize, error) with io", b"(usize, error)", "with io returning error"),
            (b"(usize, error)", b"(usize, usize)", "with io returning error"),
            (b"-> (usize, error)", b"-> (&[u32], error)", "a returned slice"),
        ):
            with self.subTest(change=new):
                self.assertEqual(source.count(old), 1)
                with self.assertRaisesRegex(Rejected, why):
                    build(self.session.choose(source.replace(old, new), "silent"), SYSTEM)

    def test_pages_have_no_proof(self):
        for system in ("macos", "linux"):
            with self.subTest(system=system):
                with self.assertRaisesRegex(Rejected, "pages has no machine-code proof"):
                    self.session.check(self.page_source(system))
                path = CORE / "tests/page_frame.pel"
                source = self.session.choose(path.read_bytes(), "page_frame", imports(path, system))
                image = self.compiled(source)
                for candidate in (None, image):
                    with self.assertRaisesRegex(Rejected, "pages has no machine-code proof"):
                        self.session.check(source, image=candidate)

    def comparison(self, system):
        path = EXAMPLES / "cmp.pel"
        return self.session.choose(path.read_bytes(), "cmp", imports(path, system))

    def test_comparing_inputs(self):
        for system in ("linux", "macos"):
            with self.subTest(system=system):
                self.session.check(self.comparison(system))

    def test_comparison_faults(self):
        source = self.comparison(SYSTEM)
        for old, new in (
            (b"return (1, 0);", b"return (0, 0);"),
            (b"n < left.len()", b"n <= left.len()"),
            (b"return different;", b"return 0;"),
            (b"if code != 0 { return 2; }", b"if code != 0 { return 1; }"),
        ):
            with self.subTest(old=old):
                self.assertEqual(source.count(old), 1)
                self.refuse(source, source.replace(old, new))

    def test_comparison_owns_both_inputs(self):
        source = self.comparison(SYSTEM)
        for old, new, reason in (
            (b"defer close_input(a)?;", b"", "still owned"),
            (b"defer close_input(b)?;", b"", "still owned"),
            (b"defer close_input(b)?;", b"defer close_input(a)?;", "already moved"),
            (b"defer close_input(b)?;", b"close_input(b)?;", "already moved"),
        ):
            with self.subTest(old=old, new=new):
                self.assertEqual(source.count(old), 1)
                with self.assertRaisesRegex(Rejected, reason):
                    self.session.check(source.replace(old, new))

    def test_compare_files_io(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        run = self.trapped(self.work, "cmp", self.comparison(SYSTEM), "compare_files.c")
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertIn(b"comparisons", run.stdout)
        print(run.stdout.decode().strip())

    def test_compare_files_native(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        out = self.work / "cmp"
        program.build(EXAMPLES / "cmp.pel", "cmp", SYSTEM, out, {})
        subprocess.run([sys.executable, "-IB", CORE / "tests/compare_files.py", out], check=True, timeout=45)

    @unproved
    def test_sort_lines(self):
        exe = self.work / "sort_lines"
        program.build(EXAMPLES / "sort_lines.pel", "sort_lines", SYSTEM, exe, {})
        contained([sys.executable, "-IB", CORE / "tests/sort_lines.py", exe], 90)

    def test_which_files_were_read(self):
        """With status 0 the named files were opened, all of them in their order, and each was read to its end."""
        path = EXAMPLES / "cat.pel"
        right = path.read_bytes()
        wish = b"names_missed(io.names, 0, args[first..args.len()], args.len() - first) == 0 ==> io.named == from - first && io.reader == 0"
        claim = b"            ==> io.reader == 0 && io.named == args.len() - after_name(args, args.len()),"
        inner = (
            b", result == 0 && old(io.reader) == file + 1 ==> io.reader == 0",
            b", old(io.reader) == file + 1 ==> io.reader == file + 1",
        )
        opened = b"open_wanted(args[from..end + 1])"
        first = b"        if pass_on(file, room) != 0 { return 1; }\n"
        other = b"const OTHER: [u8; 2] = [120, 0];\n\nfn pass_on("
        rows = (
            ("reads nothing", b"    let mut from = first;\n", b"    if first <= args.len() { return 0; }\n    let mut from = first;\n"),
            ("reads one file twice", opened, b"open_wanted(args[first..name_end(args, first) + 1])"),
            ("leaves out the last one", b"        from = end + 1;", b"        from = args.len();"),
            ("opens another name", opened, b"open_wanted(OTHER)"),
            ("reads only a part", b"write_all(OUTPUT, room[0..size])?;", b"return write_all(OUTPUT, room[0..size]);"),
            ("skips the close", b"defer close_wanted(file)?;", b""),
            ("reads another file", b"read_some(file, room)", b"read_some(INPUT, room)"),
            ("two names in one", b"name_end(args, from);", b"args.len() - 1;"),
            ("begins at the end", first, b"        let (_, moved) = file_size(file);\n        if moved != 0 { return 1; }\n" + first),
            (
                "forgets a lost file",
                b"open_wanted(args[from..end + 1]);\n        if missing != 0 { return 1; }\n",
                b"open_wanted(OTHER);\n        if missing != 0 { return 1; }\n        let (left, odd) = read_some(4294967296, room);\n        if odd != 0 || left != 0 { return 1; }\n",
            ),
            (
                "the number of a closed file",
                first,
                b"        let (_, shut) = close(file);\n        let (again, taken) = create(OTHER);\n        if shut != 0 || taken != 0 || again != file { return 1; }\n" + first,
            ),
        )
        eof = b"if size == 0 { return 0; }"
        again = b"if size == 0 { let more = read_some(file, room)?; if more != 0 { return 1; } return 0; }"
        checker = Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py")
        self.addCleanup(checker.close)
        with mock.patch.dict(os.environ, PEL_FIND="0"):
            quick = Session(BIN, ROOT / "prover/theories")
        self.addCleanup(quick.close)
        for kernel in ("linux", "macos"):
            used = imports(path, kernel)
            self.assertTrue(checker.check(self.session.choose(right, "cat", used))["Python"])
            self.assertEqual(right.count(eof), 1)
            twice = right.replace(eof, again)
            self.assertTrue(self.session.check(self.session.choose(twice, "cat", used))["OK"])
            for name, old, new in rows:
                self.assertEqual(right.count(old), 1, name)
                wrong = right.replace(old, new)
                if b"OTHER" in new:
                    wrong = wrong.replace(b"fn pass_on(", other, 1)
                with self.subTest(kernel=kernel, wrong=name):
                    with self.assertRaisesRegex(Rejected, "cannot prove (postcondition|invariant)"):
                        quick.check(quick.choose(wrong, "cat", used))
                    if kernel == "macos":
                        continue
                    self.assertEqual((wrong.count(wish), wrong.count(claim)), (1, 1))
                    blind = wrong.replace(wish, b"from <= args.len()").replace(claim, b"            ==> io.sent == io.got,")
                    for clause in inner:
                        self.assertEqual(blind.count(clause), 1)
                        blind = blind.replace(clause, b"")
                    self.assertTrue(quick.check(quick.choose(blind, "cat", used))["OK"])

    def test_the_names_are_only_there_when_asked(self):
        """A program that says nothing about the files it reads has nothing about them in the text to prove."""
        source = b"""use system;
use files;

pub fn load(path: &[u8], room: &mut [u8]) -> usize with io
    requires 0 < path.len(), path[path.len() - 1] == 0
    ensures result <= room.len()CLAIM
{
    let (file, missing) = open_read(path);
    if missing != 0 { return 0; }
    let (n, failed) = read_all(file, room);
    let (_, late) = close(file);
    if failed != 0 || late != 0 { return 0; }
    return n;
}
"""
        path = self.work / "load.pel"
        words = b"names", b"named", b"reader"
        for kernel in ("linux", "macos"):
            path.write_bytes(source.replace(b"CLAIM", b""))
            used = imports(path, kernel)
            plain = self.session.choose(path.read_bytes(), "load", used)
            full = self.session.choose(source.replace(b"CLAIM", b", io.named == old(io.named)"), "load", used)
            for word in words:
                self.assertNotRegex(plain, rb"\b(?:io\.)?" + word + rb"\b")
                self.assertRegex(full, rb"\b" + word + rb"\b")
            self.assertTrue(self.session.check(plain)["OK"])
            self.assertTrue(self.session.check(full)["OK"])
        with self.assertRaisesRegex(Rejected, "this line needs a part of the history that the program does not name"):
            mixed = [f.replace(b"io.reader == reader_moved", b"io.faults == 0 || io.reader == reader_moved") for f in used]
            self.session.choose(source.replace(b"CLAIM", b"").replace(b"close(file)", b"file_size(file)"), "load", mixed)

    def test_only_reasons_are_left_out(self):
        """Without the names of the files only `assert` and calls of lemmas fall away, never a statement that does work."""
        source = b"""use system;
use files;

pub fn put(out: &mut [u8], x: u8, ghost p: usize) -> usize
    requires out.len() >= 1
    ensures result == 0, p == p, out[0] == x
{
    out[0] = x;
    return 0;
}

lemma plain(p: usize, n: usize)
    ensures p <= p + n
{}

pub fn start(out: &mut [u8]) -> usize with io
    requires out.len() >= 1
    ensures result <= 1CLAIM
{
    out[0] = 1;
    let mut e = 1;
    LINE
    return e;
}
"""
        idle = b"""fn idle(out: &mut [u8]) -> usize with io
    requires out.len() >= 1
{
    return put(out, 3, io.named);
}
"""
        why = "this line needs a part of the history that the program does not name"
        path = self.work / "start.pel"
        claimed = b", io.named == old(io.named)"
        for kernel in ("linux", "macos"):
            for line, works in (
                (b"e = put(out, 9, io.named);", True),
                (b"let k = put(out, 9, io.reader);", True),
                (b"if e == 1 { e = put(out, 9, io.named); }", True),
                (b"e = idle(out);", True),
                (b"e = io.named;", True),
                (b"if io.named == 0 { e = 0; }", True),
                (b"plain(io.named, 1) + put(out, 9, io.named);", True),
                (b"forall i in 0..2: put(out, 9, io.named);", True),
                (b"plain(io.named, 1);", False),
                (b"assert io.named == old(io.named);", False),
                (b"forall i in 0..2: plain(io.named, i);", False),
                (b"if e == 1 { plain(io.named, 1); } else {}", False),
            ):
                whole = source + idle if b"idle" in line else source
                path.write_bytes(whole.replace(b"LINE", line))
                used = imports(path, kernel)
                text = path.read_bytes().replace(b"CLAIM", b"")
                with self.subTest(kernel=kernel, line=line):
                    if works:
                        with self.assertRaisesRegex(Rejected, why):
                            self.session.choose(text, "start", used)
                        continue
                    chosen = self.session.choose(text, "start", used)
                    self.assertNotIn(b"io.named", chosen)
                    self.assertTrue(self.session.check(chosen)["OK"])
                    full = self.session.choose(path.read_bytes().replace(b"CLAIM", claimed), "start", used)
                    self.assertIn(line.split(b"{")[-1].split(b"}")[0].strip(), full)
                    self.assertTrue(self.session.check(full)["OK"])

    def test_a_release_stays_when_names_are_left_out(self):
        """The clause behind a line that is left out is still there, and a release that names a file is refused."""
        source = b"""use system;
use files;

fn take(out: &mut [u8]) -> usize with io
    ensures result == 0, io.named == old(io.named)
    releases RELEASED
{
    return 0;
}

pub fn start(out: &mut [u8]) -> usize with io
    ensures result == 0
{
    return take(out);
}
"""
        path = self.work / "start.pel"
        path.write_bytes(source.replace(b"RELEASED", b"out[0..out.len()]"))
        used = imports(path)
        chosen = self.session.choose(path.read_bytes(), "start", used)
        self.assertRegex(chosen, rb"ensures result == 0\s+releases out\[0\.\.out\.len\(\)\]")
        self.assertTrue(self.session.check(chosen)["OK"])
        with self.assertRaisesRegex(Rejected, "this line needs a part of the history that the program does not name"):
            named = source.replace(b"RELEASED", b"io.named == 0 ==> out[0..out.len()]")
            self.session.choose(named, "start", used)

    def test_failed_writes(self):
        path = self.work / "lost.pel"
        path.write_bytes(
            b"""use system;

pub fn lost(args: &[u8], room: &mut [u8]) -> usize with io
    requires io.sent == 0
    ensures result == 3 ==> io.sent == 0
{
    let (_, error) = write(OUTPUT, room);
    if error != 0 { return 3; }
    return 0;
}
"""
        )
        for kernel in ("linux", "macos"):
            used = imports(path, kernel)
            source = self.session.choose(path.read_bytes(), "lost", used)
            known = source.replace(b"error != 0", b"error == INTERRUPTED")
            with self.subTest(kernel=kernel):
                self.assertTrue(self.session.check(known)["OK"])
                if kernel == "linux":
                    self.assertTrue(self.session.check(source)["OK"])
                    continue
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source)

    def test_system_answers(self):
        source = b"""system fn read(file: usize, buf: &mut [u8]) -> (usize, usize) with io
    ensures result.0 <= buf.len(), result.1 != 0 ==> result.0 == 0
    = KERNEL READ(file, buf, buf.len());

system fn other(file: usize, buf: &mut [u8]) -> (usize, usize) with io
    requires 16 <= buf.len()
    ensures CLAIM
    = KERNEL OTHER(file, buf, buf.len());

fn both(room: &mut [u8]) -> usize with io
    requires 16 <= room.len()
{
    let (_, first) = other(0, room);
    let (_, second) = read(0, room);
    if first != 0 || second != 0 {
        return 1;
    }
    return 0;
}
"""
        for kernel, read, free in ((b"linux", b"63", b"99"), (b"macos", b"3", b"77")):
            for number, claim, good in (
                (free, b"result.0 == 1", True),
                (free, b"result.1 == 0 ==> buf[8] < 60", True),
                (read, b"result.0 <= 3", True),
                (free, b"result.0 > buf.len(), result.0 <= buf.len()", False),
                (free, b"result.0 > buf.len()", True),
                (free, b"result.0 > buf.len() + 9223372036854775808", False),
                (read, b"result.0 > buf.len()", False),
                (read, b"result.0 == 1, result.0 > buf.len()", False),
            ):
                text = source.replace(b"KERNEL", kernel).replace(b"READ", read)
                text = text.replace(b"OTHER", number).replace(b"CLAIM", claim)
                with self.subTest(kernel=kernel, number=number, claim=claim):
                    if good:
                        self.assertTrue(self.session.check(text)["OK"])
                        continue
                    with self.assertRaisesRegex(
                        Rejected, "that a call can be answered"
                    ):
                        self.session.check(text)

    @unproved
    def test_lookup_notes(self):
        lookup, writer = self.work / "lookup", self.work / "notes"
        program.build(EXAMPLES / "lookup_notes.pel", "lookup", SYSTEM, lookup, {})
        rooms = {"room": 1 << 16, "stage": 1 << 17, "out": 4096}
        program.build(EXAMPLES / "notes.pel", "notes", SYSTEM, writer, rooms)
        contained([sys.executable, "-IB", CORE / "tests/lookup_notes.py", lookup, writer], 90)

    @unproved
    def test_read_log(self):
        reader, tiny, writer = (self.work / name for name in ("read_log", "tiny", "notes"))
        source = EXAMPLES / "read_log.pel"
        program.build(source, "read_log", SYSTEM, reader, {})
        program.build(source, "read_log", SYSTEM, tiny, {"room": 128})
        with self.assertRaisesRegex(ValueError, "for these rooms"):
            program.build(source, "read_log", SYSTEM, self.work / "invalid", {"room": 55})
        rooms = {"room": 1 << 16, "stage": 1 << 17, "out": 4096}
        program.build(EXAMPLES / "notes.pel", "notes", SYSTEM, writer, rooms)
        contained([sys.executable, "-IB", CORE / "tests/read_log.py", reader, tiny, writer], 90)

    def test_read_log_io(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        import mend
        import read_log

        mend.constants()
        archive = self.work / "log"
        archive.write_bytes(read_log.archive([[b"one", b"next"], [b"th\0ree", b"", b"four"]]))
        run = self.trapped(self.work, "read_log", self.log_example("read_log"), "read_log.c", archive)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        print(run.stdout.decode().strip())

    @unproved
    def test_notes_tail(self):
        out = self.work / "tail"
        out.mkdir()
        for path in EXAMPLES.glob("*.pel"):
            (out / path.name).write_bytes(path.read_bytes())
        rooms = {"room": 1 << 16, "stage": 1 << 17}
        whole, loose = out / "whole", out / "loose"
        program.build(out / "notes.pel", "notes", SYSTEM, whole, rooms)
        text = example("disk")
        self.assertEqual(text.count(b"if size != end {"), 1)
        (out / "disk.pel").write_bytes(
            text.replace(b"if size != end {", b"if size < end {")
        )
        program.build(out / "notes.pel", "notes", SYSTEM, loose, rooms)
        file = out / "file"

        def run(exe, text):
            got = subprocess.run(
                [exe, file], input=text, capture_output=True, timeout=10
            )
            self.assertEqual(got.returncode, 0, got.stderr)
            return got.stdout

        run(whole, b"one\n")
        base = file.read_bytes()
        run(whole, b"a\n")
        middle = len(file.read_bytes())
        for letter in b"bcdefgh":
            file.write_bytes(file.read_bytes()[:middle])
            run(whole, bytes([letter, 10]))
            hidden = file.read_bytes()[middle:]
            if b"\n" not in hidden:
                break
        self.assertNotIn(b"\n", hidden)
        file.write_bytes(base)
        run(whole, b"." * (middle - len(base) - 41) + hidden + b"...\n")
        torn = file.read_bytes()
        self.assertEqual(torn[middle : middle + len(hidden)], hidden)
        for exe, listed in (
            (whole, b"1 one\n2 a\n"),
            (loose, b"1 one\n2 a\n3 " + bytes([letter, 10])),
        ):
            file.write_bytes(torn[:-1])
            self.assertEqual(run(exe, b"a\n"), b"1 one\n2\n")
            self.assertEqual(run(whole, b""), listed)

    @unproved
    def test_durable_notes(self):
        path = EXAMPLES / "notes.pel"
        source = self.session.choose(path.read_bytes(), "notes", imports(path))
        out = self.work / "notes"
        out.mkdir()
        exe, file = out / "command", out / "file"
        program.build(path, "notes", SYSTEM, exe, {"room": 1 << 16, "stage": 1 << 17})

        def run(text, status=0):
            got = subprocess.run(
                [exe, file], input=text, capture_output=True, timeout=10
            )
            self.assertEqual(got.returncode, status, got.stderr)
            return got.stdout

        self.assertEqual(run(b"one\n\nthree"), b"1\n2\n3\n")
        listed = b"1 one\n2 \n3 three\n"
        self.assertEqual(run(b""), listed)
        whole = file.read_bytes()
        file.write_bytes(whole + b"\x05" * 50)
        self.assertEqual(run(b"four\n"), listed + b"4\n")
        file.write_bytes(file.read_bytes()[:-1])
        self.assertEqual(run(b""), listed)
        self.assertEqual(file.read_bytes(), whole)
        file.write_bytes(b"\0" + whole[1:])
        self.assertEqual(run(b"", 2), b"")
        found = self.trapped(out, "notes", source, "notes.c")
        self.assertEqual(found.returncode, 0, found.stderr)
        for old, new in (
            (b"error = write_to(file, room[last..end], last);", b"error = 0;"),
            (b"error = sync_folder(folder);", b"error = 0;"),
            (
                b"return sync_folder(names[n.next..n.folder]);",
                b"return 0;",
            ),
            (b"sync_bytes(file));", b"0);"),
            (b"at = at + sent;", b"at = text.len();"),
            (b"if lost != 0 {", b"if lost == 77 {"),
        ):
            self.assertIn(old, source)
            with self.subTest(old=old):
                changed = source.replace(old, new)
                self.assertNotEqual(
                    self.trapped(out, "notes", changed, "notes.c").returncode, 0
                )

    def test_server_program(self):
        server, script = self.work / "serve", self.work / "serve.sh"
        rooms = {"table": 1 << 30, "memory": 1 << 34, "area": 1 << 34}
        program.build(EXAMPLES / "serve.pel", "serve", SYSTEM, server, rooms)
        text = (CORE / "tests/serve.sh").read_text()
        script.write_text(f"#!/bin/sh\nSERVE={shlex.quote(str(server))}\n{text}")
        script.chmod(0o755)
        test = [sys.executable, "-IB", CORE / "tests/durable.py", script, "10"]
        contained([*test, "types"], 600)
        test = [sys.executable, "-IB", CORE / "tests/serve.py", server]
        contained(test, 600)
        if installed("redis-server"):
            test = [sys.executable, "-IB", CORE / "tests/cache.py", script]
            contained([*test, "--seconds", "3"], 600)
            test[2] = CORE / "tests/sorting.py"
            contained(test, 600)
            test[2] = CORE / "tests/hyper.py"
            contained(test, 600)
            test[2] = CORE / "tests/dump.py"
            contained([*test, "--log"], 600)
            test[2] = CORE / "tests/geo.py"
            contained(test, 600)
            test[2] = CORE / "tests/wrapped.py"
            contained(test, 600)
            test[2] = CORE / "tests/names.py"
            contained(test, 600)
            test[2] = CORE / "tests/counts.py"
            contained(test, 600)
            test[2] = CORE / "tests/crossed.py"
            contained(test, 600)
            test[2] = CORE / "tests/limit.py"
            contained(test, 600)
            test[2] = CORE / "tests/reload.py"
            contained(test, 600)
            for name in ("resp3", "scripts", "script_library"):
                test = [sys.executable, "-IB", CORE / f"tests/{name}.py", server]
                contained([*test, "--seconds", "3"], 600)
        test = [sys.executable, "-IB", CORE / "tests/compat.py", server]
        contained(test, 600)
        test[2] = CORE / "tests/start.py"
        small, rooms = self.work / "small", {**rooms, "memory": 1 << 23}
        program.build(EXAMPLES / "serve.pel", "serve", SYSTEM, small, rooms)
        contained([*test, "--small", small], 600)
        test[2] = CORE / "tests/mend.py"
        contained(test, 600)
        contained([sys.executable, "-IB", CORE / "tests/full.py", small], 900)
        tiny, rooms = self.work / "tiny", {**rooms, "memory": 1 << 21}
        program.build(EXAMPLES / "serve.pel", "serve", SYSTEM, tiny, rooms)
        test = [sys.executable, "-IB", CORE / "tests/full.py", tiny]
        contained([*test, "--megabytes", "2"], 900)
        test = [sys.executable, "-IB", CORE / "tests/mend.py", server]
        test[2] = CORE / "tests/switch.py"
        contained([*test, "--seconds", "3"], 600)
        if installed("redis-server"):
            test[2] = CORE / "tests/watch.py"
            contained(test, 600)
            test[2] = CORE / "tests/entered.py"
            contained(test, 900)
            test[2] = CORE / "tests/lags.py"
            contained(test, 600)
            test[2] = CORE / "tests/again.py"
            contained(test, 600)
            test[2] = CORE / "tests/turns.py"
            contained(test, 600)
            test[2] = CORE / "tests/claims.py"
            contained(test, 900)
            test[2] = CORE / "tests/shapes.py"
            contained([*test, "--batches", "1", "--steps", "8"], 600)
            test[2] = CORE / "tests/storm.py"
            contained([*test, "--known", "--seconds", "10"], 600)
            contained([*test, "--crowded", "--seconds", "10"], 600)
            test[2] = CORE / "tests/focus.py"
            for what in ("fields", "groups", "lists"):
                case = [*test[:3], what, *test[3:], "--known", "--seconds", "5"]
                contained(case, 600)

    def test_places_faults(self):
        seen = 0
        for test in ast.walk(ast.parse(Path(__file__).read_text())):
            if not isinstance(test, ast.FunctionDef):
                continue
            known, tables = {}, []
            for node in ast.walk(test):
                if isinstance(node, ast.Assign) and isinstance(
                    node.targets[0], ast.Name
                ):
                    if isinstance(node.value, ast.Constant):
                        known[node.targets[0].id] = node.value.value
                    if isinstance(node.value, ast.Tuple):
                        tables += node.value.elts
            for row in tables:
                if not isinstance(row, ast.Tuple) or len(row.elts) < 3:
                    continue
                name, old = (
                    known.get(x.id)
                    if isinstance(x, ast.Name)
                    else getattr(x, "value", None)
                    for x in row.elts[:2]
                )
                if not isinstance(name, str) or not isinstance(old, bytes):
                    continue
                path = EXAMPLES / f"{name}.pel"
                if not path.exists():
                    continue
                count = path.read_bytes().count(old)
                assert count == 1 or count and len(row.elts) > 3, (
                    test.name,
                    name,
                    old,
                    count,
                )
                seen += 1
        self.assertGreater(seen, 40)

    def test_shelf_faults(self):
        out = Path(tempfile.mkdtemp(dir=self.work))
        for path in (*EXAMPLES.glob("*.pel"), CORE / "tests/shelf.pel"):
            shutil.copy(path, out)
        path = out / "shelf.pel"
        source = self.session.choose(path.read_bytes(), "shelf", imports(path))
        path.write_bytes(source)
        command = [BIN / "pel-core", "sizes", path]
        run = subprocess.run(command, capture_output=True, text=True)
        assert run.returncode == 0, ("shelf.pel", run.stderr)

    def test_order_of_calls(self):
        top = b"""use system;
use files;
use disk;

fn confirm(m: &[u8], file: usize, d: &[u8]) -> usize with io
    requires 40 <= m.len(), m.read_u64_le(0) == 0, file == io.follow ==> io.dirty == 0
    ensures io.follow == old(io.follow), io.dirty == old(io.dirty)
{
    let (_, error) = send(7, d);
    return error;
}

pub fn part(names: &[u8], m: &mut [u8], b: &[u8], head: &mut [u8], file: usize, next: usize, x: usize, y: usize) -> usize with io
    requires io.dirty == 0
{
    if m.len() < 40 || m.len() >= 4611686018427387904 || b.len() >= 65536 || head.len() != LOG_HEAD { return 1; }
    if file >= 4294967296 || next >= 4294967296 || file == next { return 1; }
    if m.read_u64_le(0) > m.len() - 40 { return 1; }
    if x < 2 || y <= x || names.len() <= y { return 1; }
    if names[x - 1] != 0 || names[y - 1] != 0 || names[names.len() - 1] != 0 { return 1; }
    let n = Names { path: x, next: y, folder: names.len() };
    let (p, error) = log_put(file, m, Place { end: 32, seq: 0, prev: 0 }, 5);
    if error != 0 { return error; }
    let late = sync_bytes(file);
    if late != 0 { return late; }
    let copied = write_to(next, b, LOG_HEAD);
    if copied != 0 { return copied; }
    let told = confirm(m, file, b);
    if told != 0 { return told; }
    let bad = log_swap(names, n, next, head, 2, p.end);
    if bad != 0 { return bad; }
    return confirm(m, next, b);
}
"""
        files = {name: example(name) for name in ("files", "disk", "log")}
        files = {"system": (CORE / f"system/{SYSTEM}.pel").read_bytes(), **files}

        def chosen(source, **changed):
            used = tuple({**files, **changed}.values())
            return self.session.choose(source, "part", used)

        plain = chosen(top)
        self.accept(plain)
        saved = b"    let late = sync_bytes(file);\n    if late != 0 { return late; }\n"
        told = b"    let told = confirm(m, file, b);\n    if told != 0 { return told; }\n"
        early = top.replace(told, b"").replace(saved, told + saved)
        wrong = (
            chosen(early),
            chosen(top.replace(b" || file == next", b"")),
            chosen(top.replace(b"if bad != 0 { return bad; }", b"if bad == 9 { return bad; }")),
        )
        for k, source in enumerate(wrong):
            with self.subTest(k=k):
                self.refuse(plain, source)
        for name, old, new in (
            ("disk", b"let error = sync_file(file);\n    if", b"let error = 0;\n    if"),
            ("disk", b"    stage.write_u64_le(0, 0);\n", b""),
            ("files", b"        let (_, error) = sync_data(file);\n        if error != INTERRUPTED {\n            return error;",
             b"        let (_, error) = sync_data(file);\n        if error != INTERRUPTED {\n            return 0;"),
        ):
            text = files[name]
            self.assertEqual(text.count(old), 1)
            with self.subTest(old=old):
                self.refuse(plain, chosen(top, **{name: text.replace(old, new)}))

    def test_save_of_the_log(self):
        top = b"""
pub fn part(m: &mut [u8], a: &mut [u8], file: usize, end: usize, seq: usize, cap: usize, now: usize) -> usize with io
    requires io.dirty == 0
    ensures result == 0 && a.read_u64_le(S_LOGGED) != 0 ==> m.read_u64_le(cap) == 0,
        result == 0 && a.read_u64_le(S_LOGGED) != 0 && a.read_u64_le(S_SYNC) == EACH_TIME && file == io.follow
            ==> io.dirty == 0
{
    if a.len() < 65536 || a.len() >= 4611686018427387904 || m.len() < 40 || m.len() >= 4611686018427387904 { return 1; }
    if file >= 4294967296 || end >= 4611686018427387904 || seq >= 4611686018427387904 || cap > m.len() - 40 { return 1; }
    if m.read_u64_le(cap) > m.len() - cap - 40 { return 1; }
    if a.read_u64_le(SYNCED) > now || now > 4611686018427387904 { return 1; }
    let l = Log { file: file, end: end, seq: seq, prev: 0, cap: cap, base: 0, generation: 0 };
    let (next, error) = save(m, l, now, a);
    if next.end == 0 && error == 0 { return 0; }
    return error;
}
"""
        folder = self.work / "save"
        shutil.copytree(EXAMPLES, folder)
        shutil.copy(CORE / f"system/{SYSTEM}.pel", folder / "system.pel")
        used = imports(folder / "serve.pel")
        text = example("serve").replace(b"\npub fn serve(", b"\nfn serve(") + top
        plain = self.session.choose(text, "part", used)
        self.accept(plain)
        for old, new in (
            (
                b"    if a.read_u64_le(S_LOGGED) == 0 { return (l, 0); }",
                b"    if a.read_u64_le(S_LOGGED) != 0 { return (l, 0); }",
            ),
            (
                b"    if bad != 0 { return (l, bad); }\n    let late",
                b"    if bad == 9 { return (l, bad); }\n    let late",
            ),
            (b"    let late = save_sync(l.file, now, a);", b"    let _ = save_sync(l.file, now, a);\n    let late = 0;"),
            (b"    a.write_u64_le(UNSYNCED, 1);", b"    a.write_u64_le(UNSYNCED, 0);"),
            (b"how == NEVER { return 0; }", b"how == EACH_TIME { return 0; }"),
            (b"if how == EACH_SECOND && now", b"if how != NEVER && now"),
            (b"    return sync_bytes(file);", b"    let _ = sync_bytes(file);\n    return 0;"),
        ):
            self.assertEqual(text.count(old), 1, old)
            with self.subTest(old=old):
                self.refuse(
                    plain, self.session.choose(text.replace(old, new), "part", used)
                )

    @unittest.skipUnless(SYSTEM == "linux", "follows the system calls of Linux")
    def test_order_of_replies(self):
        tracer = self.work / "order"
        flags = ["-O2", "-Wall", "-Wextra", "-Werror"]
        subprocess.run(["cc", *flags, CORE / "tests/order.c", "-o", tracer], check=True)
        rooms = {"table": 1 << 27, "memory": 1 << 32, "area": 1 << 32}
        text = example("serve")
        saves = b"""        let (saved, lost) = save(m[0..pool], l, now, a);
        if lost != 0 {
            return lost;
        }
        l = saved;
"""
        start = text.rindex(saves)
        stopping = b"        if a.read_u64_le(STOPPING)"
        send, rest = text[start + len(saves) :].split(stopping, 1)
        early = text[:start] + send + saves + stopping + rest
        synced = b"    return sync_bytes(file);"
        held = b"    return field(a, i, F_LISTED) & 2 == 0;"
        self.assertEqual((text.count(synced), text.count(held)), (1, 1))
        wrong = (
            (early, b"always: order: a reply before its entry"),
            (text.replace(synced, b"    return 0;"), b"a reply before the sync"),
            (text.replace(held, b"    return true;"), b"always: order: a reply before its entry"),
        )
        for k, (source, cause) in enumerate(((text, None), *wrong)):
            folder = self.work / f"order{k}"
            shutil.copytree(EXAMPLES, folder)
            (folder / "serve.pel").write_bytes(source)
            server = folder / "server"
            program.build(folder / "serve.pel", "serve", SYSTEM, server, rooms)
            test = [sys.executable, "-IB", CORE / "tests/order.py", tracer, server]
            run = subprocess.run(test, capture_output=True, timeout=600)
            with self.subTest(cause=cause):
                if cause is None:
                    self.assertEqual(run.returncode, 0, run.stderr)
                    print(run.stdout.decode(), end="")
                else:
                    self.assertNotEqual(run.returncode, 0)
                    self.assertIn(cause, run.stderr)

    def test_stepwise_rewrite(self):
        steps = (
            ("rewrite", b"const PIECE: usize = 1048576;", b"const PIECE: usize = 64;"),
            ("rewrite", b"const SETTLE: usize = 8388608;", b"const SETTLE: usize = 500;"),
            ("load", b"const WINDOW: usize = 8388608;", b"const WINDOW: usize = 200;"),
        )
        copied = b"} else if r.read_u64_le(READ) < l.end {"
        uncut = b"if size != p.end {\n        error = cut_file(file, p.end);"
        faults = (
            ("disk", b"return (next, sync_bytes(file));", b"return (next, 0);"),
            ("rewrite", b"s.write_u64_le(EMITTED, part);", b"s.write_u64_le(EMITTED, 0);"),
            ("load", b"error = write_to(file, b[0..part], last);", b"error = 0;"),
            ("load", uncut, uncut.replace(b"!=", b"<")),
            ("load", b"error = sync_file(file);", b"error = 0;"),
            ("load", b"return sync_folder(folder);", b"return 0;"),
            ("rewrite", copied, copied.replace(b"(READ)", b"(READ) + 100")),
            ("rewrite", b"return frame_out(s, b, b.read_u64_le(16));", b"return (n, 0);"),
            ("rewrite", b"s.write_u64_le(FROM, from);", b"s.write_u64_le(FROM, 0);"),
            ("rewrite", b"r.write_u64_le(FROM, done);", b"r.write_u64_le(FROM, 0);"),
            ("disk", b"let error = sync_file(file);\n    if", b"let error = 0;\n    if"),
            ("disk", b"return sync_folder(names[n.next..n.folder]);", b"return 0;"),
            ("log", b"kind != LOG_MAGIC && kind != LOG_FIRST", b"kind != LOG_MAGIC"),
            ("trouble", b"if wrong == 0 { wrong = sync_file(to); }", b""),
            ("trouble", b"if wrong == 0 { wrong = sync_folder(folder); }", b""),
            ("restore", b"if e[at] == 5 {", b"if e[at] == 6 {"),
            ("restore", b"m.write_u64_le(t[CAP], 0);", b""),
            ("restore", b"if late != 0 {", b"if late == 1 {"),
            ("walk", b"if total == 0 {", b"if total == 1 << 40 {"),
            ("walk", b"p.read_u64_le(meta + GONE_SEQ));", b"0);"),
        )
        long = "PEL_LONG" in os.environ
        paths = [*EXAMPLES.glob("*.pel"), CORE / "tests/shelf.pel"]
        kept = {path.stem: path.read_bytes() for path in paths}
        for name, old, new in (*steps, *faults):
            self.assertEqual(kept[name].count(old), 1, old)
        for name, old, new in steps:
            kept[name] = kept[name].replace(old, new)

        def run(change):
            out = Path(tempfile.mkdtemp(dir=self.work))
            texts = dict(kept)
            for name, old, new in change:
                texts[name] = texts[name].replace(old, new)
            for name, text in texts.items():
                (out / f"{name}.pel").write_bytes(text)
            used = imports(out / "shelf.pel")
            source = self.session.choose(texts["shelf"], "shelf", used)
            return self.trapped(out, "shelf", source, "shelf.c", "4"), out

        with ThreadPoolExecutor(16 if long else 3) as pool:
            good = pool.submit(run, ())
            wrong = faults if long else faults[:2]
            runs = [pool.submit(run, (fault,)) for fault in wrong]
            found, out = good.result()
            self.assertEqual(found.returncode, 0, found.stderr)
            if long:

                def more(first):
                    command = [out / "fake", "8", "100", str(first)]
                    return subprocess.run(command, capture_output=True, timeout=3000)

                for one in pool.map(more, range(5, 133, 8)):
                    self.assertEqual(one.returncode, 0, one.stderr)
                    print(one.stdout.decode(), end="")
            for (_, old, _), result in zip(wrong, runs):
                with self.subTest(old=old):
                    self.assertNotEqual(result.result()[0].returncode, 0)

    @unproved
    def test_double_text(self):
        source = self.session.choose(example("digits"), "double_text")
        exe = self.natives(CORE / "tests/digits.c", {"double_text": source})
        rng = random.Random(5)
        values = [0.0, 1.5, 0.1, 1e21, 1e22, 1e23, 1e-7, 123.456, 1e17, float("inf")]
        values += [2.0**k for k in range(-1074, 1024)]
        values += [10.0**k for k in range(-323, 309)]
        values += [struct.unpack("<d", rng.randbytes(8))[0] for _ in range(20000)]
        values += [round(rng.uniform(-1e6, 1e6), rng.randrange(8)) for _ in range(9000)]
        values = [v for v in values if v == v]
        data = b"".join(struct.pack("<d", v) for v in values)
        run = subprocess.run([exe], input=data, check=True, capture_output=True)
        lines = run.stdout.decode().splitlines()
        wanted = "1.5 0.1 1e+21 1e+22 1e+23 1e-7 123.456 100000000000000000 inf"
        self.assertEqual(lines[1:10], wanted.split())

        def digits(text):
            return text.lstrip("-").split("e")[0].replace(".", "").strip("0")

        for value, line in zip(values, lines, strict=True):
            if abs(value) < 2**53 or abs(value) > 2**63:
                self.assertEqual(digits(line), digits(repr(value)))

    @unittest.skipUnless(shutil.which("redis-server"), "needs redis-server")
    def test_rdb_files(self):
        read, write = self.work / "rdb_log", self.work / "log_rdb"
        rooms = {"area": 1 << 32, "y": 4096}
        program.build(EXAMPLES / "rdb_log.pel", "rdb_log", SYSTEM, read, rooms)
        rooms = {"table": 1 << 28, "memory": 1 << 32, "area": 1 << 32}
        program.build(EXAMPLES / "log_rdb.pel", "log_rdb", SYSTEM, write, rooms)
        test = [sys.executable, "-IB", CORE / "tests/rdb.py", read, write, "5"]
        contained(test, 600)

    def test_idle_loops(self):
        system = (CORE / f"system/{SYSTEM}.pel").read_bytes()
        source = b"""use system;
        fn next(buf: &mut [u8]) -> usize with io {
            let mut n = 0;
            loop {
                let (got, error) = read(INPUT, buf);
                if error != INTERRUPTED { return got; }
                n = n + 1;
                if n > 5 { break; }
            }
            return 0;
        }
        pub fn top(buf: &mut [u8]) -> usize with io { return next(buf); }
        """
        for old, new, cause in (
            (b"", b"", None),
            (b"loop {", b"loop { if n > 3 { continue; }", "every round"),
            (b"if n > 5 { break; }", b"", "after unconditional exit"),
            (b"n = n + 1;", b"loop { n = n + 1; if n > 3 { break; } }", "every round"),
        ):
            altered = source.replace(old, new, 1)
            if cause == "after unconditional exit":
                with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                    self.session.choose(altered, "top", [system])
                continue
            changed = self.session.choose(altered, "top", [system])
            file, out = self.work / "loops.pel", self.work / "loops"
            file.write_bytes(changed)
            run = subprocess.run(
                [BIN / "pel-core", "compile", file, out], capture_output=True, text=True
            )
            with self.subTest(new=new):
                self.assertEqual(run.returncode == 0, cause is None, run.stderr)
                self.assertRegex(run.stderr, cause or "^$")

    def test_nested_calls(self):
        source = (CORE / "tests/nested.pel").read_bytes()
        names = ("guarded", "either", "order", "chain", "count", "store")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/nested.c",
            "nested",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new, cause in (
            (
                "guarded",
                b"i < s.len() && small(get(s, i))",
                b"small(get(s, i)) && i < s.len()",
                ".",
            ),
            ("either", b"i >= s.len() || small", b"i > s.len() || small", "."),
            (
                "order",
                b"s[0] * 65536 + bump(s, 0) * 256",
                b"bump(s, 0) * 256 + s[0] * 65536",
                ".",
            ),
            (
                "count",
                b"while i < s.len() && small(get(s, i))",
                b"while small(get(s, i))",
                "loop condition",
            ),
            ("count", b"invariant i <= s.len()", b"invariant small(i)", "cannot call"),
            ("store", b"get(s, 1) +", b"get(s) +", "takes 2 arguments"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_specifications_beyond_a_word(self):
        big = b"""spec fn big(n: usize) -> usize { 4294967296 * 4294967296 + n }

lemma whole(x: usize)
    ensures x as u64 <= 18446744073709551615, x.wrapping_add(0) == x as usize,
        x << 0 == x.wrapping_mul(1), x >> 0 == x, x.wrapping_sub(0) == x % 18446744073709551615 % 1 + x as u64
{}

fn f(n: u64, k: u8, t: &[u64]) -> u64
    requires n < 5, t.len() > 5
    ensures result == n, CLAIM
{
    return n.wrapping_add(0) << 0;
}
"""
        words = (
            b"n.wrapping_add(0) == n, n << 0 == n, n.wrapping_mul(1) == n, n.wrapping_sub(0) == n",
            b"k > 0 ==> n / k == (n / k) as u64",
            b"n as u64 == n, k as usize == k, t[1] as u64 == t[1], (!(!n)) == n, n.add_high(0) == 0",
        )
        forms = (
            b"big(7).wrapping_add(0)", b"big(7).wrapping_sub(0)", b"big(7).wrapping_mul(1)", b"(big(7) << 0)",
            b"(big(7) as u64)", b"(big(7) as i64 as u64)", b"(!(!big(7)))",
        )
        for claim in (*words, b"big(7).add_high(0) == 0", *(x + b" == 7" for x in forms)):
            with self.subTest(claim=claim.decode()):
                self.session.check(big.replace(b"CLAIM", claim))
        wrong = (
            *(x + b" > 7" for x in forms), b"(!big(7)) == 0", b"big(7).add_high(0) == 1",
            b"(!(18446744073709551615 - big(7))) == big(7)", b"forall i in 0..big(7): i as u64 == i",
            b"n / k == (n / k) as u64",
        )
        for claim in wrong:
            with self.subTest(claim=claim.decode()):
                with self.assertRaisesRegex(verify.Rejected, "cannot prove postcondition"):
                    self.session.check(big.replace(b"CLAIM", claim))

    def test_random_specifications(self):
        first = random.SystemRandom().getrandbits(32)
        print(f"first seed {first}", file=sys.stderr)
        with ThreadPoolExecutor(4) as pool:
            jobs = [
                pool.submit(readings.compare, BIN / "pel-core", self.work / f"readings{seed}", seed, depth=1 + seed % 4)
                for seed in range(first, first + 40)
            ]
            self.assertEqual([wrong for job in jobs for wrong in job.result()], [], f"first seed {first}")

    def test_complement_in_specifications(self):
        source = (CORE / "tests/turned.pel").read_bytes()
        self.session.check(source)
        for old, new in (
            (b"result == turned(x)", b"result == x"),
            (b"return x != 1;", b"return x == 1;"),
            (b"return x % 2 != 0;", b"return x % 2 == 0;"),
            (b"return a || x != 2;", b"return x != 2;"),
        ):
            with self.subTest(wrong=new.decode()):
                self.assertEqual(source.count(old), 1)
                with self.assertRaisesRegex(verify.Rejected, "cannot prove postcondition"):
                    self.session.check(source.replace(old, new))
        wrong = source.replace(b"{ !(x == 1) }", b"{ !x == 1 }")
        with self.assertRaisesRegex(verify.Rejected, r"write '!\(a == b\)' or '\(!a\) == b'"):
            self.session.check(wrong)

    def test_complement_inside_words(self):
        source = b"""fn both(x: u64, y: u64) -> u64
{
    return !(!x | !y);
}

fn more(x: u64, y: u64, z: u64) -> u64 {
    let a = !x & y;
    let b = !(x ^ y).wrapping_sub(z);
    let c = !x.swap_bytes().wrapping_add(!y);
    return a | (!b >> 3) | !c | !z.wrapping_mul(!x);
}

fn pick(x: u64, y: u64, m: u64) -> u64
    ensures result == (x & m) | (y & !m)
{
    return (x & m) | (y & !m);
}

fn rest(x: u64, y: u64) -> u64
    ensures result <= !x
{
    return !x & !!y;
}
"""
        self.session.check(source)
        wrong = source.replace(b"ensures result <= !x", b"ensures result <= x")
        with self.assertRaisesRegex(verify.Rejected, "cannot prove postcondition"):
            self.session.check(wrong)

    def test_signed_integers(self):
        source = (CORE / "tests/signed.pel").read_bytes()
        names = re.findall(rb"^pub fn (\w+)", source, re.M)
        names = [n.decode() for n in names]
        sources = dict.fromkeys(names, source)
        for mode in ("compile", "compile-checked", "compile-needed"):
            exe = self.natives(CORE / "tests/signed.c", sources, mode)
            subprocess.run([exe], check=True, timeout=60)
        for name in names:
            with self.subTest(name=name):
                chosen = self.session.choose(source, name)
                self.assertTrue(self.session.check(chosen)["OK"])
        need, post = "cannot prove", "cannot prove postcondition"
        for name, old, new, reason in (
            ("sums", b"(a + b, a - b)", b"(a + b, b - a)", post),
            ("sums", b"a: i32, b: i32", b"a: i64, b: i64", need),
            ("products", b"a == 0 ==> result.0 == 0", b"result.0 != 0", post),
            ("products", b"b < 0 ==> result.0 < 0", b"b <= 0 ==> result.0 < 0", post),
            ("products", b"a: i32, b: i32", b"a: i64, b: i64", need),
            ("parts", b"b != 0, a ==", b"a ==", need),
            ("parts", b", a == -9223372036854775808 ==> b != -1", b"", need),
            ("parts", b"a >= 0 ==> result.1 >= 0", b"result.1 >= 0", post),
            ("parts", b"-5 ==> result.0 == 0", b"-5 ==> result.0 == -1", post),
            ("hundreds", b"result.1 > -100", b"result.1 >= 0", post),
            ("hundreds", b"-7 ==> result.1 == -7", b"-7 ==> result.1 == 93", post),
            ("order", b"if a < b {", b"if a as u64 < b as u64 {", post),
            ("answers", b"return (a < b", b"return (a <= b", post),
            ("answers", b"a >= -3)", b"a > -3)", post),
            ("shifts", b"k < 64", b"k <= 64", need),
            ("shifts", b"a >> 7)", b"((a as u64) >> 7) as i64)", post),
            ("spread", b"result >= -1", b"result >= 0", post),
            ("clamp", b"if x < LOW", b"if x < HIGH", post),
            ("clamp", b"LOW: i64 = -500", b"LOW: i64 = -501", post),
            ("total", b"sum = sum + s[i]", b"sum = sum - s[i]", need),
            ("total", b"<= 4294967295", b"<= 4611686018427387903", need),
            ("total", b"n - 1] >= 0 { loss", b"n - 1] >= 1 { loss", need),
            ("signs", b"to[i] = -1", b"to[i] = x", need),
            ("sums", b"-> (i64, i64)", b"-> (i64, u64)", "convert"),
            ("order", b"if a < b {", b"if a < b as u64 {", "convert one with 'as'"),
            ("clamp", b"LOW + 1000", b"LOW - 9223372036854775807", "fit in i64"),
        ):
            with self.subTest(name=name, old=old):
                chosen = self.session.choose(source, name)
                self.assertIn(old, chosen)
                with self.assertRaisesRegex(verify.Rejected, reason):
                    self.session.check(chosen.replace(old, new, 1))

    def test_given_image_checks_signed_negation(self):
        source = b"""fn negate(x: i64) -> (i64, error)
    ensures !(-(x) >= -9223372036854775808 && -(x) <= 9223372036854775807) ==> result.0 == 0 && result.1 == 75,
            -(x) >= -9223372036854775808 && -(x) <= 9223372036854775807 ==> result.0 == -(x) && result.1 == 0
{ return (0, 0); }"""
        image = bytes.fromhex(
            "0c0080d2 810100cb 2000008a 0d00f0d2 1f000deb 82000054 "
            "e00301aa 010080d2 c0035fd6 610980d2 000080d2 c0035fd6"
        )
        self.assertEqual(self.session.check(source, image=image)["Image"], digest(image))
        for old, new in ((b"== 75", b"== 34"), (b"== -(x)", b"== x")):
            with self.subTest(old=old), self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                self.session.check(source.replace(old, new), image=image)

    def test_given_images_keep_signed_comparison_flags(self):
        magnitude = b"""fn magnitude(x: usize) -> i64
    ensures ((x as u32) as i32) < 0 ==> result == -((x as u32) as i32),
            ((x as u32) as i32) >= 0 ==> result == ((x as u32) as i32)
{ return 0; }"""
        cap = b"""fn cap(x: i64) -> i64
    ensures x > 63 ==> result == 63, x <= 63 ==> result == x
{ return 0; }"""
        enough = b"""fn enough(x: i64) -> usize
    ensures x >= 8 ==> result == 1, x < 8 ==> result == 0
{ return 0; }"""
        both = b"""fn both(x: i64, y: i64) -> usize
    ensures x >= 7 && y == 3 ==> result == 1, x < 7 ==> result == 0, y != 3 ==> result == 0
{ return 0; }"""
        minimum = b"""fn minimum(a: i64, b: i64) -> i64
    ensures a < b ==> result == a, a >= b ==> result == b
{ return 0; }"""
        for source, words in (
            (magnitude, "007c4093 1f0000f1 00a480da c0035fd6"),
            (cap, "1ffc00f1 ec0780d2 80c1809a c0035fd6"),
            (enough, "1f2000f1 e1079f9a e0b79f9a c0035fd6"),
            (both, "1f1c00f1 20a843fa e0179f9a c0035fd6"),
            (minimum, "3f080071 1f0001eb 20a0809a c0035fd6"),
        ):
            with self.subTest(words=words):
                image = bytes.fromhex(words)
                made = self.session.check(source, image=image)
                self.assertEqual(made["Image"], digest(image))
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(magnitude, image=bytes.fromhex("007c4093 1f0000f1 00b480da c0035fd6"))
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(cap.replace(b"== 63", b"== 62"), image=bytes.fromhex("1ffc00f1 ec0780d2 80c1809a c0035fd6"))

    def test_signed_choice_beside_kept_values(self):
        kept = range(16)
        source = f"""fn nearest(s: &mut [u64], a: i64, b: i64) -> i64
    requires s.len() >= 1
    ensures result <= b
{{
    s[0] = 0;
    let x = choose(a < b, a, b);
    return x;
}}
pub fn lower(s: &mut [u64], a: i64, b: i64) -> (i64, u64)
    requires s.len() == {len(kept)}
    ensures result.0 <= b
{{
    {" ".join(f"let v{i} = s[{i}];" for i in kept)}
    let x = nearest(s, a, b);
    let y = nearest(s, x, b);
    let z = nearest(s, y, b);
    return (z, {" ^ ".join(f"v{i}" for i in kept)});
}}""".encode()
        out = self.work / "choice"
        chosen = self.session.choose(source, "lower")
        self.assertTrue(self.session.check(chosen, output=out)["OK"])
        words = [w for (w,) in struct.iter_unpack("<I", (out / "body.bin").read_bytes())]
        self.assertTrue(any(w & 0xFFE0FC00 == 0x9A80B000 for w in words))
        self.assertTrue(any(w & 0xFFFFFC00 == 0x4E181C00 for w in words))
        false = chosen.replace(b"choose(a < b, a, b)", b"choose(a < b, b, a)")
        self.assertNotEqual(false, chosen)
        with self.assertRaisesRegex(verify.Rejected, "cannot prove postcondition"):
            self.session.check(false)

    def test_comparisons_as_values(self):
        source = (CORE / "tests/compared.pel").read_bytes()
        names = ("least", "held", "weighed", "agree", "between", "last", "run")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/compared.c",
            "compared",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new, cause in (
            ("least", b"= a < b;", b"= a > b;", "."),
            (
                "held",
                b"= i < s.len() && s[i] == x;",
                b"= s[i] == x && i < s.len();",
                ".",
            ),
            ("weighed", b"(s[0] < 5, bump(s),", b"(s[0] < 4, bump(s),", "."),
            ("agree", b"(a < b) == (b", b"(a < b) != (b", "."),
            ("between", b"(a < b, a > b)", b"(a < b, a >= b)", "."),
            ("between", b"!(c == 0)", b"(c == 0)", "."),
            ("last", b"= s[i] < x;", b"= s[i] <= x;", "."),
            ("least", b"= a < b;", b"= (a < b) + 1;", "not a number"),
            ("least", b"= a < b;", b": usize = a < b;", "incompatible type"),
            ("least", b"= a < b;", b"= a < b < 3;", "expected ';'"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_disjoint_parts(self):
        source = (CORE / "tests/parts.pel").read_bytes()
        names = ("split", "turned", "doubled", "table", "rest")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/parts.c",
            "parts",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new in (
            ("split", b"s[n + 1..2 * n + 1]);", b"s[n - 1..2 * n - 1]);"),
            ("split", b"s[n] == old(s[n])", b"s[n] == 1"),
            ("turned", b"fill(s[n..], s[0..n]);", b"fill(s, s);"),
            ("doubled", b"copy(s[0..n], s[n..]);", b"copy(s[1..n + 1], s[n..]);"),
            ("table", b"t[0..n], t[n..2 * n]", b"t[0..n + 1], t[n..2 * n]"),
            ("rest", b"t[1] = 9;", b"t[0] = 9;"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_jump_to_a_choice(self):
        source = (CORE / "tests/choices.pel").read_bytes()
        chosen = {n: self.session.choose(source, n) for n in ("turn", "name")}
        for name, count in (("turn", 2), ("name", 1)):
            image = self.compiled(chosen[name])
            words = [w for (w,) in struct.iter_unpack("<I", image)]
            jumps = sum(w & 0xFFFFFC1F == 0xD61F0000 for w in words)
            self.assertEqual(jumps, count, name)
        exe = self.link(
            CORE / "tests/choices.c",
            "choices",
            {name: {} for name in chosen},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new in (
            ("name", b"x == 9 { return 9; }", b"x == 9 { return 8; }"),
            ("name", b"return 99;", b"return 98;"),
            ("name", b"x == 3 ", b"x == 4 "),
            ("turn", b"a & 63); a", b"a & 127); a"),
            ("turn", b"a = cut(a + 15)", b"a = a + 15"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_jump_to_a_choice_with_a_stack(self):
        source = (CORE / "tests/choices_stack.pel").read_bytes()
        words = struct.iter_unpack("<I", self.compiled(source))
        jumps = sum(w & 0xFFFFFC1F == 0xD61F0000 for (w,) in words)
        self.assertEqual(jumps, 2)
        exe = self.link(
            CORE / "tests/choices_stack.c",
            "choices_stack",
            {"kept": {}},
            sources={"kept": source},
        )
        subprocess.run([exe], check=True, timeout=60)
        old, new = b"i == 3 { return (919009, 3)", b"i == 3 { return (919009, 4)"
        self.assertIn(old, source)
        with self.assertRaises(Rejected):
            self.session.check(source.replace(old, new))

    def test_powers_of_two(self):
        source = (CORE / "tests/powers.pel").read_bytes()
        names = ("bit_set", "bit_has", "bit_mask", "bit_seen")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/powers.c",
            "powers",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new in (
            ("bit_set", b"i < 64", b"i < 65"),
            ("bit_mask", b"(1 << i) - 1;", b"(1 << i) - 2;"),
            ("bit_seen", b"1 << s[i] % 64", b"1 << s[i]"),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_constant_expressions(self):
        source = b"""const BASE: usize = 64;
        const NEXT: usize = BASE + 2 * 32;
        const MASK: usize = (1 << 12) - 1;
        const PACKED: usize = NEXT << 16 | 5;
        const ROWS: [u16; NEXT / 32] = [BASE, NEXT - 1, MASK & 255, 7];
        fn pick(i: usize) -> usize
            requires i < ROWS.len()
            ensures result == ROWS[i] + 128, NEXT == 128, MASK == 4095
        { return ROWS[i] + NEXT; }
        """
        self.session.check(source)
        for old, new, cause in (
            (b"BASE + 2 * 32", b"BASE - 65", "cannot be negative"),
            (b"1 << 12", b"1 << 64", "shifts by 64"),
            (b"NEXT << 16", b"NEXT << 60", "fit in 64 bits"),
            (b"NEXT / 32", b"NEXT / 0", "divides by zero"),
            (b"NEXT / 32", b"NEXT / 16", "needs 8 values"),
            (b"BASE + 2 * 32", b"MASK + 1", "needs a number"),
            (b"MASK == 4095", b"MASK == 4096", "."),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new, 1))

    def test_tables_of_unrolled_calls(self):
        source = b"""spec fn power(b: usize, n: usize) -> usize {
            if n == 0 { 1 } else { power(b, n - 1) * b }
        }
        const TENS: [u64; 8] = [for k in 0..8: power(10, k)];
        const TWOS: [u8; 6] = [for k in 0..6: power(2, k) + 1];
        fn ten(k: usize) -> usize
            requires k < 8
            ensures result == power(10, k)
        { return TENS[k]; }
        fn two(k: usize) -> usize
            requires k < 6
            ensures result == power(2, k) + 1
        { return TWOS[k]; }
        fn go(k: usize) -> usize
            requires k < 6
            ensures result == power(10, k)
        { let x = ten(k); let y = two(k); if y == 9 { return x; } return x; }"""
        self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(source.replace(b"== power(2, k) + 1", b"== power(2, k)"))

    def test_large_specifications_unfold_once(self):
        def split(a, b):
            if b - a == 1:
                return str((a * a * 7 + a) % 251)
            m = (a + b) // 2
            return f"if i < {m} {{ {split(a, m)} }} else {{ {split(m, b)} }}"

        rows = ", ".join(str((k * k * 7 + k) % 251) for k in range(140))
        source = f"""spec fn code(i: usize) -> usize {{ {split(0, 140)} }}
        const ROWS: [u8; 140] = [{rows}];
        fn row(i: usize) -> usize
            requires i < 140
            ensures result == code(i)
        {{ return ROWS[i]; }}""".encode()
        self.session.check(source)
        files = ("candidate.thy", "pieces.thy")
        text = b"".join(self.session.compiler.render(files, "whole", source, OUTPUT))
        for name in b"code", b"ROWS":
            self.assertGreater(text.count(b"theorem spec_%s_next" % name), 100)
            self.assertLess(text.count(b"unfold [spec_%s_def]" % name), 5)
        with self.assertRaisesRegex(Rejected, UNPROVED):
            self.session.check(source.replace(b" 97];", b" 98];"))

    def test_constant_tables(self):
        source = b"""spec fn kind(c: usize) -> usize {
            if c >= b'0' && c <= b'9' { 2 }
            else if c >= b'a' && c <= b'f' || c >= b'A' && c <= b'F' { 3 }
            else { 0 }
        }
        const KIND: [u8; 256] = [for c in 0..256: kind(c)];
        const DAYS: [u16; 13] = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334, 365];
        const HEX: [u8; 16] = b"0123456789abcdef";
        fn hexes(s: &[u8], from: usize) -> usize
            requires from <= s.len()
            ensures from <= result, result <= s.len(),
                result < s.len() ==> kind(s[result]) < 2,
                forall i in from..result: kind(s[i]) >= 2
        {
            let mut i = from;
            while i < s.len() && KIND[s[i]] >= 2
                invariant from <= i, i <= s.len(), forall k in from..i: KIND[s[k]] >= 2
            {
                i = i + 1;
            }
            return i;
        }
        pub fn scan(s: &[u8]) -> usize
            ensures result <= s.len(), forall i in 0..result: kind(s[i]) >= 2
        {
            let n = hexes(s, 0);
            return n;
        }
        pub fn day(month: usize, date: u8) -> usize
            requires month >= 1, month < DAYS.len(), date <= 31
            ensures result == DAYS[month - 1] + date
        {
            return DAYS[month - 1] + date;
        }
        pub fn encode(src: &[u8], out: &mut [u8]) -> usize
            requires out.len() >= 2 * src.len(), src.len() <= 4294967296
            ensures result == 2 * src.len(),
                forall i in 0..src.len(): out[2 * i] == HEX[src[i] / 16],
                forall i in 0..src.len(): out[2 * i + 1] == HEX[src[i] % 16]
        {
            for i in 0..src.len()
                invariant forall k in 0..i: out[2 * k] == HEX[src[k] / 16],
                    forall k in 0..i: out[2 * k + 1] == HEX[src[k] % 16]
            {
                out[2 * i] = HEX[src[i] / 16];
                out[2 * i + 1] = HEX[src[i] % 16];
            }
            return 2 * src.len();
        }
        """
        chosen = {n: self.session.choose(source, n) for n in ("scan", "day", "encode")}
        exe = self.link(
            CORE / "tests/tables.c",
            "tables",
            {name: {} for name in chosen},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=300)
        for name, old, new, cause in (
            ("day", b"month < DAYS.len()", b"month <= DAYS.len() + 1", "."),
            ("day", b"[month - 1] + date;", b"[month] + date;", "."),
            ("day", b"0, 31, 59", b"0, 31, 65536", "above 16 bits"),
            ("day", b"0, 31, 59", b"0, 31", "needs 13 values"),
            ("day", b"return DAYS", b"DAYS[0] = 1; return DAYS", "."),
            ("scan", b"in 0..256: kind(c)", b"in 0..256: kind(c) % 3", "."),
            ("scan", b"in 0..256", b"in 0..255", "need the range"),
            ("encode", b"HEX[src[i] % 16];", b"HEX[src[i] / 16];", "."),
        ):
            self.assertIn(old, chosen[name])
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(chosen[name].replace(old, new, 1))

    def test_byte_string_lookup(self):
        exe = self.link(CORE / "tests/find_key.c", "find_key", {"find_key": {}})
        subprocess.run([exe], check=True, timeout=300)
        source = example("find_key")
        for old, new in (
            (b"if i == t.len() { i = 0; }", b""),
            (b"if e == 0 {", b"if e == 1 {"),
            (b"== key.len() {\n", b"<= key.len() {\n"),
            (b"if ok == true {", b"if ok == false {"),
            (b"matches(m, at + 8, key)", b"matches(m, at + 7, key)"),
            (b"let h = digest(key);", b"let h = digest(m);"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def store(self):
        names = ("store_set", "store_get", "store_del", "store_move")
        whole = example("store")
        return {name: self.session.choose(whole, name) for name in names}

    def test_store(self):
        sources = self.store()
        self.assertNotIn(b"store_del", sources["store_get"])
        clients = dict.fromkeys(sources, {})
        exe = self.link(CORE / "tests/store.c", "store", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=300)

    def test_store_faults(self):
        sources = self.store()
        for name, old, new in (
            ("store_get", b"if i == t.len() { i = 0; }", b""),
            ("store_move", b"if at <= 1 {", b"if at <= 8 {"),
            ("store_move", b"if i == u.len() { return false; }", b""),
            ("store_move", b"at + 8 + a + b]);", b"at + 8 + a]);"),
            ("store_get", b"== key.len() {\n", b"<= key.len() {\n"),
            ("store_get", b"let h = digest(key);", b"let h = digest(m);"),
            ("store_get", b"if at != 1 {", b"if at != 0 {"),
            ("store_del", b"t[i] = 1;", b"t[i] = 0;"),
            ("store_del", b"if t[i] == 0 { return t.len(); }", b""),
            ("store_set", b"left = left - key.len();", b""),
            ("store_set", b"t[i] = at;", b"t[i] = at + 1;"),
            ("store_set", b"m.write_u64_le(0, next - 8);", b""),
            ("store_set", b"copy(m[at + 8 + key.len()..next], value)", b"0"),
            ("store_set", b"m.write_u32_le(at, key.len());", b"m.write_u32_le(at, 1);"),
        ):
            source = sources[name]
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1))

    def redis(self):
        used = (example("store"),)
        return self.session.choose(example("redis"), "redis_serve", used)

    def test_redis(self):
        name = "redis_serve"
        exe = self.link(
            CORE / "tests/redis.c", "redis", {name: {}}, sources={name: self.redis()}
        )
        subprocess.run([exe], check=True, timeout=300)

    def test_redis_faults(self):
        source = self.redis()
        for old, new in (
            (
                b"let gone = remove(t, m, s[a..b]);",
                b"let gone = exists(t, m, s[a..b]);",
            ),
            (b"set(t, m, s[a..b], s[c..e])", b"set(t, m, s[a..b], s[a..b])"),
            (b"let x = tell(d, ok);", b"let x = tell(d, true);"),
            (b"let w = tally(d, here);", b"let w = tally(d, false);"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1))

    def unproven(self, sources, hosts):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in (
            "linux",
            "darwin",
        ):
            self.skipTest("native AArch64 required")
        target = "macos" if sys.platform == "darwin" else "linux"
        objects = []
        for symbol, source in sources.items():
            text, out = self.work / (symbol + ".pel"), self.work / symbol
            text.write_bytes(source)
            subprocess.run([BIN / "pel-core", "compile", text, out], check=True)
            obj = self.work / (symbol + ".o")
            command = [BIN / "pel-receive", "--object", target, symbol]
            body = (out / "body.bin").read_bytes()
            obj.write_bytes(subprocess.check_output(command, input=body))
            objects.append(obj)
        for host, exe in hosts.items():
            flags = ["-Wall", "-Wextra", "-Werror", "-O2"]
            subprocess.run(["cc", *flags, host, *objects, "-o", exe], check=True)
        return objects

    def test_cache(self):
        fuzz, server = self.work / "fuzz", self.work / "server"
        hosts = {CORE / "tests/cache.c": fuzz, EXAMPLES / "server.c": server}
        self.unproven(self.durable(), hosts)
        subprocess.run([fuzz], check=True, timeout=600)
        if installed("redis-server"):
            command = [sys.executable, "-IB", CORE / "tests/cache.py", server]
            contained([*command, "--seconds", "3"], 600)
            command[2] = CORE / "tests/sorting.py"
            contained(command, 600)
            command[2] = CORE / "tests/hyper.py"
            contained(command, 600)
            command[2] = CORE / "tests/dump.py"
            contained(command, 600)
            command[2] = CORE / "tests/geo.py"
            contained(command, 600)

    def network(self, name, host, change=None, args=()):
        names = ("net_wire", "net_bytes", "net_link", "tcp_state", "tcp", "tcp_input", "net")
        files = {n: example(n) for n in names}
        if name == "plain":
            files["net_bytes"] = example("net_plain")
        if change:
            file, was, new, *times = change
            self.assertIn(was, files[file])
            files[file] = files[file].replace(was, new, *(times or (1,)))
        calls = re.findall(rb"^pub fn (\w+)", files["net"], re.M)
        used = tuple(files[n] for n in names[:-1])
        sources = {
            call.decode(): self.session.choose(files["net"], call.decode(), used)
            for call in calls
        }
        exe = self.work / name
        text = self.work / (name + ".c")
        conditions = rules.translate(EXAMPLES / f"{n}.pel" for n in names[:4])
        (self.work / "rules.h").write_text(conditions)
        shutil.copy(CORE / "tests/net.h", self.work)
        shutil.copy(CORE / "tests" / host, text)
        self.unproven(sources, {text: exe})
        return subprocess.run([exe, *args], capture_output=True, timeout=300)

    def broken(self, host, args, faults):
        for i, change in enumerate(faults):
            with self.subTest(change=change):
                name = f"{host.partition('.')[0]}{i}"
                run = self.network(name, host, change, args)
                self.assertNotEqual(run.returncode, 0)

    def test_net(self):
        for name in ("net", "plain"):
            run = self.network(name, "net.c")
            self.assertEqual(run.returncode, 0, run.stderr)
        faults = (
            ("net", b"if t[CONNS] > 0 { tcp_error", b"if t[CONNS] <= 0 { tcp_error"),
            ("net_link", b" || p.len() < end {", b" {"),
            ("net_link", b"p.len() < at + 28", b"p.len() < at + 27"),
            ("net_link", b"n < 8 || end < from + n", b"n < 8"),
            ("net_link", b"(sum_bytes(p, at, from, 0)) != LOW16", b"(0) != 0"),
            ("net_link", b"!is_host(t, source)", b"source == 0"),
            ("net_link", b" && target == t[LOCAL] && kind == 256", b""),
        )
        self.broken("net.c", (), faults)

    def udp(self):
        used = tuple(example(n) for n in ("net_wire", "net_link", "net_plain"))
        source = example("net_udp")
        names = ("udp_open", "udp_bind", "udp_step", "udp_send")
        return {n: self.session.choose(source, n, used) for n in names}

    def test_udp(self):
        sources = self.udp()
        clients = {name: {} for name in sources}
        exe = self.link(CORE / "tests/udp.c", "udp", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=120)

    def test_udp_faults(self):
        sources = self.udp()
        faults = {
            "udp_open": (("link_open", b"mtu > LOW16", b"mtu > 70000"),),
            "udp_step": (
                ("ip_take", b" || p.len() < end {", b" {"),
                ("ip_take", b"from < at + 20 || end < from", b"end < from"),
                ("arp_take", b"p.len() < at + 28", b"p.len() < at + 27"),
                ("arp_find", b"while e + 4 <= from + 16", b"while e < from + 20"),
                ("echo", b"n + 20 > t[MTU] || !room(t, d, n + 20)", b"n + 20 > t[MTU]"),
                ("udp_take", b"n < 8 || end < from + n", b"n < 8"),
            ),
            "udp_send": (
                ("datagram", b"s.len() > t[MTU] - 28", b"s.len() > t[MTU] - 27"),
                ("room", b"n + 8 <= d.len() - t[OUT]", b"n + 7 <= d.len() - t[OUT]"),
            ),
        }
        for name, changes in faults.items():
            source = sources[name]
            for place, old, new in changes:
                self.assertIn(old, source)
                with self.subTest(name=name, new=new):
                    changed = source.replace(old, new, 1)
                    self.refuse(source, changed, "cannot prove", place)

    def net_table(self):
        used = ("net_wire", "net_plain", "net_link", "tcp_state", "tcp", "tcp_input")
        source = example("net_table")
        return self.session.choose(source, "table_run", tuple(map(example, used)))

    def test_net_table(self):
        sources = {"table_run": self.net_table()}
        clients = {"table_run": {}}
        exe = self.link(CORE / "tests/net_table.c", "net_table", clients, sources=sources)
        subprocess.run([exe], check=True, timeout=120)

    def test_net_table_faults(self):
        source = self.net_table()
        faults = (
            ("trim", b"let mut b = least(limit, adv);", b"let mut b = limit;"),
            ("ring_put", b"let at = position & side - 1;", b"let at = position & side + 1;"),
            ("range_add", b"if n == room { return (0, false); }", b""),
            ("unhash", b"let next = t[c + NEXT];", b"let next = t[c + PEER];"),
            ("pop", b"t[FREE] = t[got + NEXT];", b"t[FREE] = t[got + NAME];"),
            ("slot_clear", b"let place = k * side * 2;", b"let place = k * side * 4;"),
            ("table_run", b"t[CONNS] * t[SIDE] * 2 > m.len()", b"t[CONNS] * t[SIDE] > m.len()"),
            ("deposit", b"if body > p.len() || p.len() - body", b"if p.len() - body"),
        )
        for place, old, change in faults:
            self.assertEqual(source.count(old), 1)
            with self.subTest(place=place):
                changed = source.replace(old, change)
                self.refuse(source, changed, "cannot prove", place)

    def test_tcp(self):
        run = self.network("tcp", "tcp.c", args=("1", "300"))
        self.assertEqual(run.returncode, 0, run.stderr)
        faults = (
            ("tcp", b"least(t[c + MAX], most(t[c + EDGE], t[c + UNA]))", b"t[c + NXT]"),
            ("tcp_input", b"position + 1 == next && some <= 1", b"some > 9"),
            ("tcp_input", b"if position != next {", b"if position > adv {"),
            ("tcp_input", b"ack > t[c + MAX] || ack + t[c + WIDEST]", b"ack + 0"),
            ("tcp_input", b"let mut b = least(limit, adv);", b"let mut b = limit;"),
            ("tcp_input", b"range_cut(t, holes, HOLES_MOST, next, top, adv);", b""),
            ("tcp_input", b"t[c + NXT] = una;", b""),
            ("tcp_input", b"mark(t, c, M_PROBE);", b""),
            ("tcp", b"<< t[c + BACKOFF]", b"<< 0"),
            ("tcp", b"(from == t[c + UNA] || eager)", b"from == t[c + UNA]"),
            ("net", b"end > t[c + READ] && !closing", b"end > t[c + READ]"),
            ("net", b"how == 2 && closing", b"how == 2 && state == TIME_WAIT"),
            ("tcp_input", b"if ending != 0 { b = least(b, ending); }", b""),
            ("tcp_input", b"if top <= b {", b"if n < 9 {"),
            ("tcp_state", b"    unhash(t, c);\n", b""),
            ("net_bytes", b"high = high.wrapping_add((x >> 32)", b"high = high.wrapping_add((y >> 32)", -1),
            ("tcp_state", b"if first < n { copy_bytes(m,", b"if n == 0 { copy_bytes(m,"),
            ("tcp_state", b"a = least(a, lo);", b""),
        )
        self.broken("tcp.c", ("1", "300"), faults)

    def blocks(self, name, change=None):
        names = ("log", "cache", "pool", "table", "row")
        files = {n: example(n) for n in names}
        if change:
            self.assertIn(change[1], files[change[0]])
            files[change[0]] = files[change[0]].replace(*change[1:], 1)
        source = (CORE / "tests/blocks.pel").read_bytes()
        choose = self.session.choose
        sources = {
            "blocks_try": choose(source, "blocks_try", tuple(files.values())),
            "pool_right": choose(
                files["pool"], "pool_right", (files["log"], files["cache"])
            ),
        }
        host = self.work / name
        self.unproven(sources, {CORE / "tests/blocks.c": host})
        return subprocess.run([host], capture_output=True, timeout=300)

    def test_blocks(self):
        run = self.blocks("blocks")
        self.assertEqual(run.returncode, 0, run.stderr)
        faults = (
            ("pool", b"p.write_u32_le(end, head & 4294967293);", b""),
            ("pool", b"units = units + (head >> 2);", b""),
            ("pool", b"if end > ROOF { end = ROOF; }", b""),
            ("table", b"text_drop(p, at);\n    table_tally", b"table_tally"),
            (
                "table",
                b"if h & mask == bit {\n            pool",
                b"if h & mask != bit {\n            pool",
            ),
            ("row", b"row_add(p, path[0..32], deep, 0, n);", b""),
            ("row", b"if edge == 2 { return 0; }", b""),
        )
        for i, change in enumerate(faults):
            with self.subTest(change=change):
                self.assertNotEqual(self.blocks(f"fault{i}", change).returncode, 0)

    def test_real(self):
        used = tuple(map(example, self.rounding))
        source = self.session.choose(example("real"), "real_try", used)
        host = self.work / "real"
        self.unproven({"real_try": source}, {CORE / "tests/real.c": host})
        subprocess.run([host], check=True, timeout=600)

    def served(self, name, cache=None):
        files = imports(EXAMPLES / f"{name}.pel")
        return [cache if cache and f == example("cache") else f for f in files]

    def test_pool(self):
        source = (CORE / "tests/pool.pel").read_bytes()
        used = tuple(example(name) for name in ("log", "cache", "pool"))
        self.session.check(self.session.choose(source, "pool_links", used))
        change = b"p.write_u32_le(b + 8, 0);"
        broken = used[2].replace(change, b"p.write_u32_le(b + 8, 1);")
        self.assertNotEqual(broken, used[2])
        with self.assertRaises(Rejected):
            self.session.check(
                self.session.choose(source, "pool_links", (*used[:2], broken))
            )

    def test_containers(self):
        library = self.containers("containers.so")
        harsh = self.containers("harsh.so", (b"const HARSH: usize = 0;", b"const HARSH: usize = 7;"))
        if not installed("redis-server"):
            self.skipTest("redis-server required")
        command = [sys.executable, "-B", CORE / "tests/containers.py", library]
        contained([*command, "--turns", "10000"], 600)
        contained([*command[:3], harsh, "--turns", "40000", "--harsh"], 600)
        command[2] = CORE / "tests/conditions.py"
        contained([*command, "--seconds", "20"], 600)

    def test_old_values(self):
        whole = b"    if n > 4294967200 { return 0; }\n    let units = pool_units(n);\n"
        short = (
            whole + b"    let left = p.read_u64_le(p.len() - 8);\n"
            b"    if left >= 8589934592 && n > left - 8589934592 { return 0; }\n"
            b"    if left > 0 && left < 4294967296 || left > 4294967296 && left < 8589934592 {\n"
            b"        p.write_u64_le(p.len() - 8, left - 1);\n    }\n"
            b"    if left == 1 || left == 4294967296 || left == 4294967297 { return 0; }\n"
        )
        library = self.containers("short.so", (whole, short))
        contained([sys.executable, "-B", CORE / "tests/aside.py", library, "300"], 1800)
        contained([sys.executable, "-B", CORE / "tests/refused.py", library], 1800)
        contained([sys.executable, "-B", CORE / "tests/steps.py", CORE / "examples"], 60)

    def containers(self, out, change=None):
        choose = self.session.choose
        used = {n: self.served(n) for n in ("commands", "kinds", "cache")}
        if change:
            used = {n: [f.replace(*change) for f in files] for n, files in used.items()}
            self.assertTrue(all(any(change[1] in f for f in used[n]) for n in ("commands", "kinds")))
        sources = {
            name: choose(example(file), name, used[file])
            for name, file in {
                "serve_more": "commands",
                "kinds_open": "kinds",
                "kinds_right": "kinds",
                "cache_open": "cache",
                "cache_sweep": "cache",
            }.items()
        }
        objects = self.unproven(sources, {})
        library = self.work / out
        subprocess.run(["cc", "-shared", *objects, "-o", library], check=True)
        return library

    def part(self, name, change=None):
        source = example("server")
        head = re.search(rb"^fn %s\((.*?)\) -> ([^{\n]*)" % name, source, re.M)
        end = re.compile(rb"^fn .*\}\n|\n\}\n", re.M).search(source, head.start()).end()
        text, whole = source[: head.start()], source[head.start() : end]
        if change:
            self.assertIn(change[0], whole)
            whole = whole.replace(*change, 1)
        names = [p.split(b":")[0] for p in head[1].split(b", ")]
        need = re.search(rb"\n    requires .*?(?=\n    ensures|\n?\{\n)", whole, re.S)
        results = [b"r%d" % i for i in range(head[2].count(b",") + 1)]
        bind = b"(%s)" % b", ".join(results) if len(results) > 1 else b"r0"
        kind = b"bool" if head[2].strip() in (b"bool", b"(bool, usize)") else b"usize"
        text += whole + b"\npub fn part(%s) -> %s%s\n{\n" % (
            head[1],
            kind,
            need[0] if need else b"",
        )
        text += b"    let %s = %s(%s);\n    return r0;\n}\n" % (
            bind,
            name,
            b", ".join(names),
        )
        used = (example("log"), example("cache"))
        return self.session.choose(text, "part", used)

    def test_requests(self):
        parts = (
            "length string blank token inline parse item word integer digits number"
            " bulk okay none spell arity syntax unfit untimely full quoted unknown"
            " broken until allowed options conditions change client select config weigh"
            " repeated more moment measured integral empty phrase mistyped heed"
        )
        for name in parts.encode().split():
            with self.subTest(name=name):
                self.session.check(self.part(name))

    def test_requests_faults(self):
        for name, old, new in (
            (b"length", b"if s.len() - i == 1 {", b"if s.len() - i == 2 {"),
            (b"string", b"if end + 2 > s.len()", b"if end + 1 > s.len()"),
            (b"string", b"if p == s.len() { return (0, s.len() + 1, 0); }", b""),
            (b"token", b"if i + 1 == s.len() { return (0, 0, 0); }", b""),
            (b"item", b"if next < 2 { return (p, p, p); }", b""),
            (b"integer", b"if i == s.len() { return (false, 0); }", b""),
            (b"bulk", b"v.len() + 32 { return 0; }", b"v.len() + 9 { return 0; }"),
            (b"unknown", b"if at - base >= 128 { break; }", b""),
            (b"until", b"if n > FAR - base { return (0, 0); }", b""),
            (b"length", b"n = n * 10 + (c - 48);", b"n = n * 10 + (c - 47);"),
            (b"length", b"if s[i + 1] != 10 {", b"if s[i + 1] != 11 {"),
            (b"string", b"if s[end] != 13 ||", b"if"),
            (b"string", b"if s[p] != 36 { return (1, 4, s[p]); }", b""),
            (b"parse", b"if k == 1 { c = x; e = y;", b"if k == 1 { c = x; e = x;"),
            (b"parse", b"return (1, p, n, a, b", b"return (1, at, n, a, b"),
            (b"number", b"digits(d, 1, n)", b"digits(d, 1, n / 2)"),
            (b"bulk", b"digits(d, at + 1, v.len())", b"digits(d, at + 1, at)"),
            (b"bulk", b"copy(d[p + 2..p + 2 + v.len()], v);", b""),
        ):
            source = self.part(name, (old, new))
            with self.subTest(name=name, old=old):
                self.refuse(self.part(name), source)

    def log(self):
        names = "scan last survives note seal open head".split()
        whole = example("log")
        return {f"log_{n}": self.session.choose(whole, f"log_{n}") for n in names}

    def test_formats(self):
        (self.work / "specs.h").write_text(formats.header(example))
        exe = self.natives(
            CORE / "tests/formats.c",
            formats.sources(example, self.session.choose),
            flags=("-I", self.work),
        )
        for kind in ("json", "requests", "replies"):
            with self.subTest(kind=kind):
                run = subprocess.run([exe, kind], capture_output=True, timeout=600)
                self.assertEqual(run.returncode, 0, run.stdout)

    def test_log(self):
        for name, source in self.log().items():
            with self.subTest(name=name):
                self.session.check(source)

    def log_example(self, name):
        path = EXAMPLES / f"{name}.pel"
        return self.session.choose(path.read_bytes(), name, imports(path))

    def record_example(self, name):
        path = EXAMPLES / "record_slots.pel"
        return self.session.choose(path.read_bytes(), name, imports(path))

    def test_record_slots(self):
        for name in ("insert_note", "find_note", "discard_note"):
            with self.subTest(name=name):
                self.session.check(self.record_example(name))

    def test_record_slot_faults(self):
        for name, old, new in (
            ("insert_note", b"value.len() > width {", b"value.len() >= width {"),
            ("insert_note", b"key, value, time);", b"value, key, time);"),
            ("insert_note", b"return (ticket.slot, ticket.stamp);", b"return (ticket.slot, 0);"),
            ("find_note", b"if !live(state, slot, stamp)", b"if slot >= state.len()"),
            ("find_note", b"start..start + width", b"start.."),
            ("discard_note", b"state[ticket.slot] = ticket.stamp - RETIRED;", b"state[ticket.slot] = ticket.stamp;"),
        ):
            with self.subTest(name=name, old=old):
                source = self.record_example(name)
                self.assertEqual(source.count(old), 1)
                self.refuse(source, source.replace(old, new))

    def test_record_slots_native(self):
        names = ("insert_note", "find_note", "discard_note")
        objects = self.unproven({name: self.record_example(name) for name in names}, {})
        library = self.work / "records.so"
        subprocess.run(["cc", "-shared", *objects, "-o", library], check=True)
        subprocess.run([sys.executable, "-IB", CORE / "tests/records.py", library], check=True, timeout=30)

    def test_append_note(self):
        source = self.log_example("append_note")
        self.session.check(source)
        for old, new in (
            (b"return (next, code);", b"return (0, code);"),
            (b"write_u64_le(9, time)", b"write_u64_le(9, used)"),
            (b"record[0] = kind;", b"record[0] = 0;"),
            (b"copy(record[17 + key.len()..], value);", b""),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                self.refuse(source, source.replace(old, new))

    def test_read_note(self):
        source = self.log_example("read_note")
        self.session.check(source)
        for old, new in (
            (b"s[17..at]", b"s[16..at]"),
            (b"s[at..at + n]", b"s[at..at]"),
            (b"if !same(note.key, key)", b"if same(note.key, key)"),
            (b"value.len() > out.len()", b"value.len() >= out.len()"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, source)
                self.refuse(source, source.replace(old, new))

    def test_log_index(self):
        source = self.log_example("log_index")
        self.session.check(source)
        self.refuse(source, source.replace(b"(starts, n, p);", b"(starts, n, q);"))
        self.refuse(source, source.replace(b"(kinds, n, kind);", b"(kinds, n, 0);"))

    def test_log_index_native(self):
        sources = {name: self.log_example(name) for name in ("log_index", "read_note", "append_note")}
        objects = self.unproven(sources, {})
        library = self.work / "index.so"
        subprocess.run(["cc", "-shared", *objects, "-o", library], check=True)
        subprocess.run([sys.executable, "-IB", CORE / "tests/indexed.py", library], check=True, timeout=30)

    def test_log_faults(self):
        sources = self.log()
        for name, old, new in (
            ("log_scan", b"if s.read_u64_le(at + 8 * n) != x {", b"if x == 0 {"),
            (
                "log_scan",
                b"if s.read_u64_le(at + 8) != seq { return",
                b"if seq == at { return",
            ),
            ("log_scan", b"if 8 * n + 8 > left {", b"if 8 * n > left {"),
            ("log_seal", b"w.write_u64_le(8, seq);", b""),
            ("log_seal", b"let x = log_blend(w, prev, n);", b"let x = prev;"),
            ("log_note", b"w[at] = kind;", b"w[at] = 0;"),
            ("log_survives", b"if same == false { return false; }", b""),
            ("log_last", b"while n < frames", b"while n <= frames"),
        ):
            source = sources[name]
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1))

    def inner(self, name, more=b"", file="cache", source=None):
        source = (source or example(file)) + more
        head = b"\nfn %s(" % name
        if b"\npub " + head[1:] not in source:
            self.assertIn(head, source)
        source = source.replace(head, b"\npub fn %s(" % name)
        used = [example(n) for n in ("log", "cache") if n != file]
        return self.session.choose(source, name.decode(), tuple(used)) + PROBE

    def test_lookup(self):
        names = b"finish hashed alike span place bucket find"
        names += b" cache_drop cache_find cache_clear"
        for name in names.split():
            with self.subTest(name=name):
                self.session.check(self.inner(name))
        start = b"""
fn start(t: &mut [u64], m: &mut [u8], seed: usize) -> usize
    requires t.len() >= 1056, m.len() <= 4611686018427387904, 1 <= m.len()
    ensures store(t, m) == true, staged(t, m) == true, t[TAIL] == t[HEAD],
        t[COUNT] == FIRST, forall b in BUCKETS..FIRST + BUCKETS: led(t, m, b) == true
{
    cache_open(t, seed, m.len());
    cache_starts(t, m);
    forall b in BUCKETS..FIRST + BUCKETS: bare_led(t, m, b);
    return 0;
}
"""
        self.session.check(self.inner(b"start", start))

    @parts(
        (b"hashed", b"h = h ^ (h >> 32);", b""),
        (b"alike", b"if a[i] != b[i] {", b"if a[i] > b[i] {"),
        (b"bucket", b"if b >= t[COUNT] {", b"if b > t[COUNT] {"),
        (b"find", b"m.read_u32_le(p + HASH) == h && ", b""),
        (b"find", b"prev = at;", b""),
        (b"find", b"while at >= tail", b"while at > tail"),
        (b"find", b"if at < base {", b"if at < tail {"),
        (b"detach", b"t[b] = next;", b""),
        (b"bypass", b"m.write_u64_le(q, next);", b""),
        (b"detach", b"m.write_u32_le(p + STATE, 0);", b""),
        (b"discount", b"t[KEYS] = t[KEYS] - 1;", b""),
        (b"discount", b"if deadline == 0 { return 0; }", b""),
        (b"cache_find", b"if late == true {", b"if h > at {"),
        (
            b"touch",
            b"m.write_u32_le(p + STATE, 2 + 256 * m[p + STATE + 1]);",
            b"m.write_u32_le(p + STATE, 0);",
        ),
        (b"cache_clear", b"t[KEYS] = 0;", b""),
        (b"jot", b"let cap = t[CAP];", b"let cap = t[CAP] / 2;"),
        (b"jot", b"let cap = t[CAP];", b"let cap = t[2];"),
        (
            b"cache_drop",
            b"if late == true { return false; }",
            b"if h > at { return false; }",
        ),
        (b"cache_drop", b"erase(t, m, key, at, prev, late);", b""),
    )
    def test_lookup_faults(self, rows):
        for name, old, new in rows:
            source = self.inner(name)
            change = (x.decode() for x in (name, old, new))
            changed = altered(source.decode(), *change).encode()
            with self.subTest(name=name, new=new):
                self.refuse(source, changed, place=name.decode())

    def test_commands(self):
        self.session.check(self.inner(b"run", file="server"))

    def set_get(self, server, cache=None, entry="store_then_ask"):
        source = (CORE / "tests/set_get.pel").read_bytes()
        used = (example("log"), cache or example("cache"), server)
        return self.session.choose(source, entry, used)

    def test_serve_all(self):
        """The last GET of any number of requests returns what was set last."""
        source = self.set_get(example("server"), entry="serve_all")
        last = source[source.rindex(b"\nfn ") :]
        self.assertTrue(last.startswith(b"\nfn serve_all("))
        self.accept(source)

    @parts(
        ("cache", "cache_room", b"if t[EVICT] == 0 { return false; }", b""),
        ("server", "get", b"let gone = absent(t, m, d);", b"let gone = say(t, m, d, 1);"),
        key=1,
    )
    def test_serve_all_faults(self, rows):
        plain = self.set_get(example("server"), entry="serve_all")
        for file, name, old, new in rows:
            texts = {n: example(n) for n in ("cache", "server")}
            changed = altered(texts[file].decode(), name, old.decode(), new.decode())
            texts[file] = changed.encode()
            source = self.set_get(texts["server"], texts["cache"], "serve_all")
            with self.subTest(name=name):
                self.refuse(plain, source)

    def test_next_call(self):
        """What the store knows of a key stays true from one call to the next."""
        for name in ("empty", "call_about"):
            source = self.set_get(example("server"), entry=name)
            last = source[source.rindex(b"\nfn ") :]
            self.assertTrue(last.startswith(b"\nfn %s(" % name.encode()))
            with self.subTest(name=name):
                self.accept(source)

    @parts(
        (
            "cache",
            "lodge",
            b"if fit == false { return 0; }",
            b"if fit == false { vacate(t, m, key, at, prev); return 0; }",
        ),
        (
            "server",
            "write_value",
            b"let done = cache_put(t, m, key, value, 0);",
            b"let done = cache_put(t, m, key, value, 0);\n    t[EVICT] = 1;",
        ),
        ("cache", "passed", b"deadline != 0 && deadline <= now", b"false"),
        ("cache", "visit", b" || deadline > t[NOW]", b""),
        ("cache", "reach", b"if at != goal { return (0, 0); }", b""),
        key=1,
    )
    def test_next_call_faults(self, rows):
        plain = self.set_get(example("server"), entry="call_about")
        for file, name, old, new in rows:
            texts = {n: example(n) for n in ("cache", "server")}
            changed = altered(texts[file].decode(), name, old.decode(), new.decode())
            texts[file] = changed.encode()
            source = self.set_get(texts["server"], texts["cache"], "call_about")
            with self.subTest(name=name):
                self.refuse(plain, source)

    def test_set_get(self):
        """A GET after a SET answered with OK returns the same bytes."""
        source = self.set_get(example("server"))
        last = source[source.rindex(b"\nfn ") :]
        self.assertTrue(last.startswith(b"\nfn store_then_ask("))
        self.accept(source)

    @parts(
        ("cache", "find", b"if same == true {", b"if p == p {"),
        (
            "server",
            "write_value",
            b"let done = cache_put(t, m, key, value, 0);",
            LESS,
        ),
        ("cache", "deal", b"hang(t, m, hi, b, q, at);", b""),
        (
            "server",
            "write_value",
            b"let done = cache_put(t, m, key, value, 0);",
            b"let done = false;",
        ),
        (
            "server",
            "show",
            b"let size = bulk(d, 0, m[from..from + n]);",
            b"let size = 0;",
        ),
        key=1,
    )
    def test_set_get_faults(self, rows):
        plain = self.set_get(example("server"))
        for file, name, old, new in rows:
            texts = {n: example(n) for n in ("cache", "server")}
            text = texts[file].decode()
            changed = altered(text, name, old.decode(), new.decode())
            texts[file] = changed.encode()
            source = self.set_get(texts["server"], texts["cache"])
            with self.subTest(name=name):
                self.refuse(plain, source)

    @parts(
        (b"none", b'b"$-1\\r\\n"', b'b"$-2\\r\\n"'),
        (b"more", b"reply is too", b"reply is\\n too"),
        (b"tell", b"integral(d, n)", b"integral(d, n / 2)"),
        (b"show", b"m[from..from + n]", b"m[from..from]"),
        (b"get", b"let from = p + NODE + key.len();", b"let from = p + NODE + n;"),
        (b"get", b"let gone = absent(t, m, d);", b"let gone = 5;"),
        (b"drop_all", b"a = x;", b"a = next;"),
        (b"drop_all", b"let all = t[ARGC] - 1;", b"let all = t[ARGC];"),
        (b"count_all", b"here = here + 1;", b"here = here + 2;"),
        (b"set", b"s[from..upto], s[a..b]", b"s[from..upto], s[from..upto]"),
        (b"set", b"s[from..upto], s[a..b]", b"s[a..b], s[a..b]"),
        (b"write_value", b"if done == false", b"if done == true"),
        (b"parse", b"c = x; e = y;", b"c = x; e = x;"),
        (b"heed", b"t[FROM] = c;", b"t[FROM] = a;"),
        (b"set_new", b"return tell(t, m, d, 1);", b"return 4;"),
        (b"keep", b"if size != 0 { return size; }", b"if size == 0 { return 5; }"),
        (b"append", b" || size >= 4294967296", b""),
        (b"look", b"key.len(), n), n)", b"key.len(), n + 8), n)"),
        (b"get_all", b"if d.len() - size < 32", b"if d.len() == size"),
        (b"with_sign", b"d[1] = 45;", b"d[1] = 43;"),
        (b"remaining", b"if left > FAR", b"if left == FAR"),
        (b"hollowed", b"$-1", b"$-2"),
    )
    def test_commands_faults(self, rows):
        for name, old, new in rows:
            source = self.inner(name, file="server")
            at = source.index(b"fn %s(" % name)
            if name == b"get" and b"let from" in old:
                line = b"    let n = m.read_u32_le(p + VALUE);\n"
                kept = b"    let from = p + NODE + key.len();\n"
                self.assertIn(kept + line, source[at:])
                changed = source[at:].replace(
                    kept + line, line + b"    " + new + b"\n", 1
                )
            else:
                self.assertIn(old, source[at:])
                changed = source[at:].replace(old, new, 1)
            with self.subTest(name=name, new=new):
                self.refuse(source, source[:at] + changed)

    def test_hexadecimal_numbers(self):
        source = b"const K: [u32; 3] = [0x1F, 0xdeadBEEF, 1_000];\nfn mix(a: u32) -> u32 ensures result == a ^ 0xDEAD_BEEF { return a ^ K[0x1]; }"
        plain = source.replace(b"0x1F", b"31").replace(b"0xdeadBEEF", b"3735928559").replace(b"0xDEAD_BEEF", b"3735928559").replace(b"1_000", b"1000").replace(b"0x1", b"1")
        self.assertEqual(self.session.check(source)["Image"], self.session.check(plain)["Image"])
        self.session.check(b"fn most() -> usize ensures result == 18446744073709551615 { return 0xFFFF_FFFF_FFFF_FFFF; }")
        with self.assertRaisesRegex(Rejected, "line 1: "):
            self.session.check(source.replace(b"0xDEAD_BEEF", b"0xDEAD_BEEE").replace(b"\n", b" "))
        for word in ("0x", "0x_1", "1_", "1__0", "0xG", "0X1F", "12a", "0x1_0000_0000_0000_0000", "18446744073709551616"):
            with self.subTest(word=word), self.assertRaisesRegex(Rejected, f"^line 1: expected an unsigned word, found '{word}'"):
                self.session.check(f"fn f() -> usize {{ return {word}; }}".encode())

    def test_literal_bytes(self):
        source = b"""
spec fn plain(d: &[u8], n: usize) -> bool {
    if n == 0 { true } else { plain(d, n - 1) == true && d[n - 1] != 10 && d[n - 1] != 0 }
}

spec fn magic(d: &[u8], n: usize) -> bool {
    n == 5 && d[0] == 71 && d[1] == 73 && d[2] == 70 && d[3] == 56 && d[4] == 57
}

lemma each(d: &[u8], n: usize)
    requires forall j in 0..n: d[j] != 10, forall j in 0..n: d[j] != 0
    ensures plain(d, n) == true
{
    induction n;
}

pub fn title(d: &mut [u8]) -> usize
    requires d.len() >= 32
    ensures result == 23, plain(d, 22) == true, d[22] == 10
{
    d.write(0, b"a line without an end.\\n");
    each(d, 22);
    return 23;
}

pub fn stamp(d: &mut [u8]) -> usize
    requires d.len() >= 8
    ensures magic(d, result) == true
{
    d.write(0, b"GIF89");
    return 5;
}
"""
        for name in ("title", "stamp"):
            with self.subTest(name=name):
                self.session.check(self.session.choose(source, name, ()))
        wrong = source.replace(b"without an", b"with\\n   an")
        self.assertNotEqual(wrong, source)
        with self.assertRaisesRegex(Rejected, "cannot prove"):
            self.session.check(self.session.choose(wrong, "title", ()))

    def test_eviction(self):
        for name in (b"clean", b"evict"):
            with self.subTest(name=name):
                self.session.check(self.inner(name))

    def test_eviction_faults(self):
        for name, old, new in (
            (b"hop", b"t[TAIL] = t[BASE];", b"t[TAIL] = t[HEAD] + 1;"),
            (b"skip", b"t[TAIL] = t[TAIL] + size;", b"t[TAIL] = t[TAIL] + 32;"),
            (b"shed", b"discount(t, size, deadline);", b""),
            (b"slide", b"t[b] = head;", b""),
            (b"slide", b"t[HEAD] = head + size;", b"t[HEAD] = head + 32;"),
            (b"relay", b"m.write_u32_le(q + STATE, 1 + 256 * m[q + STATE + 1]);", b""),
            (b"shift", b"while i < n", b"while i + 1 < n"),
        ):
            source = self.inner(name)
            change = (x.decode() for x in (name, old, new))
            changed = altered(source.decode(), *change).encode()
            with self.subTest(name=name, new=new):
                self.refuse(source, changed, place=name.decode())

    def test_expiry(self):
        for name in (b"cache_expire", b"cache_room"):
            with self.subTest(name=name):
                self.session.check(self.inner(name))

    @parts(
        (b"renew", b"retime(t, before, deadline);", b""),
        (b"renew", b"m.write_u64_le(p + DEADLINE", b"m.write_u64_le(p + HASH"),
        (b"retime", b"t[TIMED] = t[TIMED] + 1;", b"t[TIMED] = t[TIMED] + 2;"),
    )
    def test_expiry_faults(self, rows):
        for name, old, new in rows:
            source = self.inner(name)
            change = (x.decode() for x in (name, old, new))
            changed = altered(source.decode(), *change).encode()
            with self.subTest(name=name, new=new):
                self.refuse(source, changed, place=name.decode())

    def test_put(self):
        self.session.check(self.inner(b"cache_put"))

    @parts(
        (b"pour", b"m.write_u32_le(p + VALUE, value.len());", b""),
        (
            b"pour",
            b"key.len() + value.len()], value);",
            b"key.len() + value.len()], key);",
        ),
        (b"plant", b"t[b] = head;", b""),
        (b"plant", b"grown(t, size, deadline);", b""),
        (b"wrap", b"t[EDGE] = head;", b""),
        (b"amend", b"retime(t, before, deadline);", b""),
        (b"amend", b"m.write_u64_le(p + DEADLINE, deadline);", b""),
        (b"vacate", b"unlink(t, m, at, prev);", b""),
        (b"lodge", b"if fit == false { return 0; }", b""),
        (b"lodge", b"vacate(t, m, key, at, prev);", b""),
    )
    def test_put_faults(self, rows):
        for name, old, new in rows:
            source = self.inner(name)
            change = (x.decode() for x in (name, old, new))
            changed = altered(source.decode(), *change).encode()
            with self.subTest(name=name, new=new):
                self.refuse(source, changed, place=name.decode())

    def test_growth(self):
        self.session.check(self.inner(b"cache_grow"))

    @parts(
        (b"hang", b"m.write_u64_le(p, at);", b""),
        (b"nullify", b"m.write_u64_le(p, 0);", b""),
        (b"halve", b"t[COUNT] = n + 1;", b""),
        (b"halve", b"t[HALF] = n + 1;", b"t[HALF] = n;"),
        (b"deal", b"hang(t, m, hi, b, q, at);", b"hang(t, m, lo, a, p, at);"),
        (b"deal", b"nullify(m, b, q);", b""),
        (b"deal", b"while at >= tail", b"while at > tail"),
        (b"split", b"if k >= 31 {", b"if k >= 32 {"),
        (b"split", b"deal(t, m, n, half, k);", b""),
        (b"cache_grow", b" && n + 1 < 4294967296", b""),
    )
    def test_growth_faults(self, rows):
        for name, old, new in rows:
            root = b"deal" if name == b"hang" else name
            source = self.inner(root)
            change = (x.decode() for x in (name, old, new))
            changed = altered(source.decode(), *change).encode()
            with self.subTest(name=name, new=new):
                self.refuse(source, changed, place=root.decode())

    def durable(self, cache=None, restore=None):
        cache, log = cache or example("cache"), example("log")
        choose = self.session.choose
        sources = self.log()
        for name in ("log_replay", "log_dump"):
            whole = restore or example("restore")
            used = imports(EXAMPLES / "restore.pel")
            kept = example("cache")
            self.assertIn(kept, used)
            used = [cache if text == kept else text for text in used]
            sources[name] = choose(whole, name, used)
        for name in ("cache_open", "cache_sweep", "cache_next"):
            sources[name] = choose(cache, name, (log,))
        used = self.served("session", cache)
        sources["session_serve"] = choose(example("session"), "session_serve", used)
        used = self.served("kinds", cache)
        for name in ("kinds_open", "kinds_right"):
            sources[name] = choose(example("kinds"), name, used)
        return sources

    def crash(self, name, objects, flags):
        exe = self.work / name
        command = ["cc", "-Wall", "-Wextra", "-O2", *flags, CORE / "tests/durable.c"]
        subprocess.run([*command, *objects, "-o", exe], check=True)
        return subprocess.run([exe, "40"], capture_output=True, timeout=600)

    def test_crashes(self):
        objects = self.unproven(self.durable(), {})
        for fault in (None, "SYNC", "FOLDER", "REWRITE", "SETTLE", "SNAPSHOT"):
            with self.subTest(fault=fault):
                flags = [f"-DBREAK_{fault}", "-Wno-unused"] if fault else ["-Werror"]
                run = self.crash(f"durable-{fault}", objects, flags)
                self.assertEqual(run.returncode, 1 if fault else 0, run.stderr)

    def test_orphans(self):
        objects = self.unproven(self.durable(), {})
        beside = b"a new server runs beside an old child"
        for fault, found in ((None, b""), ("BREAK_ORPHAN", beside)):
            with self.subTest(fault=fault):
                exe = self.work / f"server-{fault}"
                flags = ["-Wall", "-Wextra", "-Werror", "-O2", "-DPAUSE_CHILD=5000000"]
                flags += [f"-D{fault}"] if fault else []
                command = ["cc", *flags, EXAMPLES / "server.c", *objects, "-o", exe]
                subprocess.run(command, check=True)
                test = [sys.executable, "-IB", CORE / "tests/durable.py", exe]
                run = subprocess.run([*test, "1", "paused"], capture_output=True)
                self.assertEqual(run.returncode, 1 if fault else 0, run.stderr)
                self.assertIn(found, run.stderr)

    def test_changes(self):
        self.assertNotRegex(example("server"), rb"\bm(\.write|\[[^]]*\] = )")
        cache, restore = example("cache"), example("restore")
        gone = b"trace(t, m, 2, p + NODE, m.read_u32_le(p + KEY));\n"
        drop = b"settle(t, m, 2, key, key[0..0], 0, late);"
        put = b"settle(t, m, 1, key, value, deadline, false);"
        kept = b"\n    assert t[TAIL] == c[TAIL];\n    assert t[HEAD] == c[HEAD];"
        kept += b"\n    known_room(c, z, at);"
        for name, old, new in (
            ("evicted", gone + b"    assert", b"    assert"),
            ("swept", b"    trace(t, m, 2, from, n);\n", b""),
            ("deleted", drop, b"tally(t, late);"),
            ("renewed", b"settle(t, m, 3, key, key[0..0], deadline, false);", b"tally(t, false);"),
            ("cleared", b"trace(t, m, 4, 0, 0);", b""),
            ("written", put, b""),
            ("rewritten", put + kept, b""),
        ):
            self.assertIn(old, cache)
            with self.subTest(name=name):
                objects = self.unproven(self.durable(cache.replace(old, new, 1)), {})
                run = self.crash("changes-" + name, objects, ["-Werror"])
                self.assertIn(b"not an allowed prefix", run.stderr)
        old, new = b"t[NOW] = t[CLOCK];", b"t[NOW] = 0;"
        self.assertIn(old, restore)
        sources = self.durable(restore=restore.replace(old, new))
        run = self.crash("changes-time", self.unproven(sources, {}), ["-Werror"])
        self.assertIn(b"the time went back", run.stderr)

    def test_contained_runs(self):
        parent = """
import subprocess, sys, time
child = subprocess.Popen(["sleep", "300"])
open(sys.argv[1], "w").write(str(child.pid))
time.sleep(float(sys.argv[2]))
sys.exit(int(sys.argv[3]))
"""
        outer = """
import sys
sys.path.insert(0, sys.argv[1])
from contained import contained
contained(sys.argv[2:], 300)
"""
        note = self.work / "child"

        def command(seconds, code):
            note.unlink(missing_ok=True)
            return [sys.executable, "-c", parent, note, str(seconds), str(code)]

        def ended():
            pid = int(note.read_text())
            for _ in range(200):
                found = subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True)
                if found.stdout.strip()[:1] in (b"", b"Z"):
                    return True
                time.sleep(0.05)
            return False

        contained(command(0, 0), 60)
        self.assertTrue(ended())
        with self.assertRaises(subprocess.CalledProcessError):
            contained(command(0, 3), 60)
        self.assertTrue(ended())
        with self.assertRaises(subprocess.TimeoutExpired):
            contained(command(300, 0), 3)
        self.assertTrue(ended())
        holder = [sys.executable, "-c", outer, CORE / "tests", *command(300, 0)]
        run = subprocess.Popen(holder)
        for _ in range(400):
            if note.exists() and note.read_text():
                break
            time.sleep(0.05)
        run.kill()
        run.wait()
        self.assertTrue(ended())

    def test_kills(self):
        exe = self.work / "server"
        self.unproven(self.durable(), {EXAMPLES / "server.c": exe})
        test = [sys.executable, "-IB", CORE / "tests/durable.py", exe, "20"]
        contained(test, 600)

    def terms(self):
        names = ("term_admit", "term_derive")
        source = example("terms")
        return {name: self.session.choose(source, name) for name in names}

    def terms_proof(self, name):
        exe = self.natives(CORE / "tests/terms.c", self.terms())
        out = self.work / "proof"
        source = self.terms()[name]
        checked = self.session.check(source, output=out)
        built = (self.work / ("native-" + name) / "body.bin").read_bytes()
        self.assertEqual(checked["Image"], digest(built))
        received = self.session.receive(source, out, linked=(exe, name))
        self.assertEqual(received["Image"], checked["Image"])
        self.assertEqual(received["Linked"], digest(exe.read_bytes()))

    def test_terms_admit(self):
        self.terms_proof("term_admit")

    def test_terms_derive(self):
        self.terms_proof("term_derive")

    def test_terms_native(self):
        exe = self.natives(CORE / "tests/terms.c", self.terms())
        subprocess.run([exe], check=True, timeout=300)
        logic = EXAMPLES / "checker/logic.trace"
        made = subprocess.check_output([sys.executable, EXAMPLES / "checker/logic.py"])
        self.assertEqual(made, logic.read_bytes())

    def witnesses(self, *host):
        folder = CORE / "tests/traces"
        for name, line in (
            ("fair", None),
            ("refute", None),
            ("hidden", None),
            ("twins", 45),
            ("illtyped", 33),
            ("arity", 3),
            ("mist", 8),
            ("open", 4),
            ("opendef", 4),
            ("loose", 5),
            ("swap", 60),
        ):
            file = folder / f"{name}.trace"
            run = subprocess.run([*host, file], capture_output=True)
            with self.subTest(name=name):
                self.assertEqual(run.returncode, int(line is not None), run.stderr)
                if line is not None:
                    self.assertRegex(run.stderr, rb"(line |trace:)%d: " % line)

    def compare(self, lines, *host):
        rng = random.Random(3)
        fair = CORE / "tests/traces/fair.trace"
        places = [
            i
            for i, line in enumerate(lines[1:], 1)
            if line.split()[0].isupper() or line[:2] in ("a ", "l ", "b ")
        ]
        script = (
            "import sys; import check as K\n"
            "K.enter([])\n"
            "try: K.read(sys.argv[1], [], set(), {})\n"
            "except K.Bad: sys.exit(1)\n"
        )

        def judge(change):
            place, step = change
            text = list(lines)
            words = text[place].split()
            words[-1] = str(max(0, int(words[-1]) + step))
            text[place] = " ".join(words)
            file = self.work / f"changed{place}.trace"
            file.write_text("\n".join([*text, "end", ""]))
            ours = subprocess.run([*host, file, fair], capture_output=True)
            other = subprocess.run(
                [sys.executable, "-c", script, file], cwd=ROOT / "hol"
            )
            self.assertIn(ours.returncode, (0, 1))
            return ours.returncode == other.returncode, ours.returncode

        numbered = [i for i in places if lines[i].split()[-1].isdigit()]
        changes = [(i, rng.choice((-2, -1, 1, 2))) for i in rng.sample(numbered, 80)]
        with ThreadPoolExecutor(4) as pool:
            verdicts = list(pool.map(judge, [(numbered[0], 0), *changes]))
        self.assertTrue(all(same for same, _ in verdicts))
        self.assertEqual(verdicts[0][1], 0)
        self.assertGreater(sum(code for _, code in verdicts), 40)

    def probe(self, source, rule, call):
        head = b"\npub fn "
        text = source[: source.index(head)].decode()
        text += f"""
pub fn probe(a: &[u32], s: &[u32]) -> bool
    requires s.len() >= 12, s[0] < NONE, s[0] * 8 <= a.len(),
        forall i in 0..s[0]: fine(a, i) == true
    ensures result == true ==> rule(a, s[0], s[1], s[2], {rule}, s[3], s[4]) == true
{{
    let n = s[0];
    let h = s[1];
    let c = s[2];
    let v = s[3];
    let w = s[4];
    if c >= n {{ return false; }}
    let i = is_link(a, n, h);
    if i == false {{ return false; }}
    let j = is_thm(a, n, v);
    if j == false {{ return false; }}
    let k = is_thm(a, n, w);
    if k == false {{ return false; }}
    let r = {call};
    return r;
}}
"""
        return self.session.choose(text.encode(), "probe")

    def rules(self, part):
        pair = "a, n, h, c, v, w"
        cases = (
            ("REFL", "try_refl(a, n, c)", "if l != r {", "if l == NONE {"),
            ("ASSUME", "seek(a, n, c, h)", None, None),
            ("TRANS", f"try_trans({pair})", "|| q != e ||", "||"),
            ("COMB", f"try_comb({pair})", "is_pair(a, n, r, q, f)", "is_pair(a, n, l, p, e)"),
            ("EQMP", f"try_eqmp({pair})", "if p != a[w * 8 + 2] || q != c", "if q != c"),
            ("DEDUCT", f"try_deduct({pair})", "pair_ok(a, n, h, v, w, y, x)", "pair_ok(a, n, h, v, w, x, y)"),
            ("BETA", "try_beta(a, n, c, s[5])", "evident(a, n, e, 1,", "evident(a, n, e, 0,"),
            ("DEFN", "try_defn(a, n, c, s[5])", "is_const(a, n, l, r, 1)", "is_const(a, n, r, l, 1)"),
            ("ABSREP", "try_absrep(a, n, c)", "let j = is_there(a, n, u, x, r);", "let j = true;"),
            ("REPABS", "try_repabs(a, n, c)", "if a[l * 8 + 1] != p { return false; }", ""),
            ("ETA", "try_eta(a, n, c)", "if a[v * 8 + 1] != 0 { return false; }", ""),
            ("SELECT", "try_select(a, n, h, c, v)", "if a[t * 8 + 1] != p { return false; }", ""),
            ("INJECT", "try_inject(a, n, h, c, v)", "let j = is_next(a, n, q, r);", "let j = is_next(a, n, p, l);"),
            ("ABSURD", "try_absurd(a, n, h, v)", "is_const(a, n, q, 3, 0)", "is_const(a, n, q, 2, 0)"),
            ("INST", "try_move(a, n, 3, h, c, v, w, s[5], s[6])", "maps_to(a, n, m, w, a[v * 8 + 1], h, e)", "is_thm(a, n, v)"),
        )  # fmt: skip
        for rule, call, old, new in cases[part::3]:
            source = self.probe(example("terms"), rule, call)
            with self.subTest(rule=rule):
                self.session.check(source)
            if old is None:
                continue
            name = call.split("(")[0].encode()
            start = source.index(b"\nfn " + name + b"(")
            body = source[start:]
            self.assertIn(old.encode(), body)
            changed = source[:start] + body.replace(old.encode(), new.encode(), 1)
            with self.subTest(rule=rule, new=new), self.assertRaises(Rejected):
                self.session.check(changed)

    def test_terms_rules_first(self):
        self.rules(0)

    def test_terms_rules_second(self):
        self.rules(1)

    def test_terms_rules_third(self):
        self.rules(2)

    def test_terms_equality(self):
        for call, spec, old in (
            (
                "iseq(a, n, c)",
                "eq(a, s[2]) == true",
                b"    if a[e * 8 + 2] != 0 { return false; }\n",
            ),
            (
                "try_const(a, n, v, 1, w)",
                "fixed(a, s[0], s[3], 1, s[4]) == true",
                b"let q = is_term(a, n, x);",
            ),
        ):
            source = self.probe(example("terms"), "REFL", call)
            goal = b"rule(a, s[0], s[1], s[2], REFL, s[3], s[4]) == true"
            self.assertIn(goal, source)
            source = source.replace(goal, spec.encode())
            with self.subTest(call=call):
                self.session.check(source)
            self.assertIn(old, source)
            new = b"let q = x < n;" if b"is_term" in old else b""
            with self.subTest(call=call, new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_terms_faults(self):
        for name, old, new in (
            ("term_derive", b"if hit == true { return (e, n); }", b""),
            ("term_derive", b"a[n * 8 + 4] = at;", b"a[n * 8 + 4] = n;"),
            ("term_derive", b"let g = s[1] + 1;", b"let g = s[1];"),
            ("term_admit", b"needs_up(a, n, y, a[c * 8 + 1], e);", b"true;"),
            ("term_admit", b"let i = occurs_in(a, n, a[l * 8 + 1], p, d);", b"let i = true;"),
        ):
            source = self.terms()[name]
            self.assertIn(old, source)
            with self.subTest(new=new):
                self.refuse(source, source.replace(old, new, 1))

    def test_lemma_recursion(self):
        source = b"""spec fn left(a: &[u32], t: usize) -> usize { a[t * 2] }
        spec fn right(a: &[u32], t: usize) -> usize { a[t * 2 + 1] }
        spec fn has(a: &[u32], x: usize, t: usize, n: usize) -> bool {
            if n == 0 { false } else {
                t == x || left(a, t) < t && right(a, t) < t
                    && (has(a, x, left(a, t), n - 1) == true
                        || has(a, x, right(a, t), n - 1) == true)
            }
        }
        lemma stable(a: &[u32], x: usize, t: usize, n: usize, m: usize)
            ensures t < n && n <= m ==> has(a, x, t, m) == has(a, x, t, n)
        {
            induction n;
            stable(a, x, left(a, t), n - 1, m - 1);
            stable(a, x, right(a, t), n - 1, m - 1);
        }
        lemma below(a: &[u32], x: usize, t: usize, n: usize)
            ensures has(a, x, t, n) == true ==> x <= t, has(a, x, t, 0) == false
        {
            induction n;
            below(a, x, left(a, t), n - 1);
            below(a, x, right(a, t), n - 1);
        }
        fn f(a: &[u32], x: usize) -> usize
            requires x < 1000000
            ensures result == 0, has(a, x, 5, 6) == has(a, x, 5, 9),
                x > 5 ==> has(a, x, 5, 6) == false
        {
            stable(a, x, 5, 6, 9);
            below(a, x, 5, 6);
            return 0;
        }"""
        self.session.check(source)
        for old, new in (
            (b"below(a, x, left(a, t), n - 1);", b"below(a, x, left(a, t), n);"),
            (b"below(a, x, left(a, t), n - 1);", b""),
            (b"==> x <= t,", b"==> x < t,"),
            (b"below(a, x, right(a, t), n - 1);", b"below(a, x, t, n);"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_nested_products(self):
        source = b"""spec fn power(b: usize, n: usize) -> usize {
            if n == 0 { 1 } else { power(b, n - 1) * b }
        }
        lemma grouped(x: usize, y: usize, z: usize, b: usize, w: usize)
            requires x == y * z, w == z * b
            ensures x * b == y * w, (x + 2 * b) * (y + 1) == x * y + 2 * (y * b) + x + 2 * b
        {
        }
        lemma joined(b: usize, m: usize, n: usize)
            ensures power(b, m + n) == power(b, m) * power(b, n)
        {
            induction n;
        }
        fn f(n: usize) -> usize
            requires n < 60
            ensures power(3, n + 4) == power(3, n) * 81, result == n
        {
            joined(3, n, 4);
            return n;
        }"""
        self.session.check(source)
        for old, new in (
            (b"w == z * b", b"w == z * z"),
            (b"2 * (y * b) + x", b"2 * (y * x) + x"),
            (b"== power(b, m) * power(b, n)", b"== power(b, m) * power(b, m)"),
            (b"* 81", b"* 80"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_closed_specifications(self):
        source = b"""spec fn fold(n: usize, x: usize) -> usize {
            if n == 0 { x } else { fold(n - 1, x * 5 % 1000003) }
        }
        const FIVES: [u64; 300] = [for k in 0..300: fold(k, 1)];
        spec fn follows(k: usize) -> bool { FIVES[k + 1] == FIVES[k] * 5 % 1000003 }
        spec fn all(n: usize, from: usize, half: usize) -> bool {
            if n == 0 { from >= 299 || follows(from) } else {
                all(n - 1, from, half / 2) && all(n - 1, from + half, half / 2)
            }
        }
        lemma checked(n: usize)
            ensures all(9, 0, 256) == true, fold(299, 1) == FIVES[299]
        {
        }
        fn f(n: usize) -> usize
            ensures result == n, all(9, 0, 256) == true
        {
            checked(n);
            return n;
        }"""
        self.session.check(source)
        for old, new in (
            (b"FIVES[k] * 5", b"FIVES[k] * 6"),
            (b"fold(299, 1) ==", b"fold(298, 1) =="),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_many_values(self):
        names = [f"a{i}" for i in range(11)]
        given = ", ".join(f"{n}: usize" for n in names)
        limits = ", ".join(f"{n} < 1000" for n in names)
        source = f"""fn all({given}) -> usize
            requires {limits}
            ensures result == {" + ".join(names)}
        {{ return {" + ".join(names)}; }}
        fn twice({given}) -> usize
            requires {limits}
            ensures result == {" + ".join(f"{n} + {n}" for n in names)}
        {{
            let x = all({", ".join(names)});
            let y = all({", ".join(reversed(names))});
            return x + y;
        }}
        fn put(s: &mut [u8], t: &mut [u8], u: &mut [u8], n: usize) -> usize
            requires s.len() == 4, t.len() == 4, u.len() == 4, n < 200
            ensures s[0] == n, t[0] == n, u[0] == n, s[1] == old(s[1]), result == n
        {{ s[0] = n; t[0] = n; u[0] = n; return n; }}
        fn f(s: &mut [u8], t: &mut [u8], u: &mut [u8], n: usize) -> usize
            requires s.len() == 4, t.len() == 4, u.len() == 4, n < 200
            ensures s[0] == n, t[0] == n, u[0] == n, s[1] == old(s[1]),
                result == 22 * n
        {{
            let r = put(s, t, u, n);
            return twice({"n, " * 10}r);
        }}"""
        self.session.check(source.encode())
        with self.assertRaises(Rejected):
            self.session.check(source.replace("u[0] = n;", "u[1] = n;").encode())

    def test_several_results(self):
        source = b"""fn split(n: usize, d: usize) -> (usize, usize)
            requires d > 0
            ensures result.0 == n / d, result.1 == n % d
        { return (n / d, n % d); }
        pub fn swap(a: usize, b: usize) -> (usize, usize)
            ensures result.0 == b, result.1 == a
        { return (b, a); }
        pub fn put(s: &mut [u8], v: u8) -> (bool, u8)
            ensures result.0 == true ==> s[0] == v && result.1 == old(s[0])
        {
            if s.len() == 0 { return (false, 0); }
            let x = s[0];
            s[0] = v;
            return (true, x);
        }
        pub fn parts(n: usize, d: usize) -> (usize, usize)
            requires d > 0
            ensures result.0 == n % d, result.1 == n / d
        {
            let (q, r) = split(n, d);
            return (r, q);
        }
        """
        for name, old, new in (
            ("swap", b"return (b, a);", b"return (a, b);"),
            ("put", b"return (true, x);", b"return (true, v);"),
            ("parts", b"return (r, q);", b"return (q, r);"),
        ):
            chosen = self.session.choose(source, name)
            self.session.check(chosen)
            self.assertIn(old, chosen)
            with self.subTest(name=name), self.assertRaises(Rejected):
                self.session.check(chosen.replace(old, new, 1))

    def test_used_files(self):
        used = b"""const STEP: usize = 2;
        fn half(n: usize) -> usize ensures result == n / STEP { return n / STEP; }
        fn spare(n: usize) -> usize ensures result == n { return n; }
        """
        source = b"""use base;
        pub fn first(n: usize) -> usize ensures result == n / 2 { let x = half(n); return x; }
        """
        chosen = self.session.choose(source, "first", (used,))
        self.assertNotIn(b"spare", chosen)
        self.session.check(chosen)
        with self.assertRaises(Rejected):
            self.session.choose(source, "first")
        with self.assertRaises(Rejected):
            self.session.choose(source, "first", (b"use other;\n" + used,))

    def test_names_of_used_files(self):
        base, mid, top = (
            (CORE / f"tests/names/{n}.pel").read_bytes() for n in ("base", "mid", "top")
        )
        self.assertEqual(imports(CORE / "tests/names/top.pel"), [mid, base])
        chosen = self.session.choose(top, "small", (mid, base))
        for name in (b"chain_in_base", b"LIMIT_in_mid", b"Key_in_mid"):
            self.assertIn(name, chosen)
        self.session.check(chosen)
        outer = b"pub fn z(x: usize) -> usize { if small(x) { return 1; } return 0; }"
        twin = b"fn chain(x: usize) -> usize { return x; }"
        for source, name, used, cause in (
            (b"use mid;\n" + outer, "z", (mid, base), "add 'use base;'"),
            (b"use a;\n" + outer, "z", (b"use b;", b"use a;"), "use each other"),
            (top, "small", (mid,), "supply the used files"),
            (
                b"use a;\nuse b;\npub fn z(x: usize) -> usize { return chain(x); }",
                "z",
                (twin, twin),
                "in both 'a' and 'b'",
            ),
        ):
            with self.subTest(cause=cause), self.assertRaisesRegex(Rejected, cause):
                self.session.choose(source, name, used)

    def test_constants_and_texts(self):
        source = (CORE / "tests/literals.pel").read_bytes()
        names = ("greet", "kinds", "limits")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/literals.c",
            "literals",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=20)
        for name, old, new, cause in (
            ("greet", b'copy(d, 0, b"ok ")', b'copy(d, 0, b"on ")', "."),
            ("greet", b'copy(d, 0, b"ok ")', b'copy(b"ok ", 0, d)', "writable"),
            ("kinds", b'if x == b"no"', b'if x == b"on"', "."),
            ("kinds", b"1 << 63", b"1 << 62", None),
            ("kinds", b'if x == b"no"', b'if x == b"more than 8"', "one to eight bytes"),
            ("kinds", b"LOUD: bool = true", b"LOUD: bool = 1", "one of its values"),
            ("limits", b"TOP: u8 = 255", b"TOP: u8 = 256", "does not fit"),
            ("limits", b"x > WIDE { return 2;", b"x >= WIDE { return 2;", None),
            ("limits", b"x <= TOP { return 0;", b"x < TOP { return 0;", "."),
        ):
            self.assertIn(old, chosen[name])
            wrong = chosen[name].replace(old, new, 1)
            if cause is None:
                self.session.check(wrong)
                continue
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(wrong)

    def test_names_used_again(self):
        source = (CORE / "tests/scopes.pel").read_bytes()
        names = ("scopes", "greatest", "settle", "after", "inner")
        chosen = {n: self.session.choose(source, n) for n in names}
        exe = self.link(
            CORE / "tests/scopes.c",
            "scopes",
            {name: {} for name in names},
            sources=chosen,
        )
        subprocess.run([exe], check=True, timeout=20)
        for name, old, new, cause in (
            ("scopes", b"let a = b - low;", b"let c = b - low;", "."),
            ("scopes", b"let i = 2;", b"let k = 2;", "."),
            ("scopes", b"low: total + a, high }", b"low: total + a, high: low }", "."),
            ("greatest", b"let old = best;", b"let old = 0;", "."),
            ("greatest", b"let old = next; best = old;", b"let old = next; best = k;", "."),
            ("greatest", b"let least = least;", b"let least = none;", "found 'none'"),
            ("settle", b"b < 3) ||", b"b < 9) ||", None),
            ("settle", b"return x + a;", b"return x + 1;", "."),
            ("after", b"while !seen && i < s.len()", b"while !seen && i <= s.len()", "."),
            ("after", b"while !seen && i < s.len()", b"while !seen", "shows its progress"),
            ("inner", b"invariant total == a + 2 * k", b"invariant total == a + 3 * k", "."),
            ("inner", b"return total + k - a;", b"return total + k;", "."),
            ("inner", b"assert forall k in 0..k:", b"assert forall k in 0..k + 2:", "."),
            ("after", b"while !seen &&", b"while seen == false || seen &&", "."),
        ):
            self.assertIn(old, chosen[name])
            wrong = chosen[name].replace(old, new, 1)
            if cause is None:
                self.session.check(wrong)
                continue
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(wrong)

    def test_name_taken_from_one_file(self):
        first = b"const STEP: usize = 1;\nfn move(n: usize) -> usize ensures result == n % 10 { return n % 10; }"
        other = b"const STEP: usize = 2;\nfn move(n: usize) -> usize ensures result == n / 10 { return n / 10; }"
        body = b"pub fn z(n: usize) -> usize requires STEP == %d ensures result == n %s 10 { return move(n); }"
        for uses, step, sign in (
            (b"use a: move, STEP;\nuse b;\n", 1, b"%"),
            (b"use a;\nuse b: STEP, move;\n", 2, b"/"),
            (b"use a: STEP;\nuse b: move;\n", 1, b"/"),
        ):
            with self.subTest(uses=uses):
                source = uses + body % (step, sign)
                self.session.check(self.session.choose(source, "z", (first, other)))
                wrong = uses + body % (3 - step, sign)
                with self.assertRaises(Rejected):
                    self.session.check(self.session.choose(wrong, "z", (first, other)))
        for uses, cause in (
            (b"use a;\nuse b: STEP;\n", "'move' is in both 'a' and 'b': .*use a: move;"),
            (b"use a: move, STEP;\nuse b: move;\n", "'move' is in both 'a' and 'b'"),
            (b"use a: moves;\nuse b;\n", "line 1: there is no 'moves' in 'a'"),
            (b"use a: ;\nuse b;\n", "line 1: expected 'use name;'"),
            (b"use a: move STEP;\nuse b;\n", "line 1: expected 'use name;'"),
        ):
            with self.subTest(uses=uses), self.assertRaisesRegex(Rejected, cause):
                self.session.choose(uses + body % (1, b"%"), "z", (first, other))
        path = self.work / "top.pel"
        path.write_text("use a: move;\nuse b;\n")
        for name in "ab":
            path.with_name(f"{name}.pel").write_text("")
        self.assertEqual([p.stem for p in verify.used_files(path)], ["a", "b"])

    def test_lines_of_used_files(self):
        base = b"""const STEP: usize = 2;


        fn spare(n: usize) -> usize { return n; }
        fn half(n: usize) -> usize
            requires n < 100
            ensures result == n / STEP
        {
            return n / STEP;
        }
        """
        top = b"""use base;


        pub fn first(n: usize) -> usize
            requires n < 90
            ensures result == (n + 1) / 2
        {
            let x = half(n + 1);
            return x;
        }
        """
        chosen = self.session.choose(top, "first", (base,))
        self.session.check(chosen)
        for old, new, cause in (
            (b"return n / STEP", b"return n / STEPS", "^line 9 of base.pel: expected a scalar"),
            (b"return n / STEP", b"return n % STEP", "^line [79] of base.pel: cannot prove"),
            (b"fn half(n: usize)", b"fn half(n usize)", "^line 5 of base.pel: expected ':'"),
            (b"return x;", b"return y;", "^line 9: expected a scalar"),
            (
                b"n < 90",
                b"n < 100",
                "^line 6 of base.pel: cannot prove precondition of the call on line 8 ",
            ),
            (b"(n + 1) / 2", b"n / 2", "^line [69]: cannot prove"),
        ):
            files = [text.replace(old, new) for text in (top, base)]
            self.assertNotEqual(files, [top, base])
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(self.session.choose(files[0], "first", files[1:]))
        with self.assertRaisesRegex(Rejected, "line 4 of base.pel: unexpected character"):
            self.session.choose(top, "first", (base.replace(b"spare(n", b"spare($n"),))

    def test_paired_word_fills(self):
        short = b"""fn paint(t: &mut [u64], tag: usize) -> usize
    requires t.len() >= 16
    ensures result == tag, t[1] == tag, forall j in 5..16: t[j] == 31
{
    for i in 5..16
        invariant forall j in 5..i: t[j] == 31
    { t[i] = 31; }
    t[1] = tag;
    return t[1];
}
"""
        long = b"""fn paint(t: &mut [u64]) -> usize
    requires t.len() >= 163
    ensures result == 80, forall j in 0..80: t[j] == 0,
        forall j in 83..163: t[j] == 123
{
    let mut i = 0;
    while i < 80
        invariant forall j in 0..i: t[j] == 0, forall j in 83..83 + i: t[j] == 123
    {
        t[i] = 0;
        t[83 + i] = 123;
        i += 1;
    }
    return i;
}
"""
        tail = b"""fn paint(t: &mut [u64]) -> usize
    requires t.len() >= 83
    ensures result == 83, forall j in 0..83: t[j] == 9,
        forall j in 0..t.len(): 83 <= j ==> t[j] == old(t[j])
{
    let mut i = 0;
    while i < 83
        invariant forall j in 0..i: t[j] == 9,
            forall j in 0..t.len(): 83 <= j ==> t[j] == old(t[j])
    {
        t[i] = 9;
        i += 1;
    }
    return i;
}
"""
        limit = tail.replace(b"83", b"32")
        for source, count in ((short, 5), (long, 8), (tail, 4), (limit, 4)):
            with self.subTest(source=source):
                files = "body.bin", "facts.txt"
                image, facts = self.session.compiler.render(files, "compile", source, OUTPUT)
                self.assertIn(b"paired stores", facts)
                pairs = [
                    i for i, (word,) in enumerate(struct.iter_unpack("<I", image))
                    if word & 0xFFC00000 == 0xA9000000
                ]
                self.assertEqual(len(pairs), count)
                self.assertEqual(self.session.check(source)["Image"], digest(image))
                for name in ("vectors", "writable"):
                    slow, facts = self.session.compiler.render(
                        files, "--without", name, "compile", source, OUTPUT
                    )
                    self.assertNotIn(b"paired stores", facts)
                    self.assertNotEqual(slow, image)
                changed = bytearray(image)
                changed[pairs[0] * 4 + 1] ^= 128
                with self.assertRaises(Rejected):
                    self.session.check(source, image=bytes(changed))
        wrong = long.replace(b"83..163: t[j] == 123", b"83..163: t[j] == 122")
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(wrong)

    def varying_word_fills(self):
        paint = b"""fn paint(t: &mut [u64], start: usize, n: usize, value: u64) -> usize
    requires start <= t.len(), n <= t.len() - start
    ensures result == start + n, forall j in start..start + n: t[j] == value,
        forall j in 0..t.len(): j < start || start + n <= j ==> t[j] == old(t[j])
{
    for i in 0..n { t[start + i] = value; }
    return start + n;
}
"""
        split = b"""fn split(t: &mut [u64], a: usize, b: usize, n: usize, x: u64) -> usize
    requires a <= b, b <= t.len(), n <= b - a, n <= t.len() - b
    ensures result == n, forall j in 0..n: t[a + j] == x,
        forall j in 0..n: t[b + j] == 0, forall j in a + n..b: t[j] == old(t[j])
{
    for i in 0..n {
        t[b + i] = 0;
        t[i + a] = x;
    }
    return n;
}
"""
        return {"paint": paint, "split": split}

    def test_variable_word_fills(self):
        guarded = b"""fn guard(t: &mut [u64], base: usize, from: usize, to: usize, value: u64) -> usize
    ensures result <= t.len()
{
    if from > to || base > t.len() || to > t.len() - base { return 0; }
    let mut i = from;
    while i < to
        invariant from <= i, i <= to, forall j in base + from..base + i: t[j] == value
    {
        t[base + i] = value;
        i += 1;
    }
    if i > from { t[base + i - 1] = 2; }
    return i;
}
"""
        touching = b"""fn touching(t: &mut [u64], a: usize, n: usize, x: u64, y: u64) -> usize
    requires a <= t.len(), n <= t.len() - a, n <= t.len() - a - n
    ensures result == a + n + n, forall j in 0..n: t[a + j] == x,
        forall j in 0..n: t[a + n + j] == y,
        forall j in 0..a: t[j] == old(t[j]), forall j in a + n + n..t.len(): t[j] == old(t[j])
{
    for i in 0..n {
        t[a + i] = x;
        t[a + n + i] = y;
    }
    return a + n + n;
}
"""
        sources = self.varying_word_fills()
        sources["guard"] = guarded
        sources["touching"] = touching
        files = "body.bin", "facts.txt"
        with mock.patch.dict(os.environ, PEL_FIND="0"), Told(BIN, ROOT / "prover/theories") as session:
            for name, source in sources.items():
                with self.subTest(name=name):
                    image, facts = session.compiler.render(files, "compile", source, OUTPUT)
                    self.assertIn(b"paired stores", facts)
                    pairs = [
                        i for i, (word,) in enumerate(struct.iter_unpack("<I", image))
                        if word & 0xFFC00000 == 0xA9000000
                    ]
                    self.assertEqual(len(pairs), 8 if name in ("split", "touching") else 4)
                    self.assertEqual(session.check(source)["Image"], digest(image))
                    self.assertEqual(session.weakened, [])
                    for rule in ("order", "writable", "vectors"):
                        slow, facts = session.compiler.render(files, "--without", rule, "compile", source, OUTPUT)
                        self.assertNotIn(b"paired stores", facts)
                        self.assertNotEqual(slow, image)
                    changed = bytearray(image)
                    changed[pairs[-1] * 4 + 1] ^= 128
                    with self.assertRaises(Rejected):
                        session.check(source, image=bytes(changed))
        for source, old, new in (
            (sources["paint"], b"t[j] == value", b"t[j] == 12"),
            (sources["paint"], b"j < start", b"j <= start"),
            (sources["paint"], b"for i in", b"if start > 0 { t[0] = 9; } for i in"),
            (sources["split"], b"t[b + j] == 0", b"t[b + j] == 1"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, "postcondition"):
                self.session.check(source.replace(old, new))

    def test_word_fill_at_a_selected_index(self):
        source = b"""fn mark(t: &mut [u64], start: usize, end: usize, x: u64, ghost k: usize) -> usize
    requires start <= end, end <= t.len()
    ensures result == end, start <= k && k < end ==> t[k] == x
{
    for i in start..end
        invariant start <= k && k < i ==> t[k] == x
    {
        t[i] = x;
    }
    return end;
}
"""
        for case in (source, source.replace(b"ghost ", b"")):
            with self.subTest(source=case):
                files = "body.bin", "facts.txt"
                image, facts = self.session.compiler.render(files, "compile", case, OUTPUT)
                self.assertIn(b"paired stores", facts)
                self.assertEqual(self.session.check(case)["Image"], digest(image))
        wrong = source.replace(b"t[k] == x", b"t[k] == 0", 1)
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(wrong)

    def test_fixed_word_fills_at_variable_offsets(self):
        source = self.varying_word_fills()["paint"]
        for n, pairs in ((7, 3), (8, 4), (25, 12), (26, 5), (33, 4), (87, 7)):
            with self.subTest(count=n):
                case = source.replace(b"n: usize, ", b"")
                case = re.sub(rb"\bn\b", str(n).encode(), case)
                image = self.compiled(case)
                words = struct.iter_unpack("<I", image)
                self.assertEqual(sum(w & 0xFFC00000 == 0xA9000000 for (w,) in words), pairs)
                self.assertEqual(self.session.check(case)["Image"], digest(image))

    def test_variable_word_fill_guards(self):
        source = b"""fn put(t: &mut [u64], n: usize, a: usize, b: usize) -> usize
    requires a <= t.len(), b <= t.len(), n <= t.len() - a, n <= t.len() - b
    ensures result == 0
{
    for i in 0..n { t[a + i] = 7; }
    return 0;
}
"""

        def facts(text):
            return self.session.compiler.render(("facts.txt",), "compile", text, OUTPUT)[0]

        self.assertIn(b"paired stores", facts(source))
        for body in (
            b"t[a + i] = 7; t[b + i] = 8;",
            b"t[a + i] = t[b + i];",
            b"t[a + i] = 7; if i == 4 { return 0; }",
        ):
            with self.subTest(body=body):
                case = source.replace(b"t[a + i] = 7;", body)
                self.assertNotIn(b"paired stores", facts(case))
                self.session.check(case)
        called = b"fn set(i: usize) -> usize requires i != 4 { return 7; }\n"
        called += source.replace(b"fn put", b"pub fn put").replace(b"= 7;", b"= set(i);")
        for case, reason in (
            (self.session.choose(called, "put"), "precondition"),
            (source.replace(b"= 7;", b"= 7; assert i != 4;"), "assertion"),
            (source.replace(b"n <= t.len() - a, ", b""), "addition|access"),
        ):
            with self.subTest(reason=reason):
                self.assertNotIn(b"paired stores", facts(case))
                with self.assertRaisesRegex(Rejected, reason):
                    self.session.check(case)

    def test_variable_word_fill_native(self):
        host = self.work / "fill.c"
        host.write_text(
            """#include <stdint.h>
uint64_t paint(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t);
uint64_t split(uint64_t *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
int main(void) {
    uint64_t t[160];
    for (uint64_t n = 0; n <= 65; ++n) {
        for (uint64_t a = 0; a <= 7; ++a) {
            uint64_t b = a + n + n % 5, len = b + n + a, x = UINT64_MAX - a;
            for (int j = 0; j < 160; ++j) t[j] = j + 1;
            if (paint(t, len, a, n, x) != a + n) return 1;
            for (uint64_t j = 0; j < 160; ++j)
                if (t[j] != (a <= j && j < a + n ? x : j + 1)) return 2;
            if (split(t, len, a, b, n, x - 3) != n) return 3;
            for (uint64_t j = 0; j < 160; ++j)
                if (t[j] != (a <= j && j < a + n ? x - 3 : b <= j && j < b + n ? 0 : j + 1)) return 4;
        }
    }
    return 0;
}
"""
        )
        subprocess.run([self.natives(host, self.varying_word_fills())], check=True, timeout=20)

    def test_word_fill_guards(self):
        source = b"""fn put(t: &mut [u64]) -> usize
    requires t.len() >= 20
    ensures result == 0
{
    for i in 0..16 { t[i] = 7; }
    return 0;
}
"""

        def facts(text):
            return self.session.compiler.render(("facts.txt",), "compile", text, OUTPUT)[0]

        self.assertIn(b"paired stores", facts(source))
        for body in (
            b"t[i] = 7; t[i + 1] = 8;",
            b"t[i] = t[i + 1];",
            b"t[i] = 7; assert i != 5;",
        ):
            with self.subTest(body=body):
                case = source.replace(b"t[i] = 7;", body)
                self.assertNotIn(b"paired stores", facts(case))
                if b"assert" in body:
                    with self.assertRaisesRegex(Rejected, "assertion"):
                        self.session.check(case)
                else:
                    self.session.check(case)
        wrong = source.replace(b"0..16 {", b"0..16 invariant forall j in 0..i: t[j] == 8 {")
        self.assertNotIn(b"paired stores", facts(wrong))
        with self.assertRaisesRegex(Rejected, "invariant"):
            self.session.check(wrong)
        narrow = source.replace(b">= 20", b">= 15")
        self.assertNotIn(b"paired stores", facts(narrow))
        with self.assertRaisesRegex(Rejected, "access"):
            self.session.check(narrow)

    def test_loops_in_blocks(self):
        source = (CORE / "tests/blocks_of_values.pel").read_bytes()
        for name in functions(source.decode()):
            chosen = self.session.choose(source, name)
            with self.subTest(name=name):
                self.session.check(chosen)
                files = "body.txt", "facts.txt"
                made = self.session.compiler.render(files, "compile", chosen, OUTPUT)
                self.assertIn(b"Vector", made[0])
                self.assertNotIn(b"one by one", made[1])
        for name, old, new in (
            ("put", b"== s[j] ^ 32", b"== s[j] ^ 33"),
            ("letter", b"s[j] <= b'z'", b"s[j] <= 123"),
            ("text_end", b"if s[k] == 0 {", b"if s[k] == 1 {"),
            ("fold", b"c <= b'Z' { return c + 32", b"c <= b'Y' { return c + 32"),
            ("count_starts", b"s[i] >> 6 != 2", b"s[i] >> 6 != 3"),
        ):
            self.assertIn(old, source)
            wrong = self.session.choose(source.replace(old, new), name)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(wrong)

    def test_elements_that_no_contract_names(self):
        source = (CORE / "tests/unspoken.pel").read_bytes()
        names = "copy_free", "copy_still", "halves"
        sources = {name: self.session.choose(source, name) for name in names}
        for text in sources.values():
            self.session.check(text)
        exe = self.natives(CORE / "tests/unspoken.c", sources)
        ran = subprocess.run([exe], check=True, timeout=60, capture_output=True)
        self.assertGreater(int(ran.stdout), 1000)

    def test_functions_in_any_order(self):
        source = (CORE / "tests/later.pel").read_bytes()
        chosen = self.session.choose(source, "main")
        self.session.check(chosen)
        first = chosen.index(b"fn larger"), chosen.index(b"fn next"), chosen.index(b"fn main")
        self.assertEqual(list(first), sorted(first))
        exe = self.natives(CORE / "tests/later.c", {"main_later": chosen})
        subprocess.run([exe], check=True, timeout=20)
        for old, new, cause in (
            (b"return x + 1;", b"return x + 2;", "^line [2-5][0-9]: cannot prove"),
            (b"return x + 1;", b"return x + LIMITS;", "^line 23: expected a scalar"),
            (b"x < LIMIT\n    ensures result == x", b"x < LIMIT - 1\n    ensures result == x", "of the call on line 6 "),
            (b"return x + 1;", b"return larger(x, 0);", None),
            (b"return x + 1;", b"return main(x, 0);", "^line 19: 'next' and 'main' call each other"),
            (b"return b; }", b"return next(b); }", "."),
        ):
            self.assertIn(old, source)
            wrong = source.replace(old, new)
            if cause is None:
                chosen = self.session.choose(wrong, "main")
                self.assertLess(chosen.index(b"fn larger"), chosen.index(b"fn next"))
                continue
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(self.session.choose(wrong, "main"))
        used = source.replace(b"pub fn main", b"pub fn other") + b"const SPARE: usize = 1;"
        top = b"use base;\npub fn main(a: usize) -> usize requires a < START ensures result == 9 { return other(a, START); }\nconst START: usize = 8;"
        chosen = self.session.choose(top, "main", (used,))
        self.assertNotIn(b"SPARE", chosen)
        self.session.check(chosen)

    def test_ranged_lemma_result(self):
        source = b"""spec fn low(s: &[u8], i: usize) -> bool { s[i] < 9 }
        lemma each(s: &[u8], n: usize, i: usize)
            requires i < n, forall k in 0..n: s[k] < 9
            ensures low(s, i) == true, n > 0
        {}
        fn all(s: &[u8]) -> usize
            requires forall k in 0..s.len(): s[k] < 9
            ensures result == 0, forall k in 0..s.len(): low(s, k) == true
        {
            forall i in 0..s.len(): each(s, s.len(), i);
            return 0;
        }
        """
        self.session.check(source)
        wrong = source.replace(b"result == 0,", b"result == 0, s.len() > 0,")
        with self.assertRaises(Rejected):
            self.session.check(wrong)

    def test_public_functions(self):
        source = b"""const STEP: usize = 2;
        spec fn twice(n: usize) -> usize { n + n }
        lemma even(n: usize) ensures twice(n) == STEP * n {}
        fn half(n: usize) -> usize ensures result == n / STEP { return n / STEP; }
        pub fn first(n: usize) -> usize requires n < 9 ensures result == twice(n) { return n + n; }
        pub fn second(n: usize) -> usize ensures result == n / 2 { let x = half(n); return x; }
        """
        first = self.session.choose(source, "first")
        second = self.session.choose(source, "second")
        self.assertNotIn(b"half", first)
        self.assertNotIn(b"twice", second)
        self.assertNotIn(b"even", first + second)
        self.assertEqual(first.count(b"\n"), source.count(b"\n"))
        self.session.check(first)
        self.session.check(second)
        half = self.session.choose(source, "half")
        self.assertIn(b"half_alone", half)
        self.session.check(half)
        for bad, name in (
            (source, "third"),
            (source.replace(b"spec fn", b"pub spec fn"), "first"),
            (source.replace(b"fn half", b"fn twice"), "first"),
        ):
            with self.subTest(name=name), self.assertRaises(Rejected):
                self.session.choose(bad, name)
        with self.assertRaises(Rejected):
            self.session.check(source)

    def test_first_different_byte_of_words(self):
        source = b"""fn prefix(a: &[u8], b: &[u8]) -> usize
            requires a.len() == b.len()
            ensures result <= a.len(), forall j in 0..result: a[j] == b[j],
                result < a.len() ==> a[result] != b[result]
        {
            let mut i = 0;
            while a.len() - i >= 8
                invariant i <= a.len(), forall j in 0..i: a[j] == b[j]
            {
                let x = a.read_u64_le(i) ^ b.read_u64_le(i);
                if x != 0 { return i + (x.trailing_zeros() >> 3); }
                i = i + 8;
            }
            while i < a.len()
                invariant i <= a.len(), forall j in 0..i: a[j] == b[j]
            {
                if a[i] != b[i] { return i; }
                i = i + 1;
            }
            return i;
        }"""
        self.session.check(source)
        for before, after in (
            (b"a[result] != b[result]", b"a[result] == b[result]"),
            (b"a[j] == b[j]", b"a[j] != b[j]"),
            (b"trailing_zeros() >> 3", b"trailing_zeros() >> 4"),
            (b"if x != 0", b"if x == 0"),
        ):
            with self.subTest(after=after), self.assertRaisesRegex(Rejected, "cannot prove"):
                self.session.check(source.replace(before, after, 1))

    def test_first_different_byte_at_offsets(self):
        for n in (2, 4, 8):
            guard = f"if x == 0 {{ return {n}; }}" if n < 8 else ""
            source = f"""fn within(a: &[u8], b: &[u8], i: usize, j: usize) -> usize
                requires i + {n} <= a.len(), j + {n} <= b.len()
                ensures result <= {n}, forall k in 0..result: a[i + k] == b[j + k],
                    result < {n} ==> a[i + result] != b[j + result]
            {{
                let x = b.read_u{8*n}_le(j) ^ a.read_u{8*n}_le(i);
                {guard}
                return x.trailing_zeros() / 8;
            }}""".encode()
            with self.subTest(n=n):
                self.session.check(source)
                with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
                    self.session.check(source.replace(b"/ 8", b"/ 16"))

    def test_wide_copy_and_compare(self):
        copy = b"""fn copy(d: &mut [u8], s: &[u8]) -> usize
            requires d.len() == s.len()
            ensures result == 0, forall j in 0..s.len(): d[j] == s[j]
        {
            let mut i = 0;
            while s.len() - i >= 8
                invariant i <= s.len(), forall j in 0..i: d[j] == s[j]
            {
                d.write_u64_le(i, s.read_u64_le(i));
                i = i + 8;
            }
            while i < s.len()
                invariant i <= s.len(), forall j in 0..i: d[j] == s[j]
            {
                d[i] = s[i];
                i = i + 1;
            }
            return 0;
        }"""
        same = b"""spec fn same(a: &[u8], b: &[u8], n: usize) -> bool {
            if n == 0 { true } else { same(a, b, n - 1) && a[n - 1] == b[n - 1] }
        }

        lemma each(a: &[u8], b: &[u8], j: usize, n: usize)
            ensures same(a, b, n) == true && j < n ==> a[j] == b[j]
        {
            induction n;
        }

        lemma word(a: &[u8], b: &[u8], i: usize, n: usize)
            ensures same(a, b, n) == true && i + 8 <= n ==> a.read_u64_le(i) == b.read_u64_le(i)
        {
            forall j in i..i + 8: each(a, b, j, n);
        }

        lemma grow(a: &[u8], b: &[u8], i: usize)
            requires forall j in i..i + 8: a[j] == b[j]
            ensures same(a, b, i) == true ==> same(a, b, i + 8) == true
        {}

        fn matches(a: &[u8], b: &[u8]) -> bool
            requires b.len() <= a.len()
            ensures result == same(a, b, b.len())
        {
            let mut i = 0;
            while b.len() - i >= 8
                invariant i <= b.len(), same(a, b, i) == true
            {
                if a.read_u64_le(i) != b.read_u64_le(i) {
                    word(a, b, i, b.len());
                    return false;
                }
                grow(a, b, i);
                i = i + 8;
            }
            while i < b.len()
                invariant i <= b.len(), same(a, b, i) == true
            {
                if a[i] != b[i] {
                    each(a, b, i, b.len());
                    return false;
                }
                i = i + 1;
            }
            return true;
        }"""
        for source, old, new in (
            (copy, b"s.read_u64_le(i)", b"s.read_u64_le(0)"),
            (copy, b"i = i + 8;", b"i = i + 9;"),
            (
                same,
                b"a.read_u64_le(i) != b.read_u64_le(i) {",
                b"a.read_u32_le(i) != b.read_u32_le(i) {",
            ),
            (same, b"forall j in i..i + 8: each", b"forall j in i..i + 7: each"),
            (same, b"return false;", b"return true;"),
        ):
            self.session.check(source)
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_wrapping_arithmetic(self):
        source = b"""fn mix(k: usize, n: usize) -> usize
            ensures result == (k.wrapping_mul(11400714819323198485) >> 32).wrapping_add(n)
        {
            return (k.wrapping_mul(11400714819323198485) >> 32).wrapping_add(n);
        }"""
        self.session.check(source)
        for old, new in (
            (b"        return (k.wrapping_mul", b"        return (k.wrapping_add"),
            (b">> 32).wrapping_add(n);", b">> 32) + n;"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaises(Rejected):
                self.session.check(source.replace(old, new, 1))

    def test_memory_updates(self):
        reverse = b"""fn reverse(a: &mut [u8]) -> usize
            ensures result == 0,
                forall j in 0..a.len(): a[j] == old(a[a.len() - 1 - j])
        {
            let mut i = 0;
            while i < a.len() / 2
                invariant i <= a.len() / 2,
                    forall j in 0..i: a[j] == old(a[a.len() - 1 - j]),
                    forall j in a.len() - i..a.len(): a[j] == old(a[a.len() - 1 - j]),
                    forall j in i..a.len() - i: a[j] == old(a[j])
            {
                let k = a.len() - 1 - i;
                let x = a[i];
                a[i] = a[k];
                a[k] = x;
                i = i + 1;
            }
            return 0;
        }"""
        self.session.check(reverse)
        filtered = b"""fn compact(dst: &mut [u8], src: &[u8]) -> usize
            requires src.len() <= dst.len()
            ensures result <= src.len(),
                forall j in 0..result: dst[j] != 32,
                forall j in result..dst.len(): dst[j] == old(dst[j])
        {
            let mut i = 0;
            let mut n = 0;
            while i < src.len()
                invariant i <= src.len(), n <= i,
                    forall j in 0..n: dst[j] != 32,
                    forall j in n..dst.len(): dst[j] == old(dst[j])
            {
                let c = src[i];
                if c != 32 {
                    if c == 9 {
                        dst[n] = 48;
                    } else {
                        dst[n] = c;
                    }
                    n = n + 1;
                }
                i = i + 1;
            }
            return n;
        }"""
        self.session.check(filtered)
        tape = b"""fn tape(out: &mut [u8], s: &[u8]) -> usize
            requires s.len() < 1000000, s.len() * 8 <= out.len()
            ensures result == s.len(),
                forall j in 0..s.len(): out.read_u64_le(j * 8) == s[j] * 3
        {
            let mut i = 0;
            while i < s.len()
                invariant i <= s.len(),
                    forall j in 0..i: out.read_u64_le(j * 8) == s[j] * 3
            {
                out.write_u64_le(i * 8, s[i] * 3);
                i = i + 1;
            }
            return i;
        }"""
        self.session.check(tape)
        lowered = b"""spec fn total(s: &[u8], n: usize) -> usize {
            if n == 0 { 0 } else { total(s, n - 1) + s[n - 1] }
        }

        fn bump(a: &mut [u8]) -> usize
            requires a.len() < 1000
            ensures result == old(total(a, a.len())), total(a, a.len()) <= result
        {
            let mut i = 0;
            let mut sum = 0;
            while i < a.len()
                invariant i <= a.len(), sum <= i * 255, sum == old(total(a, i)), total(a, i) <= sum,
                    forall j in i..a.len(): a[j] == old(a[j])
            {
                let x = a[i];
                sum = sum + x;
                if x > 0 {
                    a[i] = x - 1;
                }
                i = i + 1;
            }
            return sum;
        }"""
        self.session.check(lowered)
        fields = b"""fn put(out: &mut [u8], at: usize, v: usize) -> usize
            requires at < 1000, at + 12 <= out.len(), v < 65536
            ensures result == at + 12,
                out.read_u64_le(at) == v, out.read_u16_le(at + 8) == v, out[at + 10] == 1, out[at + 11] == 2,
                forall j in 0..at: out[j] == old(out[j]),
                forall j in at + 12..out.len(): out[j] == old(out[j])
        {
            let mut i = 0;
            while i < 2 invariant i <= 2, i >= 1 ==> out[at + 10] == 1, i >= 2 ==> out[at + 11] == 2,
                forall j in 0..at: out[j] == old(out[j]),
                forall j in at + 12..out.len(): out[j] == old(out[j]) {
                out[at + 10 + i] = i + 1;
                i = i + 1;
            }
            out.write_u64_le(at, v);
            out.write_u16_le(at + 8, v);
            return at + 12;
        }"""
        self.session.check(fields)
        swap = b"""fn swap(a: &mut [u8], b: &mut [u8], n: usize) -> usize
            requires n <= a.len(), n <= b.len()
            ensures result == n,
                forall j in 0..n: a[j] == old(b[j]),
                forall j in 0..n: b[j] == old(a[j])
        {
            let mut i = 0;
            while i < n
                invariant i <= n,
                    forall j in 0..i: a[j] == old(b[j]),
                    forall j in 0..i: b[j] == old(a[j]),
                    forall j in i..n: a[j] == old(a[j]),
                    forall j in i..n: b[j] == old(b[j])
            {
                let x = a[i];
                a[i] = b[i];
                b[i] = x;
                i = i + 1;
            }
            return i;
        }"""
        self.session.check(swap)
        for source, old, new, cause in (
            (reverse, b"a[k] = x", b"a[k] = a[i]", "invariant"),
            (filtered, b"if c != 32 {", b"if c != 33 {", "invariant"),
            (filtered, b"dst[n] = 48", b"dst[n] = 32", "invariant"),
            (filtered, b"dst[n] = c;", b"dst[n + 1] = c;", "access|invariant"),
            (tape, b"i * 8, s[i]", b"i * 7, s[i]", "invariant"),
            (tape, b"s.len() * 8 <=", b"s.len() * 7 <=", "access"),
            (lowered, b"a[i] = x - 1", b"a[i] = x + 1", "invariant"),
            (lowered, b"a[i] = x - 1", b"a[0] = x - 1", "invariant"),
            (fields, b"write_u16_le(at + 8", b"write_u16_le(at + 7", "postcondition"),
            (fields, b"v < 65536", b"v < 65537", "narrowing"),
            (swap, b"b[i] = x", b"a[i] = x", "invariant"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new, 1))

    def test_updated_contents(self):
        exe = self.link(CORE / "tests/updates.c", "updates", {"sort": {}, "strip": {}})
        rng = random.Random(11)
        texts = [bytes(rng.choices(b"a \xffz\x00 ", k=n % 40)) for n in range(4000)]
        data = b"".join(struct.pack("=I", len(t)) + t for t in texts)
        found = subprocess.run(
            [exe], input=data, capture_output=True, check=True, timeout=10
        ).stdout
        wanted = b"".join(
            struct.pack("=I", len(kept)) + kept + bytes(sorted(text))
            for text in texts
            for kept in [text.replace(b" ", b"")]
        )
        self.assertEqual(found, wanted)
        for name, old, new, cause in (
            ("sort", b"a[k - 1] > x\n", b"a[k - 1] < x\n", "invariant"),
            ("sort", b"        a[k] = x;", b"        a[k] = a[0];", "invariant"),
            ("sort", b"requires k < n, ", b"requires ", "lemma"),
            ("strip", b"dst[n] = c", b"dst[n] = 32", "invariant"),
            (
                "strip",
                b"if c != 32 {\n            dst",
                b"if c != 31 {\n            dst",
                "invariant",
            ),
        ):
            source = example(name)
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new, 1))

    def test_helper_functions(self):
        skip = b"""spec fn blank(c: u8) -> bool { c == 32 || c == 9 }

        fn skip(s: &[u8], from: usize) -> usize
            requires from <= s.len()
            ensures from <= result, result <= s.len(),
                forall j in from..result: blank(s[j]) == true,
                result < s.len() ==> blank(s[result]) == false
        {
            let mut i = from;
            while i < s.len()
                invariant from <= i, i <= s.len(), forall j in from..i: blank(s[j]) == true
            {
                if s[i] != 32 && s[i] != 9 { return i; }
                i = i + 1;
            }
            return i;
        }

        fn gaps(s: &[u8]) -> usize
            ensures result <= s.len()
        {
            let mut n = 0;
            let mut i = 0;
            while i < s.len()
                invariant i <= s.len(), n <= i
            {
                let at = skip(s, i);
                if at > i { n = n + 1; }
                if at == s.len() { return n; }
                i = at + 1;
            }
            return n;
        }"""
        self.session.check(skip)
        parts = b"""fn fill(dst: &mut [u8], v: u8) -> usize
            ensures result == dst.len(), forall j in 0..dst.len(): dst[j] == v
        {
            let mut i = 0;
            while i < dst.len()
                invariant i <= dst.len(), forall j in 0..i: dst[j] == v
            {
                dst[i] = v;
                i = i + 1;
            }
            return i;
        }

        fn frame(dst: &mut [u8], src: &[u8]) -> usize
            requires dst.len() >= 8, src.len() > 0
            ensures result == src[0], dst[0] == src[0], dst[1] == 7, dst[dst.len() - 1] == 9, dst[2] == 3
        {
            dst[0] = 1;
            fill(dst, 3);
            dst[0] = src[0];
            fill(dst[1..2], 7);
            let n = fill(dst[4..dst.len()], 9);
            return dst[0];
        }"""
        self.session.check(parts)
        kinds = b"""enum Kind { Word, Other }

        fn letter(c: u8) -> bool
            ensures result == true ==> c >= 97, result == false ==> c < 97 
        {
            return c >= 97;
        }

        fn kind(s: &[u8], at: usize) -> Kind
            requires at < s.len()
            ensures result == Kind::Word ==> s[at] >= 97
        {
            let ok = letter(s[at]);
            if ok { return Kind::Word; }
            return Kind::Other;
        }

        fn lift(x: usize, y: usize) -> usize
            ensures result <= x
        {
            if x < y { return 0; }
            return x - y;
        }

        fn first(s: &[u8], a: usize, b: usize, c: usize) -> usize
            ensures result <= s.len(), result < s.len() ==> s[result] >= 97
        {
            let mut i = 0;
            let mut spare = a;
            while i < s.len()
                invariant i <= s.len()
            {
                let mut k = kind(s, i);
                if k == Kind::Word { return i; }
                spare = lift(spare, b);
                i = i + 1;
            }
            return i;
        }"""
        self.session.check(kinds)
        packet = example("packet")
        for source, old, new, cause in (
            (skip, b"i = at + 1;", b"i = at + 2;", "invariant"),
            (
                skip,
                b"let at = skip(s, i);",
                b"let at = skip(s, i + 2);",
                "precondition",
            ),
            (skip, b"!= 9 { return i; }", b"!= 8 { return i; }", "postcondition"),
            (parts, b"dst[1..2], 7", b"dst[0..1], 7", "postcondition"),
            (parts, b"dst[4..dst.len()]", b"dst[2..dst.len()]", "postcondition"),
            (parts, b"dst[4..dst.len()]", b"dst[4..dst.len() + 1]", "range"),
            (kinds, b"ensures result <= x\n", b"ensures result < x\n", "postcondition"),
            (
                packet,
                b"copy(out[10..end], body)",
                b"copy(out[9..end], body)",
                "assertion",
            ),
            (packet, b"write_u64_le(0, again)", b"write_u64_le(1, again)", "post"),
            (packet, b"body.len() < 60000", b"body.len() < 70000", "narrowing"),
            (
                packet,
                b"        i = i + 1;\n    }\n    return n;",
                b"        i = i + 1;\n    }\n    return i;",
                "postcondition",
            ),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new, 1))
        one = b"fn a(x: usize) -> usize { return x; } "
        write = b"fn w(a: &mut [u8], b: &[u8]) -> usize { return 0; } "
        for source, cause in (
            (one + one, "duplicate function"),
            (one + b"fn c() -> usize { let y = b(1); return y; }", "unknown function"),
            (one + b"fn c() -> usize { let y = c(); return y; }", "decreases clause"),
            (one + b"fn c() -> usize { let y = a(1, 2); return y; }", "arguments"),
            (
                write + b"fn c(s: &mut [u8]) -> usize { w(s, s); return 0; }",
                "cannot prove disjoint",
            ),
            (write + b"fn c(s: &[u8]) -> usize { w(s, s); return 0; }", "writable"),
        ):
            with self.subTest(cause=cause), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source)

    def test_packet_encoder(self):
        exe = self.link(CORE / "tests/packet.c", "packet", {"packet": {}})
        rng = random.Random(13)
        bodies = [rng.randbytes(n) for n in (*range(40), 255, 256, 59999)]
        data = b"".join(struct.pack("=I", len(b)) + b for b in bodies)
        found = subprocess.run(
            [exe], input=data, capture_output=True, check=True, timeout=10
        ).stdout
        wanted = b"".join(
            struct.pack("<QH", sum(body), len(body)) + body for body in bodies
        )
        self.assertEqual(found, wanted)

    def test_word_operators(self):
        for params, body, claims in (
            (b"x: usize", b"x >> 3", (b"result == x / 8",)),
            (b"x: usize", b"x >> 8", (b"result == x / 256",)),
            (b"x: usize", b"x & 31", (b"result < 32", b"result == x % 32")),
            (b"x: usize", b"x << 4", (b"result == x << 4",)),
            (b"x: usize", b"x % 10", (b"result < 10", b"result == x % 10")),
            (b"x: usize, y: usize", b"x & y | 7 ^ x", (b"result == (x & y | 7 ^ x)",)),
            (b"x: u8, y: u8", b"x | y", (b"result <= x + y", b"result >= y")),
        ):
            head = b"fn f(%s) -> usize ensures %s" % (params, b", ".join(claims))
            with self.subTest(body=body):
                self.session.check(head + b" { return %s; }" % body)
                with self.assertRaisesRegex(Rejected, "postcondition"):
                    self.session.check(head + b" { return 77; }")
        wide = (
            b"fn f(x: usize, y: usize) -> usize requires %s ensures %s { return %s; }"
        )
        for need, claim, body, cause in (
            (b"y > 0", b"result == x / y, result <= x", b"x / y", "division"),
            (b"y > 0", b"result == x % y, result < y", b"x % y", "division"),
            (b"y < 64", b"result == x >> y", b"x >> y", "shift"),
            (b"y < 64", b"result == x << y", b"x << y", "shift"),
        ):
            with self.subTest(body=body):
                self.session.check(wide % (need, claim, body))
                with self.assertRaisesRegex(Rejected, cause):
                    self.session.check(wide % (b"y < 65", claim, body))
        space = example("space")
        self.session.check(space)
        for old, new in ((b"4294977024", b"4294977025"), (b"c > 32", b"c > 31")):
            self.assertIn(old, space)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, "postcond"):
                self.session.check(space.replace(old, new))
        with self.assertRaisesRegex(Rejected, "below 64"):
            self.session.check(b"fn f(x: usize) -> usize { return x >> 64; }")

    def test_quantified_invariants(self):
        source = b"""fn first(s: &[u8], x: u8) -> usize
    ensures result <= s.len(),
        forall j in 0..result: s[j] != x,
        result < s.len() ==> s[result] == x
{
    let mut i = 0;
    while i < s.len()
        invariant i <= s.len(), forall j in 0..i: s[j] != x
    {
        if s[i] == x { return i; }
        i = i + 1;
    }
    return i;
}"""
        self.session.check(source, interface=source[: source.index(b"\n{")] + b";")
        for old, new, cause in (
            (b"return i; }", b"return i + 1; }", "postcondition"),
            (b"s[i] == x", b"s[0] == x", "invariant"),
            (b"0..i: s[j] != x\n    {", b"0..i + 1: s[j] != x\n    {", "invariant"),
        ):
            self.assertIn(old, source)
            with self.subTest(new=new), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source.replace(old, new))

    def test_searches_in_a_window(self):
        head = (
            b"fn after(s: &[u8], at: usize, x: usize) -> usize "
            b"requires at <= s.len() ensures "
        )
        exact = head + b"result == s[at..].find(x) "
        loop = exact + (
            b"{ for i in at..s.len() { if s[i] == x { return i - at; } } "
            b"return s.len() - at; }"
        )
        search = exact + b"{ return s[at..].find(x); }"
        patch = (
            b"fn put(s: &mut [u8], at: usize, x: u8) -> usize requires at <= s.len() "
            b"ensures result == old(s[at..].find(x)) { let i = s[at..].find(x); "
            b"if i < s.len() - at { s[at + i] = 0; } return i; }"
        )
        for source in (
            search,
            loop,
            patch,
            head + b"result == at + s[at..].find(x) { return at + s[at..].find(x); }",
            head + b"at + result < s.len() ==> s[at + result] == x, "
            b"result <= s.len() { return s[at..].find(x); }",
            b"fn body(s: &[u8]) -> usize requires 4 <= s.len() "
            b"ensures result == s[4..].find(10) { return s[4..].find(10); }",
        ):
            with self.subTest(source=source):
                self.session.check(source)
        for source, cause in (
            (search.replace(b"result == s[at..]", b"result == s"), "postcondition"),
            (search.replace(b"requires at <= s.len() ", b""), "cannot prove range"),
            (loop.replace(b"return i - at", b"return i"), "postcondition"),
            (loop.replace(b"s[i] == x", b"s[i] == x && i > at"), "postcondition"),
            (loop.replace(b"in at..", b"in 0.."), ""),
            (patch.replace(b"old(s[at..].find(x))", b"s[at..].find(x)"), ""),
            (search.replace(b"return s[at..]", b"return s[0..at]"), "postcondition"),
        ):
            self.assertNotIn(source, (search, loop, patch))
            with (
                self.subTest(source=source),
                self.assertRaisesRegex(Rejected, cause),
            ):
                self.session.check(source)

    def test_search_between_offsets(self):
        head = (
            b"fn locate(s: &[u8], lo: usize, hi: usize, x: usize) -> usize "
            b"requires lo <= hi, hi <= s.len() ensures "
        )
        goal = b"result <= hi - lo, result == s[lo..hi].find(x) "
        search = head + goal + b"{ return s[lo..hi].find(x); }"
        for source in (
            search,
            head + goal + b"{ let row = s[lo..hi]; return row.find(x); }",
            head + b"result <= hi - lo { let a = s[lo..hi].find(x); "
            b"let b = s[lo..hi].find(9); if a < b { return a; } return b; }",
            head + b"result <= s.len() { return s[..s.find(x)].find(9); }",
            head + b"result <= s.len() { let i = s.find(x); return s[i..].find(0); }",
        ):
            with self.subTest(source=source):
                self.session.check(source)
        for old, new, cause in (
            (b"lo <= hi, ", b"", "cannot prove range"),
            (b", hi <= s.len()", b"", "cannot prove range"),
            (b"return s[lo..hi]", b"return s[..hi]", "postcondition"),
            (b"return s[lo..hi]", b"return s[lo..]", "postcondition"),
            (b"find(x);", b"find(0);", "postcondition"),
        ):
            self.assertIn(old, search)
            with self.subTest(change=old), self.assertRaisesRegex(Rejected, cause):
                self.session.check(search.replace(old, new))

    def test_search_bounds_and_mutation(self):
        for source in (
            b"""fn suffix(s: &[u8], x: usize) -> usize
            ensures result == s.len() - s.find(x)
            { let i = s.find(x); return s.len() - i; }""",
            b"""fn first(s: &[u8], x: usize) -> usize
            ensures result == s.find(x)
            { if s.len() == 0 { return 0; }
              if x > 255 { return s.len(); }
              return s.find(x); }""",
            b"""fn earlier(s: &[u8], k: usize) -> usize
            requires k < s.len() ensures result <= k
            { return s.find(s[k]); }""",
            b"""fn head(s: &[u8]) -> usize
            requires s.len() > 0 ensures result == 0
            { return s.find(s[0]); }""",
        ):
            with self.subTest(source=source):
                self.session.check(source)
        patch = example("replace_first")
        for invalid in (
            patch.replace(b"old(bytes.find(from))", b"bytes.find(from)"),
            patch.replace(b"bytes[pos] = to;", b"bytes[pos] = from;"),
            patch.replace(b"i != result ==> ", b""),
            patch.replace(b"pos < bytes.len()", b"pos <= bytes.len()"),
        ):
            with self.subTest(invalid=invalid):
                self.refuse(patch, invalid)

    def test_calls_from_loop_exits(self):
        def check(source):
            return self.session.check(
                example("common"),
                interface=declaration("common"),
                callers=[caller("equal"), source],
            )

        source = caller("field_is")
        loop = example("field_is/loop")
        declared = source.split(b"{")[0]
        written = (
            declared
            + b"""{
            let mut end = 0;
            while end < text.len() {
                if text[end] == delimiter { break; }
                end = end + 1;
            }
            return equal(text[0..end], key);
        }"""
        )
        short = check(source)
        self.assertEqual(short["Image"], check(written)["Image"])
        self.assertNotEqual(short["Image"], check(loop)["Image"])
        optional = (
            source.replace(b"delimiter: usize", b"delimiter: usize, whole: usize")
            .replace(
                b"ensures result",
                b"ensures whole != 0 ==> result == (text == key), whole == 0 ==> result",
            )
            .replace(b"{", b"{ if whole != 0 { return equal(text, key); }")
        )
        check(optional)
        check(source.split(b"ensures")[0] + b"{" + source.split(b"{")[1])
        for wrong in (
            loop.replace(b"text[0..i]", b"text"),
            loop.replace(b"text[i] == delimiter", b"text[i] == 42"),
            loop.replace(b"return equal(text, key);", b"return false;"),
            source.replace(b"], key);", b"], text);"),
            optional.replace(b"return equal(text, key)", b"return equal(text, text)"),
        ):
            with self.subTest(wrong=wrong), self.assertRaises(Rejected):
                check(wrong)

    def test_linked_proof_fields(self):
        exe = self.link(
            CORE / "tests/fields.c",
            "fields",
            {
                "next_line": {"interface": declaration("find_from")},
                "field_end": {"interface": declaration("find_from")},
                "token_is": {"interface": declaration("common")},
                "field_is": {"interface": declaration("common")},
                "parse_index": {"fold": example("parse_index/numeral")},
                "read_be32": {"fold": example("read_be32/word")},
                "field_index": {"interface": related(declaration("parse_index"))},
                "read_size": {"interface": related(declaration("read_be32"))},
                "operand": {"interface": related(declaration("parse_index"))},
                "refers_back": {"interface": related(declaration("parse_index"))},
            },
            sources={
                "index_leaf": related(caller("parse_index")),
                "size_leaf": related(caller("read_be32")),
            },
            relations=[example("parse_index/numeral"), example("read_be32/word")],
            calls={
                "field_index": ("index_leaf", ["field_index"]),
                "read_size": ("size_leaf", ["read_size"]),
                "operand": ("index_leaf", ["operand"]),
                "refers_back": ("index_leaf", ["operand", "refers_back"]),
                "next_line": ("find_from", ["next_line"]),
                "field_end": ("find_from", ["field_end"]),
                "token_is": ("common", ["equal", "token_is"]),
                "field_is": ("common", ["equal", "field_is"]),
            },
        )
        cases = [
            self.work / f"linked-{name}" / f"{role}.holproof"
            for name, role in (
                ("next_line", "candidate"),
                ("field_end", "caller1"),
                ("token_is", "assembly2"),
                ("field_is", "caller2"),
            )
        ]
        exercise(self, exe, cases)

    def test_checked_products(self):
        for source in (
            b"fn area(x: usize, y: usize) -> usize requires x <= 4294967295, y <= 4294967295 ensures result == x * y { return x * y; }",
            b"fn dot(a: u8, b: u8, c: u8, d: u8) -> usize ensures result <= 130050 { return a * b + c * d; }",
            b"fn offset(i: usize) -> usize requires i < 1024 ensures result == i * 3 + 1 { return 1 + i * 3; }",
            b"fn zero(i: usize) -> usize ensures result == 0 { return i * 0; }",
        ):
            with self.subTest(source=source):
                self.session.check(source)
        with self.assertRaisesRegex(Rejected, "cannot prove multiplication"):
            self.session.check(b"fn mul(x: usize, y: usize) -> usize { return x * y; }")
        src = b"fn scale(i: usize) -> usize requires i <= 1844674407370955161 { return i * 10; }"
        bundle = self.work / "scale"
        self.session.check(src, output=bundle)
        image = bytearray((bundle / "body.bin").read_bytes())
        for i in range(0, len(image), 4):
            (word,) = struct.unpack_from("<I", image, i)
            if word & 0xFFE0FC00 == 0x9B007C00:
                struct.pack_into("<I", image, i, word ^ 0x10000)
                break
        else:
            self.fail("missing product")
        with self.assertRaises(Rejected):
            self.session.check(src, image=image)
        with self.assertRaisesRegex(Rejected, "cannot prove multiplication"):
            self.session.check(src.replace(b"5161", b"5162"))

    def test_fold_policies(self):
        source = example("parse_index")
        relation = example("parse_index/numeral")
        bundle = self.work / "digits"
        result = self.session.check(source, fold=relation, output=bundle)
        self.assertEqual(result["Relation"], digest(relation))
        self.assertEqual((bundle / "relation.pel").read_bytes(), relation)
        self.assertEqual(
            self.session.receive(None, bundle, fold=relation)["Image"], result["Image"]
        )
        cases = (
            (source, relation.replace(b"initial 0", b"initial 1")),
            (source, relation.replace(b"empty 9223372036854775808", b"empty 0")),
            (source, relation.replace(b"invalid 9223372036854775808", b"invalid 0")),
            (source, relation.replace(b"next <=", b"next <")),
            (source, relation.replace(b"byte <= b'9'", b"byte <= b'8'")),
            (source.replace(b"c > b'7'", b"c > b'6'"), relation),
            (source.replace(b"* 10", b"* 9"), relation),
        )
        for changed, rule in cases:
            with self.subTest(source=changed, rule=rule), self.assertRaises(Rejected):
                self.session.check(changed, fold=rule)
            if rule != relation:
                with self.assertRaises(Rejected):
                    self.session.receive(None, bundle, fold=rule)
        warm = self.session.check(source, fold=relation)
        self.assertEqual(warm["Image"], result["Image"])
        self.assertEqual(warm["Hits"], warm["Files"])
        with self.assertRaisesRegex(Rejected, "cannot prove the fold transition"):
            self.session.check(source, fold=relation.replace(b"* 10", b"* 11"))
        with self.assertRaisesRegex(Rejected, "choose one"):
            self.session.check(source, prefix=relation, fold=relation)

    def test_fold_results(self):
        index = related(caller("parse_index"))
        images = set()
        for name, leaf, outer, body in (
            ("find", "parse_index", "field_index", caller("field_index")),
            ("loop", "parse_index", "field_index", example("field_index/loop")),
            ("size", "read_be32", "read_size", caller("read_size")),
            ("operand", "parse_index", "operand", caller("operand")),
        ):
            with self.subTest(name=name):
                source = related(caller(leaf))
                chosen = related(declaration(leaf))
                bundle = self.work / name
                options = dict(interface=chosen, callers=[related(body)])
                built = self.session.check(source, output=bundle, **options)
                images.add(built["Image"])
                received = self.session.receive(
                    None,
                    bundle,
                    interface=chosen,
                    callers=[related(declaration(outer))],
                )
                self.assertEqual(received["Image"], built["Image"])
                again = self.session.check(source, **options)
                self.assertEqual(again["Hits"], again["Files"])
        self.assertEqual(len(images), 4)
        bundle = self.work / "find"
        chosen = related(declaration("parse_index"))
        outer = related(declaration("field_index"))
        for wrong in (
            outer.replace(b"line[0..line.find(delimiter)]", b"line"),
            outer.replace(b"* 10", b"* 9"),
            outer.replace(b"numeral(line", b"word(line"),
            outer.replace(b"invalid 9223372036854775808", b"invalid 0"),
        ):
            self.assertNotEqual(wrong, outer)
            with self.subTest(outer=wrong), self.assertRaises(Rejected):
                self.session.receive(None, bundle, interface=chosen, callers=[wrong])
        for wrong in (
            chosen.replace(b"<= 9223372036854775807", b"< 9223372036854775807"),
            chosen.replace(b"numeral(s", b"word(s"),
        ):
            self.assertNotEqual(wrong, chosen)
            with self.subTest(leaf=wrong), self.assertRaises(Rejected):
                self.session.receive(None, bundle, interface=wrong, callers=[outer])
        with self.assertRaises(Rejected):
            self.session.receive(
                index.replace(b"value * 10", b"10 * value"),
                bundle,
                interface=chosen,
                callers=[outer],
            )

    def test_fold_calls(self):
        digits = related(caller("parse_index"))
        digit_law = related(declaration("parse_index"))
        words = related(caller("read_be32"))
        word_law = related(declaration("read_be32"))
        whole = b"fn whole(d: &[u8]) -> usize ensures numeral(d, result) "
        part = (
            b"fn part(d: &[u8], lo: usize, hi: usize) -> usize "
            b"requires lo <= hi, hi <= d.len() ensures word(d[lo..hi], result) "
        )
        size = caller("read_size")
        field = caller("field_index")
        returned = b"return read_be32(data[at..at + 4]);"
        early = b"{ if d.len() == 0 { return 9223372036854775808; } return parse_index(d); }"
        bound = b"{ let n = parse_index(d); return n; }"
        binding = b"let n = read_be32(data[at..at + 4]); return n;"
        token = (
            b"fn token(d: &[u8], at: usize, x: usize) -> usize requires at <= d.len() "
            b"ensures word(d[at..at + d[at..].find(x)], result) "
            b"{ return read_be32(d[at..at + d[at..].find(x)]); }"
        )
        operand = caller("operand")
        written = operand.split(b"{")[0] + (
            b"{ for i in at..line.len() { if line[i] == b' ' "
            b"{ return parse_index(line[at..i]); } } "
            b"return parse_index(line[at..]); }"
        )
        for source, law, text in (
            (words, word_law, token),
            (digits, digit_law, written),
            (digits, digit_law, whole + bound),
            (digits, digit_law, whole + early),
            (words, word_law, part + b"{ return read_be32(d[lo..hi]); }"),
            (words, word_law, part + b"{ let n = read_be32(d[lo..hi]); return n; }"),
            (words, word_law, size.replace(returned, binding)),
        ):
            with self.subTest(text=text):
                self.session.check(source, interface=law, callers=[related(text)])
        first = (
            b"fn first(d: &[u8]) -> usize ensures numeral(d[0..d.find(b' ')], result) "
            b"{ return field_index(d, b' '); }"
        )
        self.session.check(
            digits, interface=digit_law, callers=[related(field), related(first)]
        )
        second = (
            b"fn second(d: &[u8]) -> usize requires 3 <= d.len() "
            b"ensures numeral(d[3..3 + d[3..].find(b' ')], result) "
            b"{ return operand(d, 3); }"
        )
        self.session.check(
            digits, interface=digit_law, callers=[related(operand), related(second)]
        )
        with self.assertRaisesRegex(Rejected, "caller 2, line 1: cannot prove range"):
            self.session.check(
                digits,
                interface=digit_law,
                callers=[related(operand), related(second.replace(b"3 <=", b"2 <="))],
            )
        changed = bound.replace(b"return n", b"if n == 7 { return 8; } return n")
        entire = field.replace(
            b"parse_index(line[0..line.find(delimiter)])", b"parse_index(line)"
        )
        for source, law, text in (
            (digits, digit_law, whole + changed),
            (digits, digit_law, whole + early.replace(b"== 0", b"== 1")),
            (digits, digit_law, whole.replace(b"numeral", b"word") + bound),
            (digits, digit_law, entire),
            (digits, digit_law, written.replace(b"line[at..i]", b"line[0..i]")),
            (words, word_law, size.replace(b"32(data[at..at + 4])", b"32(data[0..4])")),
            (
                words,
                word_law,
                size.replace(b"32(data[at..at + 4])", b"32(data[at..at])"),
            ),
        ):
            with (
                self.subTest(text=text),
                self.assertRaisesRegex(Rejected, "cannot prove the declared result"),
            ):
                self.session.check(source, interface=law, callers=[related(text)])

    def test_named_values(self):
        digits = related(caller("parse_index"))
        law = related(declaration("parse_index"))
        operand = caller("operand")
        back = caller("refers_back")
        low = (
            b"fn low(d: &[u8], k: usize) -> bool "
            b"ensures let n = numeral(d), result == (n < k) "
        )
        bound = low + b"{ let v = parse_index(d); return v < k; }"
        again = (
            b"fn again(l: &[u8], at: usize, k: usize) -> bool requires at <= l.len() "
            b"ensures let m = numeral(l[at..at + l[at..].find(b' ')]), "
            b"result == (m < k) { return refers_back(l, at, k); }"
        )
        for texts in (
            [bound],
            [
                low + b"{ let v = parse_index(d); if v < k { return true; } "
                b"return false; }"
            ],
            [
                b"fn slot(d: &[u8]) -> usize ensures let n = numeral(d), "
                b"n < 1000 ==> result == n * 8 + 16, n >= 1000 ==> result == 0 "
                b"{ let v = parse_index(d); if v >= 1000 { return 0; } "
                b"return v * 8 + 16; }"
            ],
            [operand, back],
            [operand, back, again],
        ):
            with self.subTest(texts=texts):
                self.session.check(
                    digits, interface=law, callers=[related(t) for t in texts]
                )
        twice = (
            b"fn twice(l: &[u8], at: usize, k: usize) -> usize "
            b"requires at <= l.len() ensures result <= 1 "
            b"{ let b = refers_back(l, at, k); if b { return 1; } return 0; }"
        )
        for texts, cause in (
            ([bound.replace(b"v < k", b"v <= k")], "caller 1.*postcondition"),
            ([bound.replace(b"numeral", b"word")], "cannot prove the declared result"),
            ([low + b"{ let v = parse_index(d); return true; }"], "postcondition"),
            ([low + b"{ return true; }"], "must come from a call"),
            (
                [operand, back.replace(b"operand(line, at)", b"operand(line, 0)")],
                "caller 2, line 1: cannot prove the declared result",
            ),
            (
                [operand, back.replace(b"return n < step", b"return n <= step")],
                "caller 2.*postcondition",
            ),
            ([operand, back, twice], "'refers_back' binds a call itself"),
        ):
            with self.subTest(texts=texts), self.assertRaisesRegex(Rejected, cause):
                self.session.check(
                    digits, interface=law, callers=[related(t) for t in texts]
                )

    def test_register_convention_is_only_a_hint(self):
        law = related(declaration("parse_index"))
        names = ("operand", "refers_back")
        bundle = self.work / "convention"
        made = self.session.check(
            related(caller("parse_index")),
            interface=law,
            callers=[related(caller(name)) for name in names],
            output=bundle,
        )
        chosen = [related(declaration(name)) for name in names]

        def receive():
            return self.session.receive(None, bundle, interface=law, callers=chosen)

        hint = bundle / "saved1"
        self.assertEqual(hint.read_bytes(), b"16")
        self.assertFalse((bundle / "saved2").exists())
        self.assertEqual(receive()["Image"], made["Image"])
        (bundle / "saved2").write_bytes(b"16")
        self.assertEqual(receive()["Image"], made["Image"])
        hint.write_bytes(b"17")
        with self.assertRaisesRegex(Rejected, "invalid register convention"):
            receive()
        hint.write_bytes(b"18")
        with self.assertRaises(Rejected):
            receive()
        hint.unlink()
        with self.assertRaises(Rejected):
            receive()

    def test_fold_sources(self):
        source = related(caller("parse_index"))
        relation = example("parse_index/numeral")
        plain = self.session.check(source)
        policy = self.session.check(source, fold=relation)
        self.assertEqual(plain["Image"], policy["Image"])
        self.assertEqual(plain["Source"], policy["Source"])
        local = self.session.check(relation + caller("parse_index"))
        self.assertEqual(local["Source"], plain["Source"])
        self.assertEqual(local["Hits"], local["Files"])
        for wrong in (
            source.replace(b"> 9223372036854775807", b"> 9223372036854775808"),
            source.replace(b"value * 10 + (c", b"value * 9 + (c"),
        ):
            self.assertNotEqual(wrong, source)
            with (
                self.subTest(wrong=wrong),
                self.assertRaisesRegex(Rejected, "cannot prove the fold transition"),
            ):
                self.session.check(wrong)
        with self.assertRaisesRegex(Rejected, "does not establish the selected"):
            self.session.check(
                example("parse_index"), interface=related(declaration("parse_index"))
            )
        scan = b"fn scan(s: &[u8]) -> usize ensures word(s, result) { return 0; }"
        for text, cause in (
            (scan, "requires a loop"),
            (scan.replace(b"word(s,", b"word(s[0..0],"), "cover the whole input"),
            (scan.replace(b"word(s,", b"word(s.len(),"), "expected a byte slice"),
            (scan.replace(b"&[u8]", b"&mut [u8]"), "read-only"),
            (scan.replace(b"-> usize", b"-> u8"), "returns usize"),
            (scan.replace(b"result)", b"result), numeral(s, result)"), "at most one"),
            (scan.replace(b"word(", b"other("), "unknown fold 'other'"),
            (relation + scan, "duplicate fold"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(Rejected, cause):
                self.session.check(related(text))

    def test_fold_inputs(self):
        rule = example("read_be32/word")
        source = example("read_be32")
        for invalid, cause in (
            (rule.replace(b"byte: u8", b"value: u8"), "duplicate"),
            (rule.replace(b" + byte", b" + missing"), "unknown fold parameter"),
            (rule.replace(b"&&", b"||"), "conjunction"),
            (rule + b"fail", "unexpected input"),
        ):
            with self.subTest(rule=invalid), self.assertRaisesRegex(Rejected, cause):
                self.session.check(source, fold=invalid)
        sign = b"""fold score(v: usize, b: u8, w: usize)
            initial 7 empty 7 invalid 256 { w == v + b && w < 256 }"""
        score = b"""fn score(s: &[u8]) -> usize {
            let mut value = 7;
            for i in 0..s.len() {
                if value >= 256 || s[i] >= 256 - value { return 256; }
                value = value + s[i];
            }
            return value;
        }"""
        self.session.check(score, fold=sign)
        extra = score.replace(
            b"let mut value", b"let mut last = 0; let mut value"
        ).replace(b"value = value + s[i];", b"last = s[i]; value = value + last;")
        self.session.check(extra, fold=sign)
        reordered = extra.replace(
            b"let mut last = 0; let mut value = 7;", b"let mut value = 7; let mut last = 0;"
        )
        self.assertNotEqual(reordered, extra)
        self.session.check(reordered, fold=sign)

    def test_generated_scanners(self):
        for rule in (
            "end == start + 1",
            "end == start + s.read_u16_le(start)",
            "end == start + 8 + s.read_u64_le(start)",
            "end == start + 16 + s.read_u64_le(start) + s.read_u64_le(start + 8)",
            's.matches_at(start + 1, b"tag") && end == start + 4 + s[start]',
            '!s.matches_at(start, b"END") && end == start + 3',
            "s[start] == 1 && end == start + 2 + s[start + 1] || "
            "s[start] == 2 && end == start + 3 + s.read_u16_le(start + 1)",
        ):
            with self.subTest(rule=rule):
                relation = f"relation item(s: &[u8], start: usize, end: usize) {{ {rule} }}".encode()
                src = self.scan(relation)
                accepted = self.session.check(src, prefix=relation)
                self.assertEqual(accepted["Relation"], digest(relation))
                self.assertEqual(accepted["Files"], 12)

    def test_generated_scanner_refusals(self):
        rule = (EXAMPLES / "records/record.pel").read_bytes()
        scan = self.scan(rule)
        narrower = rule.replace(b"u32", b"u16")
        out = self.work / "length-field"
        good = self.session.check(scan, prefix=rule, output=out)
        with self.assertRaises(Rejected):
            self.session.receive(scan, out, prefix=narrower)
        for other, expected in (
            (scan.replace(b"u32", b"u16"), "consumes a valid segment"),
            (scan.replace(b"<= remaining", b"< remaining"), "ends a maximal prefix"),
        ):
            with self.subTest(source=other):
                self.assertNotEqual(scan, other)
                self.assertTrue(self.session.check(other)["OK"])
                with self.assertRaisesRegex(Rejected, expected):
                    self.session.check(other, prefix=rule)
        short = rule.replace(b"start + 4", b"start + 2")
        self.assertNotEqual(scan, self.scan(short))
        with self.assertRaisesRegex(Rejected, "consumes a valid segment"):
            self.session.check(scan, prefix=short)
        self.assertEqual(
            self.session.receive(scan, out, prefix=rule)["Image"], good["Image"]
        )

    def test_linked_writers(self):
        program = self.link(
            CORE / "tests/writers.c",
            "writers",
            {
                "write_header": {},
                "exchange_word": {},
                "patch_field": {},
                "record_size": {},
                "records": {"prefix": (EXAMPLES / "records/record.pel").read_bytes()},
                "try_encode": {"interface": declaration("encode_record")},
            },
            {"try_encode": ("encode_record", ["try_encode"])},
        )
        self.assertEqual(subprocess.check_output([program]), b"writers passed\n")

    def test_linked_readers(self):
        program = self.link(
            CORE / "tests/readers.c",
            "readers",
            {
                "header": {},
                "begin": {},
                "find_block": {},
                "record_size": {},
                "frames": {"prefix": (EXAMPLES / "frames/frame.pel").read_bytes()},
                "decimal": {"prefix": (EXAMPLES / "decimal/digit.pel").read_bytes()},
                "count": {},
                "words": {},
                "common": {"interface": declaration("common")},
                "transfer": {"interface": declaration("transfer")},
                "copy_bytes": {"interface": declaration("copy_bytes")},
                "fill": {"interface": declaration("fill")},
                "replace": {"interface": declaration("replace")},
                "equal": {"interface": declaration("common")},
                "copy_value": {"interface": declaration("copy_bytes")},
                "same_key": {"interface": declaration("common")},
                "read_value": {"interface": declaration("copy_bytes")},
            },
            {
                "equal": ("common", ["equal"]),
                "copy_value": ("copy_bytes", ["copy_if_fits", "copy_value"]),
                "same_key": ("common", ["equal", "same_key"]),
                "read_value": ("copy_bytes", ["read_value"]),
            },
        )
        traces = [
            self.work / ("linked-" + name) / "source.holproof"
            for name in ("words", "decimal", "frames")
        ]
        subprocess.run([program, *traces], check=True, timeout=300)
        out = self.work / "linked-equal"
        options = dict(interface=declaration("common"), callers=[declaration("equal")])
        with self.assertRaises(Rejected):
            self.session.receive(None, out, linked=(program, "common"), **options)
        data = bytearray(program.read_bytes())
        body = (out / "body.bin").read_bytes()
        starts = []
        pos = data.find(body)
        while pos >= 0:
            starts.append(pos)
            pos = data.find(body, pos + len(body))
        self.assertTrue(starts)
        for part, offset in (
            ("branch", 0),
            ("target", len((out / "front1.bin").read_bytes())),
        ):
            changed = self.work / ("changed-" + part)
            for start in starts:
                data[start + offset] ^= 1
            changed.write_bytes(data)
            with self.subTest(part=part), self.assertRaises(Rejected):
                self.session.receive(None, out, linked=(changed, "equal"), **options)
            for start in starts:
                data[start + offset] ^= 1

    def test_linked_log(self):
        chosen = files(EXAMPLES / "append")
        log = self.link(
            EXAMPLES / "append/host.c",
            "log",
            {
                "prefix": {},
                "advance": {},
                "append": chosen,
                "recover": {"prefix": (EXAMPLES / "recover/record.pel").read_bytes()},
            },
        )
        data = log.read_bytes()
        policy = chosen["policy"]
        out = self.work / "linked-append"
        subprocess.run([log], check=True, timeout=300)
        with self.assertRaisesRegex(Rejected, "symbol"):
            self.session.receive(
                example("append"), out, policy=policy, linked=(log, "other")
            )
        code = (out / "body.bin").read_bytes()
        self.assertEqual(data.count(code), 1)
        broken = self.work / "changed"
        broken.write_bytes(data.replace(code, bytes(len(code))))
        with self.assertRaisesRegex(Rejected, "linked bytes differ"):
            self.session.receive(
                example("append"), out, policy=policy, linked=(broken, "append")
            )

    def test_prefix_policies(self):
        for name, relation in (
            ("recover", "record"),
            ("frames", "frame"),
            ("decimal", "digit"),
        ):
            with self.subTest(source=name):
                source = example(name)
                spec = (EXAMPLES / name / (relation + ".pel")).read_bytes()
                out = self.work / ("contract-" + name)
                r = self.session.check(source, output=out, prefix=spec)
                self.assertEqual(r["Files"], 12)
                self.assertEqual(r["Relation"], digest(spec))
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Hits"], 12
                )
                (out / "relation.pel").write_bytes(b"ignored")
                (out / "policy.thy").write_bytes(b"ignored")
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Relation"],
                    digest(spec),
                )
                with self.assertRaisesRegex(Rejected, "choose a local policy"):
                    self.session.receive(source, out)
                changed = spec.replace(b"end ==", b"end !=")
                with self.assertRaises(Rejected):
                    self.session.receive(source, out, prefix=changed)
                with self.assertRaises(Rejected):
                    self.session.check(source, prefix=changed)
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Hits"], 12
                )

    def test_recovery_requires_an_exact_boundary(self):
        src = example("recover")
        spec = (EXAMPLES / "recover/record.pel").read_bytes()
        for wrong, refusal in (
            (src.replace(b"op > 1", b"op > 2"), "consumes a valid segment"),
            (
                src.replace(b"size > remaining", b"size >= remaining"),
                "ends a maximal prefix",
            ),
        ):
            with self.subTest(failure=refusal):
                self.assertTrue(self.session.check(wrong)["OK"])
                with self.assertRaisesRegex(Rejected, refusal):
                    self.session.check(wrong, prefix=spec)
                self.assertTrue(self.session.check(src, prefix=spec)["OK"])

    def test_progress_and_carried_state(self):
        recover = example("recover")
        count = example("count")
        for source, reason in (
            (recover.replace(b"return at;", b"continue;", 1), "progress"),
            (recover.replace(b"remaining < 3", b"remaining < 2"), "access"),
            (count.replace(b"hits + 1", b"hits + 2"), "addition"),
            (count.replace(b"result <=", b"result <"), "postcondition"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(Rejected, reason):
                self.session.check(source)

    def test_loop_invariants_and_parallel_updates(self):
        count = example("count")
        guarded = count.replace(b"if bytes[i]", b"if hits > i {return 0;} if bytes[i]")
        original = self.session.check(count)
        updated = self.session.check(guarded)
        self.assertEqual(original["Reference"], updated["Reference"])
        self.assertNotEqual(original["Candidate"], updated["Candidate"])
        stronger = guarded.replace(
            b"ensures", b"ensures bytes.len() > 0 && bytes[0] == target ==> result > 0,"
        )
        checked = self.session.check(stronger)
        self.assertEqual(updated["Image"], checked["Image"])
        self.assertNotEqual(updated["Reference"], checked["Reference"])
        with self.assertRaisesRegex(Rejected, "cannot prove postcondition"):
            self.session.check(stronger.replace(b"hits > i", b"hits >= i"))
        scalar = self.compiled(count, "compile-scalar")
        self.assertEqual(scalar, self.compiled(guarded, "compile-scalar"))
        self.session.check(count, image=scalar)
        self.session.check(guarded, image=scalar)
        wrong = count.replace(b"if bytes[i]", b"assert hits < i; if bytes[i]")
        self.assertEqual(scalar, self.compiled(wrong, "compile-scalar"))
        with self.assertRaisesRegex(Rejected, "cannot prove assertion"):
            self.session.check(wrong, image=scalar)
        self.session.check(b"""fn rotate(data:&[u8],x:usize,y:usize,z:usize)->usize{
            let mut a=x; let mut b=y; let mut c=z;
            for i in 0..data.len(){let saved=a; a=b; b=c; c=saved;}
            return a;
        }""")

    def test_nonzero_origins_and_loop_results(self):
        scan = b"""fn next(data:&[u8], start:usize)->usize
            requires start<=data.len()
            ensures result>=start, result<=data.len()
        {
            let mut at=start;
            while at<data.len() {
                let size=data[at]+1;
                if size>data.len()-at {return at;}
                at=at+size;
            }
            return at;
        }"""
        largest = b"""fn largest(data:&[u8], floor:u8)->u8 {
            let mut best=floor;
            for i in 0..data.len(){if data[i]>best{best=data[i];}}
            return best;
        }"""
        flag = b"""enum Flag {Clear, Set}
        fn status(data:&[u8])->Flag {
            let mut flag=Flag::Clear;
            for i in 0..data.len(){if data[i]==10{flag=Flag::Set;}}
            return flag;
        }"""
        for source in (scan, largest, flag):
            with self.subTest(source=source):
                self.assertTrue(self.session.check(source)["OK"])
        with self.assertRaisesRegex(Rejected, r"cannot prove byte \(best <= 255\)"):
            self.session.check(largest.replace(b"floor:u8", b"floor:usize"))
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(scan.replace(b"requires start<=data.len()", b""))

    def test_loop_ranges_include_the_seed_and_each_update(self):
        recent = b"""fn recent(s: &[u16], seed: u16) -> u16 {
            let mut v = seed;
            for i in 0..s.len() { if s[i] != 0 { v = s[i]; } }
            return v;
        }"""
        wide = recent.replace(b"seed: u16", b"seed: u32")
        bounded = wide.replace(b"-> u16", b"-> u16 requires seed < 65536")
        self.session.check(recent)
        self.session.check(bounded)
        for source in (
            wide,
            bounded.replace(b"< 65536", b"<= 65536"),
            recent.replace(b"v = s[i];", b"v = s[i] + 1;"),
        ):
            with self.subTest(source=source), self.assertRaisesRegex(
                Rejected, r"cannot prove narrowing \(v <= 65535\)"
            ):
                self.session.check(source)

    def test_small_programs(self):
        for src in (
            b"fn constant() -> usize { return 2; }",
            b"fn before(x: usize) -> usize requires x > 0 { return x - 1; }",
            b"fn min(x: usize, y: usize) -> usize { if x < y { return x; } return y; }",
        ):
            with self.subTest(source=src):
                self.assertTrue(self.session.check(src)["OK"])

    def test_obligation_invalidation(self):
        s = example("stage")
        current = self.session.check(s)
        same = self.session.check(s)
        self.assertEqual(same["Hits"], 10)
        self.assertEqual(same["Replayed"], 0)
        weaker = s.replace(b"assert staged[1] == key", b"assert staged[1] < 256")
        edit = self.session.check(weaker)
        self.assertEqual(edit["Reused"], [0, 1, 2, 3, 4, 5, 8])
        self.assertGreater(edit["Replayed"], 0)
        self.assertNotEqual(edit["Demands"], current["Demands"])
        self.assertEqual(edit["Candidate"], current["Candidate"])
        renamed = self.session.check(weaker.replace(b"saved", b"before"))
        self.assertEqual(renamed["Hits"], 10)
        self.assertNotEqual(edit["Input"], renamed["Input"])
        change = s.replace(b"page.len() >= 2", b"page.len() >= 3")
        changed = self.session.check(change)
        self.assertEqual(changed["Reused"], list(range(5)))
        self.assertEqual(changed["Image"], current["Image"])
        self.assertNotEqual(changed["Reference"], current["Reference"])

    def test_edits_are_isolated(self):
        src = example("prefix")
        changes = [
            src.replace(b"return 2;", f"return {i};".encode(), 1) for i in range(8, 15)
        ]
        with ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(self.session.check, changes))
        self.assertEqual([r["Input"] for r in results], list(map(digest, changes)))
        self.assertEqual(len({r["Image"] for r in results}), len(changes))

    def test_client_requirements(self):
        chosen = files(EXAMPLES / "append")
        source = example("append")
        out = self.work / "append"
        valid = self.session.check(source, output=out, **chosen)
        self.assertEqual(valid["Files"], 12)
        for mutation, failed in [
            (
                source.replace(b"return Action::Trim;", b"return Action::Write;", 1),
                "step_order",
            ),
            (source.replace(b"total > 0", b"total > 1"), "all_inputs"),
        ]:
            alone = self.session.check(mutation)
            self.assertEqual(alone["Files"], 10)
            if failed == "all_inputs":
                self.assertEqual(alone["Image"], valid["Image"])
            with self.assertRaisesRegex(Rejected, failed):
                self.session.check(mutation, **chosen)
            self.assertEqual(self.session.check(source, **chosen)["Hits"], 12)
        with self.assertRaisesRegex(Rejected, "expected policy"):
            self.session.check(
                source,
                policy=chosen["policy"],
                proof=b"theorem applies: guaranteed body\nproof apply delivered qed\n",
            )
        with self.assertRaisesRegex(Rejected, "choose a local policy"):
            self.session.receive(source, out)
        with self.assertRaises(Rejected):
            self.session.receive(
                source, out, policy=chosen["policy"].replace(b"r 0 < 5", b"r 0 < 9")
            )
        with self.assertRaises(Rejected):
            self.session.check(source, policy=chosen["policy"])
        for file in (
            "input.pel",
            "reference.thy",
            "client.thy",
            "request.json",
            "receipt.json",
            "demands.holproof",
            "policy.holproof",
            "arm.holproof",
        ):
            (out / file).write_text("The sender does not select this input.")
        with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py") as other:
            r = other.receive(source, out, policy=chosen["policy"])
            self.assertEqual(r["Replayed"], r["Steps"])
            self.assertEqual(r["Image"], valid["Image"])
            self.assertTrue(r["Python"])

    def test_received_proofs(self):
        src = example("exchange")
        out = self.work / "sent"
        self.session.check(src, output=out)
        original = self.session.receive(src, out)
        self.assertEqual(original["Hits"], 10)
        cold = json.loads(
            subprocess.check_output([BIN / "pel-receive", out / "request.json"])
        )
        self.assertTrue(cold["OK"])
        self.assertEqual(cold["Hits"], 0)
        self.assertEqual(cold["Delivery"], original["Delivery"])
        with self.assertRaises(FileExistsError):
            self.session.check(src, output=out)
        with self.assertRaises(Rejected):
            self.session.receive(
                src.replace(b"page.len() >= 1", b"page.len() >= 2"), out
            )
        with self.assertRaises(Rejected):
            self.session.receive(src, out, image=bytes(original["Bytes"]))
        for role in (
            "source.holproof",
            "candidate.holproof",
            "delivery.holproof",
            "body.bin",
        ):
            with self.subTest(role=role):
                path = out / role
                before = path.read_bytes()
                path.write_bytes(before[: len(before) // 2])
                with self.assertRaises(Rejected):
                    self.session.receive(src, out)
                path.write_bytes(before)
                self.assertEqual(self.session.receive(src, out)["Hits"], 10)
        (out / "delivery.holproof").write_bytes(
            (out / "candidate.holproof").read_bytes()
        )
        with self.assertRaises(Rejected):
            self.session.receive(src, out)

    def test_model_cache_identity(self):
        inputs = verify.theory_files(ROOT / "prover/theories", verify.MODEL)
        names = [(name, [verify.digest(text) for text in texts]) for name, texts in inputs]
        pins = verify.expected_model(names)
        self.assertEqual(tuple(pins), tuple(verify.MODEL))
        self.assertIsNone(verify.expected_model(names[1:]))
        before = names[0]
        names[0] = before[0], [verify.digest(b"changed")]
        self.assertIsNone(verify.expected_model(names))
        names[0] = before
        with mock.patch.object(verify, "HERE", self.work):
            path = self.work / "proof/model.json"
            path.parent.mkdir()
            self.assertIsNone(verify.expected_model(names))
            for bad in ("{", "[]", "{}", json.dumps({before[0]: {"key": pins[before[0]]["key"]}})):
                path.write_text(bad)
                self.assertIsNone(verify.expected_model(names))

    def test_stored_model_publication(self):
        program = self.work / "pel-prover"
        program.write_bytes(b"worker")
        (self.work / "arm.thy").write_bytes(b"theory")
        path = self.work / "arm.holproof"
        path.write_bytes(b"proof")
        proof = verify.Proof(path, verify.stamp(path), "key")
        proof.library.write_bytes(b"library")
        shelf = self.work / "model"
        reached, finish = threading.Event(), threading.Event()

        def slow(*args):
            reached.set()
            self.assertTrue(finish.wait(10))
            return proof, False

        pins = {"arm": {"key": proof.key, ".lib": verify.stamp(proof.library), ".holproof": proof.sha}}

        def start(build=None):
            prover = mock.Mock(store=self.work)
            prover.worker.program = program
            prover.build.side_effect = build
            prover.build.return_value = proof, False
            (result,) = verify.basis(prover, self.work, ("arm",))
            self.assertEqual(result.sha, proof.sha)
            return prover.build.called

        with (
            mock.patch.dict(os.environ, PEL_MODEL="1"),
            mock.patch.object(verify, "expected_model", return_value=pins),
            ThreadPoolExecutor(1) as pool,
        ):
            delayed = pool.submit(start, slow)
            try:
                self.assertTrue(reached.wait(10))
                self.assertTrue(start())
                (place,) = shelf.iterdir()
                index = place / "index.json"
                with index.open() as winner:
                    finish.set()
                    self.assertTrue(delayed.result(timeout=10))
                    self.assertTrue(os.path.samestat(os.fstat(winner.fileno()), index.stat()))
            finally:
                finish.set()
            with mock.patch.object(os, "utime", side_effect=PermissionError):
                self.assertFalse(start())
            (snapshot,) = verify.borrow(mock.Mock(store=self.work), place, pins)
            for original in (snapshot.path, snapshot.library):
                stored = place / original.name
                before = original.read_bytes()
                self.assertFalse(stored.samefile(original))
                stored.write_bytes(b"changed")
                self.assertEqual(original.read_bytes(), before)
                self.assertTrue(start())
                self.assertFalse(start())
            index.unlink()
            rename = Path.rename
            failed = False

            def fail(path, target):
                nonlocal failed
                if target == place and not failed:
                    failed = True
                    raise OSError("publication failed")
                return rename(path, target)

            with mock.patch.object(Path, "rename", fail):
                self.assertTrue(start())
            self.assertTrue(failed)
            with mock.patch.dict(os.environ, PEL_MODEL="0"):
                with self.assertRaisesRegex(RuntimeError, "cannot read the stored model"):
                    start()
            self.assertTrue(start())
            self.assertFalse(start())
            with tempfile.TemporaryDirectory(dir=shelf) as name:
                staging = Path(name) / "model"
                staging.mkdir()
                os.utime(name, (0, 0))
                for i in range(6):
                    program.write_bytes(bytes([i]))
                    self.assertTrue(start())
                self.assertTrue(staging.is_dir())
            self.assertEqual(len(list(shelf.iterdir())), 4)
            self.assertFalse(start())

    def test_stored_model(self):
        source = example("line_end")
        tools, theories = self.work / "tools", self.work / "theories"
        shutil.copytree(ROOT / "prover/theories", theories)
        tools.mkdir()
        for name in ("pel-core", "pel-prover", "pel-receive"):
            shutil.copy2(BIN / name, tools)

        def run(PEL_MODEL="1"):
            with (
                unittest.mock.patch.dict(os.environ, PEL_MODEL=PEL_MODEL),
                Session(tools, theories) as session,
            ):
                return session.check(source)["Model"]

        def places():
            return {p.name for p in (tools / "model").glob("*")}

        right = run(PEL_MODEL="0")
        self.assertEqual(places(), set())
        self.assertEqual(run(), right)
        (honest,) = places()
        self.assertEqual(run(), right)
        self.assertEqual(run(PEL_MODEL="0"), right)

        file = theories / "decoding.thy"
        kept = file.read_text()
        file.write_text(kept + "\ndefine unasked (n:num) = n;\n")
        other = run()
        self.assertNotEqual(other, right)
        file.write_text(kept)
        (forged,) = places() - {honest}
        shutil.rmtree(tools / "model" / honest)
        (tools / "model" / forged).rename(tools / "model" / honest)
        with self.assertRaisesRegex(RuntimeError, "decoding differs"):
            run(PEL_MODEL="0")
        self.assertEqual(run(), right)
        self.assertEqual(run(PEL_MODEL="0"), right)

        shutil.rmtree(tools / "model")
        self.assertEqual(run(), right)
        damaged = tools / "model" / honest / "base.holproof"
        damaged.write_bytes(damaged.read_bytes()[:-1])
        with self.assertRaisesRegex(RuntimeError, "base differs"):
            run(PEL_MODEL="0")
        self.assertEqual(run(), right)
        self.assertEqual(run(PEL_MODEL="0"), right)

    def replay_pieces(self, out, count=None):
        pieces = sorted(path.stem for path in out.glob("piece*.holproof"))
        roles = ("base", "arm", "machine", "decoding", "bridge")
        roles += ("reference", "demands", "source")
        names = (*roles, *pieces, "candidate", "delivery")
        files = [out / (name + ".holproof") for name in names]
        rows = [arg for path in files for arg in (path, digest(path.read_bytes()))]
        image = out / "body.bin"
        command = [sys.executable, "-IB", CORE / "check/replay.py"]
        command += [ROOT / "hol/check.py", image, digest(image.read_bytes())]
        command += ["--pieces", str(len(pieces) if count is None else count)]
        return subprocess.run([*command, *rows], capture_output=True, text=True)

    def test_parts_are_read_while_others_are_made(self):
        source, seen = example("cover"), []
        with Session(BIN, ROOT / "prover/theories", apart=True) as session:
            prepare = session.receiver.prepare

            def watched(proofs):
                reply = prepare(proofs)
                seen.append((sum(p.piece for p in proofs), reply[0]["Replayed"]))
                return reply

            session.receiver.prepare = watched
            self.assertTrue(session.check(source)["OK"])
            self.assertEqual(max(seen)[0], 5)
            self.assertGreater(sum(steps for n, steps in seen if n), 0)

        part = functools.partial(verify.Proof, Path("x"), "", piece=True)
        known, old, new = [verify.Proof(Path("k"), "", "k")], part("old"), part("new")

        def done(proof=None, error=None):
            job = Future()
            job.set_exception(error) if error else job.set_result((proof, False))
            return job

        for last, expected in (
            (done(new), (*known, new, new)),
            (done(error=Rejected("no")), (*known, new)),
        ):
            worker = mock.Mock(last=None)
            waiting = queue.SimpleQueue()
            for item in ([done(old)], [done(new), last], None):
                waiting.put(item)
            with ThreadPoolExecutor(1) as pool, verify.Replay(pool, worker) as replay:
                replay.start(known)
                replay.follow(known, waiting)
                prefixes = [prefix for prefix, _ in replay.pending]
                self.assertEqual(prefixes, [tuple(known), expected])

    def test_proof_in_pieces(self):
        source = example("cover")
        plain = self.session.check(source)
        checker = ROOT / "hol/check.py"
        out = self.work / "pieces"
        with Session(BIN, ROOT / "prover/theories", checker, apart=True) as session:
            made = session.check(source, output=out)
            files = sorted(out.glob("piece*.holproof"))
            self.assertEqual(len(files), 5)
            self.assertEqual(made["Files"], plain["Files"] + 5)
            for key in ("Image", "Reference", "Demands", "Delivery"):
                self.assertEqual(made[key], plain[key])
            self.assertEqual(len(session.receive(source, out)["Pieces"]), 5)
            wrong = b"if one == 1 { return 0; }"
            with self.assertRaisesRegex(Rejected, "line .*cannot prove postcondition"):
                session.check(source.replace(b"if one == 1 { return 1; }", wrong))
        head = source[source.index(b"fn cover(") :]
        api = head[: head.index(b"stack")] + b" stack 32768 ensures result <= 1;"
        with Session(BIN, ROOT / "prover/theories", apart=True) as session:
            made = session.check(source, interface=api)
            self.assertEqual(made["Files"], plain["Files"] + 7)
        whole = [path.read_bytes() for path in files]
        cases = {
            "exchanged": [whole[1], whole[0], *whole[2:]],
            "missing": whole[:-1],
            "cut": [*whole[:2], whole[2][: len(whole[2]) // 2], *whole[3:]],
            "repeated": [*whole, whole[-1]],
        }
        for case, texts in cases.items():
            for path in out.glob("piece*.holproof"):
                path.unlink()
            for i, text in enumerate(texts):
                (out / f"piece{i:02}.holproof").write_bytes(text)
            with self.subTest(case=case), self.assertRaises(Rejected):
                self.session.receive(source, out)
        for path, text in zip(files, whole, strict=True):
            path.write_bytes(text)
        forged = out / "piece05.holproof"
        self.assertTrue(forged.exists())
        head = "pel-hol-4\nbegin\nta bool\nta fun 0 0\nta fun 0 1\nc T 0\n"
        constant = head + "define {} 0\nend\n"
        lemma = head + "c = 2\na 1 0\na 2 0\nREFL 0\nlemma {} 0 3\nend\n"
        for text, name, clash in (
            (constant, "harmless", None),
            (constant, "possible", "possible is defined in two files"),
            (constant, "offered", "offered is defined in two files"),
            (lemma, "harmless", None),
            (lemma, "possible_def", "possible_def is proved in two files"),
            (lemma, "source_valid", "source_valid is proved in two files"),
        ):
            forged.write_text(text.format(name))
            tried = self.replay_pieces(out)
            with self.subTest(name=name, text=text):
                if clash is None:
                    self.assertEqual(tried.returncode, 0)
                    self.assertTrue(self.session.receive(source, out)["OK"])
                    continue
                self.assertEqual(tried.returncode, 1)
                self.assertIn(clash, tried.stderr)
                with self.assertRaisesRegex(Rejected, clash):
                    self.session.receive(source, out)
        forged.unlink()
        self.assertTrue(self.session.receive(source, out)["OK"])

        request = json.loads((out / "request.json").read_text())
        rows = [*request["Model"], *request["Pieces"], request["Image"]]
        rows += [v for v in request.values() if isinstance(v, dict)]
        for row in rows:
            row["Path"] = str(out / Path(row["Path"]).name)
        ask = self.session.receiver.request
        self.assertTrue(ask(request)["OK"])
        pieces = request.pop("Pieces")
        self.assertFalse(ask(request)["OK"])
        plainly = [{k: v for k, v in p.items() if k != "Piece"} for p in pieces]
        self.assertTrue(ask({**request, "Pieces": plainly})["OK"])
        marked = {**request["Candidate"], "Piece": True}
        self.assertFalse(ask({**request, "Pieces": pieces, "Candidate": marked})["OK"])
        self.assertFalse(ask({**request, "Pieces": [*pieces, marked]})["OK"])

        for count, code in ((5, 0), (4, 1), (6, 1), (0, 1)):
            with self.subTest(count=count):
                self.assertEqual(self.replay_pieces(out, count).returncode, code)

    def test_system_proof_in_pieces(self):
        path = EXAMPLES / "json_check.pel"
        checker = ROOT / "hol/check.py"
        with Session(BIN, ROOT / "prover/theories", checker, apart=True) as session:
            for kernel in ("linux", "macos"):
                used = imports(path, kernel)
                source = self.session.choose(path.read_bytes(), "json_check", used)
                out = self.work / f"parts-{kernel}"
                made = session.check(source, output=out)
                self.assertTrue(made["OK"] and made["Python"])
                files = sorted(out.glob("piece*.holproof"))
                self.assertGreater(len(files), 5)
                self.assertTrue(self.session.receive(source, out)["OK"])
                files[1].unlink()
                with self.assertRaises(Rejected):
                    self.session.receive(source, out)

    def test_a_longer_function_changes_no_other_proof(self):
        source = example("tape")
        start = source.index(b"fn number(")
        at = source.index(b"{\n", source.index(b"ensures", start)) + 2
        longer = source[:at] + b"    if from > s.len() { return 0; }\n" + source[at:]
        texts = []
        with Session(BIN, ROOT / "prover/theories", apart=True) as session:
            for name, text in (("before", source), ("after", longer)):
                out = self.work / name
                self.assertTrue(session.check(text, output=out)["OK"])
                files = sorted(out.glob("piece*.holproof"))
                texts.append([path.read_bytes() for path in files])
                texts[-1].append((out / "body.bin").read_bytes())
        before, after = texts
        self.assertEqual(len(before), len(after))
        self.assertLess(len(before[-1]), len(after[-1]))
        pairs = zip(before[:-1], after[:-1], strict=True)
        self.assertEqual(sum(a != b for a, b in pairs), 1)

    def test_interface_uses_only_a_local_declaration(self):
        src = example("common")
        api = declaration("common")
        out = self.work / "public"
        report = self.session.check(src, output=out, compact=True, interface=api)
        roles = ("reference", "demands", "source", "candidate", "delivery", "client")
        self.assertEqual(
            {f.name for f in out.iterdir()},
            {"body.bin", "contract.peli", *(k + ".holproof" for k in roles)},
        )
        saved = out / "contract.peli"
        self.assertEqual(saved.read_bytes(), api)
        with self.assertRaisesRegex(Rejected, "local source or contract"):
            self.session.receive(None, out)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api, policy=b"")
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=src)
        wrong = api.replace(b"a[i] == b[i]", b"a[i] != b[i]")
        saved.write_bytes(wrong)
        with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py") as other:
            cold = other.receive(None, out, interface=api)
        self.assertEqual(cold["Hits"], 0)
        self.assertEqual(cold["Interface"], digest(api))
        self.assertIsNone(cold["Input"])
        self.assertTrue(cold["Python"])
        for key in ["Image", "Policy", "Client", "Steps"]:
            self.assertEqual(report[key], cold[key])
        (out / "input.pel").write_bytes(b"ignored")
        (out / "policy.holproof").write_bytes(b"ignored")
        for name in ("reference", "demands", "client"):
            file = out / (name + ".holproof")
            original = file.read_bytes()
            file.write_bytes(original[:-40])
            with self.subTest(role=name), self.assertRaises(Rejected):
                self.session.receive(None, out, interface=api)
            file.write_bytes(original)
            self.assertEqual(self.session.receive(None, out, interface=api)["Hits"], 12)
        saved.write_bytes(api)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=wrong)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api, image=bytes(report["Bytes"]))
        saved.unlink()
        same = self.session.receive(
            None, out, interface=api.replace(b"common", b"prefix")
        )
        self.assertEqual(same["Policy"], cold["Policy"])
        self.assertNotEqual(same["Interface"], cold["Interface"])

    def common_implementations(self):
        src = example("common")
        reversed_args = src.replace(
            b"left: &[u8], right: &[u8]", b"right: &[u8], left: &[u8]"
        )
        return src, reversed_args

    def test_a_changed_loop_can_keep_its_reference(self):
        src = example("common")
        api = declaration("common")
        swapped = (
            src.replace(b"0..left.len()", b"0..right.len()")
            .replace(b"i >= right.len()", b"i >= left.len()")
            .replace(b"return left.len();", b"return right.len();")
        )
        out = self.work / "left"
        alt = self.work / "right"
        one = self.session.check(src, interface=api, output=out, compact=True)
        two = self.session.check(swapped, interface=api, output=alt, compact=True)
        roles = verify.MODEL + verify.ROLES
        reused = {roles[i] for i in two["Reused"]}
        self.assertEqual(one["Reference"], two["Reference"])
        self.assertIn("Reference", reused)
        self.assertNotEqual(one["Candidate"], two["Candidate"])
        self.assertNotIn("Candidate", reused)
        self.assertNotEqual(one["Image"], two["Image"])
        self.assertNotIn("Delivery", reused)
        with self.assertRaisesRegex(Rejected, "differ from the proved image"):
            self.session.receive(
                None, out, interface=api, image=(alt / "body.bin").read_bytes()
            )

    def test_interface_is_shared_across_implementations(self):
        src, swapped = self.common_implementations()
        api = declaration("common")
        one = self.session.check(src, interface=api)
        two = self.session.check(swapped, interface=api)
        self.assertNotEqual(one["Reference"], two["Reference"])
        self.assertNotEqual(one["Image"], two["Image"])
        self.assertEqual(one["Policy"], two["Policy"])
        self.assertIn(10, two["Reused"])
        restricted = src.replace(b"ensures", b"requires left.len() > 0 ensures")
        self.assertEqual(one["Image"], self.session.check(restricted)["Image"])
        weaker = b"fn common(a:&[u8],b:&[u8])->usize ensures result<=a.len();"
        kept = self.session.check(src, interface=weaker)
        self.assertEqual(one["Image"], kept["Image"])
        self.assertNotEqual(one["Policy"], kept["Policy"])
        for source, claim in (
            (restricted, api),
            (src, api.replace(b"result <= a.len()", b"result == 0")),
            (src, api.replace(b"!= b[result]", b"== b[result]")),
            (src, api.replace(b"-> usize", b"-> u8")),
            (src, api.replace(b"ensures", b"requires a.len()==1,a.len()==2 ensures")),
            (src, api.replace(b"ensures", b"requires a[0]==0 ensures")),
        ):
            with self.subTest(claim=claim), self.assertRaises(Rejected):
                self.session.check(source, interface=claim)

    def test_preparation_cannot_approve_a_request(self):
        out = self.work / "queued"
        original = self.session.check(example("prefix"), output=out)
        request = json.loads((out / "request.json").read_bytes())
        proofs = [
            *request["Model"],
            *(request[key] for key in ("Reference", "Demands", "Source", "Candidate")),
        ]
        for obj in [*proofs, request["Image"], request["Delivery"]]:
            obj["Path"] = str(out / obj["Path"])
        worker = Worker(BIN / "pel-receive", "--serve")
        self.addCleanup(worker.close)

        def prepare(files):
            reply = worker.request(files, b"prepare ")
            self.assertFalse(reply["OK"])
            return reply

        for invalid in (proofs[:4], proofs + [request["Delivery"]], request):
            self.assertIn("Error", prepare(invalid))
        first = prepare(proofs[:6])
        self.assertTrue(first["Prepared"])
        self.assertEqual(first["Hits"], 0)
        self.assertIn("Error", prepare([*proofs[:-1], request["Source"]]))
        full = prepare(proofs)
        self.assertTrue(full["Prepared"])
        self.assertEqual(full["Files"], 9)
        self.assertIn("Error", worker.request(dict(request, Prepared=True)))
        self.assertIn("Error", worker.request(dict(request, Source=proofs[8])))
        self.assertIn("Error", worker.request(dict(request, Delivery=proofs[7])))
        image = out / "other.bin"
        image.write_bytes(bytes(original["Bytes"]))
        changed = {"Path": str(image), "SHA256": digest(image.read_bytes())}
        with self.assertRaisesRegex(Rejected, "differ from the proved image"):
            worker.receive(dict(request, Image=changed))
        valid = worker.receive(request)
        self.assertEqual(valid["Image"], original["Image"])
        self.assertEqual(valid["Steps"], original["Steps"])
        self.assertEqual(valid["Hits"], 10)

    def test_interleaved_revisions_recheck_changed_dependencies(self):
        def prefix(source):
            receiver = self.session.receiver
            with mock.patch.object(receiver, "receive", wraps=receiver.receive) as sent:
                self.assertTrue(self.session.check(source)["OK"])
            request = sent.call_args.args[0]
            return [*request["Model"], *(request[k] for k in ("Reference", "Demands", "Source", "Candidate"))]

        scan = example("find_byte").replace(b", target: usize", b"")
        first = prefix(scan.replace(b"target", b"17"))
        other = prefix(b"fn same(x: usize) -> usize ensures result == x { return x; }")
        edited = prefix(scan.replace(b"target", b"19"))
        self.assertNotEqual(first[-1]["SHA256"], edited[-1]["SHA256"])

        def replay(interleave):
            with contextlib.closing(Worker(BIN / "pel-receive", "--revisions")) as worker:
                def prepare(files):
                    reply = worker.request(files, b"prepare ")
                    self.assertFalse(reply["OK"])
                    return reply

                self.assertTrue(prepare(first)["Prepared"])
                if interleave:
                    self.assertTrue(prepare(other)["Prepared"])
                    self.assertIn("Error", prepare([*edited[:-1], first[-1]]))
                result = prepare(edited)
                self.assertTrue(result["Prepared"])
                return result.get("ReusedSteps", 0), result.get("ReusedObligations", 0), result["Steps"]

        consecutive = replay(False)
        self.assertGreater(consecutive[0], 0)
        self.assertEqual(replay(True), consecutive)

    def test_compiler_snapshots_follow_direct_inputs(self):
        api = declaration("copy_bytes")
        main = bytearray(caller("copy_value"))
        child = caller("copy_if_fits")
        out = self.work / "snapshots"
        with Session(BIN, ROOT / "prover/theories") as s:

            def check(dep=child, **kw):
                return s.check(
                    example("copy_bytes"), interface=api, callers=[dep, main], **kw
                )

            first = check(output=out)
            self.assertEqual(first["Hits"], 0)
            self.assertEqual(first["Replayed"], first["Steps"])
            self.assertGreater(first["EarlyReplayMs"], 0)
            self.assertEqual((first["CompilerJobs"], first["CompilerHits"]), (4, 0))
            self.assertNotIn(b"return", (out / "interface1.peli").read_bytes())
            (out / "body.bin").write_bytes(b"changed")
            (out / "caller1.thy").write_bytes(b"changed")
            second = check()
            self.assertEqual(first["Image"], second["Image"])
            self.assertEqual(second["CompilerHits"], 4)
            self.assertEqual(second["Hits"], 18)
            self.assertEqual(second["EarlyReplayMs"], 0)
            self.assertEqual(second["Replayed"], 0)
            alternative = child.replace(
                b"to.len() < from.len()", b"from.len() > to.len()"
            )
            variant = check(alternative)
            self.assertNotEqual(variant["CallerInputs"], first["CallerInputs"])
            self.assertEqual(variant["CompilerHits"], 3)
            self.assertIn(16, variant["Reused"])
            main[:] = main.replace(b"255", b"254")
            changed = check()
            self.assertNotEqual(changed["Image"], first["Image"])
            self.assertEqual(changed["CompilerHits"], 3)
            self.assertEqual(changed["Reused"], list(range(15)))
            with self.assertRaisesRegex(Rejected, "caller 2"):
                check(
                    child.replace(
                        b"from.len() <= to.len() ==> result == from.len(),", b""
                    )
                )
            main[:] = main.replace(b"return 0", b"return 1")
            with self.assertRaisesRegex(Rejected, "caller 2"):
                check()
            main[:] = caller("copy_value")
            self.assertEqual(check()["Image"], first["Image"])

    def test_split_proofs_require_their_named_providers(self):
        source = example("parse_index")
        wrong = related(declaration("parse_index"))
        cache = self.work / "cache"
        tools = BIN, ROOT / "prover/theories"
        with Session(*tools, cache=cache, apart=True) as split:
            expected = split.check(source)
        with Session(*tools, cache=cache) as whole:
            with self.assertRaisesRegex(Rejected, "does not establish the selected"):
                whole.check(source, interface=wrong)
            self.assertGreater(whole.candidate.reused, 0)
            self.assertLess(whole.candidate.reused, whole.candidate.asked)
            receipt = whole.check(source)
            self.assertFalse(whole.candidate.again)
            self.assertEqual(receipt["Image"], expected["Image"])
        with Session(*tools, cache=cache) as fresh:
            warm = fresh.check(source)
            self.assertEqual(warm["Image"], expected["Image"])
            self.assertGreater(warm["Units"], 0)
            self.assertEqual(warm["ReusedUnits"], warm["Units"])
            self.assertEqual(warm["Replayed"], warm["Steps"])

    def test_remembered_proofs_cannot_prove_false_claims(self):
        mark = b"pelstore"

        def entries(path):
            data, at, out = path.read_bytes(), 0, []
            while at < len(data):
                self.assertEqual(data[at : at + 8], mark)
                size = int.from_bytes(data[at + 24 : at + 28], "little")
                out.append((data[at + 8 : at + 24], data[at + 28 : at + 28 + size]))
                at += 36 + size
            return out

        def bare(path, data):
            path.with_name(f"{path.name}.keys").unlink(missing_ok=True)
            path.write_bytes(data)

        def write(path, records):
            data = b""
            for key, body in records:
                total = quick(quick(0, key), body).to_bytes(8, "little")
                data += mark + key + len(body).to_bytes(4, "little") + body + total
            bare(path, data)

        base = self.session.base[0]
        with tempfile.TemporaryDirectory(dir=self.work) as name:
            folder = Path(name)
            store = folder / "units.000000000000"
            claim = "theorem claim: (probe <= 0) = T proof simp qed\n"
            other = "theorem other: (probe <= 1) = T proof simp qed\n"

            def prove(value, text):
                (folder / "claim.thy").write_text(
                    f"define probe = {value};\ntheorem fact [simp]: probe <= {value} "
                    f"proof simp [probe_def] qed\n{text}"
                )
                out = folder / "claim.holproof"
                command = [BIN / "pel-prover", "--use", base.library, "--compact"]
                command += ["--units", folder, folder / "claim.thy", "--save"]
                command += [folder / "claim.lib", "--export", out, text.split()[1][:-1]]
                done = subprocess.run(command, capture_output=True, text=True)
                return done.returncode == 0, done.stdout + done.stderr

            def accepted():
                files = [base.path, folder / "claim.holproof"]
                command = [sys.executable, "-IB", ROOT / "hol/check.py", *files]
                done = subprocess.run(command, capture_output=True, text=True)
                return done.returncode == 0, done.stdout + done.stderr

            ok, text = prove(0, claim)
            self.assertTrue(ok, text)
            self.assertTrue(*accepted())
            ok, text = prove(0, claim)
            self.assertTrue(ok)
            self.assertIn("units: 2 of 2", text)
            self.assertTrue(accepted()[0])
            old = dict(entries(store))
            self.assertFalse(prove(1, claim)[0])
            self.assertTrue(prove(1, other)[0])
            every = dict(entries(store))

            def parts(records):
                blocks = {k: b for k, b in records.items() if b.startswith(b"pel-unit-")}
                claims = [(k, b) for k, b in records.items() if k not in blocks]
                self.assertEqual((len(blocks), len(claims)), (2, 2))
                roots = {k: b[33:49] for k, b in claims}
                late = [k for k, _ in claims if any(b"\0" + b[:16] in blocks[roots[k]] for _, b in claims)]
                self.assertEqual(len(late), 1)
                claims.sort(key=lambda c: c[0] in late)
                return [(k, b, roots[k], blocks[roots[k]]) for k, b in claims]

            (fact, says, shared, block), (goal, told, root, body) = parts(old)
            (_, says1, shared1, block1), (_, told1, root1, body1) = parts({k: b for k, b in every.items() if k not in old})

            def swapped(data, before, after):
                self.assertEqual(data.count(before), 1)
                return data.replace(before, after)

            def key(data):
                return hashlib.sha256(data).digest()[:16]

            turned = swapped(body, b"\0" + says[:16], b"\0" + says1[:16])
            damaged = {
                "a block exchanged for another": {shared: block1},
                "a block that names another fact": {root: turned},
                "a block that names another block": {root: swapped(body, b"\2" + shared + b"\1", b"\2" + shared + b"\5")},
                "a block missing": {shared: None},
                "the last block missing": {root: None},
                "a claim missing": {goal: None},
                "the entry of another claim": {goal: says},
            }
            for case, change in damaged.items():
                with self.subTest(case=case):
                    write(store, [(k, b) for k, b in (old | change).items() if b is not None])
                    ok, text = prove(0, claim)
                    self.assertTrue(ok, text)
                    self.assertRegex(text, "units: [01] of 2")
                    self.assertTrue(*accepted())
            for kind, name in ((b"d", b"T"), (b"f", b"arith_suc_0")):
                with self.subTest(case="a block from other theories", name=name):
                    read = re.search(re.escape(kind) + b"(.{16})" + bytes([len(name)]) + name, block, re.DOTALL)
                    past = swapped(block, read[0], read[0].replace(read[1], bytes(16)))
                    late = body.replace(shared, key(past))
                    records = {key(past): past, key(late): late}
                    records |= {fact: swapped(says, shared, key(past)), goal: swapped(told, root, key(late))}
                    write(store, records.items())
                    ok, text = prove(0, claim)
                    self.assertTrue(ok, text)
                    self.assertIn("units: 0 of 2", text)
                    self.assertTrue(*accepted())
            foreign = {
                "the entry of another true claim": {goal: told1},
                "a block of another claim": {root: body1},
            }
            for case, change in foreign.items():
                with self.subTest(case=case):
                    write(store, (every | change).items())
                    self.assertFalse(prove(1, claim)[0])
            far = swapped(body, b"\2" + shared + b"\1", b"\2" + shared + b"\5")
            forged = {
                "a block that names another fact": {goal: swapped(told, root, key(turned)), key(turned): turned},
                "the root of another claim": {goal: swapped(told, root, root1)},
                "a fact under the name of another": {key1: says[:16] + says1[16:] for key1, b in every.items() if b == says1},
            }
            for case, change in forged.items():
                with self.subTest(case=case):
                    write(store, (every | change).items())
                    ok, text = prove(1, claim)
                    if ok:
                        self.assertFalse(accepted()[0])
                    else:
                        self.assertIn("claim: unsolved goal", text)
                        self.assertIn("|- probe <= 0", text)
            with self.subTest(case="a block that names another block"):
                write(store, (old | {goal: swapped(told, root, key(far)), key(far): far}).items())
                self.assertFalse(prove(0, claim)[0] and accepted()[0])
            for value, found in (("0", 0), ("0", 1), ("(1 = 1)", 0)):
                text = f"define probe = {value};\ntheorem same: probe = probe proof simp qed\n"
                (folder / "claim.thy").write_text(text)
                command = [BIN / "pel-prover", "--use", base.library, "--units", folder, folder / "claim.thy"]
                command += ["--save", folder / "claim.lib", "--export", folder / "claim.holproof", "same"]
                done = subprocess.run(command, capture_output=True, text=True)
                self.assertEqual(done.returncode, 0, done.stderr)
                self.assertIn(f"units: {found} of 1", done.stdout)
                self.assertTrue(*accepted())

        source = example("copy_bytes")
        with tempfile.TemporaryDirectory(dir=self.work) as name:
            cache = Path(name)
            store = cache / "units.000000000000"

            def check():
                with Session(BIN, ROOT / "prover/theories", cache=cache) as s:
                    return s.check(source)

            first = check()
            again = check()
            self.assertGreater(again["Units"], 0)
            self.assertEqual(again["ReusedUnits"], again["Units"])
            self.assertEqual(again["Replayed"], again["Steps"])
            good = entries(store)
            bodies = [body for _, body in good]
            moved = [
                (key, body[:16] + bodies[i - 1][16:])
                for i, (key, body) in enumerate(good)
            ]
            whole = store.read_bytes()
            for case, change in {
                "exchanged": lambda: write(store, moved),
                "short": lambda: write(store, [(k, b[: len(b) // 2]) for k, b in good]),
                "empty": lambda: write(store, [(k, b"") for k, _ in good]),
                "flipped": lambda: bare(store, bytes(b ^ 1 for b in whole)),
                "cut": lambda: bare(store, whole[: len(whole) // 2]),
            }.items():
                with self.subTest(case=case):
                    change()
                    found = check()
                    self.assertEqual(found["Image"], first["Image"])
                    self.assertGreater(found["Replayed"], 0)
                    if case == "cut":
                        self.assertLess(found["ReusedUnits"], found["Units"])
                    else:
                        self.assertEqual(found["ReusedUnits"], first["ReusedUnits"])

    def test_lemma_searches_survive_a_new_caller_and_its_buffers(self):
        source = b"""spec fn total(a: &[u8], n: usize) -> usize {
    if n == 0 { 0 } else { total(a, n - 1) + a[n - 1] }
}
lemma most(a: &[u8], n: usize)
    requires n <= a.len()
    ensures total(a, n) <= n * 255
{
    induction n;
}
fn first(a: &[u8]) -> usize
    ensures result <= 255
{
    if a.len() == 0 { return 0; }
    most(a, 1);
    return a[0];
}
"""
        caller = source + b"""spec fn cell(a: &[u64], i: usize) -> usize { a[i] }
fn write_first(a: &[u8], out: &mut [u64], i: usize) -> usize stack 1048576
    requires i < out.len()
    ensures result <= 255, cell(out, i) == result
{
    let n = first(a);
    out[i] = n;
    return n;
}
"""
        cache = self.work / "cache"
        with Session(BIN, ROOT / "prover/theories", cache=cache, apart=True) as seed:
            first = seed.check(source)
        with Session(BIN, ROOT / "prover/theories", cache=cache, apart=True) as session:
            _, reused, _ = session.propose(caller, None, self.work)
            self.assertIn("checked_0", reused)
            result = session.check(caller)
            self.assertNotEqual(result["Image"], first["Image"])
            self.assertEqual(result["Steps"], result["Replayed"])
            self.assertEqual(result["RenewedGoals"], 0)
            with self.assertRaisesRegex(Rejected, "cannot prove lemma"):
                session.check(caller.replace(b"n * 255", b"n * 254"))
            with self.assertRaisesRegex(Rejected, "i < out"):
                session.check(caller.replace(b"requires i < out.len()", b""))

    def test_remembered_goals_cannot_prove_false_claims(self):
        source = b"""fn count(n: usize) -> usize
    requires n <= 100
    ensures result == n
{
    let mut k = 0;
    while k < n
        invariant k <= n
    {
        k = k + 1;
    }
    return k;
}"""
        wrong = source.replace(b"k = k + 1", b"k = k + 2")
        mark = b"pelstore"

        def altered(data, change, seal=True):
            out, at = b"", 0
            while at < len(data):
                self.assertEqual(data[at : at + 8], mark)
                key = data[at + 8 : at + 24]
                size = int.from_bytes(data[at + 24 : at + 28], "little")
                body = data[at + 28 : at + 28 + size]
                total = data[at + 28 + size : at + 36 + size]
                at += 36 + size
                body = change(body)
                if seal:
                    total = quick(quick(0, key), body).to_bytes(8, "little")
                out += mark + key + len(body).to_bytes(4, "little") + body + total
            return out

        def bare(path, data):
            path.with_name(f"{path.name}.keys").unlink(missing_ok=True)
            path.write_bytes(data)

        def check(cache, text):
            with Session(BIN, ROOT / "prover/theories", cache=cache) as s:
                return s.check(text)

        with tempfile.TemporaryDirectory(dir=self.work) as name:
            cache = Path(name)
            store = cache / "goals.000000000000"
            first = check(cache, source)
            self.assertEqual(first["ReusedGoals"], 0)
            self.assertGreater(first["Goals"], 0)
            with self.assertRaises(Rejected):
                check(cache, wrong)
            good = store.read_bytes()
            again = check(cache, source)
            self.assertEqual(again["ReusedGoals"], again["Goals"])
            self.assertEqual((first["RenewedGoals"], again["RenewedGoals"]), (0, 0))
            self.assertEqual(again["Image"], first["Image"])
            cases = {
                "flipped": altered(good, lambda b: bytes([b[0] ^ 1]) + b[1:], False),
                "cut": good[: len(good) // 2],
                "noise": bytes(range(256)) * 16,
                "failure": altered(good, lambda b: b"1 \0"),
                "stale": altered(good, lambda b: b"1 \1  reflexivity\n"),
                "escape": altered(good, lambda b: b"1 \1 } qed theorem"),
            }
            for case, data in cases.items():
                with self.subTest(case=case):
                    bare(store, data)
                    with self.assertRaises(Rejected):
                        check(cache, wrong)
                    bare(store, data)
                    found = check(cache, source)
                    self.assertEqual(found["Image"], first["Image"])
                    self.assertEqual(found["Replayed"], found["Steps"])
                    unfit = case in ("stale", "escape")
                    self.assertEqual(found["RenewedGoals"] > 0, unfit)

    def test_scripts_that_do_not_fit_are_searched_again(self):
        source = b"""spec fn low(d: &[u8], n: usize) -> bool {
    if n == 0 { true } else { low(d, n - 1) && d[n - 1] < 9 }
}
lemma stays(d: &[u8], n: usize)
    requires n <= d.len(), low(d, n) != true
    ensures low(d, n) == false
{ }
fn go(d: &[u8]) -> usize
    requires d.len() >= 1
    ensures result == 1 ==> low(d, 1) == false, result == 0 ==> low(d, 1) == true
{
    if d[0] < 9 { return 0; }
    stays(d, 1);
    return 1;
}"""
        mark = b"pelstore"

        def check(cache):
            with Session(BIN, ROOT / "prover/theories", cache=cache) as s:
                return s.check(source)

        def entries(data):
            at = 0
            while at < len(data):
                size = int.from_bytes(data[at + 24 : at + 28], "little")
                yield data[at + 8 : at + 24], data[at + 28 : at + 28 + size]
                at += 36 + size

        def spoiled(rows, chosen):
            out = b""
            for n, (key, body) in enumerate(rows):
                cost, _, text = body.partition(b" ")
                if n == chosen and text != b"\0":
                    body = cost + b" \1  apply no_such_fact\n"
                total = quick(quick(0, key), body).to_bytes(8, "little")
                out += mark + key + len(body).to_bytes(4, "little") + body + total
            return out

        with tempfile.TemporaryDirectory(dir=self.work) as name:
            cache = Path(name)
            store = cache / "goals.000000000000"
            first = check(cache)
            rows = list(entries(store.read_bytes()))
            self.assertGreater(len(rows), 1)
            for chosen in range(len(rows)):
                with self.subTest(chosen=chosen):
                    for path in cache.glob("*.0*"):
                        path.unlink()
                    store.write_bytes(spoiled(rows, chosen))
                    again = check(cache)
                    self.assertEqual(again["Image"], first["Image"])
                    self.assertLessEqual(again["RenewedGoals"], 1)
                    self.assertEqual(check(cache)["RenewedGoals"], 0)

    def test_compiler_cache_is_bounded_and_excludes_failed_work(self):
        with tempfile.TemporaryDirectory(dir=self.work) as name:
            compiler = Compiler(BIN / "pel-core", Path(name), budget=48)

            def build(source):
                return compiler.render(("body.bin",), "compile", source, OUTPUT)[0]

            first = b"fn one()->usize { return 1; }"
            second = first.replace(b"1", b"2")
            original = build(first)
            self.assertEqual(original, build(first))
            self.assertEqual(compiler.hits, 1)
            self.assertNotEqual(original, build(second))
            for _ in range(2):
                with self.assertRaises(Rejected):
                    build(b"fn")
            self.assertEqual(build(first), original)
            self.assertLessEqual(compiler.used, 48)
            self.assertEqual(compiler.hits, 1)
            self.assertEqual(compiler.calls, 6)
            large = first + b" " * 64
            for _ in range(2):
                self.assertEqual(build(large), original)
            self.assertEqual(compiler.hits, 1)
            self.assertEqual(build(first), original)
            self.assertEqual(compiler.hits, 2)

    @mock.patch.dict(os.environ, {"PEL_BLOCKS": "0"})
    def test_grouped_steps_preserve_the_scalar_contract(self):
        variant = b"""fn ingress(input: &[u8], token: usize, output: &mut [u8]) -> usize
    requires output.len() <= input.len()
    ensures result == token, forall k in 0..output.len(): output[k] == input[k]
{
    let mut at = 0;
    while at < output.len() {
        let element = input[at];
        output[at] = element;
        at = 1 + at;
    }
    return token;
}"""
        extra = variant.replace(b"token: usize,", b"token: usize, spare: &mut [u8],")
        for name, src, length, reader, writer in (
            ("copy_bytes", example("copy_bytes"), 3, 2, 0),
            ("multiple", extra, 6, 0, 5),
            ("ingress", variant, 4, 0, 3),
        ):
            with self.subTest(name=name):
                out = self.work / (name + "-grouped")
                fast = self.session.check(src, output=out)
                default = (out / "body.bin").read_bytes()
                self.assertEqual(digest(default), fast["Image"])
                pair = struct.pack("<II", 0xA8C1396D, 0xA881398D)
                (scalar,) = self.session.compiler.render(
                    ("body.bin",), "compile-scalar", src, OUTPUT
                )
                self.assertNotIn(pair, scalar)
                self.assertEqual(scalar[:4], struct.pack("<I", 0xD2800008))
                prefix = struct.pack(
                    "<11I", 0xAA0003E9 | length << 16, 0xD280020A,
                    0x9100000B | reader << 5, 0x9100000C | writer << 5,
                    0x14000004, 0xA8C1396D, 0xA881398D, 0xD1004129, 0xEB0A013F,
                    0x54FFFF82, 0xCB090008 | length << 5,
                )
                image = prefix + scalar[4:]
                index = image.index(pair)
                grouped = self.session.check(src, image=image)
                slow = self.session.check(src, image=scalar)
                self.assertEqual(grouped["Image"], digest(image))
                self.assertNotEqual(grouped["Image"], slow["Image"])
                self.assertEqual(grouped["Source"], slow["Source"])
                self.assertNotEqual(fast["Image"], slow["Image"])
                self.assertEqual(fast["Input"], slow["Input"])
                self.assertEqual(fast["Source"], slow["Source"])
                with self.assertRaises(Rejected):
                    self.session.receive(src, out, image=scalar)
                swapped = (
                    image[: index + 4]
                    + struct.pack("<I", 0xA881358E)
                    + image[index + 8 :]
                )
                with self.assertRaisesRegex(
                    Rejected, "the branch at byte 36 does not test what the source tests there"
                ):
                    self.session.check(src, image=swapped)
                self.assertEqual(self.session.check(src)["Image"], fast["Image"])
                origin, target = struct.unpack_from("<II", image, 8)
                self.assertEqual(origin & 0xFFC00000, 0x91000000)
                self.assertEqual(target & 0xFFC00000, 0x91000000)
                rn = 31 << 5
                alias = (
                    image[:8]
                    + struct.pack("<I", (origin & ~rn) | (target & rn))
                    + image[12:]
                )
                self.assertNotEqual(alias, image)
                with self.assertRaisesRegex(Rejected, "the given machine code"):
                    self.session.check(src, image=alias)
        wrong = variant.replace(b"return token;", b"return output.len();").replace(
            b"result == token", b"result == output.len()"
        )
        with self.assertRaisesRegex(Rejected, "the given machine code"):
            self.session.check(wrong, image=image)

    def test_a_refusal_leaves_no_proofs_behind(self):
        """The session trims its store after a refusal too, and later checks do not miss what is gone."""
        source = self.inner(b"alike")
        wrong = source.replace(b"{ return x; }\n", b"{ if x == 9 { return 8; } return x; }\n")
        self.assertNotEqual(wrong, source)
        with Session(BIN, ROOT / "prover/theories", apart=True) as session, mock.patch.object(verify, "KEPT", 0):
            for _ in range(2):
                with self.assertRaisesRegex(Rejected, UNPROVED):
                    session.check(wrong)
                self.assertFalse(session.parts.cache or session.candidate.cache)
                session.check(source)
                self.assertFalse(session.parts.cache or session.candidate.cache)

    def test_a_program_is_checked_again_after_its_pieces_are_gone(self):
        """The session keeps fewer pieces than programs, so a known program can come back with new pieces."""
        source = self.inner(b"alike")
        with Session(BIN, ROOT / "prover/theories", apart=True) as session:
            first = session.check(source)
            self.assertTrue(session.parts.cache)
            while session.parts.cache:
                session.parts.drop()
            self.assertEqual(session.check(source)["Image"], first["Image"])

    def test_loop_alignment_preserves_text_on_both_targets(self):
        for name in ("lookup", "copy_bytes", "common"):
            out = self.work / ("alignment-" + name)
            self.session.check(example(name), output=out)
            body = (out / "body.bin").read_bytes()
            spans = []
            for i, (word,) in enumerate(struct.iter_unpack("<I", body)):
                if word & 0xFF000010 == 0x54000000 and word & (1 << 23):
                    delta = (word >> 5 & 0x7FFFF) - (1 << 19)
                    spans.append((4 * (i + delta), 4 * i))
                if word & 0xFC000000 == 0x14000000 and word & (1 << 25):
                    delta = (word & 0x3FFFFFF) - (1 << 26)
                    spans.append((4 * (i + delta), 4 * i))
            power = max(
                [4] + [(a ^ b).bit_length() for a, b in spans if a // 64 == b // 64]
            )
            for target in ("macos", "linux"):
                with self.subTest(name=name, target=target):
                    obj = subprocess.check_output(
                        [BIN / "pel-receive", "--object", target, "function"],
                        input=body,
                    )
                    if target == "macos":
                        offset, align = struct.unpack_from("<II", obj, 152)
                        alignment = 1 << align
                    else:
                        (sections,) = struct.unpack_from("<Q", obj, 40)
                        (offset,) = struct.unpack_from("<Q", obj, sections + 64 + 24)
                        (alignment,) = struct.unpack_from("<Q", obj, sections + 64 + 48)
                    self.assertEqual(alignment, 1 << power)
                    self.assertEqual(offset % alignment, 0)
                    self.assertEqual(obj[offset : offset + len(body)], body)

    def test_calls_check_borrowed_ranges_at_the_caller(self):
        for leaf, names, bad, wanted in (
            (
                "common",
                ["equal"],
                caller("same_key").replace(b"x > a.len() || ", b""),
                "range",
            ),
            (
                "common",
                ["equal"],
                caller("same_key").replace(b"a[3..x]", b"a[x..3]"),
                "range",
            ),
            (
                "copy_bytes",
                [],
                caller("read_value").replace(b" || record[2] > to.len()", b""),
                "precondition",
            ),
            (
                "copy_bytes",
                [],
                caller("copy_at").replace(b"to.len() - at", b"to.len()"),
                "addition|range",
            ),
        ):
            with (
                self.subTest(leaf=leaf, body=bad),
                self.assertRaisesRegex(
                    Rejected, rf"caller \d+, line \d+: cannot prove ({wanted})"
                ),
            ):
                self.session.check(
                    example(leaf),
                    interface=declaration(leaf),
                    callers=[*map(caller, names), bad],
                )
        out = self.work / "at"
        r = self.session.check(
            example("copy_bytes"),
            interface=declaration("copy_bytes"),
            callers=[caller("copy_at")],
            output=out,
            compact=True,
        )
        self.assertEqual(r["Files"], 15)
        opts = dict(
            interface=declaration("copy_bytes"), callers=[declaration("copy_at")]
        )
        self.assertEqual(self.session.receive(None, out, **opts)["Image"], r["Image"])
        with self.assertRaises(Rejected):
            self.session.receive(
                None,
                out,
                interface=declaration("copy_bytes"),
                callers=[declaration("read_value")],
            )

    def test_imports_are_by_contract(self):
        src, second = self.common_implementations()
        api = declaration("common")
        use = caller("equal")
        public = declaration("equal")
        opts = dict(interface=api, callers=[use], compact=True)
        out = self.work / "equal-one"
        alt = self.work / "equal-two"
        first = self.session.check(src, output=out, **opts)
        other = self.session.check(second, output=alt, **opts)
        self.assertNotEqual(first["Image"], other["Image"])
        self.assertNotEqual(first["Reference"], other["Reference"])
        self.assertNotEqual(first["Candidate"], other["Candidate"])
        self.assertEqual(first["Policy"], other["Policy"])
        self.assertEqual(first["Layers"][0]["Caller"], other["Layers"][0]["Caller"])
        self.assertIn(13, other["Reused"])
        self.assertNotIn(14, other["Reused"])
        self.assertEqual(
            (out / "caller1.holproof").read_bytes(),
            (alt / "caller1.holproof").read_bytes(),
        )
        self.assertEqual(len(list(out.iterdir())), 9)
        selected = dict(interface=api, callers=[public])
        for group, r in [(out, first), (alt, other)]:
            result = self.session.receive(None, group, **selected)
            self.assertEqual(r["Layers"], result["Layers"])
            self.assertEqual(result["CallerInputs"], [digest(public)])
        with self.assertRaises(Rejected):
            self.session.receive(
                None, out, image=(alt / "body.bin").read_bytes(), **selected
            )
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api)
        bad = public.replace(b"result == (a == b)", b"result == false")
        self.assertNotEqual(bad, public)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api, callers=[bad])
        with self.assertRaises(Rejected):
            self.session.check(
                src,
                **{
                    **opts,
                    "callers": [use.replace(b"return false", b"return true")],
                },
            )

    def test_returning_calls_need_the_full_contract(self):
        api = declaration("common")
        src = example("common")
        use = caller("equal")
        weak = b"fn common(a:&[u8],b:&[u8])->usize ensures result<=a.len(),result<=b.len();"
        self.session.check(src, interface=weak)
        with self.assertRaises(Rejected):
            self.session.check(src, interface=weak, callers=[use])
        for error in (
            use.replace(b"n == a.len()", b"n != a.len()"),
            use.replace(b"return false", b"return true"),
            use.replace(b"n == a.len()", b"true"),
            use.replace(b"let n =", b"let overflow = a.len()*3; let n ="),
        ):
            with self.subTest(program=error), self.assertRaises(Rejected):
                self.session.check(src, interface=api, callers=[error])
        out = self.work / "returning"
        report = self.session.check(src, interface=api, callers=[use], output=out)
        body = (out / "body.bin").read_bytes()
        self.assertEqual(report["Image"], digest(body))
        self.assertEqual(
            body, (out / "front1.bin").read_bytes() + (out / "leaf.bin").read_bytes()
        )
        calls = [
            i
            for i, (word,) in enumerate(struct.iter_unpack("<I", body))
            if word >> 26 == 37
        ]
        self.assertEqual(len(calls), 1)
        pc = calls[0] * 4
        changed = bytearray(body)
        changed[pc] ^= 1
        opts = dict(interface=api, callers=[declaration("equal")])
        with self.assertRaises(Rejected):
            self.session.receive(None, out, image=changed, **opts)
        self.assertEqual(
            self.session.receive(None, out, image=body, **opts)["Hits"], 15
        )
        with self.assertRaises(Rejected):
            self.session.receive(
                None, out, image=(out / "leaf.bin").read_bytes(), **opts
            )

    def test_boolean_values_at_the_abi(self):
        self.session.check(
            b"fn small(n:usize)->bool ensures result==(n<8){return n<8;}"
        )
        self.session.check(b"fn select(x:bool)->bool ensures result==x {return x;}")
        self.session.check(b"fn active(mode:bool, n:usize)->bool {return mode && n>0;}")
        for bad in (
            b"fn wrong()->bool {return 1;}",
            b"fn opposite(n:usize)->bool ensures result==(n<8){return n>=8;}",
            b"fn open(x:u8)->bool {return x;}",
        ):
            with self.subTest(src=bad), self.assertRaises(Rejected):
                self.session.check(bad)
        leaf = b"fn pick(x:usize)->usize ensures result==x {return x;}"
        api = b"fn pick(x:usize)->usize ensures result==x;"
        caller = b"fn classify(x:usize)->bool ensures result==(x==0) { let y=pick(x); return y==0; }"
        self.session.check(leaf, interface=api, callers=[caller])

    def test_independent_receivers_require_the_import_rule(self):
        out = self.work / "wrong-rule"
        self.session.check(
            example("common"),
            interface=declaration("common"),
            callers=[caller("equal")],
            output=out,
        )
        policy = [
            self.session.policies.build(
                "test-" + name,
                self.session.base,
                [(out / (name + ".thy")).read_bytes()],
            )[0]
            for name in ("policy", "policy1")
        ]
        text = (out / "caller1.thy").read_bytes().split(b"theorem transforms1:")[0]
        unrelated = b"theorem transforms1: !target. policy target ==> policy target\nproof intro; assumption qed\n"
        bad, _ = self.session.transforms.build(
            "other", [*self.session.base, *policy], [text + unrelated], "transforms1"
        )
        (out / "caller1.holproof").write_bytes(bad.path.read_bytes())
        with self.assertRaisesRegex(Rejected, "policy1"):
            self.session.receive(
                None,
                out,
                interface=declaration("common"),
                callers=[declaration("equal")],
            )
        files = (
            "base",
            "arm",
            "machine",
            "decoding",
            "bridge",
            "reference",
            "demands",
            "source",
            "candidate",
            "delivery",
            "policy",
            "client",
            "policy1",
            "caller1",
            "assembly1",
        )
        nodes = []
        for name in files:
            path = out / (name + ".holproof")
            nodes.append(Proof(path, digest(path.read_bytes()), ""))
        binary = out / "body.bin"
        with self.assertRaisesRegex(Rejected, "incorrect statement of transforms1"):
            check_again(
                ROOT / "hol/check.py", nodes, binary, digest(binary.read_bytes())
            )

    def test_imports_require_a_complete_chain(self):
        out = self.work / "values"
        src = example("copy_bytes")
        api = declaration("copy_bytes")
        middle, outer = "copy_if_fits", "copy_value"
        impls = [caller(middle), caller(outer)]
        decls = [declaration(middle), declaration(outer)]
        report = self.session.check(
            src, output=out, compact=True, interface=api, callers=impls
        )
        self.assertEqual((out / "saved1").read_bytes(), b"16")
        self.assertEqual(len(list(out.iterdir())), 12)
        opts = dict(interface=api, callers=decls)
        self.assertEqual(report["Files"], 18)
        self.assertEqual(len(report["Layers"]), 2)
        with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py") as other:
            cold = other.receive(None, out, **opts)
        self.assertTrue(cold["Python"])
        self.assertEqual(cold["Hits"], 0)
        self.assertEqual(cold["Image"], report["Image"])
        self.assertEqual(cold["Layers"], report["Layers"])
        self.assertEqual(cold["CallerInputs"], list(map(digest, decls)))
        for name in ("caller1", "caller2", "assembly1", "assembly2"):
            proof = out / (name + ".holproof")
            original = proof.read_bytes()
            proof.write_bytes(
                (
                    out
                    / (
                        "assembly1.holproof"
                        if name != "assembly1"
                        else "caller1.holproof"
                    )
                ).read_bytes()
            )
            with self.subTest(role=name), self.assertRaises(Rejected):
                self.session.receive(None, out, **opts)
            proof.write_bytes(original)
            self.assertEqual(self.session.receive(None, out, **opts)["Hits"], 18)
        for bad in (
            decls[:1],
            decls[1:],
            decls[::-1],
            [decls[0], decls[0]],
            [decls[0].replace(b"== from[i]", b"!= from[i]"), decls[1]],
            [decls[0], decls[1].replace(b"255", b"256")],
        ):
            with self.subTest(bad=bad), self.assertRaises(Rejected):
                self.session.receive(None, out, interface=api, callers=bad)
        skipped = b"fn unchecked(to: &mut [u8], from: &[u8])->usize {\nreturn copy_bytes(to,from);\n}"
        with self.assertRaisesRegex(
            Rejected, "caller 1, line 2: cannot prove precondition"
        ):
            self.session.check(src, interface=api, callers=[skipped])
        for invalid in (
            impls[::-1],
            impls * 5,
            [impls[0].replace(b"< from.len() {", b"> from.len() {")],
            [
                impls[0],
                impls[1].replace(b"if from.len() > 255", b"if from.len() > 256"),
            ],
        ):
            with self.subTest(bad=invalid), self.assertRaises(Rejected):
                self.session.check(src, interface=api, callers=invalid)
        with self.assertRaises(Rejected):
            self.session.check(src, callers=impls)

    def test_interface_preserves_unowned_memory(self):
        src = example("transfer")
        api = declaration("transfer")
        self.assertTrue(self.session.check(src, interface=api)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(src, interface=api.replace(b"&mut", b"&"))
        with self.assertRaises(Rejected):
            self.session.check(src, interface=api.replace(b"old(to[i])", b"to[i]"))
        bad = src.replace(b"    dst[at] = src[from];", b"").replace(
            b", dst[at] == old(src[from])", b""
        )
        self.assertTrue(self.session.check(bad)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(bad, interface=api)
        self.session.check(b"""fn swap(a:&mut [u8],b:&mut [u8])->u8
            requires a.len()>0, b.len()>0
            ensures a[0]==old(b[0]), b[0]==old(a[0]), result==old(a[0])
        {let x=a[0]; a[0]=b[0]; b[0]=x; return x;}""")

    def test_updates_preserve_every_required_byte(self):
        src = example("copy_bytes")
        api = declaration("copy_bytes")
        replace = example("replace")
        out = self.work / "updates"
        receipt = self.session.check(src, interface=api, compact=True, output=out)
        for body, before, after, reason in (
            (src, b"dst[i] = src[i]", b"dst[i] = 0", "postcondition"),
            (src, b"dst[j] == old", b"dst[j] != old", "postcondition"),
            (src, b"src.len() <=", b"src.len() >=", "access"),
            (replace, b"bytes[i] == before", b"bytes[i] != before", "postcondition"),
            (replace, b"bytes[i] = after", b"bytes[i] = 0", "postcondition"),
        ):
            other = body.replace(before, after)
            self.assertNotEqual(body, other)
            with self.subTest(before=before), self.assertRaisesRegex(Rejected, reason):
                self.session.check(other)
        weak = (
            src.split(b"ensures")[0]
            + b"""ensures result == src.len()
        {for i in 0..src.len(){dst[i]=0;} return src.len();}"""
        )
        self.assertTrue(self.session.check(weak)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(weak, interface=api)
        incorrect = api.replace(b"dst[j] == old", b"dst[j] != old")
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=incorrect)
        image = bytearray((out / "body.bin").read_bytes())
        body = bytes(image)
        self.assertEqual(len(body), receipt["Bytes"])
        store = next(
            i
            for i in range(0, len(body), 4)
            if body[i + 3] == 0x38 and not body[i + 2] & 64
        )
        image[store] ^= 1
        with self.assertRaises(Rejected):
            self.session.check(src, image=bytes(image))
        self.assertEqual(
            self.session.receive(None, out, interface=api)["Image"], receipt["Image"]
        )

    def test_result_width_is_checked_on_all_paths(self):
        api = b"fn level(x:usize)->u8;"
        source = b"""fn level(x:usize)->u8
            ensures result<=255
        {if x<256 {return x;} return 255;}"""
        self.assertTrue(self.session.check(source, interface=api)["OK"])
        for clause in (b"result<=256", b"x<256 ==> result<=255", b"result<257"):
            bad = source.replace(b"result<=255", clause).replace(
                b"return 255", b"return 256"
            )
            with (
                self.subTest(clause=clause),
                self.assertRaisesRegex(Rejected, "postcondition"),
            ):
                self.session.check(bad, interface=api)

    def test_raw_contract_is_stronger_than_one_bound(self):
        src = example("prefix")
        with self.assertRaises(Rejected):
            self.session.check(src, image=bytes.fromhex("000080d2c0035fd6"))
        out = self.work / "lookup"
        strong = example("lookup")
        self.assertEqual(self.session.check(strong, output=out)["Bytes"], 8)
        weak = strong.replace(b"requires index < data.len()", b"").replace(
            b"ensures result == data[index]",
            b"ensures index < data.len() ==> result == data[index]",
        )
        self.session.check(weak)
        with self.assertRaises(Rejected):
            self.session.check(weak, image=(out / "body.bin").read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("-k", action="append", default=[])
    args, other = parser.parse_known_args()
    BIN = args.bin.resolve()
    switches.begin(BIN, verify.shared_cache())
    other += choose(parser, Verification, args.k)
    unittest.main(argv=[sys.argv[0], *other], verbosity=2)
