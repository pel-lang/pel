import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import queue
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fields import exercise
from paused import skip_paused
from shared import choose

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from offer import pack
import switches
from verify import OUTPUT, Rejected, Session, declare, imports, shared_cache

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
SOURCE = CORE / "examples/submit"
BIN = ROOT / "target/release"
PY = (sys.executable, "-IB")
EXTRA = b"begin\nta bool\nc T 0\ndefine extra 0\n"


def extend(path, lines, text=None):
    text = path.read_bytes() if text is None else text
    path.write_bytes(text.removesuffix(b"end\n") + lines + b"end\n")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def claim(source, folder, *args):
    subprocess.run(
        [*PY, CORE / "offer.py", "claim", source, folder, "--bin", BIN, *args],
        check=True,
    )
    return folder


def compile_example(name, output, leaf, *callers):
    examples = CORE / "examples"
    source = examples / (leaf + ".pel")
    contract = examples / leaf / "interface.peli"
    if not contract.is_file():
        contract = source.with_suffix(".peli")
    with Session(BIN, ROOT / "prover/theories") as session:
        session.check(
            source.read_bytes(),
            output=output / (name + "-export"),
            interface=contract.read_bytes(),
            callers=[(examples / c / "main.pel").read_bytes() for c in callers],
            callee=True,
        )
    dest = output / name
    dest.mkdir()
    pack(output / (name + "-export"), dest)
    return dest


class Submission(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        work = Path(temporary.name)
        cls.profile = claim(SOURCE / "double.peli", work / "claim", "--callee")
        cls.build = compile_example("compiled", work, "submit/double")
        support = cls.library = work / "library"
        subprocess.run([*PY, SOURCE / "prepare.py", support, "--bin", BIN], check=True)
        cls.hand = support / "hand"

        cls.bare = work / "standalone"
        cls.bare.mkdir()
        for source, path in (
            (ROOT / "hol/check.py", "hol/check.py"),
            (CORE / "check/submission.py", "core/check/submission.py"),
            (CORE / "check/linked.py", "core/check/linked.py"),
            (CORE / "check/still.py", "core/check/still.py"),
        ):
            dest = cls.bare / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, dest)
        shutil.copy(BIN / "pel-accept", cls.bare)
        cls.go = (cls.bare / "pel-accept",)
        cls.py = (*PY, cls.bare / "core/check/submission.py")
        for name in (
            "arithmetic.py",
            "hol.py",
            "compute.py",
            "statement.py",
            "compose.py",
            "dispatch.py",
        ):
            shutil.copyfile(CORE / "author" / name, cls.bare / name)
        cls.raw = cls.author(cls.profile, work / "third", "e10300aa2000018bc0035fd6")
        cls.pin = json.loads(cls.run_bare(*cls.go, "--identify", cls.profile).stdout)[
            "Claim"
        ]

        cls.batch = [cls.worker(command, "--batch") for command in (cls.go, cls.py)]
        for worker in cls.batch:
            cls.addClassCleanup(cls.stop, worker)

    @classmethod
    def worker(cls, command, *args):
        return subprocess.Popen(
            [*command, *args],
            cwd=cls.bare,
            env={**os.environ, "PATH": str(cls.bare)},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )

    @staticmethod
    def stop(worker):
        worker.stdin.close()
        worker.stdout.close()
        if worker.wait(timeout=15):
            raise RuntimeError("verifier exited unsuccessfully")

    def submit(self, item, failure=None, workers=None):
        commands = self.batch if workers is None else workers
        raw = item if isinstance(item, str) else json.dumps(item)
        for p in commands:
            p.stdin.write(raw + "\n")
            p.stdin.flush()
        responses = [json.loads(p.stdout.readline()) for p in commands]
        for r in responses:
            if failure is None:
                self.assertTrue(r["Result"]["Accepted"], r["Error"])
                self.assertFalse(r["Error"])
                self.assertLess(r["ReusedFiles"], r["Result"]["Files"])
                self.assertLess(r["ReusedSteps"], r["Result"]["Steps"])
            else:
                self.assertFalse(r["Result"]["Accepted"])
                self.assertTrue(r["Error"])
                self.assertIn(failure, r["Error"])
                self.assertEqual((r["ReusedFiles"], r["ReusedSteps"]), (0, 0))
        self.assertEqual(responses[0]["Result"], responses[1]["Result"])
        if failure is None:
            self.assertEqual(responses[0], responses[1])
        return responses[0]

    def item(self, profile, pin, package, *options):
        image = options and options[0] == "--image"
        invocation = () if image else options
        row = self.run_bare(
            *self.py, "--request", package, "--profile", profile, pin, *invocation
        )
        item = json.loads(row.stdout)
        if image:
            item["Image"] = sha(options[1])
        return item

    resume = False

    def setUp(self):
        skip_paused("submission", self)
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name)

    @classmethod
    def run_bare(cls, *cmd, check=True):
        return subprocess.run(
            cmd,
            env={**os.environ, "PATH": str(cls.bare)},
            cwd=cls.bare,
            capture_output=True,
            text=True,
            check=check,
        )

    @classmethod
    def author(cls, profile, package, code, *options):
        cls.run_bare(
            *PY,
            cls.bare / "arithmetic.py",
            profile,
            cls.library,
            code,
            package,
            *options,
        )
        return package

    def verify(
        self, profile, pin, package, *options, failure=None, both=True, cold=False
    ):
        if both and not cold:
            item = self.item(profile, pin, package, *options)
            report = self.submit(item, failure)["Result"]
            if failure is None:
                self.assertEqual(report["Claim"], pin)
                self.assertEqual(report["Image"], sha(package / "body.bin"))
                self.assertEqual(report["Evidence"], item["Evidence"])
                return report
            return None
        reports = []
        for checker in (self.go, self.py) if both else (self.go,):
            p = self.run_bare(
                *checker, "--verify", profile, pin, package, *options, check=False
            )
            if failure is not None:
                self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
                self.assertIn("rejected:", p.stdout + p.stderr)
                self.assertIn(failure, p.stdout + p.stderr)
                continue
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            report = json.loads(p.stdout)
            self.assertTrue(report["Accepted"])
            self.assertEqual(report["Claim"], pin)
            self.assertEqual(report["Image"], sha(package / "body.bin"))
            reports.append(report)
        if reports:
            self.assertEqual(reports[0], reports[-1])
            return reports[0]

    def test_one_statement_three_producers(self):
        shown = json.loads(
            self.run_bare(*self.py, "--identify", self.profile, "--show").stdout
        )
        self.assertFalse(shown["Accepted"])
        self.assertEqual(shown["Claim"], self.pin)
        self.assertIn("complete", shown["Definitions"]["policy"])
        packages = [self.build, self.hand, self.raw]
        reports = [
            self.verify(
                self.profile, self.pin, p, "--image", p / "body.bin", cold=p == self.raw
            )
            for p in packages
        ]
        self.assertEqual(len({r["Image"] for r in reports}), 3)
        self.assertEqual(len({r["Evidence"] for r in reports}), 3)
        self.assertEqual([r["Bytes"] for r in reports], [8, 12, 12])

    def test_source_and_image(self):
        source = CORE / "examples/advance.pel"
        local = claim(source, self.work / "advance", "--reference")
        pin = json.loads(self.run_bare(*self.go, "--identify", local).stdout)["Claim"]
        export = self.work / "ordinary"
        with Session(BIN, ROOT / "prover/theories") as session:
            session.check(source.read_bytes(), output=export)
        pkg = self.work / "exact"
        pkg.mkdir()
        pack(export, pkg)
        self.assertEqual(
            self.verify(local, pin, pkg, cold=True)["Predicate"], "implements"
        )
        changed = self.work / "changed.pel"
        changed.write_text(
            source.read_text().replace(
                "ensures result == sent + written", "ensures result == sent"
            )
        )
        other = claim(changed, self.work / "condition", "--reference")
        new_pin = json.loads(self.run_bare(*self.go, "--identify", other).stdout)[
            "Claim"
        ]
        self.assertNotEqual(pin, new_pin)
        self.verify(other, new_pin, pkg, failure="EQMP")
        sorted(pkg.glob("*.holproof"))[-1].unlink()
        self.verify(local, pin, pkg, failure="wrong final predicate", both=False)

    def test_log_records(self):
        src = CORE / "examples"
        relation = src / "recover/record.pel"
        selected = claim(relation, self.work / "records", "--prefix")
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        export = self.work / "reader"
        with Session(BIN, ROOT / "prover/theories") as session:
            session.check(
                (src / "recover.pel").read_bytes(),
                output=export,
                prefix=relation.read_bytes(),
            )
        prefix = self.work / "prefix"
        prefix.mkdir()
        pack(export, prefix)
        self.verify(selected, pin, prefix)
        local = claim(src / "recover.pel", self.work / "recover", "--reference")
        exact_pin = json.loads(self.run_bare(*self.go, "--identify", local).stdout)[
            "Claim"
        ]
        exact = self.work / "loop"
        exact.mkdir()
        pack(export, exact, reference=True)
        self.assertEqual(sha(exact / "body.bin"), sha(prefix / "body.bin"))
        self.verify(local, exact_pin, exact, both=False)
        self.verify(
            selected,
            exact_pin,
            exact,
            failure="differs from the selected claim",
            both=False,
        )

    def test_journal_implementations(self):
        src = CORE / "examples"
        relation = src / "journal/entry.pel"
        profile = claim(relation, self.work / "entry", "--prefix")
        pin = json.loads(self.run_bare(*self.go, "--identify", profile).stdout)["Claim"]
        law = relation.read_bytes()
        images = set()
        with Session(BIN, ROOT / "prover/theories") as session:
            (scanner,) = session.compiler.render(("scan.pel",), "scan", law, OUTPUT)
            for name, source in [
                ("loop", (src / "journal.pel").read_bytes()),
                ("derived", scanner),
            ]:
                export = self.work / (name + "-export")
                session.check(source, output=export, prefix=law)
                package = self.work / name
                package.mkdir()
                pack(export, package)
                images.add(sha(package / "body.bin"))
                self.verify(profile, pin, package)
        self.assertEqual(len(images), 2)

        switched = self.choose(
            "scan", 1, profile, self.work / "loop", self.work / "derived"
        )
        self.verify(profile, pin, switched)

    def test_code_that_a_signal_breaks(self):
        for command in (self.go, self.py):
            done = self.run_bare(*command, "--still", "--verify", self.profile, self.pin, self.raw)
            self.assertTrue(json.loads(done.stdout)["Accepted"])
        moved = "moves the stack pointer"
        named = "names the register x18"
        words = (
            (0x911003FF, moved), (0xD10043FF, moved), (0x9100001F, moved), (0x927CEC1F, moved),
            (0x8B2163FF, moved), (0xA9BF7BFD, moved), (0xA8C17BFD, moved), (0xF81F0FE0, moved),
            (0xF84107E0, moved), (0x4C9F7BE0, moved), (0xAA1203F1, named), (0xAA0003F2, named),
            (0xD2800012, named), (0xF9400240, named), (0xF8726820, named), (0xA9404801, named),
            (0x9E670240, named), (0x9E660012, named), (0x4E183C12, named), (0x4C402A40, named),
            (0x9B004812, named), (0xD61F0240, named), (0xB4000012, named),
            (0xF90003E0, None), (0x910003E9, None), (0xF100481F, None), (0x9E660240, None),
            (0x4E183E40, None), (0x4E1F0640, None), (0x4E010E40, named), (0xFA5218E4, None), (0xEB12027F, named), (0x3DC00012, None),
        )
        package = self.work / "still"
        package.mkdir()
        shutil.copyfile(self.raw / "000.holproof", package / "000.holproof")
        for command in (self.go, self.py):
            worker = self.worker(command, "--still", "--serve", self.profile, self.pin)
            self.addCleanup(self.stop, worker)
            worker.stdout.readline()
            for word, reason in words:
                (package / "body.bin").write_bytes(bytes.fromhex("1f2003d5") + word.to_bytes(4, "little"))
                request = dict(Package=str(package), Image=sha(package / "body.bin"), Evidence="0" * 64)
                worker.stdin.write(json.dumps(request) + "\n")
                worker.stdin.flush()
                error = json.loads(worker.stdout.readline())["Error"]
                with self.subTest(word=hex(word), command=command[-1]):
                    self.assertTrue(error)
                    if reason:
                        self.assertEqual(error, "the word at byte 4 " + reason)
                    else:
                        self.assertNotIn("the word at", error)

    def test_stack_contracts(self):
        self.stack_contracts("depth", "tree", "reverse", "ledger", less=("depth",))

    def test_stack_contracts_deep(self):
        self.stack_contracts("json_valid", "cover", less=("cover",))

    def test_stack_contracts_spills(self):
        self.stack_contracts("pressure")

    def stack_contracts(self, *names, less=()):
        frames = CORE / "tests/frame"
        heads = {
            "depth": (
                "fn depth(n: u64) -> u64",
                1616,
                "requires n <= 100 ensures result <= 100",
            ),
            "tree": ("fn tree(t: &[u32], at: usize) -> usize", 4096, ""),
            "pressure": (
                "fn pressure(s: &[u8], a: usize, b: usize, c: usize) -> usize",
                2048,
                "requires s.len() >= 70",
            ),
            "reverse": (
                "fn reverse(s: &[u8], out: &mut [u8]) -> usize",
                512,
                "requires out.len() == s.len()",
            ),
            "json_valid": ("fn json_valid(s: &[u8]) -> usize", 8192, ""),
            "ledger": (
                "fn ledger(s: &[u8], out: &mut [u32]) -> u64",
                4096,
                "requires out.len() == 4 ensures out[0] == old(out[0])",
            ),
            "cover": (
                "fn cover(a: &[u32], t: usize, g: usize) -> usize",
                32768,
                "ensures result <= 1",
            ),
        }
        kept = {}
        with Session(BIN, ROOT / "prover/theories", apart=True) as session:
            for name in names:
                head, bound, laws = heads[name]
                file = self.work / (name + ".peli")
                file.write_text(f"{head} stack {bound} {laws};")
                source = frames / (name + ".pel")
                if name in ("json_valid", "cover"):
                    file_name = "descent" if name == "json_valid" else name
                    source = CORE / f"examples/{file_name}.pel"
                out = self.work / (name + "-export")
                session.check(
                    source.read_bytes(), output=out, interface=file.read_bytes()
                )
                package = self.work / (name + "-pack")
                package.mkdir()
                pack(out, package)
                kept[name] = package

        def contract(case):
            name, stack = case
            head, _, laws = heads[name]
            label = f"{name}-{stack.replace(' ', '')}"
            file = self.work / (label + ".peli")
            file.write_text(f"{head} {stack} {laws};")
            return claim(file, self.work / (label + "-claim"))

        cases = [(name, f"stack {heads[name][1]}") for name in names]
        cases += [(name, "") for name in names]
        cases += [(name, f"stack {heads[name][1] - 16}") for name in less]
        with ThreadPoolExecutor(2) as pool:
            for (name, stack), law in zip(cases, pool.map(contract, cases)):
                bound = heads[name][1]
                shown = self.run_bare(*self.go, "--identify", law).stdout
                pin = json.loads(shown)["Claim"]
                with self.subTest(name=name, stack=stack):
                    same = stack == f"stack {bound}" or (not stack and bound == 4096)
                    failure = None if same else "hypotheses"
                    self.verify(law, pin, kept[name], failure=failure)

    def test_vector_scan(self):
        source = (CORE / "examples/line_end.pel").read_bytes()
        head = source[: source.index(b"{")].decode().strip()
        law = self.work / "scan.peli"
        law.write_text(head + ";")
        export, package = self.work / "scan-export", self.work / "scan-pack"
        with Session(BIN, ROOT / "prover/theories") as session:
            session.check(source, output=export, interface=law.read_bytes())
        package.mkdir()
        pack(export, package)
        body = (package / "body.bin").read_bytes()
        words = [w for (w,) in struct.iter_unpack("<I", body)]
        loads = [i for i, w in enumerate(words) if w & 0xFFE00C00 == 0x3CE00800]
        self.assertTrue(loads)
        profile = claim(law, self.work / "scan-claim")
        shown = self.run_bare(*self.go, "--identify", profile).stdout
        pin = json.loads(shown)["Claim"]
        self.verify(profile, pin, package)
        words[loads[0]] ^= 1 << 5
        (package / "body.bin").write_bytes(struct.pack(f"<{len(words)}I", *words))
        self.verify(profile, pin, package, failure="")

    def test_system_calls_need_their_own_claim(self):
        head = "fn send(s: &[u8]) -> usize"
        law = "ensures result <= s.len()"
        path = self.work / "send.pel"
        path.write_text(
            f"""use system;
pub {head} with io {law}
{{
    let (sent, error) = write(OUTPUT, s);
    if error != 0 {{ return 0; }}
    return sent;
}}
"""
        )
        plain = f"{head} {law} {{ return s.len(); }}".encode()
        interface = self.work / "send.peli"
        interface.write_text(f"{head} {law};")
        profile = claim(interface, self.work / "send-claim")
        shown = self.run_bare(*self.go, "--identify", profile).stdout
        pin = json.loads(shown)["Claim"]
        with Session(BIN, ROOT / "prover/theories") as session:
            export, package = self.work / "plain", self.work / "plain-pack"
            session.check(plain, output=export, interface=interface.read_bytes())
            package.mkdir()
            pack(export, package)
            self.verify(profile, pin, package)
            for kernel, call in (("linux", 0xD4000001), ("macos", 0xD4001001)):
                with self.subTest(kernel=kernel):
                    used = imports(path, kernel)
                    source = session.choose(path.read_bytes(), "send", used)
                    export = self.work / kernel
                    session.check(source, output=export)
                    session.receive(source, export)
                    body = (export / "body.bin").read_bytes()
                    self.assertIn(call.to_bytes(4, "little"), body)
                    with self.assertRaisesRegex(Rejected, "at byte 16 is a call"):
                        session.check(plain, body)
                    with self.assertRaises(Rejected):
                        session.receive(plain, export)
                    with self.assertRaisesRegex(Rejected, "contract"):
                        session.check(source, interface=interface.read_bytes())
                    offered = self.work / (kernel + "-pack")
                    offered.mkdir()
                    pack(export, offered)
                    self.verify(profile, pin, offered, failure="")
                    shutil.copy(export / "body.bin", package)
                    self.verify(profile, pin, package, failure="differs")

    def test_numeric_policy(self):
        root = CORE / "examples"
        relation = root / "parse_index/numeral.pel"
        selected = claim(relation, self.work / "numeral", "--fold")
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        source = (root / "parse_index.pel").read_bytes()
        reverse = source.replace(b"c < b'0' || c > b'9'", b"c > b'9' || c < b'0'")
        self.assertNotEqual(reverse, source)
        images = set()
        with Session(BIN, ROOT / "prover/theories") as session:
            law = relation.read_bytes()
            session.check(reverse, fold=law)
            (scalar,) = session.compiler.render(
                ("body.bin",), "compile-scalar", reverse, OUTPUT
            )
            for name, impl, image in (
                ("ascending", source, None),
                ("descending", reverse, scalar),
            ):
                export = self.work / (name + "-export")
                session.check(impl, image=image, output=export, fold=law)
                package = self.work / name
                package.mkdir()
                pack(export, package)
                images.add(self.verify(selected, pin, package)["Image"])
        self.assertEqual(len(images), 2)
        switched = self.choose(
            "fast", 1, selected, self.work / "ascending", self.work / "descending"
        )
        self.verify(selected, pin, switched)
        other = claim(root / "read_be32/word.pel", self.work / "word", "--fold")
        self.verify(other, pin, package, failure="differs from the selected claim")
        shutil.copyfile(self.work / "ascending/body.bin", package / "body.bin")
        self.verify(selected, pin, package, failure="differs from the proved image")

    def test_projected_search(self):
        contract = CORE / "examples/field_end/interface.peli"
        profile = claim(contract, self.work / "claim", "--caller")
        pin = json.loads(self.run_bare(*self.go, "--identify", profile).stdout)["Claim"]
        bundle = compile_example("fields", self.work, "find_from", "field_end")
        self.verify(profile, pin, bundle)

    def test_direct_expression(self):
        selected = claim(
            SOURCE / "product.thy", self.work / "product", "--theory", "product"
        )
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        self.assertNotEqual(self.pin, pin)
        own = self.work / "independent"
        self.run_bare(*PY, self.bare / "statement.py", self.profile, own)
        issued = json.loads(self.run_bare(*self.go, "--identify", own).stdout)
        self.assertNotEqual(pin, issued["Claim"])
        forms = ["007c019bc0035fd6", "e80301aa007c089bc0035fd6"]
        for i, code in enumerate(forms):
            other = self.author(own, self.work / f"form{i}", code, "--word")
            a = self.verify(own, issued["Claim"], other)
            b = self.verify(selected, pin, other, both=False)
            self.assertEqual(a["Evidence"], b["Evidence"])
            self.assertEqual(a["Target"], b["Target"])
            self.assertNotEqual(a["Policy"], b["Policy"])

    def caller(self, name, declaration, *sources):
        dest = self.work / name
        subprocess.run(
            [
                *PY,
                CORE / "offer.py",
                "caller",
                declaration,
                *sources,
                dest,
                "--bin",
                BIN,
            ],
            check=True,
        )
        return dest

    def compose(self, selected, wrapper, package, name):
        out = self.work / name
        self.run_bare(*PY, self.bare / "compose.py", selected, wrapper, package, out)
        return out

    def test_arbitrary_names_in_a_callee(self):
        caller = self.work / "wrapper.pel"
        caller.write_text(
            "fn scale(x: usize) -> usize requires x < 256 ensures result == x + x { return twice(x); }"
        )
        contract = caller.with_suffix(".peli")
        contract.write_text("fn scale(x: usize) -> usize requires x < 256 ensures result == x + x;")
        wrapper = self.caller("wrapped", SOURCE / "double.peli", caller)
        selected = claim(contract, self.work / "scale", "--caller")
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        proofs = set()
        for i, package in enumerate((self.build, self.hand, self.raw)):
            out = self.compose(selected, wrapper, package, f"wrapped{i}")
            self.verify(selected, pin, out, both=(i == 2))
            proofs.add(sha(sorted(out.glob("*.holproof"))[-1]))
        self.assertEqual(len(proofs), 1)

    def test_leaf_and_caller_share_a_claim(self):
        interface = CORE / "examples/try_encode/interface.peli"
        selected = claim(interface, self.work / "record", "--caller")
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        joined = compile_example("joined", self.work, "encode_record", "try_encode")
        direct = compile_example("direct", self.work, "try_encode")
        wrapper = self.caller("adapter", interface)
        adapted = self.compose(selected, wrapper, direct, "entry")
        self.assertEqual(sha(direct / "body.bin"), sha(adapted / "body.bin"))
        first = self.verify(selected, pin, joined)
        second = self.verify(selected, pin, adapted)
        self.assertEqual(first["Claim"], second["Claim"])
        self.assertNotEqual(first["Evidence"], second["Evidence"])
        self.verify(selected, pin, direct, failure="")
        wrong = self.compose(selected, wrapper, self.hand, "wrong")
        self.verify(selected, pin, wrong, failure="")

    def test_only_outer_contract_is_local(self):
        selected = claim(
            CORE / "examples/same_key/interface.peli", self.work / "keys", "--caller"
        )
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        pkg = compile_example("compare", self.work, "common", "equal", "same_key")
        self.verify(selected, pin, pkg)
        src = CORE / "examples"
        wrapper = self.caller(
            "two",
            src / "common/interface.peli",
            src / "equal/main.pel",
            src / "same_key/main.pel",
        )
        leaf = compile_example("common", self.work, "common")
        independent = self.compose(selected, wrapper, leaf, "same")
        self.assertEqual(sha(pkg / "body.bin"), sha(independent / "body.bin"))
        self.verify(selected, pin, independent, both=False)

    def routes(self):
        support = self.library.parent / "routing"
        if support.is_dir():
            return support
        subprocess.run(
            [*PY, CORE / "offer.py", "routing", support, "--bin", BIN], check=True
        )
        return support

    def choose(self, name, register, profile, first, second):
        return self.dispatch("choose", name, register, profile, first, second)

    def route(self, name, register, zero, other, *packages):
        mode = "link" if packages else "claim"
        return self.dispatch(mode, name, register, zero, other, *packages)

    def dispatch(self, mode, name, register, *parts):
        out = self.work / name
        self.run_bare(
            *PY,
            self.bare / "dispatch.py",
            mode,
            self.routes(),
            str(register),
            *parts,
            out,
        )
        return out

    def native(self, stem, sources, routines):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in (
            "darwin",
            "linux",
        ):
            self.skipTest("native AArch64 required")
        target = "macos" if sys.platform == "darwin" else "linux"
        program = self.work / stem
        objects = []
        for symbol, _, _, package in routines:
            obj = self.work / (symbol + ".o")
            obj.write_bytes(
                subprocess.check_output(
                    [BIN / "pel-receive", "--object", target, symbol],
                    input=(package / "body.bin").read_bytes(),
                )
            )
            objects.append(obj)
        subprocess.run(
            [
                "cc",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-O2",
                *(CORE / "tests" / src for src in sources),
                *objects,
                "-o",
                program,
            ],
            check=True,
        )
        for symbol, profile, chosen, package in routines:
            report = self.verify(
                profile,
                chosen,
                package,
                "--linked",
                program,
                symbol,
                cold=symbol == routines[0][0],
            )
            self.assertEqual(report["Linked"], sha(program))
            self.assertEqual(report["Symbol"], symbol)
        return program

    def test_linked_code(self):
        selected = claim(
            SOURCE / "product.thy", self.work / "native", "--theory", "product"
        )
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        first = self.author(selected, self.work / "a", "007c019bc0035fd6", "--word")
        second = self.author(
            selected, self.work / "b", "e80301aa007c089bc0035fd6", "--word"
        )
        both = self.route("combined", 2, self.profile, selected)
        choice = json.loads(self.run_bare(*self.py, "--identify", both).stdout)["Claim"]
        generated = self.route(
            "generated", 2, self.profile, selected, self.build, first
        )
        external = self.route("external", 2, self.profile, selected, self.hand, second)
        self.assertNotEqual(sha(generated / "body.bin"), sha(external / "body.bin"))
        switched = self.choose("switched", 0, self.profile, self.build, self.raw)
        multiplied = self.choose("multiplied", 1, selected, first, second)
        routines = [
            ("compiled_twice", self.profile, self.pin, self.build),
            ("multiply_twice", self.profile, self.pin, self.hand),
            ("move_twice", self.profile, self.pin, self.raw),
            ("product_a", selected, pin, first),
            ("product_b", selected, pin, second),
            ("choose_a", both, choice, generated),
            ("choose_b", both, choice, external),
            ("same_twice", self.profile, self.pin, switched),
            ("same_product", selected, pin, multiplied),
        ]
        program = self.native("native-test", ["submit.c"], routines)
        item = self.item(both, choice, external, "--linked", program, "choose_b")
        self.submit(item)
        repeat = self.submit(item)
        self.assertEqual(repeat["ReusedFiles"], repeat["Result"]["Files"] - 1)
        self.submit({**item, "Linked": "0" * 64}, "wrong requested executable")
        reason = "linked bytes differ"
        if (
            repeat["Result"]["Platform"] == "linux-arm64"
            and (generated / "body.bin").stat().st_size != repeat["Result"]["Bytes"]
        ):
            reason = "expected an ELF function of the proved size"
        self.submit({**item, "Symbol": "choose_a"}, reason)
        self.assertEqual(self.submit(item), repeat)
        for profile, identifier, package in (
            (selected, pin, first),
            (self.profile, self.pin, self.raw),
            (both, choice, external),
        ):
            reply = self.submit(self.item(profile, identifier, package))
            self.assertEqual(reply["ReusedFiles"], 3)
            self.assertEqual(reply["Result"]["Claim"], identifier)
        self.assertEqual(self.submit(item), repeat)
        self.verify(
            self.profile,
            self.pin,
            self.raw,
            "--linked",
            program,
            "multiply_twice",
            failure="linked bytes differ",
        )
        subprocess.run([program], check=True)
        code = (external / "body.bin").read_bytes()
        executable = program.read_bytes()
        self.assertEqual(executable.count(code), 1)
        changed = self.work / "changed"
        changed.write_bytes(executable.replace(code, bytes([code[0] ^ 1]) + code[1:]))
        self.submit({**item, "Executable": str(changed)}, "wrong requested executable")
        self.verify(
            both,
            choice,
            external,
            "--linked",
            changed,
            "choose_b",
            failure="linked bytes differ",
        )

    def test_conditional_refusals(self):
        selected = self.route("valid", 3, self.profile, self.profile)
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        package = self.route(
            "branch", 3, self.profile, self.profile, self.hand, self.raw
        )
        self.verify(selected, pin, package, both=False)
        changed = self.route("other", 4, self.profile, self.profile)
        altered = json.loads(self.run_bare(*self.go, "--identify", changed).stdout)[
            "Claim"
        ]
        self.assertNotEqual(pin, altered)
        self.verify(changed, altered, package, failure="TRANS")
        body = package / "body.bin"
        original = body.read_bytes()
        for mask in (1, 32):
            body.write_bytes(bytes([original[0] ^ mask]) + original[1:])
            self.verify(
                selected,
                pin,
                package,
                failure="differs from the proved image",
                both=(mask == 32),
            )
        bad = self.work / "bad"
        result = self.run_bare(
            *PY,
            self.bare / "dispatch.py",
            "choose",
            self.routes(),
            "1",
            self.profile,
            self.raw,
            package,
            bad,
            check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("component byte differs", result.stderr)
        self.assertFalse(bad.exists())
        other = shutil.copytree(self.profile, self.work / "mismatch")
        extend(other / "machine.holproof", EXTRA)
        result = self.run_bare(
            *PY,
            self.bare / "dispatch.py",
            "claim",
            self.routes(),
            "2",
            self.profile,
            other,
            bad,
            check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("different claim targets", result.stderr)
        self.assertFalse(bad.exists())

    def test_linked_reader(self):
        examples = CORE / "examples"
        claims = {}
        packages = {}
        folds = {"parse_index": "numeral", "read_be32": "word"}
        calls = {
            "next_line": ("find_from", ["next_line"]),
            "field_end": ("find_from", ["field_end"]),
            "token_is": ("common", ["equal", "token_is"]),
            "field_is": ("common", ["equal", "field_is"]),
        }
        fields = {
            "field_index": ("parse_index", "main"),
            "read_size": ("read_be32", "main"),
            "field_loop": ("parse_index", "loop"),
            "operand": ("parse_index", "main"),
            "refers_back": ("parse_index", "main"),
        }
        between = {"refers_back": ["operand/main.pel"]}

        free = queue.Queue()

        def export(name, source, **options):
            folder = self.work / (name + "-export")
            session = free.get()
            try:
                session.check(source, output=folder, **options)
            finally:
                free.put(session)
            packages[name] = self.work / (name + "-pack")
            packages[name].mkdir()
            pack(folder, packages[name])
            shutil.rmtree(folder)

        tasks = []
        for name, (leaf, body) in fields.items():
            outer = "field_index" if name == "field_loop" else name
            rule = examples / leaf / (folds[leaf] + ".pel")
            if name == outer:
                claims[name] = claim(
                    examples / name / "interface.peli",
                    self.work / (name + "-claim"),
                    "--caller",
                    "--relation",
                    rule,
                )
            source, interface, *callers = [
                declare([rule.read_bytes()], (examples / path).read_bytes())
                for path in (
                    f"{leaf}/main.pel",
                    f"{leaf}/interface.peli",
                    *between.get(name, ()),
                    f"{outer}/{body}.pel",
                )
            ]
            tasks.append((name, source, {"interface": interface, "callers": callers}))
        for name, rule in folds.items():
            policy = examples / name / (rule + ".pel")
            claims[name] = claim(policy, self.work / (name + "-claim"), "--fold")
            source = (examples / (name + ".pel")).read_bytes()
            tasks.append((name, source, {"fold": policy.read_bytes()}))
        steps = {name: [step + "/main" for step in calls[name][1]] for name in calls}
        steps["loop"] = ["equal/main", "field_is/loop"]
        for name, callers in steps.items():
            leaf = "common" if name == "loop" else calls[name][0]
            if name != "loop":
                policy = examples / name / "interface.peli"
                claims[name] = claim(policy, self.work / (name + "-claim"), "--caller")
            options = {
                "interface": (examples / leaf / "interface.peli").read_bytes(),
                "callers": [(examples / (c + ".pel")).read_bytes() for c in callers],
            }
            tasks.append((name, (examples / (leaf + ".pel")).read_bytes(), options))
        theories = ROOT / "prover/theories"
        with (
            Session(BIN, theories) as left,
            Session(BIN, theories) as right,
            ThreadPoolExecutor(2) as pool,
        ):
            free.put(left)
            free.put(right)
            for done in [pool.submit(export, n, s, **o) for n, s, o in tasks]:
                done.result()
        loop = packages["loop"]

        selections = [
            ("number", 2, "parse_index", "read_be32"),
            ("boundary", 4, "field_end", "next_line"),
            ("value", 7, "number", "boundary"),
            ("inspect", 6, "token_is", "value"),
        ]
        for name, slot, zero, other in selections:
            claims[name] = self.route(
                name + "-claim", slot, claims[zero], claims[other]
            )
        selected = claims["inspect"]
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        for name, slot, zero, other in selections:
            packages[name] = self.route(
                name + "-pack",
                slot,
                claims[zero],
                claims[other],
                packages[zero],
                packages[other],
            )
        package = packages["inspect"]
        field = claims["field_is"]
        field_pin = json.loads(self.run_bare(*self.go, "--identify", field).stdout)[
            "Claim"
        ]
        self.verify(field, field_pin, loop)
        self.assertNotEqual(
            sha(loop / "body.bin"), sha(packages["field_is"] / "body.bin")
        )
        numbers = []
        for name in ("field_index", "read_size", "operand", "refers_back"):
            shown = self.run_bare(*self.go, "--identify", claims[name]).stdout
            numbers.append(
                (name, claims[name], json.loads(shown)["Claim"], packages[name])
            )
        (_, index, index_pin, first), (_, size, size_pin, other), *_ = numbers
        self.verify(index, index_pin, packages["field_loop"])
        self.assertNotEqual(
            sha(first / "body.bin"), sha(packages["field_loop"] / "body.bin")
        )
        self.verify(index, index_pin, other, failure="")
        self.verify(size, size_pin, first, failure="")
        program = self.native(
            "reader",
            ["fields.c", "dispatch.c"],
            [
                ("inspect", selected, pin, package),
                ("field_is", field, field_pin, packages["field_is"]),
                *numbers,
            ],
        )
        parts = sorted(package.glob("*.holproof"))
        exercise(self, program, [parts[0], parts[len(parts) // 2], parts[-1]])
        pair = self.route("more-claim", 5, selected, claims["value"])
        other = packages["value"]
        large = self.route("more", 5, selected, claims["value"], package, other)
        report = json.loads(self.run_bare(*self.go, "--identify", pair).stdout)
        self.verify(pair, report["Claim"], large)
        self.assertLessEqual(len(list(large.glob("*.holproof"))), 64)

    def test_reverse_substitution(self):
        transfer = self.library / "reverse"
        leaf = claim(
            CORE / "examples/copy_bytes/interface.peli",
            self.work / "transfer",
            "--callee",
        )
        leaf_pin = json.loads(self.run_bare(*self.go, "--identify", leaf).stdout)[
            "Claim"
        ]
        self.verify(leaf, leaf_pin, transfer)
        selected = claim(
            CORE / "examples/read_value/interface.peli",
            self.work / "reader",
            "--caller",
        )
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        src = CORE / "examples"
        partial = self.caller(
            "reading", src / "copy_bytes/interface.peli", src / "read_value/main.pel"
        )
        alternate = self.compose(selected, partial, transfer, "reversed")
        replaced = self.verify(selected, pin, alternate)
        default = compile_example("read", self.work, "copy_bytes", "read_value")
        original = self.verify(selected, pin, default, both=False)
        self.assertNotEqual(original["Image"], replaced["Image"])
        caller = (partial / "front1.bin").read_bytes()
        self.assertEqual(caller, (self.work / "read-export/front1.bin").read_bytes())
        self.assertEqual(
            sha(partial / "caller1.holproof"), sha(default / "009.holproof")
        )
        self.assertEqual(
            (alternate / "body.bin").read_bytes(),
            caller + (transfer / "body.bin").read_bytes(),
        )
        shutil.copyfile(default / "body.bin", alternate / "body.bin")
        self.verify(
            selected,
            pin,
            alternate,
            failure="differs from the proved image",
            both=False,
        )

    def test_replay_session(self):
        profile = shutil.copytree(self.profile, self.work / "fixed")
        package = shutil.copytree(self.raw, self.work / "edited")
        edited = self.author(
            profile, self.work / "different-code", "ee0300aac0010e8bc0035fd6"
        )

        def request(path):
            return json.loads(self.run_bare(*self.py, "--request", path).stdout)

        initial, changed = request(package), request(edited)
        first = self.verify(profile, self.pin, package, both=False)
        next_report = self.verify(profile, self.pin, edited)
        with ExitStack() as stack:
            workers = [
                stack.enter_context(self.worker(command, "--serve", profile, self.pin))
                for command in (self.go, self.py)
            ]
            headers = [json.loads(p.stdout.readline()) for p in workers]
            self.assertEqual(headers[0], headers[1])
            header = headers[0]
            self.assertFalse(header["Accepted"])
            self.assertEqual(header["Claim"], self.pin)

            def send(item, expected=None, hits=None):
                reply = self.submit(item, "" if expected is None else None, workers)
                if expected is not None:
                    self.assertEqual(reply["Result"], expected, reply["Error"])
                    self.assertEqual(reply["ReusedFiles"], hits)
                    self.assertGreaterEqual(reply["ReusedSteps"], header["Steps"])
                return reply

            send(initial, first, 4)
            shutil.rmtree(profile)
            send(initial, first, 6)
            send(changed, next_report, 6)
            send({})
            send({**initial, "Image": changed["Image"]})
            send({**initial, "Evidence": changed["Evidence"]})
            send(initial, first, 6)
            image = package / "body.bin"
            data = image.read_bytes()
            image.write_bytes((edited / "body.bin").read_bytes())
            send(initial)
            send(request(package))
            image.write_bytes(data)
            for i in range(3):
                file = package / f"{i:03}.holproof"
                original = file.read_bytes()
                file.write_bytes(original[:-1])
                send(initial)
                send(request(package))
                file.write_bytes(original)
                send(initial, first, 6)
            dependency = package / "000.holproof"
            saved = dependency.read_bytes()
            dependency.write_bytes(
                b"pel-hol-4\n" + EXTRA + b"end\n"
            )
            send(request(package))
            extend(dependency, EXTRA, saved)
            replaced = request(package)
            send(initial)
            comparison = self.verify(self.profile, self.pin, package, both=False)
            self.assertNotEqual(comparison["Evidence"], first["Evidence"])
            send(replaced, comparison, 4)
            dependency.write_bytes(saved)
            send(initial, first, 4)
            send(
                request(self.hand),
                self.verify(self.profile, self.pin, self.hand, both=False),
                5,
            )
            send(initial, first, 5)
            for worker in workers:
                worker.stdin.close()
                self.assertEqual(worker.wait(timeout=15), 0)

    def test_batch_context(self):
        profile = shutil.copytree(self.profile, self.work / "profile")
        item = self.item(profile, self.pin, self.raw)
        first = self.submit(item)["Result"]
        reply = self.submit(item)
        self.assertEqual(reply["Result"], first)
        self.assertEqual(reply["ReusedFiles"], first["Files"] - 1)
        for field in ("Image", "Evidence", "Claim"):
            self.submit(
                {**item, field: "f" * 64},
                "wrong requested"
                if field != "Claim"
                else "differs from the selected claim",
            )
        self.submit({**item, "Symbol": "ghost"}, "invalid request")
        self.submit({**item, "Unknown": "ignored"}, "invalid request")
        self.submit({**item, "Profile": None}, "invalid request")
        self.submit({**item, "Evidence": item["Evidence"].upper()}, "invalid digest")
        self.submit(json.dumps(item) + " " * 65536, "")
        self.submit(json.dumps(item) + "{}", "")
        self.submit(json.dumps(item)[:-1] + ', "Image":"' + item["Image"] + '"}', "")
        for name in (
            "base.holproof",
            "arm.holproof",
            "machine.holproof",
            "policy.holproof",
            "predicate",
        ):
            path = profile / name
            original = path.read_bytes()
            path.write_bytes(original[:-1])
            self.submit(item, "")
            path.write_bytes(original)
            self.assertEqual(self.submit(item), reply)
        alias = self.work / "second"
        shutil.copytree(profile, alias)
        self.assertEqual(self.submit({**item, "Profile": str(alias)}), reply)

    def test_controlled_inputs(self):
        self.verify(
            self.profile,
            self.pin,
            self.raw,
            "--image",
            self.hand / "body.bin",
            failure="wrong requested image",
            cold=True,
        )
        swapped = shutil.copytree(self.raw, self.work / "swapped")
        shutil.copyfile(self.hand / "body.bin", swapped / "body.bin")
        self.verify(
            self.profile, self.pin, swapped, failure="differs from the proved image"
        )
        other = shutil.copytree(self.profile, self.work / "other")
        extend(other / "machine.holproof", EXTRA)
        self.verify(
            other, self.pin, self.raw, failure="differs from the selected claim"
        )
        changed = self.work / "different.peli"
        changed.write_bytes(
            (SOURCE / "double.peli").read_bytes().replace(b"x + x", b"x + 1")
        )
        local = claim(changed, self.work / "different")
        self.verify(
            local,
            self.pin,
            self.raw,
            failure="differs from the selected claim",
            both=False,
        )
        new_pin = json.loads(self.run_bare(*self.go, "--identify", local).stdout)[
            "Claim"
        ]
        self.verify(local, new_pin, self.raw, failure="TRANS")

    def test_final_conclusion(self):
        pkg = shutil.copytree(self.raw, self.work / "forged")
        proof = pkg / "002.holproof"
        lines = proof.read_text("ascii").splitlines()
        label, _, index, goal = lines[-2].split()
        self.assertEqual((label, lines[-1]), ("theorem", "end"))
        lines[-3] = "ASSUME " + goal
        proof.write_text("\n".join(lines) + "\n")
        self.verify(self.profile, self.pin, pkg, failure="hypotheses")
        proof.write_bytes(
            b"pel-hol-4\nbegin\nta bool\nta fun 0 0\nta fun 0 1\nc T 0\nc = 2\na 1 0\na 2 0\nREFL 0\ntheorem applies 0 3\nend\n"
        )
        self.verify(
            self.profile, self.pin, pkg, failure="wrong final predicate", cold=True
        )
        extend(
            proof,
            f"theorem second {index} {goal}\n".encode(),
            (self.raw / proof.name).read_bytes(),
        )
        self.verify(
            self.profile, self.pin, pkg, failure="single final theorem", both=False
        )
        proof.write_bytes((self.raw / proof.name).read_bytes()[:-1])
        self.verify(self.profile, self.pin, pkg, failure="cut short", both=False)
        proof.write_bytes(
            (self.raw / proof.name).read_bytes().replace(b"EQMP", b"CERTIFY", 1)
        )
        self.verify(self.profile, self.pin, pkg, failure="CERTIFY")
        proof.unlink()
        proof.symlink_to(self.raw / proof.name)
        self.verify(self.profile, self.pin, pkg, failure="invalid", both=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, default=BIN)
    parser.add_argument("-k", action="append", default=[])
    args, other = parser.parse_known_args()
    BIN = args.bin.resolve()
    switches.begin(BIN, shared_cache())
    other += choose(parser, Submission, args.k)
    unittest.main(argv=[sys.argv[0], *other], verbosity=2)
