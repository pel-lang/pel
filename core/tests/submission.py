import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fields import exercise

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from offer import pack
from verify import OUTPUT, Session

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
SOURCE = CORE / "examples/submit"
BIN = ROOT / "target/release"
PY = (sys.executable, "-IB")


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
        cls.profile = claim(SOURCE / "double.peli", work / "claim")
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

    def setUp(self):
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

    def verify(self, profile, pin, package, *options, failure=None, both=True):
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
            self.verify(self.profile, self.pin, p, "--image", p / "body.bin")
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
        self.assertEqual(self.verify(local, pin, pkg)["Predicate"], "implements")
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

    def test_numeric_policy(self):
        root = CORE / "examples"
        relation = root / "parse_index/numeral.pel"
        selected = claim(relation, self.work / "numeral", "--fold")
        pin = json.loads(self.run_bare(*self.go, "--identify", selected).stdout)[
            "Claim"
        ]
        source = (root / "parse_index.pel").read_bytes()
        reverse = source.replace(b"c < b'0' || c > b'9'", b"c > b'9' || c < b'0'")
        images = set()
        with Session(BIN, ROOT / "prover/theories") as session:
            for name, impl in [("ascending", source), ("descending", reverse)]:
                export = self.work / (name + "-export")
                session.check(impl, output=export, fold=relation.read_bytes())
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
            "fn scale(x: u8) -> usize ensures result == x + x { return twice(x); }"
        )
        contract = caller.with_suffix(".peli")
        contract.write_text("fn scale(x: u8) -> usize ensures result == x + x;")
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
            report = self.verify(profile, chosen, package, "--linked", program, symbol)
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
        with (other / "machine.holproof").open("ab") as f:
            f.write(b"begin\nta bool\nc T 0\ndefine extra 0\n")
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
        }
        with Session(BIN, ROOT / "prover/theories") as session:
            for name in [*folds, *calls]:
                if name in folds:
                    leaf = name
                    policy = examples / name / (folds[name] + ".pel")
                    args = {"fold": policy.read_bytes()}
                    mode = "--fold"
                else:
                    leaf, steps = calls[name]
                    policy = examples / name / "interface.peli"
                    args = {
                        "interface": (examples / leaf / "interface.peli").read_bytes(),
                        "callers": [
                            (examples / step / "main.pel").read_bytes()
                            for step in steps
                        ],
                    }
                    mode = "--caller"
                claims[name] = claim(policy, self.work / (name + "-claim"), mode)
                folder = self.work / (name + "-export")
                session.check(
                    (examples / (leaf + ".pel")).read_bytes(), output=folder, **args
                )
                packages[name] = self.work / (name + "-pack")
                packages[name].mkdir()
                pack(folder, packages[name])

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
        program = self.native(
            "reader", ["fields.c", "dispatch.c"], [("inspect", selected, pin, package)]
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
            CORE / "examples/copy_bytes/interface.peli", self.work / "transfer"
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
        with subprocess.Popen(
            [*self.go, "--serve", profile, self.pin],
            cwd=self.bare,
            env={**os.environ, "PATH": str(self.bare)},
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        ) as worker:
            header = json.loads(worker.stdout.readline())
            self.assertFalse(header["Accepted"])
            self.assertEqual(header["Claim"], self.pin)

            def send(item, expected=None, hits=None):
                worker.stdin.write(json.dumps(item) + "\n")
                worker.stdin.flush()
                reply = json.loads(worker.stdout.readline())
                if expected is None:
                    self.assertFalse(reply["Result"]["Accepted"])
                    self.assertTrue(reply["Error"])
                else:
                    self.assertEqual(reply["Result"], expected, reply["Error"])
                    self.assertEqual(reply["ReusedFiles"], hits)
                    self.assertGreaterEqual(reply["ReusedSteps"], header["Steps"])
                    self.assertLess(reply["ReusedSteps"], expected["Steps"])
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
                b"pel-hol-3\nbegin\nta bool\nc T 0\ndefine extra 0\n"
            )
            send(request(package))
            dependency.write_bytes(saved + b"begin\nta bool\nc T 0\ndefine extra 0\n")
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
            worker.stdin.close()
            self.assertEqual(worker.wait(timeout=15), 0)

    def test_controlled_inputs(self):
        self.verify(
            self.profile,
            self.pin,
            self.raw,
            "--image",
            self.hand / "body.bin",
            failure="wrong requested image",
        )
        swapped = shutil.copytree(self.raw, self.work / "swapped")
        shutil.copyfile(self.hand / "body.bin", swapped / "body.bin")
        self.verify(
            self.profile, self.pin, swapped, failure="differs from the proved image"
        )
        other = shutil.copytree(self.profile, self.work / "other")
        with (other / "machine.holproof").open("ab") as f:
            f.write(b"begin\nta bool\nc T 0\ndefine extra 0\n")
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
        label, _, index, goal = lines[-1].split()
        self.assertEqual(label, "theorem")
        lines[-2] = "ASSUME " + goal
        proof.write_text("\n".join(lines) + "\n")
        self.verify(self.profile, self.pin, pkg, failure="hypotheses")
        proof.write_bytes(
            b"pel-hol-3\nbegin\nta bool\nta fun 0 0\nta fun 0 1\nc T 0\nc = 2\na 1 0\na 2 0\nREFL 0\ntheorem applies 0 3\n"
        )
        self.verify(self.profile, self.pin, pkg, failure="wrong final predicate")
        proof.write_bytes(
            (self.raw / proof.name).read_bytes()
            + f"theorem second {index} {goal}\n".encode()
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
    args, other = parser.parse_known_args()
    BIN = args.bin.resolve()
    unittest.main(argv=[sys.argv[0], *other], verbosity=2)
