from contextlib import closing
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author import hol, splice
from verify import HERE, ROOT, Prover, Worker

BIN = ROOT / "target/release"
GO = BIN / "pel-accept"
LEFT = "Byte 1 (Byte 2 End)"
RIGHT = "Byte 3 (Byte 4 End)"


def fixture(root):
    profile = root / "profile"
    profile.mkdir()
    (profile / "predicate").write_text("chained\n")
    with closing(Worker(BIN / "pel-prover", "--worker")) as worker:
        prover = Prover(worker, root)

        def build(role, uses, text, *exports):
            return prover.build(role, uses, [text.encode()], *exports, piece=role == "piece00")[0]

        theories = ROOT / "prover/theories"
        base, _ = prover.build("base", [], [
            (theories / f"{name}.thy").read_bytes() for name in ("bool", "num", "tree", "arith")
        ])
        arm = build("arm", [base], "datatype bytes = End | Byte num bytes;")
        machine = build("machine", [base, arm], r"""
            primrec join:
              (!y. join End y = y) /\
              (!b x y. join (Byte b x) y = Byte b (join x y));
        """)
        shared = [base, arm, machine]
        policy = build("policy", shared, f"define chained image = image = join ({LEFT}) ({RIGHT});")
        for part in [*shared, policy]:
            shutil.copyfile(part.path, profile / part.path.name)
        imports = []
        components = []
        for prefix, body in (("left_", LEFT), ("right_", RIGHT)):
            reference = build("reference", shared, f"""
                define expected = {body};
                define request image = image = expected;
            """)
            piece = build("piece00", [*shared, reference], """
                theorem agree: request expected proof rewrite [request_def] qed
            """, "agree")
            candidate = build("candidate", [*shared, reference, piece], f"""
                define body = {body};
                theorem exact_image: request body
                proof
                  note ok agree
                  unfold_at ok [expected_def]
                  rewrite [body_def]; assumption
                qed
            """, "exact_image")
            source = root / prefix
            source.mkdir()
            components.append((prefix, source))
            for part in (reference, piece, candidate):
                shutil.copyfile(part.path, source / part.path.name)
            imports.append(build(prefix, shared, f"""
                define {prefix}expected = {body};
                define {prefix}request image = image = {prefix}expected;
                define {prefix}body = {body};
            """))
        connector = build("connector", [*shared, policy, *imports], rf"""
            define combined = join left_body right_body;
            theorem literals: left_body = {LEFT} /\ right_body = {RIGHT}
            proof split {{ rewrite [left_body_def] }} {{ rewrite [right_body_def] }} qed
            theorem connect: left_request left_body ==> right_request right_body ==> chained combined
            proof
              intro
              unfold_at h1 [left_request_def, left_expected_def]
              unfold_at h2 [right_request_def, right_expected_def]
              rewrite [chained_def, combined_def, h1, h2]
            qed
        """, "connect")
    return profile, components, connector.path


class Splice(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        cls.profile, cls.components, cls.connector = fixture(cls.root)
        cls.base = cls.profile / "base.holproof"
        cls.pin = json.loads(subprocess.check_output([GO, "--identify", cls.profile]))["Claim"]

    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=self.root)
        self.addCleanup(temp.cleanup)
        self.package = Path(temp.name)
        self.first = self.package / "000.holproof"
        self.first.write_bytes(b"pel-hol-4\nend\n")

    def write(self, components):
        return splice.write(self.package, components, self.connector, start=1, base=self.base)

    def test_pair(self):
        self.assertEqual(self.write(self.components), 9)
        self.assertEqual(self.first.read_bytes(), b"pel-hol-4\nend\n")
        self.assertIn(b"lemma left_piece00_agree ", (self.package / "002.holproof").read_bytes())
        self.assertIn(b"NAMED left_agree\n", (self.package / "003.holproof").read_bytes())
        self.assertIn(b"DEF right_body\n", (self.package / "007.holproof").read_bytes())
        body = bytes((1, 2, 3, 4))
        image = self.package / "body.bin"
        image.write_bytes(body)
        args = ["--verify", self.profile, self.pin, self.package]
        receipts = []
        for reader in ([GO], [sys.executable, "-IB", HERE / "check/submission.py"]):
            receipts.append(json.loads(subprocess.check_output([*reader, *args])))
        self.assertEqual(*receipts)
        self.assertTrue(receipts[0]["Accepted"])
        self.assertEqual(receipts[0]["Image"], hashlib.sha256(body).hexdigest())
        image.write_bytes(body[::-1])
        bad = subprocess.run([GO, *args], capture_output=True)
        self.assertEqual(bad.returncode, 1)
        self.assertIn(b"differs", bad.stderr + bad.stdout)

    def test_wrong_components_with_their_own_image(self):
        left, right = self.components
        self.write([(left[0], right[1]), (right[0], left[1])])
        (self.package / "body.bin").write_bytes(bytes((3, 4, 1, 2)))
        bad = subprocess.run(
            [GO, "--verify", self.profile, self.pin, self.package], capture_output=True
        )
        self.assertEqual(bad.returncode, 1)
        self.assertIn(b"007.holproof", bad.stderr + bad.stdout)

    def test_unrelated_true_theorem_about_the_same_body(self):
        left, right = self.components
        folder = shutil.copytree(left[1], self.root / "unrelated")
        file = folder / "candidate.holproof"
        body = dict(hol.declarations(file, {"body"}))["body"]
        t = hol.Trace({})
        t.define("body", body)
        wrong = t.refl(hol.const("body", hol.BYTES))
        t.line("theorem", "exact_image", wrong.index, t.term(wrong.term))
        file.write_text(t.text(), encoding="ascii")
        self.write([(left[0], folder), right])
        (self.package / "body.bin").write_bytes(bytes((1, 2, 3, 4)))
        bad = subprocess.run(
            [GO, "--verify", self.profile, self.pin, self.package], capture_output=True
        )
        self.assertEqual(bad.returncode, 1)
        self.assertIn(b"008.holproof", bad.stderr + bad.stdout)
        self.assertIn(b"EQMP", bad.stderr + bad.stdout)

    def test_missing_premise(self):
        with self.assertRaisesRegex(ValueError, "connector conclusion"):
            self.write(self.components[:1])
        self.assertEqual(list(self.package.iterdir()), [self.first])

    def test_premise_order(self):
        with self.assertRaisesRegex(ValueError, "connector premise"):
            self.write(self.components[::-1])
        self.assertEqual(list(self.package.iterdir()), [self.first])

    def test_duplicate_prefix(self):
        with self.assertRaisesRegex(ValueError, "distinct component"):
            self.write([self.components[0]] * 2)


if __name__ == "__main__":
    unittest.main()
