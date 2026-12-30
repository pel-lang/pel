import importlib.util
from pathlib import Path
import sys
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check import replay
from verify import ROOT, Refused, Session, digest, expand


BIN = ROOT / "target/release"
REFERENCE = b"""
define admitted = T;
define expected = T;
define request (image:bytes) = image = image;
"""
DEMANDS = b"""
define possible = T;
define safe_steps = T;
define laws = T;
define guaranteed (image:bytes) = image = image;
define offered = T;
define definition_ok = T;
"""
SOURCE = b"theorem source_valid: definition_ok proof simp [definition_ok_def] qed\n"
LITERALS = """
define fixed_a = Byte 1 (Byte 2 (Byte 3 (Byte 4 End)));
define fixed_b = Byte 5 (Byte 6 (Byte 7 (Byte 8 End)));
define fixed_c = Byte 9 (Byte 10 (Byte 11 (Byte 12 End)));
"""
FORM = """!u v. extent u = 4 ==> extent v = 8 ==>
    claim (join fixed_a (join fixed_a (join u (join fixed_b (join v (join fixed_c End))))))"""
IMAGE = bytes(range(1, 5)) * 2 + b"data" + bytes(range(5, 9)) + b"moredata" + bytes(range(9, 13))


def fixture(session, form=FORM, *, early=False, literals=LITERALS, delivered="layouts guaranteed",
            legacy=False, label="delivered_layout"):
    base = session.base
    reference, _ = session.reference.build("reference", base, [REFERENCE])
    common = [*base, reference]
    demands, _ = session.demands.build("demands", common, [DEMANDS])
    source, _ = session.source.build("source", [*common, demands], [SOURCE], "source_valid")
    layout = f"define layouts (claim:bytes -> bool) = {form};\n"
    piece, _ = session.candidate.build(
        "piece00", common, [(literals + (layout if early else "")).encode()], piece=True
    )
    statement = """theorem exact_image: layouts request
proof unfold [layouts_def, request_def]; intro; simp qed
"""
    if legacy:
        statement = """define body = join fixed_a End;
theorem exact_image: request body proof simp [request_def] qed
"""
        delivered = "guaranteed body"
        label = "delivered"
    candidate, _ = session.candidate.build(
        "candidate", common, [(statement if early else layout + statement).encode()],
        "exact_image", pieces=(piece,),
    )
    dependencies = [*common, demands, source, candidate]
    delivery = f"""theorem {label}: {delivered}
proof unfold [layouts_def, guaranteed_def, request_def]; intro; simp qed
"""
    result, _ = session.delivery.build("delivery", dependencies, [delivery.encode()], label)
    return [*dependencies, result]


def cases(session):
    good = fixture(session)
    yield "good", good, IMAGE, None
    yield "other-gaps", good, IMAGE[:8] + b"test" + IMAGE[12:16] + bytes(8) + IMAGE[24:], None
    for index in (7, 12, 24):
        altered = bytearray(IMAGE)
        altered[index] ^= 1
        yield f"fixed-{index}", good, bytes(altered), "different image"
    yield "short", good, IMAGE[:-4], "exceeds"
    yield "long", good, IMAGE + bytes(4), "different image"
    yield "early", fixture(session, early=True), IMAGE, "candidate must define layouts"
    yield "wrong-delivery", fixture(session, delivered="layouts request"), IMAGE, "statement of delivered_layout"
    yield "wrong-label", fixture(session, label="delivered"), IMAGE, "expected delivered_layout"
    yield "legacy", fixture(session, legacy=True), IMAGE[:4], None
    for name, before, after, reason in (
        ("zero", "= 4", "= 0", "invalid layout extent"),
        ("unaligned", "= 4", "= 3", "invalid layout extent"),
        ("expression", "= 4", "= 2 + 2", "invalid layout extent"),
        ("noncanonical", "= 4", "= BIT0 (BIT0 (BIT1 (BIT0 0)))", "not normal"),
        ("wrong-order", "extent u", "extent v", "ordered layout extents"),
        ("constraint", "claim ", "u = v ==> claim ", "layout expression"),
        ("repeated", "join v", "join u", "unexpected layout gap"),
        ("swapped", "join u", "join v", "unexpected layout gap"),
        ("adjacent", "join fixed_b (join v", "join v (join fixed_b", "unexpected layout gap"),
        ("leading", "join fixed_a (join fixed_a (join u", "join u (join fixed_a (join fixed_a", "unexpected layout gap"),
        ("trailing", "join v (join fixed_c End)", "join fixed_c (join v End)", "incomplete layout"),
        ("missing", "join v", "join fixed_a", "incomplete layout"),
        ("unnamed", "join fixed_b", "join (join fixed_b End)", "named byte fragment"),
    ):
        yield name, fixture(session, FORM.replace(before, after)), IMAGE, reason
    for name, literal in (("empty", "End"), ("partial", "Byte 5 End")):
        text = LITERALS.replace("Byte 5 (Byte 6 (Byte 7 (Byte 8 End)))", literal)
        yield name, fixture(session, literals=text), IMAGE, "invalid layout fragment"
    policy, _ = session.policies.build("policy", session.base, [b"define policy (x:bytes) = T;"])
    client, _ = session.clients.build(
        "client", [*good, policy], [b"theorem applies: policy End proof simp [policy_def] qed"], "applies"
    )
    yield "policy", [*good, policy, client], IMAGE, "direct execution proof"


class LayoutReplay(unittest.TestCase):
    def test_layouts(self):
        spec = importlib.util.spec_from_file_location("hol", ROOT / "hol/check.py")
        kernel = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(kernel)
        with Session(BIN, ROOT / "prover/theories", cache=None) as session:
            pins = tuple(proof.sha for proof in session.base)
            binary = session.store / "layout.bin"
            saved = ()
            for name, proofs, image, error in cases(session):
                with self.subTest(name=name):
                    binary.write_bytes(image)
                    if error is None:
                        receipt = session.accept(session.store, proofs, None, time.perf_counter(), "received", binary=binary)
                        self.assertTrue(receipt["OK"])
                        self.assertEqual(receipt.get("Layout", False), name != "legacy")
                        self.assertEqual(receipt["Image"], digest(image))
                    else:
                        with self.assertRaises(Refused):
                            session.accept(session.store, proofs, None, time.perf_counter(), "received", binary=binary)
                    rows = expand(proofs)
                    parts = [arg for proof in rows for arg in (str(proof.path), proof.sha)]
                    args = [str(binary), digest(image), "--pieces", str(len(rows) - len(proofs)), *parts]
                    model = len(proofs), pins, saved
                    try:
                        if error is None:
                            saved = replay.replay(kernel, *args, model=model)
                        else:
                            with self.assertRaisesRegex(kernel.Bad, error):
                                replay.replay(kernel, *args, model=model)
                    finally:
                        kernel.Stream.cur = None
                        kernel.clear_terms()
                        kernel.enter(())
            kernel.enter(saved)
            with self.assertRaisesRegex(kernel.Bad, "missing model equation"):
                replay.layout_equations(kernel, saved[:4])
            for name in ("join_def", "extent_def", "plus_one_suc", "arith_suc_0", "arith_suc_b0", "arith_suc_b1"):
                other = "arith_suc_0" if name != "arith_suc_0" else "arith_suc_b0"
                with self.subTest(name=name), patch.dict(kernel.named, {name: kernel.named[other]}):
                    with self.assertRaises(kernel.Bad):
                        replay.layout_equations(kernel, saved)


if __name__ == "__main__":
    unittest.main()
