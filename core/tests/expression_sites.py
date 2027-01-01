import hashlib
import json
from pathlib import Path
from struct import pack
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.expression_sites import proposals
from author.window import Site
from linked_names import FORMATS, elf
from verify import Rejected


def declaration(names, *rules, kind="usize"):
    return SimpleNamespace(stack="0", releases=[], acts=[], tables=[], ghosts=[], cleared=[], macos=False,
                           parameters=[(name, kind) for name in names], row={"results": [kind] * len(rules)},
                           ensures=rules)


def code(words):
    return pack(f"<{len(words)}I", *words)


def matches(page, words):
    data = elf([("body", code(words))])
    return [(s["offset"], s["bytes"], s["inputs"], s["output"]) for s in proposals(data, page)]


PAIR = declaration(["bits", "base"], "result.1 == bits & (bits - 1)",
                   "result.0 == 1 + (bits.trailing_zeros() + base)")
WORDS = [0xDAC00023, 0xDAC01063, 0x8B0300C3, 0xD1000428, 0x8A080021, 0x91000463]


class ExpressionSites(unittest.TestCase):
    def test_independent_instructions_can_move(self):
        for platform, file, prefix in FORMATS:
            for order in ((0, 1, 2, 3, 4, 5), (3, 0, 4, 1, 2, 5), (0, 1, 2, 5, 3, 4)):
                with self.subTest(platform=platform, order=order):
                    body = code([WORDS[i] for i in order])
                    program = file([(prefix + "loop.inner", bytes(4) + body), (prefix + "elsewhere", bytes(4))])
                    site = dict(symbol="loop.inner", offset=4, bytes=24, inputs=[1, 6], output=[3, 1],
                                program=hashlib.sha256(program).hexdigest())
                    self.assertEqual(proposals(program, PAIR), [site])
                    self.assertEqual(proposals(program, PAIR, "elsewhere"), [])
                    selected = Site.select(program, PAIR, json.dumps(site).encode())
                    self.assertEqual(selected.image[4:], body)
                    with self.assertRaises(Rejected):
                        proposals(program, PAIR, "absent")

    def test_changed_dependencies_widths_and_constants(self):
        for i, mask in [(0, 1 << 31), (1, 1 << 5), (2, 1 << 16), (3, 1 << 10),
                        (4, 1 << 4), (5, 1 << 10), (5, 2)]:
            with self.subTest(i=i, mask=mask):
                words = WORDS.copy()
                words[i] ^= mask
                self.assertEqual(matches(PAIR, words), [])
        self.assertEqual(matches(PAIR, WORDS[:2] + [0xD65F03C0] + WORDS[2:]), [])

    def test_shared_value_and_preserved_input(self):
        page = declaration(["a", "b"], "result.0 == a - b", "result.1 == a.wrapping_mul(a - b)")
        self.assertEqual(matches(page, [0xCB010002, 0x9B007C44]), [(0, 8, [0, 1], [2, 4])])
        self.assertEqual(matches(page, [0xCB010002, 0x9B007C42]), [])
        page = declaration(["a"], "result.0 == a", "result.1 == a.leading_zeros()")
        self.assertEqual(matches(page, [0xDAC011EC]), [(0, 4, [15], [15, 12])])
        self.assertEqual(matches(page, [0xDAC011EF]), [])

    def test_unused_work_cannot_extend_a_range(self):
        page = declaration(["a", "b"], "result.0 == a.trailing_zeros()", "result.1 == a.trailing_zeros() + b")
        steps = [0xDAC00122, 0xDAC01042, 0x8B080043]
        unused = [0x8B080105]
        self.assertEqual(matches(page, unused + steps + unused), [(4, 12, [9, 8], [2, 3])])
        self.assertEqual(matches(page, steps[:1] + unused + steps[1:]), [])

    def test_width_and_mask(self):
        narrow = [0x53037C43, 0x4A040067, 0x12001CE5]
        wide = [0xD343FC43, 0xCA040067, 0x92401CE5]
        for kind, words, wrong in (("u32", narrow, wide), ("u64", wide, narrow)):
            with self.subTest(kind=kind):
                page = declaration(["v", "salt"], "result == ((v >> 3) ^ salt) & 0xff", kind=kind)
                self.assertEqual(matches(page, wrong + words), [(12, 12, [2, 4], 5)])
                self.assertEqual(matches(page, words[:2] + wrong[2:]), [])
        page = declaration(["x"], "result == x & 0xff00ff00ff00ff00")
        self.assertEqual(matches(page, [0x92089CA3]), [(0, 4, [5], 3)])
        page = declaration(["x"], "result == x << 5")
        self.assertEqual(matches(page, [0xD37BE8C1]), [(0, 4, [6], 1)])

    def test_three_inputs_and_ambiguous_bindings(self):
        page = declaration(["a", "b", "c"], "result == a / b + c")
        self.assertEqual(matches(page, [0x9AC608A4, 0x8B0400EB]), [(0, 8, [5, 6, 7], 11)])
        page = declaration(["a", "b"], "result == a | b")
        self.assertEqual(matches(page, [0xAA070085]), [(0, 4, [4, 7], 5), (0, 4, [7, 4], 5)])

    def test_unsupported_forms_and_bounds(self):
        for rule in ("result == a + b", "result >= a", "a < 2 ==> result == a + 1", "result == a.unknown()",
                     "result == a + ", "result == a + 1.0", "result == a" + " + 1" * 13, "result == " + "1" * 513):
            with self.subTest(rule=rule):
                self.assertEqual(matches(declaration(["a"], rule), [0x91000401]), [])
        duplicate = declaration(["a"], "result.0 == a", "result.0 == a + 1")
        self.assertEqual(matches(duplicate, [0x91000401]), [])
        page = declaration(["a"], "result == a + 1")
        self.assertEqual(matches(page, [0x91000401] + [0] * 4096), [])
        with self.assertRaises(Rejected):
            matches(page, [0x91000401] * 33)
        many = elf([(f"long{i}", bytes(16384)) for i in range(17)])
        with self.assertRaises(Rejected):
            proposals(many, page)
        self.assertEqual(proposals(many, page, "long0"), [])


if __name__ == "__main__":
    unittest.main()
