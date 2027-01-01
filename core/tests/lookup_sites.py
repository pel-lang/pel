import hashlib
import json
from pathlib import Path
from struct import pack
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.lookup_sites import index, proposals, read_key
from author.window import Site
from verify import Rejected


PRODUCT = [
    0xD29B922D, 0xF2AE48CD, 0x9B0D7C05, 0xD35BFCA5, 0x924010A5,
    0xF8657863, 0x92407C65, 0xD360FC63, 0xEB05001F, 0x9A9F0060,
]
DIRECT = [0x92400802, 0xF8627821, 0x92407C22, 0xD360FC21, 0xEB02001F, 0x9A9F0020]
SHIFTED = [0xD358FC02, 0x92400842, *DIRECT[1:-1], 0xD280026D, 0x9A8D0020]


def code(words):
    return pack(f"<{len(words)}I", *words)


def declaration():
    spec = 'spec fn classify(x: usize) -> usize { if x == 43 { 1 } else { 0 } }'
    return SimpleNamespace(
        parameters=[("tag", "usize")], macos=False, requires=["tag <= 0xffffffff"],
        stack="0", releases=[], acts=[], tables=[], ghosts=[], cleared=False, result="usize",
        ensures=["result == classify(tag)"],
        row={"results": ["usize"], "definitions": [dict(kind="spec", name="classify", text=spec)]},
    )


def executable(words, *, writable=False, name="pel.bytes.14", length=256):
    text = code(words)
    labels = b"\0.rodata\0handler\0" + name.encode("ascii") + b"\0"
    symbols = bytes(24) + pack("<IBBHQQ", 9, 2, 0, 1, 0x400000, len(text))
    symbols += pack("<IBBHQQ", 17, 1, 0, 2, 0x401100, length)
    header = pack(
        "<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1,
        0x400000, 64, 768, 0, 64, 56, 2, 64, 5, 3,
    )
    sections = bytes(64)
    for label, at, addr, size, flags, mode in (
        (0, 256, 0x400000, len(text), 6, 5),
        (1, 512, 0x401100, 256, 2, 6 if writable else 4),
    ):
        header += pack("<IIQQQQQQ", 1, mode, at, addr, addr, size, size, 8)
        sections += pack("<IIQQQQIIQQ", label, 1, flags, addr, at, size, 0, 0, 8, 0)
    start = 768 + 5 * 64
    sections += pack("<IIQQQQIIQQ", 0, 3, 0, 0, start + len(symbols), len(labels), 0, 0, 1, 0)
    sections += pack("<IIQQQQIIQQ", 0, 2, 0, 0, start, len(symbols), 3, 1, 8, 24)
    return (header.ljust(256, b"\0") + text).ljust(768, b"\0") + sections + symbols + labels


class LookupSites(unittest.TestCase):
    def test_index_guidance(self):
        self.assertEqual(index(code(DIRECT), 0, 1, 64), (1, 0))
        self.assertEqual(index(code(SHIFTED), 0, 1, 64), (1, 24))
        self.assertEqual(index(code(PRODUCT), 0, 3, 256), (1917246609, 27))
        self.assertEqual(index(code([0xD28000AD, *PRODUCT[2:]]), 0, 3, 256), (5, 27))

    def test_bad_data_flow_and_bounds(self):
        for key, base, size in ((2, 3, 256), (0, 1, 256), (0, 3, 32), (0, 3, 255), (False, 3, 256)):
            with self.assertRaises(Rejected):
                index(code(PRODUCT), key, base, size)
        for i, delta in enumerate((1, 1, 32, 32, 1024, 4096, 32, 65536, 32, 4096)):
            changed = PRODUCT.copy()
            changed[i] ^= delta
            with self.subTest(at=i), self.assertRaises(Rejected):
                index(code(changed), 0, 3, 256)
        for block in (b"", code(PRODUCT)[:-1], code(DIRECT) + bytes(4)):
            with self.assertRaises(Rejected):
                index(block, 0, 1, 64)

    def test_page_pair_and_relaxed_address(self):
        for setup in ([0xB0000003, 0x91040063], [0xD503201F, 0x100087E3]):
            program = executable([*setup, *PRODUCT, 0xD65F03C0])
            expected = dict(
                symbol="handler", offset=0, bytes=48, inputs=[0], output=0,
                program=hashlib.sha256(program).hexdigest(),
                lookup=dict(symbol="pel.bytes.14", bytes=256),
            )
            self.assertEqual(proposals(program, declaration()), [expected])
            self.assertEqual(proposals(program, declaration(), "handler"), [expected])

    def test_preserved_register_result_needs_explicit_permission(self):
        program = executable([0xB0000003, 0x91040063, *PRODUCT[:-1], (PRODUCT[-1] & ~31) | 19])
        page = declaration()
        found, = proposals(program, page)
        self.assertEqual(found["output"], 19)
        self.assertEqual(found["clobbers"], [19])
        self.assertEqual(Site.select(program, page, json.dumps(found).encode()).clobbers, (19,))
        del found["clobbers"]
        with self.assertRaises(Rejected):
            Site.select(program, page, json.dumps(found).encode())

    def test_byte_expression(self):
        page = declaration()
        page.parameters = [("buf", "&[u8]"), ("at", "usize")]
        page.requires = ["at <= buf.len()", "buf.len() - at >= 4"]
        page.ensures = ["result == classify(buf[at: le u32] & 0xdfdfdfdf)"]
        key = read_key(page)
        self.assertEqual((key.variable, key.bits, key.mask, key.size), (True, 32, 0xdfdfdfdf, 8))
        self.assertIn(b"requires at <= buf.len(), buf.len() - at >= 4", key.declaration())
        for ref in ("buf[at: be u32]", "buf[0: le u32]", "buf[at: le u64]", "other[at]"):
            page.ensures = [f"result == classify({ref})"]
            self.assertIsNone(read_key(page))

    def test_proposals_require_a_matching_read_only_object(self):
        words = [0xB0000003, 0x91040063, *PRODUCT]
        for options in (dict(length=128), dict(name="other"), dict(writable=True)):
            self.assertEqual(proposals(executable(words, **options), declaration()), [])
        for change in (0x91040463, 0x91040062, 0x91040043):
            self.assertEqual(proposals(executable([words[0], change, *PRODUCT]), declaration()), [])
        page = declaration()
        page.row["definitions"][0]["text"] = "spec fn classify(x: usize) -> usize { x }"
        self.assertEqual(proposals(executable(words), page), [])
        page = declaration()
        page.requires = []
        self.assertEqual(proposals(executable(words), page), [])
        with self.assertRaises(Rejected):
            proposals(executable(words), declaration(), "absent")


if __name__ == "__main__":
    unittest.main()
