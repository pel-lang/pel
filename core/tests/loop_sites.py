import hashlib
import json
from pathlib import Path
from struct import pack
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.loop_sites import candidates, proposals
from author.window import Site
from linked_names import FORMATS, elf
from verify import Rejected


RET = 0xD65F03C0
COPY_SUM = 0xAA0903E0


def declaration(*kinds, results=1):
    return SimpleNamespace(name="query", stack="0", releases=[], acts=[], tables=[], ghosts=[], cleared=[], macos=False,
                           ensures=["result <= 100"], row={"results": ["usize"] * results},
                           parameters=list(enumerate(kinds)))


def code(words):
    return pack(f"<{len(words)}I", *words)


def branch(distance):
    return 0x14000000 | (distance & 0x3FFFFFF)


def loop(setup, body, left, right=None, condition=2):
    skip = (len(body) + 2) << 5
    if right is None:
        guard = [0xB4000000 | skip | left]
    else:
        guard = [0xEB00001F | right << 16 | left << 5, 0x54000000 | skip | condition]
    return setup + guard + body + [branch(-len(body) - len(guard))]


def load(scale, index=7):
    return 0x38606800 | scale << 30 | int(scale != 0) << 12 | index << 16 | 12 << 5 | 15


def reduction(scale=0, extra=0):
    body = [load(scale)] + [0x910001EF] * extra + [0x8B0F0129, 0x910004E7]
    return loop([0xD2800007, 0xD2800009], body, 7, 3)


def picture(words):
    return elf([("example", code(words))])


class LoopSites(unittest.TestCase):
    def test_scaled_reductions_and_exit_use(self):
        for platform, file, prefix in FORMATS:
            for scale, width in enumerate((8, 16, 32, 64)):
                with self.subTest(platform=platform, width=width):
                    page = declaration(f"&[u{width}]")
                    words = reduction(scale)
                    body = code([COPY_SUM, RET] + words + [branch(-len(words)-2)])
                    data = file([(prefix + "read.sum", body)])
                    expected = dict(symbol="read.sum", offset=8, bytes=len(words)*4, inputs=[12, 3],
                                    output=9, program=hashlib.sha256(data).hexdigest())
                    self.assertEqual(proposals(data, page), [expected])
                    selected = Site.select(data, page, json.dumps(expected).encode())
                    self.assertEqual(selected.image[selected.offset:selected.offset+selected.size], code(words))

    def test_handoff_includes_only_a_store_of_the_delivered_register(self):
        page = declaration("&[u8]")
        words = reduction()
        for platform, file, prefix in FORMATS:
            for register in (0, 1):
                with self.subTest(platform=platform, register=register):
                    store = 0xF90003E0 | (3 << 10) | register
                    body = code([COPY_SUM, store, RET] + words + [branch(-len(words)-3)])
                    program = file([(prefix + "sum", body)])
                    ordinary, = proposals(program, page)
                    self.assertNotIn("handoff", ordinary)
                    (selected,), tails = candidates(program, page, handoff=True)
                    self.assertFalse(tails)
                    move = dict(offset=0, register=0)
                    if register == 0:
                        move["stack"] = 24
                    self.assertEqual(selected, ordinary | dict(handoff=move))

    def test_countdown_and_scalar_order(self):
        words = loop([0xAA0303E7, 0xD2800009], [0xD10004E7, load(1), 0xCA0501EF, 0x8B0F0129], 7)
        data = picture(words + [COPY_SUM, RET])
        for kinds, inputs in [(("usize", "&[u16]"), [5, 12, 3]), (("&[u16]", "usize"), [12, 3, 5])]:
            with self.subTest(kinds=kinds):
                item, = proposals(data, declaration(*kinds))
                self.assertEqual((item["inputs"], item["output"]), (inputs, 9))

    def test_word_loop_and_scope(self):
        words = loop([0xAA0803E5, 0xD2800000], [0x8B050000, 0xD10004A5], 5)
        data = elf([("other", code([RET])), ("sum", code(words + [RET]))])
        page = declaration("usize")
        item, = proposals(data, page, "sum")
        self.assertEqual((item["symbol"], item["inputs"], item["output"]), ("sum", [8], 0))
        self.assertEqual(proposals(data, page, "other"), [])
        with self.assertRaises(Rejected):
            proposals(data, page, "missing")

    def test_two_moving_bounds_with_reversed_compare(self):
        body = [0xCB0E0181, 0xD341FC21, 0x8B0101C6, 0xB8667888, 0xEB0B011F, 0x9A86918C, 0x9A8685CE]
        words = loop([0xD280000E, 0xAA0203EC], body, 12, 14, 9)
        data = picture(words + [0xAA0E03E1, 0xD280000C, RET])
        page = declaration("&[u32]", "usize")
        item, = proposals(data, page)
        self.assertEqual((item["inputs"], item["output"]), ([4, 2, 11], 14))
        words[0] |= 1 << 5
        data = picture(words + [0xAA0E03E1, 0xD280000C, RET])
        self.assertEqual(proposals(data, page), [])
        self.assertEqual(candidates(data, page)[1][0]["inputs"], [4, 2, 11])

    def test_call_uses_the_remaining_argument_register(self):
        page = declaration("&[u32]", "usize")
        body = [0xCB020060, 0xD341FC00, 0x8B000040, 0xB8607A64, 0xEB01009F, 0x9A803063, 0x9A802442]
        words = loop([0xD2800002, 0xAA1403E3], body, 2, 3)
        for call in (0x94000002, 0xD63F0200):
            for overwrite, expected in ((3, 2), (2, 3)):
                args = [0x910123E0, 0xD2800140 | overwrite, 0xD28002A1]
                image = picture(words + args + [call, RET, RET])
                result, = proposals(image, page)
                self.assertEqual(result["inputs"], [19, 20, 1])
                self.assertEqual(result["output"], expected)
            ambiguous = proposals(picture(words + [call, RET, RET]), page)
            self.assertEqual([r["output"] for r in ambiguous], [2, 3])

    def test_loop_with_read_only_saved_inputs(self):
        page = declaration("&[u32]", "usize")
        words = [0xD2800020, 0xAA1403E3, 0xEB03001F, 0x54000122, 0xCB000061, 0xD341FC21, 0x8B010001,
                 0xB8617A64, 0xEB02009F, 0x9A813063, 0x9A812400, 0x17FFFFF7, 0xEB14001F, RET]
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                data = file([(prefix + "query", code(words)), (prefix + "main", code(words))])
                full, (choice,) = candidates(data, page)
                self.assertEqual(full, [])
                self.assertEqual(choice["symbol"], "main")
                self.assertEqual(choice["inputs"], [19, 20, 2])
                self.assertEqual((choice["output"], choice["bytes"]), (0, 48))
                self.assertEqual(candidates(data, page, "query")[1][0]["symbol"], "query")
                Site.select(data, page, json.dumps(choice).encode())
                for changes in [dict(output=19)] + [dict(inputs=[r, 20, 2]) for r in (16, 17, 18, 29, 30, 31)]:
                    with self.subTest(changes=changes), self.assertRaises(Rejected):
                        Site.select(data, page, json.dumps(choice | changes).encode())
        for r in (16, 17, 18, 29, 30, 31):
            changed = words.copy()
            changed[7] = 0xB8617804 | r << 5
            self.assertEqual(candidates(picture(changed), page), ([], []))

    def test_ambiguous_outputs_are_explicit(self):
        data = picture(reduction())
        single = proposals(data, declaration("&[u8]"))
        self.assertEqual([s["output"] for s in single], [7, 9])
        page = declaration("&[u8]", results=2)
        pair = proposals(data, page)
        self.assertEqual([s["output"] for s in pair], [[7, 9], [9, 7]])
        for item in pair:
            Site.select(data, page, json.dumps(item).encode())

    def test_reject_wrong_liveness_guard_and_address(self):
        for pos, word in [
            (0, 0xD2800027), (0, 0xAA0603E7), (1, RET), (2, 0xEB0700FF),
            (3, 0x54000082), (3, 0x540000A9), (4, load(3)), (4, load(0, 3)),
            (4, load(0, 31)), (4, load(0) & ~0x400000), (5, 0x8B090129),
            (5, 0x8B0F0130), (5, 0x8B0F012C), (6, 0x91000486), (6, 0x94000001),
            (7, branch(-4)), (7, branch(1)),
        ]:
            with self.subTest(pos=pos, word=hex(word)):
                words = reduction()
                words[pos] = word
                self.assertEqual(proposals(picture(words), declaration("&[u8]")), [])
        words = reduction(3)
        words[4] &= ~0x1000
        self.assertEqual(proposals(picture(words), declaration("&[u64]")), [])
        data = picture(reduction())
        for kinds in (("usize", "usize"), ("&[u8]", "usize"), ("&[u8]", "&[u8]")):
            with self.subTest(kinds=kinds):
                self.assertEqual(proposals(data, declaration(*kinds)), [])

    def test_bounded_search(self):
        page = declaration("&[u8]")
        self.assertEqual(proposals(picture(reduction(extra=120)), page)[0]["bytes"], 512)
        self.assertEqual(proposals(picture(reduction(extra=121)), page), [])
        self.assertEqual(proposals(picture(reduction() + [RET] * 4096), page), [])
        with self.assertRaises(Rejected):
            proposals(picture((reduction() + [COPY_SUM, RET]) * 33), page)


if __name__ == "__main__":
    unittest.main()
