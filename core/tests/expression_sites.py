import hashlib
from itertools import permutations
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
from loop_sites import loop
from verify import Rejected


def declaration(names, *rules, kind="usize"):
    return SimpleNamespace(stack="0", known={}, releases=[], acts=[], tables=[], ghosts=[], cleared=[], macos=False,
                           parameters=[(name, kind) for name in names], row={"results": [kind] * len(rules)},
                           ensures=rules)


def indexed(parameters, *rules, results=("usize",)):
    page = declaration([], *rules)
    page.parameters = parameters
    page.row["results"] = results
    return page


def load(dest, base, index, scale=3):
    return 0x38606800 | scale << 30 | int(scale != 0) << 12 | index << 16 | base << 5 | dest


def compare(left, right, wide=True):
    return 0x6B00001F | wide << 31 | right << 16 | left << 5


def select(dest, yes, no, condition, *, increment=False, wide=True):
    return 0x1A800000 | wide << 31 | no << 16 | condition << 12 | increment << 10 | yes << 5 | dest


def code(words):
    return pack(f"<{len(words)}I", *words)


def matches(page, words):
    data = elf([("body", code(words))])
    return [(s["offset"], s["bytes"], s["inputs"], s["output"]) for s in proposals(data, page)]


PAIR = declaration(["bits", "base"], "result.1 == bits & (bits - 1)",
                   "result.0 == 1 + (bits.trailing_zeros() + base)")
WORDS = [0xDAC00023, 0xDAC01063, 0x8B0300C3, 0xD1000428, 0x8A080021, 0x91000463]
COUNT = """spec fn hits(xs: &[u8], byte: u8, k: usize) -> usize {
    if k == 0 { 0 } else { hits(xs, byte, k - 1) + if xs[k - 1] == byte { 1 } else { 0 } }
}"""
PAIRED = [0x4F05E4A1, 0xAD410B7D, 0x6E218FA6, 0x6E218C42, 0x4E268447, 0xAD400B7D,
          0x6E218FA6, 0x6E218C42, 0x4E2684E7, 0x4E27845F, 0x6E20BBF2, 0x4E31BA57, 0x0E013EF6]


def tally(size, *, target="0xa5", spec=COUNT):
    page = indexed([("data", "&[u8]")], f"result == hits(data, {target}, {size})")
    page.row["definitions"] = [dict(name="hits", kind="spec", text=spec)]
    return page


def accumulated(groups):
    words = [0x4F05E4B3, 0x3DC00074, 0x6E338E94]
    for i in range(1, groups):
        words.extend([0x3DC00075 | i << 10, 0x6E338EB5, 0x4E3486B4])
    return words + [0x6E20BA94, 0x4E31BA94, 0x0E013E83]


def strided(width, seed=7, target="0xa5", op="=="):
    page = tally(width, spec=COUNT.replace("== byte", f"{op} byte"))
    page.parameters.append(("end", "usize"))
    page.row["results"] = ["usize", "usize"]
    page.ensures = [f"result.0 == {seed} + hits(data, {target}, result.1)", "result.1 >= end",
                    f"result.1 <= end + {width - 1}", f"result.1 % {width} == 0"]
    return page


def counted(groups, seed=7):
    body = [0x8B0002E3, *accumulated(groups), 0x8B0300E7, 0x91000000 | (16 * groups) << 10]
    return loop([0xD2800007 | seed << 5, 0xD2800000], body, 0, 4)


MARKS = """spec fn bits(buf: &[u8], end: usize) -> usize {
    if end == 0 { 0 } else { bits(buf, end - 1) + if buf[end - 1] == 165 { 1 << (end - 1) } else { 0 } }
}"""
WIDE_MASK = [0xAD410C02, 0x4E080C27, 0x4F05E4A6, 0xAD400400, 0x6E228CC4, 0x6E238CC5, 0x4E241CE2, 0x4E271CA3,
             0x4E23BC44, 0x6E268C00, 0x4E271C00, 0x6E268C21, 0x4E271C21, 0x4E21BC00, 0x4E24BC05, 0x4E25BCA5,
             0x9E6600A0]
NARROW_MASK = [0x4F07E7F6, 0x3DC00005, 0x6E368CA5, 0x4E080C37, 0x4E251EE5, 0x4E25BCA5, 0x4E25BCA5,
               0x4E25BCA5, 0x0E023CA0]


def mask(size=64, spec=MARKS):
    page = indexed([("block", "&[u8]"), ("powers", "usize")], f"result == bits(block, {size})")
    page.requires = [f"block.len() >= {size}", "powers == 9241421688590303745"]
    page.row["definitions"] = [dict(name="bits", kind="spec", text=spec)]
    return page


PACKED_READ = [0xB86B68D8, 0x9200DB16, 0xD282C839, 0xF2A64E39, 0xEB16033F, 0x1A9F07FB]


def packed(index="at", bits=32, mask="0x7f7f7f7f7f7f7f7f", literal="0x32711641", *, equal=False):
    parameters = [("chunk", "&[u8]")]
    if index == "at":
        parameters.append((index, "usize"))
        bounds = ["chunk.len() - at >= 4", "at <= chunk.len()"]
    else:
        bounds = [f"chunk.len() >= {index + bits // 8}"]
    expr = f"(chunk[{index}: le u{bits}] & {mask})"
    page = indexed(parameters, f"{expr} != {literal} ==> result == {str(not equal).lower()}",
                   f"{expr} == {literal} ==> result == {str(equal).lower()}", results=("bool",))
    page.requires = bounds
    return page


BYTE_TESTS = r"""spec fn selected(buf: &[u8], p: usize) -> bool {
    (buf[p] & 0x7f) == b'A' &&
    (buf[p + 1] & 127) == b'\x16' &&
    (buf[p+2] & 0x7f) == 113 &&
    (buf[p+3] & 0x7f) == b'2'
}"""


def bytewise(text=BYTE_TESTS):
    page = packed()
    page.ensures = ["result == selected(chunk, at)"]
    page.row["definitions"] = [dict(name="selected", kind="spec", text=text)]
    return page


class ExpressionSites(unittest.TestCase):
    def test_disjoint_comparisons_use_the_unsigned_word_domain(self):
        words = [0xD1002C01, 0xF100043F, 0x54000068, 0xA94153F3, 0xFFFFFFFF,
                 0xF100801F, 0x54FFFFA0, 0xD65F03C0]
        for rule in ("k == 32 || k == 11 || k == 12", "11 <= k && k < 13 || k == 32"):
            page = indexed([("k", "usize")], "result == (" + rule + ")", results=["bool"])
            self.assertEqual(matches(page, words), [(0, 28, [0], {"false": 28, "true": 12})])
        for index, bit in ((0, 1 << 10), (1, 1 << 10), (2, 1), (6, 1), (6, 1 << 5)):
            changed = words.copy()
            changed[index] ^= bit
            self.assertFalse(matches(page, changed))

    def test_masked_comparisons_can_share_an_interior_exit(self):
        words = [0xF1008C3F, 0x54000141, *([0xD65F03C0] * 9),
                 0x927BF821, 0xF100BC3F, 0x54FFFEA0, 0xD65F03C0]
        for rule in ("c == 63 || c == 35 || c == 47", "c != 35 && c != 47 && c != 63"):
            page = indexed([("c", "usize")], "result == (" + rule + ")", results=["bool"])
            no, yes = (56, 8) if "==" in rule else (8, 56)
            self.assertEqual(matches(page, words), [(0, 56, [1], {"false": no, "true": yes})])
            for index, bit in ((11, 1 << 5), (11, 1 << 16), (12, 1 << 10), (13, 1)):
                changed = words.copy()
                changed[index] ^= bit
                self.assertFalse(matches(page, changed))

    def test_bit_operations_preserve_unsigned_comparison_domains(self):
        from author.decision_sites import WORD, _taken, _preimage

        for op, arg, value in (("&", WORD - 17, lambda x: x & ~16),
                               ("|", 5, lambda x: x | 5),
                               ("^", 1 << 63, lambda x: x ^ (1 << 63)),
                               ("<<", 2, lambda x: x * 4 % WORD),
                               (">>", 5, lambda x: x >> 5)):
            for n in (0, 1, 35, 63, 97, (1 << 63) - 1, WORD - 1):
                for cond in (0, 1, 2, 3, 8, 9):
                    spans = _preimage(op, arg, _taken(cond, n))
                    self.assertIsNotNone(spans)
                    for base in (0, n, 1 << 63, n << 5, n >> 2):
                        for d in (-1, 0, 1, 16):
                            x = (base + d) % WORD
                            y = value(x)
                            wanted = {0: y == n, 1: y != n, 2: y >= n, 3: y < n, 8: y > n, 9: y <= n}[cond]
                            self.assertEqual(any(lo <= x < hi for lo, hi in spans), wanted)
        self.assertIsNone(_preimage("&", 255, _taken(0, 17)))

    def test_shifted_comparison_handles_both_sides_of_zero(self):
        from author.decision_sites import WORD, _taken

        values = [0, 1, 5, 8, 9, WORD - 9, WORD - 2, WORD - 1]
        for limit in values:
            for shift in (-9, 0, 5, 9):
                for x in {*values, (limit + shift) % WORD, (limit + shift - 1) % WORD}:
                    result = (x - shift) % WORD
                    for cond, wanted in ((0, result == limit), (2, result >= limit), (8, result > limit)):
                        for invert in (0, 1):
                            spans = _taken(cond ^ invert, limit, shift)
                            self.assertEqual(any(lo <= x < hi for lo, hi in spans), wanted ^ bool(invert))

    def test_branch_results_from_record_loads(self):
        words = [0xA9400440, 0xF9400842, compare(0, 1), 0x54000082,
                 compare(1, 2), 0x9A9F87E2, 0xB5000042, 0xD65F03C0, 0xD65F03C0]
        page = indexed([("r", "&[u64; 3]")], "result == (r[0] < r[1] && r[1] <= r[2])", results=["bool"])
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "bounded", code([0, *words]))])
                site, = proposals(program, page)
                self.assertEqual((site["offset"], site["bytes"], site["inputs"]), (4, 28, [2]))
                self.assertEqual(site["output"], {"false": 32, "true": 36})
                picked = Site.select(program, page, json.dumps(site).encode())
                self.assertEqual(picked.decision, (28, 32))
        for index, bit in ((3, 1), (6, 1 << 24), (1, 1 << 10)):
            other = words.copy()
            other[index] ^= bit
            self.assertFalse(matches(page, other))

    def test_a_disjunction_can_take_the_earlier_exit(self):
        words = [0xF1001C7F, 0x54000060, 0xF1002C7F, 0x54000041, 0xD65F03C0, 0xD65F03C0]
        page = indexed([("key", "usize")], "result == (key == 7 || key == 11)", results=["bool"])
        self.assertEqual(matches(page, words), [(0, 16, [3], {"true": 16, "false": 20})])

    def test_bytewise_conjunction_matches_the_loaded_little_endian_bytes(self):
        words = [*PACKED_READ[:-1], 0x1A9F17FB]
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "read", code([0, *words, 0]))])
                page = bytewise()
                self.assertEqual(proposals(program, page), proposals(program, packed(equal=True)))
                site, = proposals(program, page)
                self.assertEqual(site["inputs"], [6, None, 11])
                Site.select(program, page, json.dumps(site).encode())
                page.parameters.reverse()
                self.assertEqual(proposals(program, page), [dict(site, inputs=[11, 6, None])])
        self.assertEqual(matches(bytewise(), PACKED_READ), [])
        self.assertEqual(matches(packed(mask="0x7f7f7f7f", equal=True), words), [])

    def test_bytewise_fixed_offset_and_distinct_masks(self):
        words = [0x78407263, 0x92402C63, 0xF102B07F, 0x9A9F17E0]
        text = """spec fn selected(buf: &[u8]) -> bool {
            (buf[7] & 255) == 172 && (buf[8] & 0x0f) == 0
        }"""
        page = packed(7, 16)
        page.ensures = ["result == selected(chunk)"]
        page.row["definitions"] = [dict(name="selected", kind="spec", text=text)]
        self.assertEqual(matches(page, words), [(0, 16, [19, None], 0)])
        for old, new in (("[8]", "[7]"), ("0x0f", "0xf0"), ("172", "173"), ("255", "511")):
            page.row["definitions"][0]["text"] = text.replace(old, new)
            self.assertEqual(matches(page, words), [], old)

    def test_bytewise_comparison_requires_exact_arguments_bounds_and_fields(self):
        words = [*PACKED_READ[:-1], 0x1A9F17FB]
        for old, new in (("b'A'", "b'B'"), ("127", "126"), ("113", "256"), ("0x7f", "0xff"),
                         ("p+2", "p+1"), ("p+3", "p+4"), ("buf[p]", "other[p]"), ("&&", "||"),
                         ("& 127", "| 127"), ("== 113", "!= 113"), ("selected", "other")):
            self.assertEqual(matches(bytewise(BYTE_TESTS.replace(old, new)), words), [], old)
        for clause in ("result == selected(chunk, 0)", "result == other(chunk, at)",
                       "result == selected(chunk, at + 1)", "result == selected(chunk)"):
            page = bytewise()
            page.ensures = [clause]
            self.assertEqual(matches(page, words), [], clause)
        page = bytewise()
        page.requires[0] = "chunk.len() - at >= 3"
        self.assertEqual(matches(page, words), [])
        page = bytewise()
        page.row["definitions"] *= 2
        self.assertEqual(matches(page, words), [])

    def test_masked_packed_comparison_binds_each_live_input_and_written_register(self):
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "read", code([0, *PACKED_READ, 0]))])
                page = packed()
                site, = proposals(program, page)
                self.assertEqual(site, dict(symbol="read", offset=4, bytes=24, inputs=[6, None, 11], output=27,
                                            program=hashlib.sha256(program).hexdigest(), clobbers=[22, 24, 25, 27]))
                Site.select(program, page, json.dumps(site).encode())
                page.parameters.reverse()
                self.assertEqual(proposals(program, page), [dict(site, inputs=[11, 6, None])])

    def test_masked_packed_comparison_fixed_byte_offsets_and_literals(self):
        wide = [0xF9400821, 0x92009C21, 0xD28000A3, 0xF2A00023, 0xF2C00063, 0xF2E00083, 0xEB03003F, 0x9A9F17E1]
        tail = [0x78407263, 0x92402C63, 0xF102B07F, 0x9A9F17E0]
        half = [0x79400800, 0x12001C00, 0x71000C1F, 0x1A9F17E2]
        body = wide + tail + half
        negative = [0xF9400000, 0x927CEC00, 0x928003E2, 0xEB02001F, 0x9A9F17E0]
        page = packed(16, 64, "0x00ff00ff00ff00ff", "0x0004000300010005", equal=True)
        self.assertEqual(matches(page, body), [(0, 32, [1, None], 1)])
        self.assertEqual(matches(packed(7, 16, 4095, 172, equal=True), body), [(32, 16, [19, None], 0)])
        self.assertEqual(matches(packed(4, 16, 255, 3, equal=True), body), [(48, 16, [0, None], 2)])
        self.assertEqual(matches(packed(7, 16, 4095, 171, equal=True), body), [])
        self.assertEqual(matches(packed(2, 16, 255, 3, equal=True), body), [])
        inverted = packed(0, 64, "0xfffffffffffffff0", "0xffffffffffffffe0", equal=True)
        self.assertEqual(matches(inverted, negative), [(0, 20, [0, None], 0)])
        page.requires = ["chunk.len() >= 23"]
        self.assertEqual(matches(page, body), [])

    def test_masked_packed_comparison_needs_both_arms_and_the_full_mask(self):
        for page in (packed(mask="0x7f7f7f7f"), packed(equal=True), packed(bits=16), packed(index=0)):
            self.assertEqual(matches(page, PACKED_READ), [])
        for old, new in (("at:", "j:"), ("le", "be"), ("u32", "u16"), ("&", "|"), ("== 0x", "!= 0x"),
                         ("false", "true"), ("1641", "1642"), ("chunk", "other")):
            page = packed()
            page.ensures = [page.ensures[0], page.ensures[1].replace(old, new)]
            self.assertEqual(matches(page, PACKED_READ), [], old)
        for bounds in ([], ["at <= chunk.len()"], ["chunk.len() - at >= 4"],
                       ["at <= chunk.len()", "chunk.len() - at >= 3"]):
            page = packed()
            page.requires = bounds
            self.assertEqual(matches(page, PACKED_READ), [])

    def test_masked_packed_comparison_rejects_partial_ranges_and_stale_operands(self):
        page = packed()
        for i in range(len(PACKED_READ)):
            self.assertEqual(matches(page, PACKED_READ[:i] + PACKED_READ[i + 1:]), [])
        for i, bit in ((0, 12), (0, 22), (0, 30), (1, 5), (1, 16), (1, 31), (2, 0), (2, 5),
                       (3, 5), (3, 21), (3, 31), (4, 16), (4, 31), (5, 5), (5, 12)):
            changed = PACKED_READ.copy()
            changed[i] ^= 1 << bit
            self.assertEqual(matches(page, changed), [], (i, bit))
        for i, offset, reg in ((0, 16, 6), (0, 5, 31), (1, 0, 17), (2, 0, 22), (3, 0, 22), (5, 0, 29)):
            changed = PACKED_READ.copy()
            changed[i] = changed[i] & ~(31 << offset) | reg << offset
            self.assertEqual(matches(page, changed), [])
        for extra in (0xD503201F, 0xD2800019, 0xF2A64E39, 0xF2C00019, compare(2, 3)):
            self.assertEqual(matches(page, PACKED_READ[:4] + [extra] + PACKED_READ[4:]), [])

    def test_packed_byte_predicate_finds_both_widths_and_binds_the_registers(self):
        short = mask(16, MARKS.replace("165", "255"))
        short.parameters.reverse()
        short.requires = ["powers == 0x8040201008040201", "block.len() == 16"]
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                words = [*NARROW_MASK, 0, *WIDE_MASK[:-1], WIDE_MASK[-1] | 23]
                program = file([(prefix + "pick", code(words))])
                expected = dict(symbol="pick", program=hashlib.sha256(program).hexdigest())
                self.assertEqual(proposals(program, short),
                                 [dict(expected, offset=0, bytes=36, inputs=[1, 0, None], output=0)])
                site, = proposals(program, mask())
                self.assertEqual(site, dict(expected, offset=40, bytes=68, inputs=[0, None, 1], output=23,
                                            clobbers=[23]))
                Site.select(program, mask(), json.dumps(site).encode())
        self.assertEqual(matches(mask(16, MARKS.replace("165", "0")), [0x4F00E416, *NARROW_MASK[1:]]),
                         [(0, 36, [0, None, 1], 0)])

    def test_packed_byte_predicate_needs_each_octet_in_order(self):
        page = mask()
        singles = [0x3DC00802, 0x3DC00C03, *WIDE_MASK[1:3], 0x3DC00000, 0x3DC00401, *WIDE_MASK[4:]]
        self.assertEqual(matches(page, singles), [(0, 76, [0, None, 1], 0)])
        for i, word in ((0, 0xAD400C02), (0, 0xAD410C42), (1, 0x4E080C07), (1, 0x4E010C27),
                        (2, 0x4F05E486), (3, 0xAD400800), (4, 0x6E228CC3), (5, 0x6E628CC5),
                        (6, 0x4E241CC2), (7, 0x4E671CA3), (8, 0x4E22BC64), (13, 0x4E20BC20),
                        (14, 0x4E21BC05), (15, 0x4E65BCA5), (16, 0x0E023CA0), (16, 0x9E6600BF)):
            with self.subTest(i=i, word=word):
                self.assertEqual(matches(page, [*WIDE_MASK[:i], word, *WIDE_MASK[i + 1:]]), [])
        for i in range(len(WIDE_MASK)):
            self.assertEqual(matches(page, [*WIDE_MASK[:i], *WIDE_MASK[i + 1:]]), [])
        for extra in (0xD503201F, 0x4F05E4A2, 0x3DC00004):
            self.assertEqual(matches(page, [*WIDE_MASK[:7], extra, *WIDE_MASK[7:]]), [])

    def test_packed_byte_predicate_requires_the_same_definition_and_inputs(self):
        for old, new in (("end == 0", "end == 1"), ("bits(buf, end", "bits(buf, 3"), ("165", "166"),
                         ("165", "other"), ("buf[end - 1]", "buf[end]"), ("<<", ">>"), ("1 <<", "2 <<"),
                         ("<< (end - 1)", "<< (end - 2)"), ("+ if", "- if"), ("== 165", "!= 165")):
            self.assertEqual(matches(mask(spec=MARKS.replace(old, new)), WIDE_MASK), [])
        for size in (0, 16, 32, 65, "block.len()"):
            self.assertEqual(matches(mask(size), WIDE_MASK), [])
        for slot, clause in ((0, "block.len() >= 63"), (1, "powers == 7"), (1, "other == 9241421688590303745")):
            page = mask()
            page.requires[slot] = clause
            self.assertEqual(matches(page, WIDE_MASK), [])
        page = mask()
        page.requires.pop()
        self.assertEqual(matches(page, WIDE_MASK), [])
        page = mask()
        definitions = page.row["definitions"]
        definitions.extend(definitions)
        self.assertEqual(matches(page, WIDE_MASK), [])

    def test_strided_count_includes_setup_and_skips_carried_tails(self):
        for groups, seed in ((1, 0), (4, 1), (12, 37), (15, 65535)):
            with self.subTest(groups=groups):
                words = counted(groups, seed)
                page = strided(groups * 16, seed)
                prefix = counted(groups, seed ^ 1)
                body = prefix + words + words[2:]
                self.assertEqual(matches(page, body), [(4 * len(prefix), 4 * len(words), [23, None, 4], [7, 0])])
                self.assertEqual(matches(strided(groups * 16 + 16, seed), body), [])

    def test_strided_count_reversed_guard_and_independent_updates(self):
        body = [0x8B06031B, *PAIRED, 0x91010318, 0x8B1302D3]
        words = loop([0xD2800018, 0xD2810013], body, 25, 24, 9)
        page = strided(64, 2048)
        page.parameters.reverse()
        page.ensures.reverse()
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "rank", bytes(4) + code(words))])
                site, = proposals(program, page)
                self.assertEqual(site, dict(symbol="rank", program=hashlib.sha256(program).hexdigest(), offset=4,
                                            bytes=4 * len(words), inputs=[25, 6, None], output=[19, 24],
                                            clobbers=[19, 22, 24, 27]))
                Site.select(program, page, json.dumps(site).encode())
        for limit in (6, 19, 22, 24, 27):
            self.assertEqual(matches(page, loop(words[:2], body, limit, 24, 9)), [])

    def test_strided_count_runtime_byte_and_parameter_order(self):
        words = [0xD280000B, 0xD2800003, 0xEB01007F, 0x540001A2, 0x8B03000D, 0xAD4019A5, 0x4E010C44,
                 0x6E248CA5, 0x6E248CC6, 0x4E2584C5, 0x6E20B8A5, 0x4E31B8A5, 0x0E013CAD, 0x8B0B01AB,
                 0x91008063, 0x17FFFFF3]
        page = strided(32, 0, "wanted")
        page.ensures[0] = "result.0 == hits(data, wanted, result.1)"
        slots = {"data": [0, None], "wanted": [2], "end": [1]}
        for order in permutations([*page.parameters, ("wanted", "u8")]):
            page.parameters = list(order)
            inputs = [r for name, _ in order for r in slots[name]]
            self.assertEqual(matches(page, words), [(0, 64, inputs, [11, 3])])
        for source in (0, 1, 3, 11, 13):
            self.assertEqual(matches(page, [*words[:6], words[6] ^ (2 ^ source) << 5, *words[7:]]), [])

    def test_strided_count_matches_all_clauses(self):
        words = [0xD28000E7, 0xD2800006, 0xEB0100DF, 0x54000162, 0x8B060004, 0x3DC00083, 0x4F04E405,
                 0x6E253463, 0x6E20B863, 0x4E31B863, 0x0E013C64, 0x8B0400E7, 0x910040C6, 0x17FFFFF5]
        page = strided(16, 7, 128, ">")
        page.ensures[0] = "result.0 == hits(data, 128, result.1) + 7"
        self.assertEqual(matches(page, words), [(0, 56, [0, None, 1], [7, 6])])
        for other in (strided(16, 7, 128), strided(16, 7, 128, ">="), strided(16, 7, 129, ">")):
            self.assertEqual(matches(other, words), [])
        clauses = page.ensures
        for index in range(len(clauses)):
            page.ensures = clauses[:index] + clauses[index + 1:]
            self.assertEqual(matches(page, words), [])
            page.ensures.append(clauses[(index + 1) % len(clauses)])
            self.assertEqual(matches(page, words), [])
        for i, old, new in ((0, "result.1", "end"), (0, "result.0", "result.1"), (1, ">=", ">"),
                            (2, "15", "14"), (2, "end", "start"), (3, "16", "32"), (3, "0", "1")):
            page.ensures = clauses.copy()
            page.ensures[i] = clauses[i].replace(old, new)
            self.assertEqual(matches(page, words), [])

    def test_strided_count_requires_closed_branches_and_distinct_registers(self):
        words = counted(4)
        page = strided(64)
        for i, mask in ((0, 1 << 5), (1, 1 << 5), (2, 1 << 31), (3, 2), (3, 1 << 5), (3, 1 << 24),
                        (4, 1 << 16), (4, 1), (4, 1 << 31), (6, 1 << 10), (-3, 1 << 5), (-3, 1 << 16),
                        (-3, 1 << 31), (-2, 1 << 10), (-2, 1 << 30), (-1, 1), (-1, 1 << 31)):
            with self.subTest(i=i, mask=mask):
                changed = words.copy()
                changed[i] ^= mask
                self.assertEqual(matches(page, changed), [])
        for base in (0, 3, 4, 7, 16, 17, 18, 29, 30, 31):
            self.assertEqual(matches(page, [*words[:4], 0x8B000003 | base << 5, *words[5:]]), [])
        for pos in (5, -3):
            body = [*words[4:pos], 0xD503201F, *words[pos:-1]]
            self.assertEqual(matches(page, loop(words[:2], body, 0, 4)), [])

    def test_byte_count_reordered_pairs_and_register_reuse(self):
        page = tally(64)
        for platform, file, prefix in FORMATS:
            for words in (PAIRED, [PAIRED[1], PAIRED[0], *PAIRED[2:]]):
                with self.subTest(platform=platform, first=words[0]):
                    body = code(words)
                    program = file([(prefix + "gather", bytes(4) + body + bytes(4))])
                    site, = proposals(program, page, "gather")
                    self.assertEqual(site, dict(symbol="gather", program=hashlib.sha256(program).hexdigest(),
                                                offset=4, bytes=52, inputs=[27, None], output=22, clobbers=[22]))
                    selected = Site.select(program, page, json.dumps(site).encode())
                    self.assertEqual(selected.image[selected.offset:selected.offset + selected.size], body)

    def test_byte_count_exact_width_and_wraparound(self):
        for groups in range(1, 16):
            with self.subTest(groups=groups):
                words = accumulated(groups)
                page = tally(16 * groups)
                self.assertEqual(matches(page, words), [(0, 4 * len(words), [3, None], 3)])
                self.assertEqual(matches(tally(16 * groups + 16), words), [])
                self.assertEqual(matches(page, accumulated(groups + 1)), [])
        self.assertEqual(matches(tally(256), accumulated(16)), [])
        for n in (0, 15, 17, "data.len()", "n", "1" * 4096):
            self.assertEqual(matches(tally(n), accumulated(1)), [])
        with self.assertRaises(Rejected):
            matches(tally(16), accumulated(1) * 33)

    def test_byte_count_signedness_and_comparison_direction(self):
        for op, reverse, word in (("==", "==", 0x6E338E94), (">", "<", 0x6E333694), (">=", "<=", 0x6E333E94)):
            with self.subTest(op=op):
                words = accumulated(1)
                words[2] = word
                for test in (f"xs[k - 1] {op} byte", f"byte {reverse} xs[k - 1]"):
                    page = tally(16, spec=COUNT.replace("xs[k - 1] == byte", test))
                    self.assertEqual(matches(page, words), [(0, 24, [3, None], 3)])
                for mask in (1 << 29, 1 << 22, 1 << 11):
                    self.assertEqual(matches(page, [*words[:2], word ^ mask, *words[3:]]), [])
                if op != "==":
                    self.assertEqual(matches(tally(16), words), [])
                    words[2] ^= (19 ^ 20) << 16 | (19 ^ 20) << 5
                    self.assertEqual(matches(page, words), [])

    def test_byte_count_broadcast_input(self):
        for target, movi in ((0, 0x4F00E413), (255, 0x4F07E7F3)):
            literal = [movi, *accumulated(1)[1:]]
            self.assertEqual(matches(tally(16, target=target), literal), [(0, 24, [3, None], 3)])
        words = [0x3DC00260, 0x4E010CBC, 0x6E208F9C, 0x6E20BB9C, 0x4E31BB9C, 0x0E013F85]
        page = tally(16, target="needle")
        page.parameters.append(("needle", "u8"))
        self.assertEqual(matches(page, words), [(0, 24, [19, None, 5], 5)])
        page.parameters.reverse()
        self.assertEqual(matches(page, words), [(0, 24, [5, 19, None], 5)])
        self.assertEqual(matches(tally(16), words), [])
        self.assertEqual(matches(page, accumulated(1)), [])
        for reg in (16, 17, 18, 19, 29, 30, 31):
            self.assertEqual(matches(page, [words[0], words[1] ^ (5 ^ reg) << 5, *words[2:]]), [])

    def test_byte_count_requires_the_recursive_definition(self):
        words = accumulated(1)
        for old, new in (("k == 0", "k == 1"), ("{ 0 } else", "{ 1 } else"), ("{ 1 }", "{ 2 }"),
                         ("hits(xs, byte,", "hits(xs, 0,"), ("xs[k - 1]", "xs[k]"), ("k - 1)", "k - 2)"),
                         ("== byte", "!= byte"), ("byte: u8", "byte: u16"), (" + ", " - ")):
            with self.subTest(change=new):
                self.assertEqual(matches(tally(16, spec=COUNT.replace(old, new)), words), [])
        for target in (0, 164, 256, "unknown"):
            self.assertEqual(matches(tally(16, target=target), words), [])
        page = tally(16)
        page.row["definitions"].clear()
        self.assertEqual(matches(page, words), [])

    def test_byte_count_rejects_incomplete_or_overlapping_reductions(self):
        page = tally(64)
        for i, mask in ((0, 1 << 16), (0, 1 << 5), (1, 31), (1, 16), (1, 10 << 10), (1, 1 << 16),
                        (1, 1 << 21), (1, 1 << 23), (2, 1 << 5), (2, 1 << 16), (3, 4),
                        (4, 4 << 16), (5, 1 << 5), (5, 1 << 15), (6, 1 << 22), (7, 1 << 29),
                        (8, 1 << 5), (9, 1 << 30), (10, 1 << 5), (11, 1 << 22), (12, 1 << 17), (12, 6)):
            with self.subTest(i=i, mask=mask):
                changed = PAIRED.copy()
                changed[i] ^= mask
                self.assertEqual(matches(page, changed), [])
        for extra in (0xD65F03C0, 0xD503201F, 0x4F05E4A0, 0x3DC00364):
            self.assertEqual(matches(page, [*PAIRED[:4], extra, *PAIRED[4:]]), [])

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

    def test_shift_and_remainder_with_carried_registers(self):
        for platform, file, prefix in FORMATS:
            for kind, wide, shift in (("u32", 0, 5), ("usize", 1, 7), ("u64", 1, 3)):
                with self.subTest(platform=platform, kind=kind):
                    size = 1 << shift
                    down = (0xD340FC00 if wide else 0x53007C00) | shift << 16 | 28 << 5 | 9
                    factor = 0x52800000 | wide << 31 | size << 5 | 23
                    residue = 0x1B008000 | wide << 31 | 23 << 16 | 28 << 10 | 9 << 5 | 9
                    subtract = 0x4B000000 | wide << 31 | 9 << 16 | 28 << 5 | 19
                    block = [down, factor, residue, subtract]
                    name = "count.inner"
                    data = file([(prefix + name, bytes(4) + code(block))])
                    common = dict(symbol=name, offset=4, inputs=[28], program=hashlib.sha256(data).hexdigest())
                    for expr, details in [
                        (f"n >> {shift}", dict(bytes=4, output=9)),
                        (f"n / {size}", dict(bytes=4, output=9)),
                        (f"n % {size}", dict(bytes=12, output=9, clobbers=[23])),
                        (f"n - (n % {size})", dict(bytes=16, output=19, clobbers=[19, 23])),
                    ]:
                        page = declaration(["n"], "result == " + expr, kind=kind)
                        item, = proposals(data, page, name)
                        self.assertEqual(item, common | details)
                        Site.select(data, page, json.dumps(item).encode())
                    self.assertEqual(matches(page, [factor, down, residue, subtract]), [(0, 16, [28], 19)])
                    for i, mask in ((0, 1 << 16), (1, 1 << 5), (1, 1 << 21), (2, 1 << 15), (2, 1 << 10),
                                    (2, 1 << 16), (2, 1 << 31), (3, 1 << 5)):
                        changed = block.copy()
                        changed[i] ^= mask
                        self.assertEqual(matches(page, changed), [])

    def test_division_and_fused_products(self):
        page = declaration(["n", "d"], "result.0 == n / d", "result.1 == n % d")
        divide = 0x9AC00800 | 7 << 16 | 24 << 5 | 22
        residue = 0x9B008000 | 22 << 16 | 24 << 10 | 7 << 5 | 24
        item, = proposals(elf([("pair", code([divide, residue]))]), page)
        self.assertEqual(item["inputs"], [24, 7])
        self.assertEqual(item["output"], [22, 24])
        self.assertEqual(item["clobbers"], [22, 24])
        self.assertEqual(matches(page, [divide, residue ^ 15 << 10]), [])
        self.assertEqual(matches(page, [divide, residue ^ 14]), [])
        remainder = declaration(["a"], "result == a % 13")
        self.assertEqual(matches(remainder, [0xD28001A7, divide, residue]), [(0, 12, [24], 24)])
        self.assertEqual(matches(remainder, [0xD28001A7, divide, 0xD65F03C0, residue]), [])
        for op in ("%", "/"):
            zero = declaration(["a"], f"result == a {op} 0")
            self.assertEqual(matches(zero, [0xD2800007, divide, residue]), [])
        page = declaration(["a", "b", "c"], "result == c + a * b")
        self.assertEqual(matches(page, [residue ^ 0x8000]),
                         [(0, 4, [7, 22, 24], 24), (0, 4, [22, 7, 24], 24)])

    def test_flag_writes_and_scalar_register_boundaries(self):
        page = declaration(["x", "y"], "result == x - y")
        for op in (0xCB000000, 0xEB000000):
            word = op | 20 << 16 | 27 << 5 | 20
            data = elf([("adjust", code([word]))])
            item, = proposals(data, page)
            self.assertEqual((item["inputs"], item["output"], item["clobbers"]), ([27, 20], 20, [20]))
            Site.select(data, page, json.dumps(item).encode())
            for reg in (16, 17, 18, 29, 30, 31):
                for shift in (0, 5, 16):
                    self.assertEqual(matches(page, [word & ~(31 << shift) | reg << shift]), [])
        page = declaration(["x"], "result.0 == x", "result.1 == x + 1")
        self.assertEqual(matches(page, [0xB1000420]), [(0, 4, [1], [1, 0])])
        self.assertEqual(matches(page, [0xB1000660]), [])
        page = indexed([("xs", "&[u64]"), ("i", "usize"), ("key", "usize")],
                       "xs[i] > key ==> result == i + 1", "xs[i] <= key ==> result == key")
        body = [load(15, 12, 1), compare(15, 4), 0x91000420, select(0, 0, 4, 8)]
        self.assertEqual(matches(page, body), [(0, 16, [12, None, 1, 4], 0)])
        body[2] |= 1 << 29
        self.assertEqual(matches(page, body), [])

    def test_constants_count_toward_the_instruction_limit(self):
        def candidates(count):
            page = declaration(["value"], "result == value" + " + 1" * count)
            words = [0xD2800037, 0x8B170359] + [0x8B170339] * (count - 1)
            return proposals(elf([("sum", code(words))]), page)

        item, = candidates(11)
        self.assertEqual((item["inputs"], item["output"], item["clobbers"], item["bytes"]),
                         ([26], 25, [23, 25], 48))
        self.assertEqual(candidates(12), [])

    def test_independent_guards_and_overwritten_inputs(self):
        page = indexed([("u", "usize"), ("data", "&[u64]"), ("v", "usize"), ("a", "usize"), ("b", "usize")],
                       "data[v] <= b ==> result.1 == v + 1", "data[u] > a ==> result.0 == u",
                       "b < data[v] ==> result.1 == v", "a >= data[u] ==> result.0 == u + 1",
                       results=("usize", "usize"))
        body = code([load(25, 27, 6), compare(25, 21), select(26, 6, 6, 8, increment=True),
                     load(21, 27, 14), compare(10, 21), select(13, 14, 14, 3, increment=True)])
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "update", bytes(4) + body)])
                shared = dict(symbol="update", offset=4, bytes=24, clobbers=[21, 25, 26],
                              program=hashlib.sha256(program).hexdigest())
                self.assertEqual(proposals(program, page), [
                    dict(shared, inputs=[6, 27, None, 14, 21, 10], output=[26, 13]),
                    dict(shared, inputs=[14, 27, None, 6, 10, 21], output=[13, 26]),
                ])
        with self.assertRaises(Rejected):
            proposals(elf([("many", (body + bytes(4)) * 17)]), page)

    def test_select_loaded_elements(self):
        for scale, bits in enumerate((8, 16, 32, 64)):
            kind = f"u{bits}"
            for op, opposite, cond in [("==", "!=", 0), ("!=", "==", 1), (">=", "<", 2),
                                       ("<", ">=", 3), (">", "<=", 8), ("<=", ">", 9)]:
                with self.subTest(bits=bits, op=op):
                    page = indexed([("items", f"&[{kind}]"), ("i", "usize"), ("key", kind)],
                                   f"items[i] {op} key ==> result == items[i]",
                                   f"items[i] {opposite} key ==> result == key", results=(kind,))
                    words = [load(11, 23, 7, scale), compare(11, 2, bits == 64),
                             select(3, 11, 2, cond, wide=bits == 64)]
                    item, = proposals(elf([("pick", code(words))]), page)
                    self.assertEqual((item["inputs"], item["output"]), ([23, None, 7, 2], 3))
                    self.assertNotIn("clobbers", item)
                    words[1] ^= 1 << 31
                    self.assertEqual(matches(page, words), [])

    def test_shared_comparison_and_index_arithmetic(self):
        middle = "lo + (hi - lo) / 2"
        page = indexed([("xs", "&[u64]"), ("lo", "usize"), ("hi", "usize"), ("key", "u64")],
                       f"xs[{middle}] < key ==> result.0 == {middle} + 1 && result.1 == hi",
                       f"xs[{middle}] >= key ==> result.0 == lo && result.1 == {middle}",
                       results=("usize", "usize"))
        words = [0xCB000082, 0xD341FC42, 0x8B020002, load(5, 3, 2), compare(5, 10),
                 select(4, 4, 2, 3), select(0, 0, 2, 2, increment=True)]
        self.assertEqual(matches(page, words), [(0, 28, [3, None, 0, 4, 10], [0, 4])])
        for i, mask in ((1, 3 << 16), (3, 1 << 16), (5, 1 << 12), (6, 1 << 10)):
            changed = words.copy()
            changed[i] ^= mask
            self.assertEqual(matches(page, changed), [])

    def test_observed_length_is_an_input(self):
        page = indexed([("at", "usize"), ("items", "&[u64]")],
                       "items[at] >= 17 ==> result == items.len()", "17 > items[at] ==> result == at")
        words = [load(9, 1, 12), 0xF100001F | 17 << 10 | 9 << 5, select(2, 4, 12, 2)]
        self.assertEqual(matches(page, words), [(0, 12, [12, 1, 4], 2)])
        words[1] ^= 1 << 10
        self.assertEqual(matches(page, words), [])

    def test_read_at_a_selected_position(self):
        params = [("i", "usize"), ("first", "&[u64]"), ("x", "u64"), ("second", "&[u64]"), ("y", "u64")]
        rules = ["first[i] > x && second[i] > y ==> result == i",
                 "first[i] > x && second[i] <= y ==> result == i + 1",
                 "first[i] <= x && second[i + 1] > y ==> result == i + 1",
                 "first[i] <= x && second[i + 1] <= y ==> result == i + 1 + 1"]
        body = [load(12, 10, 9), compare(12, 1), select(20, 9, 9, 8, increment=True),
                load(11, 21, 20), compare(11, 8), select(3, 20, 20, 8, increment=True)]
        page = indexed(params, *reversed(rules))
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                program = file([(prefix + "two", code(body))])
                entry, = proposals(program, page)
                self.assertEqual(entry["inputs"], [9, 10, None, 1, 21, None, 8])
                self.assertEqual(entry["output"], 3)
                self.assertEqual(entry["clobbers"], [20])
                self.assertEqual(entry["bytes"], 24)
                Site.select(program, page, json.dumps(entry).encode())
        for change in [rules[:3], [rules[0], *rules], [rules[0], *rules[:3]],
                       [*rules[:3], rules[3].replace("i + 1]", "i]")],
                       [*rules[:3], rules[3].replace("1 + 1", "1")],
                       [*rules[:3], rules[3].replace("second", "first")]]:
            with self.subTest(change=change):
                self.assertEqual(matches(indexed(params, *change), body), [])
        for mutated in (load(11, 21, 9), load(11, 10, 20), load(11, 21, 20, 2)):
            self.assertEqual(matches(page, body[:3] + [mutated] + body[4:]), [])
        self.assertEqual(matches(page, body[:2] + [body[2] ^ (1 << 31)] + body[3:]), [])
        self.assertEqual(matches(page, body + body), [(0, 24, [9, 10, None, 1, 21, None, 8], 3),
                                                       (24, 24, [9, 10, None, 1, 21, None, 8], 3)])

    def test_indexed_operands_flags_and_complements(self):
        parameters = [("xs", "&[u64]"), ("at", "usize"), ("n", "usize")]
        one = "xs[at] < n ==> result == at"
        two = "xs[at] >= n ==> result == at + 1"
        page = indexed(parameters, one, two)
        words = [load(6, 5, 8), compare(6, 7), select(2, 8, 8, 3, increment=True)]
        self.assertEqual(matches(page, words), [(0, 12, [5, None, 8, 7], 2)])
        for reg in (16, 17, 18, 29, 30, 31):
            for index, shift in ((0, 0), (0, 5), (0, 16), (1, 5), (1, 16), (2, 0), (2, 5), (2, 16)):
                with self.subTest(reg=reg, index=index, shift=shift):
                    changed = words.copy()
                    changed[index] = changed[index] & ~(31 << shift) | reg << shift
                    self.assertEqual(matches(page, changed), [])
        for index, mask in ((0, 1 << 22), (0, 1 << 30), (0, 1 << 12), (0, 1 << 15), (0, 1 << 16),
                            (1, 1 << 10), (1, 1 << 31), (2, 1 << 31), (2, 1 << 30), (2, 1 << 12), (2, 1 << 10)):
            with self.subTest(index=index, mask=mask):
                changed = words.copy()
                changed[index] ^= mask
                self.assertEqual(matches(page, changed), [])
        for extra in (compare(6, 9), 0xD65F03C0, load(6, 5, 7), 0x91000421):
            self.assertEqual(matches(page, words[:2] + [extra, words[2]]), [])
        self.assertEqual(matches(page, [words[0], words[2]]), [])
        self.assertEqual(matches(indexed([*parameters, ("unused", "usize")], one, two), words), [])
        for other in (one, two.replace(">=", ">"), two.replace("at]", "n]"), two.replace("at + 1", "at"),
                      two.replace("n ==>", "unknown ==>"), "result == at", two + " " * 512):
            with self.subTest(other=other):
                self.assertEqual(matches(indexed(parameters, one, other), words), [])

    def test_repeated_clobbers_and_range_limit(self):
        def candidates(count):
            value = "items[i" + " + 1" * count + "]"
            page = indexed([("items", "&[u64]"), ("i", "usize"), ("key", "usize")],
                           f"{value} == key ==> result == i", f"{value} != key ==> result == key")
            words = [0x91000519] + [0x91000739] * (count - 1)
            words += [load(25, 2, 25), compare(25, 7), select(25, 8, 7, 0)]
            return proposals(elf([("choose", code(words))]), page)

        item, = candidates(9)
        self.assertEqual((item["inputs"], item["clobbers"], item["bytes"]), ([2, None, 8, 7], [25], 48))
        self.assertEqual(candidates(10), [])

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
