import hashlib
from pathlib import Path
from struct import pack, pack_into
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.discover import proposals
from linked_names import DOTTED, FORMATS, elf, macho
from verify import Rejected


def code(*words):
    return pack(f"<{len(words)}I", *words)


def registers(op, dest, left, right):
    return op | dest | left << 5 | right << 16


def difference(left, right, temp, output):
    return code(registers(0xEB000000, temp, left, right), registers(0xDA808400, output, temp, temp))


RET = code(0xD65F03C0)
LEAF = difference(0, 1, 2, 0) + RET
FIRST = difference(4, 2, 7, 4)
SECOND = difference(13, 8, 15, 15)


def site(binary, name, offset, inputs, output, size=8):
    return dict(symbol=name, offset=offset, bytes=size, inputs=inputs, output=output,
                program=hashlib.sha256(binary).hexdigest())


class Discover(unittest.TestCase):
    def test_paired_results_in_declaration_order(self):
        ref = code(0xDAC00002, 0xDAC01042, 0x8B020022, 0xD1000403, 0x8A030001, 0x91000440) + RET
        prefix = code(0xDAC00023, 0xDAC01063, 0x8B0300C3, 0xD1000428, 0x8A080021)
        good = prefix + code(0x91000463)
        clobbered = prefix + code(0x91000461)
        for platform, file, label in FORMATS:
            with self.subTest(platform=platform):
                data = file([(label + "ref", ref), (label + DOTTED, clobbered + good)])
                self.assertEqual(proposals(data, "ref", 2, DOTTED, results=2),
                                 [site(data, DOTTED, 24, [1, 6], [3, 1], 24)])

    def test_preserved_result_must_still_be_live(self):
        for ref, good, lost, inputs, outputs in [
            (0xDAC01001, 0xDAC010EC, 0xDAC010E7, [7], [7, 12]),
            (0x8B010000, 0x8B0700C6, 0x8B0700C7, [6, 7], [6, 7]),
        ]:
            with self.subTest(word=hex(ref)):
                data = elf([("ref", code(ref) + RET), ("body", code(lost, good))])
                self.assertEqual(proposals(data, "ref", len(inputs), results=2),
                                 [site(data, "body", 4, inputs, outputs, 4)])

    def test_no_inferred_result_or_input(self):
        for word, slots in [(0xDAC00000, 1), (0xDAC00000, 2), (0x8B010002, 2)]:
            with self.subTest(word=hex(word), slots=slots), self.assertRaises(Rejected):
                proposals(elf([("ref", code(word) + RET)]), "ref", slots, results=2)
        for count in (0, 3, True, 2.0):
            with self.subTest(count=count), self.assertRaises(Rejected):
                proposals(elf([("ref", LEAF)]), "ref", 2, results=count)

    def test_bit_operations_require_exact_width_and_dependency(self):
        ref = code(0xDAC00000, 0xDAC01000) + RET
        good = code(0xDAC00062, 0xDAC01042)
        for left, right in [(0x5AC00062, 0xDAC01042), (0xDAC00062, 0x5AC01042),
                            (0xDAC00062, 0xDAC01062), (0xDAC01062, 0xDAC01042)]:
            with self.subTest(left=hex(left), right=hex(right)):
                data = elf([("ref", ref), ("body", code(left, right) + good)])
                self.assertEqual(proposals(data, "ref", 1), [site(data, "body", 8, [3], 2)])
        for word in (0x5AC00000, 0x5AC01000, 0xDAC01400):
            with self.subTest(word=hex(word)), self.assertRaises(Rejected):
                proposals(elf([("ref", code(word) + RET)]), "ref", 1)

    def test_distinct_instances(self):
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                data = file([(prefix + "reference", LEAF), (prefix + DOTTED, RET + FIRST + SECOND),
                             (prefix + "other", FIRST)])
                inside = [site(data, DOTTED, 4, [4, 2], 4), site(data, DOTTED, 12, [13, 8], 15)]
                self.assertEqual(proposals(data, "reference", 2, DOTTED), inside)
                self.assertEqual(proposals(data, "reference", 2), [site(data, "other", 0, [4, 2], 4), *inside])
                self.assertEqual(proposals(data, "reference", 2, "reference"), [])
                with self.assertRaises(Rejected):
                    proposals(data, "reference", 2, "missing")

    def test_whole_symbol_boundaries(self):
        for platform, file, prefix in FORMATS:
            with self.subTest(platform=platform):
                data = file([(prefix + "ref", LEAF), (prefix + "left", FIRST[:4]), (prefix + "right", FIRST[4:])])
                self.assertEqual(proposals(data, "ref", 2), [])

    def test_comparison_without_destination(self):
        ref = code(0xEB01001F, 0x9A810000) + RET
        good = code(0xEB07009F, 0x9A870086)
        wrong = code(0xEB070084, 0x9A870086)
        data = elf([("ref", ref), ("body", wrong + good)])
        self.assertEqual(proposals(data, "ref", 2), [site(data, "body", 8, [4, 7], 6)])

    def test_exact_condition_width_and_sources(self):
        for bit in (31, 29, 10, 32 + 12, 32 + 5, 32 + 16):
            with self.subTest(bit=bit):
                changed = (int.from_bytes(FIRST, "little") ^ (1 << bit)).to_bytes(8, "little")
                data = elf([("ref", LEAF), ("body", changed + SECOND)])
                self.assertEqual(proposals(data, "ref", 2), [site(data, "body", 8, [13, 8], 15)])

    def test_register_bounds_and_aliases(self):
        for fields in [(2, 2, 7, 4), (16, 2, 7, 4), (4, 31, 7, 4), (4, 2, 17, 4), (4, 2, 7, 18)]:
            with self.subTest(fields=fields):
                data = elf([("ref", LEAF), ("body", difference(*fields))])
                self.assertEqual(proposals(data, "ref", 2), [])

    def test_live_values(self):
        ref = code(0x91000402, 0x8B010040) + RET
        good = code(0x910004C3, 0x8B040066)
        clobbered = code(0x910004C3, 0x8B030066)
        duplicate = code(0x910004C3, 0x8B060066)
        data = elf([("ref", ref), ("body", clobbered + duplicate + good)])
        self.assertEqual(proposals(data, "ref", 2), [site(data, "body", 16, [6, 4], 6)])

    def test_result_survives(self):
        ref = code(0x91000400, 0x91000802) + RET
        good = code(0x910004C3, 0x91000865)
        lost = code(0x910004C3, 0x91000863)
        data = elf([("ref", ref), ("body", lost + good)])
        self.assertEqual(proposals(data, "ref", 1), [site(data, "body", 8, [6], 3)])

    def test_loads(self):
        ref = code(0xF8617802, 0xF9400442, 0x8B010040) + RET
        good = code(0xF86378A6, 0xF94004C6, 0x8B0300C3)
        for i, bit in [(0, 12), (1, 10), (1, 5), (2, 16)]:
            with self.subTest(i=i, bit=bit):
                changed = bytearray(good)
                changed[4 * i + bit // 8] ^= 1 << (bit % 8)
                data = elf([("ref", ref), ("body", good + changed)])
                self.assertEqual(proposals(data, "ref", 2), [site(data, "body", 0, [5, 3], 3, 12)])

    def test_read_modify_write_and_zero_register(self):
        for ref, candidate, wrong, inputs, result in [
            (0xF2A000E0, 0xF2A000EC, 0xF28000EC, [12], 12),
            (0xB3400020, 0xB3400047, 0xB3400042, [7, 2], 7),
            (0x9B017C00, 0x9B037CA4, 0x9B030CA4, [5, 3], 4),
            (0x8A010000, 0x8A070082, 0x8A470082, [4, 7], 2),
            (0x92401C00, 0x92401CE2, 0x924018E2, [7], 2),
            (0x9AC10800, 0x9AC70882, 0x9AC70C82, [4, 7], 2),
        ]:
            with self.subTest(word=hex(ref)):
                data = elf([("ref", code(ref) + RET), ("body", code(wrong, candidate))])
                self.assertEqual(proposals(data, "ref", len(inputs)), [site(data, "body", 4, inputs, result, 4)])

    def test_limits(self):
        add = code(0x91000400)
        data = elf([("ref", add * 128 + RET), ("fits", RET * 3968 + add * 128),
                    ("too_long", RET * 3969 + add * 128)])
        self.assertEqual(proposals(data, "ref", 1), [site(data, "fits", 15872, [0], 0, 512)])
        ref = code(*(registers(0x8B000000, 0, 0, i) for i in range(1, 8)))
        body = code(*(registers(0x8B000000, 15, 15, i) for i in range(14, 7, -1)))
        data = elf([("ref", ref + RET), ("body", body)])
        self.assertEqual(proposals(data, "ref", 8), [site(data, "body", 0, list(range(15, 7, -1)), 15, 28)])

    def test_unsupported_references(self):
        add = code(0x91000400)
        for ref in (RET, add, add * 129 + RET, RET + add + RET, code(0x14000001) + add + RET,
                    code(0xF9000400) + add + RET, code(0xF94003E0) + add + RET,
                    code(0x9A800000) + RET, code(0x91000401) + RET, code(0x91000410) + add + RET,
                    code(0x91000440) + RET, code(0x9240FC00) + RET):
            with self.subTest(ref=ref[:8].hex(), size=len(ref)), self.assertRaises(Rejected):
                proposals(elf([("ref", ref)]), "ref", 1)
        data = elf([("ref", LEAF)])
        for slots in (0, 1, 3, 9, 2.0):
            with self.subTest(slots=slots), self.assertRaises(Rejected):
                proposals(data, "ref", slots)

    def test_wrong_architecture(self):
        for file, prefix, at, machine in [(elf, "", 18, 62), (macho, "_", 4, 0x1000007)]:
            data = bytearray(file([(prefix + "ref", LEAF), (prefix + "body", FIRST)]))
            pack_into("<H" if at == 18 else "<I", data, at, machine)
            with self.subTest(machine=machine), self.assertRaises(Rejected):
                proposals(bytes(data), "ref", 2)


if __name__ == "__main__":
    unittest.main()
