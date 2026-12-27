import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contract import Unsaid, functions

ROOT = Path(__file__).resolve().parents[2]


class HeaderNames(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)

    def command(self, *args):
        result = subprocess.run(args, cwd=self.root, env=dict(os.environ, PEL_CACHE="0", PEL_MODEL="0"), capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, (args, result.stdout, result.stderr))
        return result.stdout

    def compile(self, main=None):
        for cc, std, ext in (("cc", "c11", "c"), ("c++", "c++20", "cpp")):
            if cc == "c++" and not shutil.which(cc):
                continue
            with self.subTest(language=std):
                driver = self.root / ("driver." + ext)
                driver.write_text('#include "unit.h"\n' + (main or ""))
                flags = [cc, "-std=" + std, "-Wall", "-Wextra", "-Werror", "-pedantic-errors", driver]
                if main:
                    self.command(*flags, "unit.o", "-o", "client")
                    self.command(self.root / "client")
                else:
                    self.command(*flags, "-fsyntax-only")

    def selected(self, page, code, main):
        (self.root / "unit.peli").write_text(page)
        (self.root / "unit.pel").write_text(code)
        inputs = ["unit.pel", "--contract", "unit.peli"]
        self.command(ROOT / "bin/pel", "build", *inputs, "--library", "--assume-inputs", "-o", "unit.o")
        name = page.split("(")[0].split()[-1]
        reported = self.command(ROOT / "target/release/pel-compiler", "page", *inputs, "--entry", name)
        self.assertEqual(reported, page)
        self.compile(main)
        return (self.root / "unit.h").read_text()

    def test_backing_capacity_and_logical_length(self):
        header = self.selected(
            """fn payload_size(packet: &[u8], packet_len: usize, tag: usize) -> usize
    stack 0
    requires packet_len <= packet.len(), tag <= packet_len
    ensures result + tag == packet_len;
""",
            "impl payload_size { return packet_len - tag; }\n",
            "int main(void) { uint8_t data[64] = {0}; return payload_size(data, 64, 49, 12) != 37; }\n",
        )
        self.assertIn("const uint8_t *packet, size_t packet_len_2, size_t packet_len, size_t tag", header)
        self.assertIn("requires packet_len <= packet.len()", header)

    def test_multiple_counts_and_later_parameters(self):
        value = "a.len() + 2*a_len + 3*a_len_2 + 4*b_len + 5*b.len() + 6*b_len_2"
        header = self.selected(
            f"""fn combine(a: &[u8], a_len: usize, a_len_2: usize, b_len: usize, b: &[u8], b_len_2: usize) -> usize
    ensures result == {value};
""",
            f"impl combine {{ return {value}; }}\n",
            """int main(void) {
    uint8_t a[11] = {0}, b[9] = {0};
    return combine(a, 11, 2, 17, 3, b, 9, 63) != 501;
}
""",
        )
        self.assertIn("size_t a_len_3, size_t a_len, size_t a_len_2", header)
        self.assertIn("size_t b_len, const uint8_t *b, size_t b_len_3, size_t b_len_2", header)

    def test_keywords_types_and_header_guard(self):
        self.selected(
            """fn marks(switch: &[u8], class: usize, pel_class: usize, size_t: usize, MARKS_H: usize, UINT8_MAX: usize) -> usize
    ensures result == switch.len() + class + pel_class + size_t + MARKS_H + UINT8_MAX;
""",
            "impl marks { return switch.len() + class + pel_class + size_t + MARKS_H + UINT8_MAX; }\n",
            "int main(void) { uint8_t data[7] = {0}; return marks(data, 7, 1, 2, 3, 4, 5) != 22; }\n",
        )

    def test_flattened_records_and_fixed_slices(self):
        source = """struct Pair { left: usize, class: usize }
pub fn pick(cols: &[Pair], item: Pair, item_left: usize, item_left_2: usize, key: &[u8; 2]) -> Pair {
    return item;
}
"""
        header = functions(source)["pick"].header()
        self.assertIn("size_t item_left_3, size_t item_class, size_t item_left, size_t item_left_2", header)
        self.assertIn("const uint8_t key[2]", header)
        self.assertNotIn("key_len", header)
        (self.root / "unit.h").write_text(header)
        self.compile()

    def test_an_exported_symbol_cannot_be_renamed(self):
        with self.assertRaisesRegex(Unsaid, "switch"):
            functions("fn switch(x: usize) -> usize ensures result == x;")["switch"].header()


if __name__ == "__main__":
    unittest.main()
