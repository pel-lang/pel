from pathlib import Path
import struct
import subprocess
import tempfile
import unittest


TOOL = Path(__file__).resolve().parents[2] / "target/release/pel-core"


def table(bits, count, values, definitions=""):
    return (
        f"{definitions}\nconst T: [u{bits}; {count}] = {values};\n"
        f"fn pick(i: usize) -> usize requires i < {count} {{ return T[i]; }}\n"
    )


def compile_table(source):
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        path = out / "table.pel"
        path.write_text(source)
        result = subprocess.run([TOOL, "compile", path, out], capture_output=True)
        if result.returncode:
            raise ValueError(result.stderr.decode().strip())
        return (out / "body.bin").read_bytes()


class ConstantImages(unittest.TestCase):
    def test_layout(self):
        for bits, code in ((8, "B"), (16, "H"), (32, "I"), (64, "Q")):
            values = [0, 7, 1 << (bits - 1), (1 << bits) - 1]
            text = table(bits, len(values), str(values))
            with self.subTest(bits=bits):
                self.assertTrue(compile_table(text).endswith(struct.pack("<4" + code, *values)))

    def test_computed(self):
        fn = "spec fn pow(n: usize) -> usize { if n == 0 { 1 } else { 2 * pow(n - 1) } }"
        text = table(32, 16, "[for i in 0..16: pow(i)]", fn)
        data = struct.pack("<16I", *(2**i for i in range(16)))
        self.assertTrue(compile_table(text).endswith(data))

    def test_evaluation_limit(self):
        fn = "spec fn grow(n: usize) -> usize { if n == 0 { 1 } else { grow(n - 1) + grow(n - 1) } }"
        text = table(64, 1, "[for i in 0..1: grow(i + 13)]", fn)
        self.assertTrue(compile_table(text).endswith(struct.pack("<Q", 8192)))
        with self.assertRaisesRegex(ValueError, "cannot compute"):
            compile_table(text.replace("i + 13", "i + 14"))

    def test_limits(self):
        text = table(8, 65536, "[255; 65536]")
        self.assertTrue(compile_table(text).endswith(bytes([255]) * 65536))
        for text, message in [
            (table(8, 65537, "[255; 65537]"), "at most 65536"),
            (table(16, 2, "[1, 65536]"), "above 16 bits"),
            (table(8, 4, "[for i in 0..4: 1 / (3 - i)]"), "cannot compute 'T\\[3\\]'"),
        ]:
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, message):
                compile_table(text)


if __name__ == "__main__":
    unittest.main()
