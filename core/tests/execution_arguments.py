import json
from pathlib import Path
import platform
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"


def inputs(n):
    return ", ".join(f"a{i}: usize" for i in range(n))


class ExecutionArguments(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.obj = self.root / "run.o"
        self.bundle = self.root / "proof"

    def pel(self, *args, status=0):
        result = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, status, (result.stdout, result.stderr))
        if "--json" in args:
            return json.loads(result.stdout)

    def verify(self, src, name):
        self.pel("build", "--library", src, name, "-o", self.obj)
        claim = (src, name, "--execution", "--object", self.obj, "--json")
        made = self.pel("check", *claim, "--out", self.bundle)
        got = self.pel("verify", self.bundle, *claim, "--python")
        self.assertTrue(got["receipt"]["Python"])
        self.assertEqual(made["receipt"]["Image"], got["receipt"]["Image"])
        return ("verify", self.bundle, *claim)

    def test_stacked_record_field_reaches_the_written_bytes(self):
        self.verify(ROOT / "core/examples/rewrite.pel", "put_log")
        if platform.machine().lower() in ("aarch64", "arm64"):
            caller = self.root / "caller.c"
            caller.write_text("""#include "run.h"
int main(void) {
    uint8_t data[272] = {0};
    if (put_log(data, 256, 1, 2, 3, 4, 5, 6, 7)) return 1;
    for (size_t i = 0; i < sizeof(data); i++) {
        size_t want = i >= 128 && i < 184 && i % 8 == 0 ? (i - 128) / 8 + 1 : 0;
        if (data[i] != want) return 2;
    }
    return 0;
}
""")
            exe = self.root / "caller"
            subprocess.run(["cc", caller, self.obj, "-o", exe], check=True, timeout=30)
            subprocess.run([exe], check=True, timeout=10)

    def test_the_last_argument_crosses_a_private_call(self):
        src = self.root / "nested.pel"
        text = f"""fn leaf({inputs(13)}) -> usize {{
    if a12 != 0 {{ return a12; }}
    return a8;
}}
fn root({inputs(14)}) -> usize {{
    let t = leaf(a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13);
    return t ^ a0;
}}
"""
        src.write_text(text)
        verify = self.verify(src, "root")
        src.write_text(text.replace("a12,a13);", "a12,a12);"))
        stale = self.pel(*verify, status=1)
        self.assertIn("does not prove this contract", stale["reason"])
        self.pel("build", "--library", src, "root", "-o", self.obj)
        src.write_text(text)
        stale = self.pel(*verify, status=1)
        self.assertIn("submitted bytes differ", stale["reason"])

    def test_inline_input_and_result_share_long_expressions(self):
        src = self.root / "expand.pel"
        text = f"""inline fn plus(n: usize, m: usize) -> usize {{
    return n.wrapping_add(m).wrapping_add(n).wrapping_add(m);
}}
fn root({inputs(9)}) -> usize {{
    let x = a8.wrapping_add(a1).wrapping_add(a8).wrapping_add(a1);
    return plus(x, a0);
}}
"""
        src.write_text(text)
        verify = self.verify(src, "root")
        for changed in (
            text.replace("wrapping_add(a8)", "wrapping_add(a7)"),
            text.replace("wrapping_add(n)", "wrapping_add(m)"),
        ):
            src.write_text(changed)
            stale = self.pel(*verify, status=1)
            self.assertIn("does not prove this contract", stale["reason"])

    def test_unused_division_still_needs_a_nonzero_stack_argument(self):
        src = self.root / "unused.pel"
        src.write_text(f"fn root({inputs(9)}) -> usize {{ let y = a0 / a8; return a7; }}")
        bad = self.pel("check", src, "root", "--execution", "--json", status=1)
        self.assertIn("cannot prove division (0 < a8)", bad["reason"])


if __name__ == "__main__":
    unittest.main()
