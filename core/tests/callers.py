from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
EXAMPLES = ROOT / "core/examples"


class Callers(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)

    def pel(self, *args, accepted=True):
        process = subprocess.run(
            [PEL, *args, "--json"],
            cwd=self.work,
            capture_output=True,
            timeout=180,
            env=dict(os.environ, PEL_CACHE="0"),
        )
        self.assertEqual(
            process.returncode, int(not accepted), (args, process.stdout[-500:], process.stderr[-500:])
        )
        result = json.loads(process.stdout)
        self.assertEqual(result["accepted"], accepted)
        if not accepted:
            self.assertNotIn("receipt", result)
            self.assertTrue(result["reason"])
        return result

    def replay(self, build, name, declaration, driver, inputs):
        source = self.work / "main.pel"
        source.write_text(driver)
        program = self.work / (build.name + ".exe")
        obj = build / "component.o"
        policy = EXAMPLES / name / "interface.peli"
        boundary = self.work / "interface.peli"
        boundary.write_text(declaration)
        subprocess.run(
            [PEL, "build", source, "--link", boundary, obj, "-o", program],
            check=True,
            capture_output=True,
            timeout=60,
        )
        result = self.pel(
            "verify", build / "package", policy, "--caller", "--object", obj, "--program", program, "--python"
        )
        receipt = result["receipt"]
        self.assertEqual(result["program_status"], "open")
        self.assertTrue(receipt["Python"])
        self.assertEqual(receipt["Symbol"], name)
        self.assertEqual(receipt["Linked"], sha256(program.read_bytes()).hexdigest())
        self.assertEqual(receipt["Image"], sha256((build / "package/body.bin").read_bytes()).hexdigest())
        for data, expected in inputs:
            result = subprocess.run([program], input=data, capture_output=True, check=True, timeout=10)
            self.assertEqual(result.stdout, expected)
        return receipt

    def test_result_after_call(self):
        out = self.work / "line"
        made = self.pel(
            "compose",
            EXAMPLES / "next_line/main.pel",
            "--callee",
            EXAMPLES / "find_from/interface.peli",
            EXAMPLES / "find_from.pel",
            "-o",
            out,
        )
        read = self.replay(
            out,
            "next_line",
            "fn next_line(input: &[u8], start: usize) -> usize ensures result <= input.len();",
            """use io: read_all, write_all;
use interface: next_line;

fn main() -> error with io {
    let data = read_all(0)?;
    let n = next_line(data, 0);
    write_all(1, data[..n])?;
    return 0;
}
""",
            [(b"a\nb", b"a\n"), (b"no newline", b""), (b"", b"")],
        )
        self.assertEqual(read["Claim"], made["receipt"]["Claim"])
        self.assertEqual(read["Image"], made["receipt"]["Image"])

    def test_replacing_a_copy_function(self):
        body = EXAMPLES / "copy_bytes.pel"
        helper = EXAMPLES / "copy_bytes/interface.peli"
        outer = EXAMPLES / "read_value/main.pel"
        policy = EXAMPLES / "read_value/interface.peli"
        first, second = self.work / "first", self.work / "second"
        command = ["compose", outer, "--callee", helper]
        initial = self.pel(*command, body, "-o", first)
        self.assertEqual(initial["caller_proofs_reused"], 0)
        alternate = self.work / "copy.pel"
        alternate.write_text(
            body.read_text().replace(
                "    for i", "    if src.len() == 1 { dst[0] = src[0]; return 1; }\n    for i", 1
            )
        )
        revision = self.pel(*command, alternate, "-o", second, "--reuse", first)
        self.assertEqual(revision["caller_proofs_reused"], 1)
        self.assertEqual(initial["receipt"]["Claim"], revision["receipt"]["Claim"])
        self.assertNotEqual(initial["callee_image"], revision["callee_image"])
        for file in ("caller/front1.bin", "caller/inputs.json", "package/003.holproof"):
            self.assertEqual((first / file).read_bytes(), (second / file).read_bytes())
        self.replay(
            second,
            "read_value",
            """fn read_value(to: &mut [u8], record: &[u8]) -> usize
    changes to[0..to.len()]
    ensures result <= to.len();
""",
            """use io: read_all, write_all;
use interface: read_value;

fn main() -> error with io {
    let record = read_all(0)?;
    let mut value = allocate[u8](record.len())?;
    let n = read_value(value, record);
    write_all(1, value[..n])?;
    return 0;
}
""",
            [(b"\0\1\1kv", b"v"), (b"\0\1\2kv", b""), (b"\0", b"")],
        )
        self.pel(
            "verify",
            first / "package",
            policy,
            "--caller",
            "--program",
            self.work / "second.exe",
            accepted=False,
        )
        stale = second / "callee/body.bin"
        stale.write_bytes((first / "callee/body.bin").read_bytes())
        self.pel("verify", second / "callee", helper, "--callee", "--python", accepted=False)
        shutil.rmtree(second)
        imported = self.pel(
            "compose",
            EXAMPLES / "copy_if_fits/main.pel",
            EXAMPLES / "copy_value/main.pel",
            "--callee",
            helper,
            first / "callee",
            "-o",
            second,
        )
        self.assertTrue(imported["callee_provided"])
        self.assertEqual(imported["callers"], 2)
        self.assertEqual(imported["callee_image"], initial["callee_image"])
        self.pel("verify", second / "package", EXAMPLES / "copy_value/interface.peli", "--caller")
        shutil.rmtree(second)
        changed = self.work / "changed.pel"
        changed.write_text(outer.read_text().replace("return 0;", "return 1;", 1))
        self.pel("compose", changed, "--callee", helper, body, "--reuse", first, "-o", second, accepted=False)
        stronger = self.work / "stronger.peli"
        stronger.write_text(helper.read_text().replace("src.len() <= dst.len()", "src.len() < dst.len()"))
        self.pel("compose", outer, "--callee", stronger, body, "--reuse", first, "-o", second, accepted=False)
        reason = self.pel("compose", outer, "--callee", stronger, body, "-o", second, accepted=False)
        self.assertIn("cannot prove precondition", reason["reason"])
        self.assertIn("record[2] < to.len()", reason["reason"])
        self.assertIn("record[2] <= to.len()", reason["reason"])
        self.assertFalse(second.exists())
        for part, expected in [
            ("caller/front1.bin", "code generated for caller 1 changed"),
            ("package/003.holproof", "caller proof changed"),
        ]:
            original = (first / part).read_bytes()
            (first / part).write_bytes(original[:-1])
            changed = self.pel(*command, body, "--reuse", first, "-o", second, accepted=False)
            self.assertIn(expected, changed["reason"])
            self.assertFalse(second.exists())
            (first / part).write_bytes(original)
        image = first / "package/body.bin"
        code = bytearray(image.read_bytes())
        target = (first / "caller/front1.bin").stat().st_size
        for at in range(0, target, 4):
            word = int.from_bytes(code[at : at + 4], "little")
            if word & 0xFC000000 in (0x14000000, 0x94000000) and at + 4 * (word & 0x3FFFFFF) == target:
                code[at] ^= 1
                break
        else:
            self.fail("expected a direct branch into the helper")
        image.write_bytes(code)
        self.pel("verify", first / "package", policy, "--caller", "--python", accepted=False)


if __name__ == "__main__":
    unittest.main()
