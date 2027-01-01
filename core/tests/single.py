import hashlib
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "core"))

import pel
from author import linked
from author.single import Single
from verify import Rejected


SOURCE = """use io: write_all;

pub fn remove_bias(data: &mut [u8]) -> usize
    requires forall i in 0..data.len(): data[i] >= 32
{
    for i in 0..data.len() {
        data[i] = data[i] - 32;
    }
    return data.len();
}

fn emit(data: &mut [u8]) -> error with io {
    let n = remove_bias(data);
    write_all(1, data[..n])?;
    return 0;
}

fn main() -> error with io {
    let mut input = allocate[u8](256)?;
    let n = read(0, input)?;
    emit(input[..n])?;
    return 0;
}
"""
HELPER = """fn remove_bias(data: &mut [u8]) -> usize
    stack 0
    requires forall i in 0..data.len(): data[i] >= 32
    ensures result == data.len(),
        forall j in 0..data.len(): data[j] == old(data[j]) - 32;
"""
RESULT = b"""fn decode(buf: &mut [u8]) -> usize
    stack 0
    requires buf.len() >= 64, forall k in 0..buf.len(): buf[k] >= 64
    ensures result == buf.len(),
        forall k in 0..buf.len(): buf[k] == old(buf[k]) - 32;
"""
NAMES = ("pel_local_emit", "remove_bias")


class OverlappingFrame(Single):
    def statement(self, compiler, text):
        statement, submit = super().statement(compiler, text)
        return statement.replace(b"separate lo n (r 0) (r 1)", b"separate lo n (r 0) 0"), submit


class DirectSlice(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory(prefix="single slice ")
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.app = self.root / "program"
        self.proof = self.root / "helper"
        self.bundle = self.root / "combined"
        (self.root / "main.pel").write_text(SOURCE)
        (self.root / "helper.peli").write_text(HELPER)
        self.pel("build", "main.pel", "--keep-call", "remove_bias", "--objects", "objects", "-o", self.app)
        self.pel("check", "helper.peli", "--object", "objects/pel.program.o", "--out", self.proof)

    def pel(self, *args):
        subprocess.run([ROOT / "bin/pel", *args], cwd=self.root, check=True, timeout=180)

    def produce(self, program, output, text=RESULT):
        output.mkdir()
        plan = Single.candidate(program, NAMES).using((self.proof,), pel.hollow)
        return linked.check(pel.BIN, output, text, plan, program, False, True)

    def test_linked_helper(self):
        data = bytes(range(64, 256))
        run = subprocess.run([self.app], input=data, capture_output=True, check=True, timeout=10)
        self.assertEqual(run.stdout, bytes(range(32, 224)))
        program = self.app.read_bytes()
        check = Single.select(program, NAMES)
        self.assertIsNone(check.setup)
        self.assertEqual(check.placement["begin"], 0)
        self.assertEqual(check.placement["end"], check.placement["first_call"] + 4)
        self.assertEqual(check.frame_bytes % 16, 0)
        self.assertGreater(check.frame_bytes, 0)
        with self.assertRaisesRegex(Rejected, "--from-entry"):
            Single.select(program, NAMES, from_entry=False)
        with self.assertRaisesRegex(Rejected, "one proof"):
            check.using((), pel.hollow)
        bad = bytearray(program)
        entry = check.placement["at"]
        pc = entry + check.placement["first_call"]
        bad[pc:pc + 4] = bytes.fromhex("c0035fd6")
        with self.assertRaisesRegex(Rejected, "one direct call"):
            Single.select(bytes(bad), NAMES)
        broken = bytearray(program)
        save = next(offset for offset in range(entry, pc, 4)
                    if struct.unpack_from("<I", program, offset)[0] & 0xFFE07C00 == 0xA9007800)
        broken[save + 1] |= 4
        with self.assertRaisesRegex(Rejected, "register saves"):
            self.produce(bytes(broken), self.root / "wrong save")
        altered = RESULT.replace(b" - 32;", b" - 31;")
        with self.assertRaisesRegex(Rejected, "declared result"):
            self.produce(program, self.root / "wrong result", altered)
        weaker = b"".join(line for line in RESULT.splitlines(keepends=True) if b"requires" not in line)
        with self.assertRaisesRegex(Rejected, "input conditions"):
            self.produce(program, self.root / "wrong input", weaker)
        proved = self.produce(program, self.bundle)
        self.assertEqual(proved["receipt"]["Linked"], hashlib.sha256(program).hexdigest())
        self.assertEqual({reg["Symbol"] for reg in proved["receipt"]["Regions"]}, set(NAMES))
        shutil.rmtree(self.proof)
        for name in ("program", "policy.thy", "contract.peli"):
            (self.bundle / name).unlink()
        received = linked.check(pel.BIN, self.bundle, RESULT, check, program, True, False)
        self.assertTrue(received["accepted"] and received["python"])
        self.assertEqual(received["receipt"], proved["receipt"])
        with self.assertRaisesRegex(Rejected, "submitted image differs"):
            linked.check(pel.BIN, self.bundle, RESULT, Single.select(bytes(broken), NAMES), bytes(broken), False, False)
        with self.assertRaisesRegex(Rejected, "holproof"):
            linked.check(pel.BIN, self.bundle, RESULT, OverlappingFrame.select(program, NAMES), program, False, False)
        with self.assertRaisesRegex(Rejected, "holproof"):
            linked.check(pel.BIN, self.bundle, altered, check, program, False, False)


if __name__ == "__main__":
    unittest.main()
