from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import HERE as CORE, OUTPUT, Rejected, SYSTEM, Session, digest, imports

BIN = CORE.parent / "target/release"
THEORIES = CORE.parent / "prover/theories"

READ = b"""use btree;
use btree_store;
use btree_page;
use system;

pub fn read_some(t: &mut [u64], area: &mut [u8], fd: usize, out: &mut [u8]) -> Answer with io
    stack 4096
    requires t.len() >= CELLS, area.len() >= PAGE * FIRST_FRAME, cache_ready(t, area) == true
    example t.len() == 514, area.len() == 278528, t[Store::shift] == 63, t[Store::mask] == 1,
        t[Store::stack] == 514, t[Store::list] == 514
    ensures cache_ready(t, area) == true, result.size <= out.len(), result.status != 0 ==> result.size == 0,
        io.got == old(io.got) + result.size, forall j in 0..result.size: out[j] == io.input[old(io.got) + j]
{
    let (n, code) = read(fd, out);
    if code != 0 { return Answer { status: code, size: 0 }; }
    return Answer { status: 0, size: n };
}
"""

HOST = b"""#include "btree.h"

Answer read_some(STORE_AND uint64_t, uint8_t *, uint64_t);

int main(void) {
    uint64_t t[514] = {[44] = 63, [45] = 1, [46] = 514, [47] = 514};
    static uint8_t area[278528];
    uint8_t out[2];
    Answer got = read_some(t, 514, area, sizeof area, 0, out, sizeof out);
    if (got.status || got.size != 2 || memcmp(out, "ok", 2)) return 1;
    Answer bad = read_some(t, 514, area, sizeof area, UINT64_MAX, out, sizeof out);
    return !bad.status || bad.size != 0;
}
"""


class ReadClaims(unittest.TestCase):
    def test_linked_read(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("linux", "darwin"):
            self.skipTest("native AArch64 required")
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            source, bundle = work / "read.pel", work / "proof"
            source.write_bytes(READ)
            with Session(BIN, THEORIES) as producer:
                chosen = producer.choose(READ, "read_some", imports(source))
                producer.check(chosen, output=bundle)
            image = (bundle / "body.bin").read_bytes()
            obj, exe = work / "read.o", work / "read"
            command = [BIN / "pel-receive", "--object", SYSTEM, "read_some"]
            obj.write_bytes(subprocess.check_output(command, input=image))
            command = ["cc", "-I", CORE / "tests", obj, "-x", "c", "-", "-o", exe]
            subprocess.run(command, input=HOST, check=True)
            subprocess.run([exe], input=b"ok", check=True, timeout=10)
            with Session(BIN, THEORIES, CORE.parent / "hol/check.py") as receiver:
                local = receiver.choose(source.read_bytes(), "read_some", imports(source))
                reference, = receiver.compiler.render(("reference.thy",), "reference", local, OUTPUT)
                self.assertIn(br"u 0 = v /\ u 1 = also1 /\ u 41 = also41", reference)
                self.assertIn(b"agreed r h v also1 also41", reference)
                self.assertIn(b"spec_cache_ready rest", reference)
                report = receiver.receive(local, bundle, linked=(exe, "read_some"))
                self.assertEqual(report["Symbol"], "read_some")
                self.assertEqual(report["Image"], digest(image))
                self.assertEqual(report["Linked"], digest(exe.read_bytes()))
                self.assertTrue(report["Python"])
                for old, new in (
                    (b"result.status != 0", b"result.status == 0"),
                    (b"result.size <= out.len()", b"result.size < out.len()"),
                    (b"old(io.got) + result.size", b"old(io.got) + result.status"),
                    (b"out[j] == io.input", b"out[j] != io.input"),
                    (b"result.0 <= buf.len()", b"result.0 <= buf.len() + 1"),
                    (b"ensures cache_ready(t, area) == true", b"ensures cache_ready(t, area) == false"),
                ):
                    with self.subTest(clause=new):
                        self.assertEqual(local.count(old), 1)
                        changed = local.replace(old, new)
                        body, = receiver.compiler.render(("body.bin",), "compile", changed, OUTPUT)
                        self.assertEqual(body, image)
                        with self.assertRaisesRegex(Rejected, "does not prove this contract"):
                            receiver.receive(changed, bundle, linked=(exe, "read_some"))
                wrong = local.replace(b"status: code, size: 0", b"status: code, size: 1")
                altered, = receiver.compiler.render(("body.bin",), "compile", wrong, OUTPUT)
                self.assertNotEqual(image, altered)
                self.assertEqual(len(image), len(altered))
                with self.assertRaisesRegex(Rejected, "submitted bytes differ"):
                    receiver.receive(local, bundle, image=altered)
                data = exe.read_bytes()
                self.assertEqual(data.count(image), 1)
                other = work / "other"
                other.write_bytes(data.replace(image, altered))
                with self.assertRaisesRegex(Rejected, "linked bytes differ"):
                    receiver.receive(local, bundle, linked=(other, "read_some"))


if __name__ == "__main__":
    unittest.main()
