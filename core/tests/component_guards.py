import json
from pathlib import Path
import resource
import signal
import subprocess
import tempfile
import unittest

PEL = Path(__file__).resolve().parents[2] / "bin/pel"


def disable_core_dumps():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


class ComponentGuards(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        root = Path(work.name)
        (root / "seats.peli").write_text("""fn pairs_needed(n: usize) -> usize
    requires n <= 9
    ensures result == (n + 1) / 2;
""")
        (root / "seats.pel").write_text("""fn full_pairs(n: usize) -> usize { return n / 2; }
impl pairs_needed { return full_pairs(n); }
""")
        (root / "main.pel").write_text("""use io: read_all, write_all;
use seats: pairs_needed as pairs;

fn main() -> error with io {
    let row = read_all(0)?;
    let n = row.len();
    if pairs(n) == (n + 1) / 2 {
        write_all(1, "all paired")?;
    } else {
        write_all(1, "one left")?;
    }
    return 0;
}
""")
        cls.program = root / "counter"
        report = root / "open.json"
        subprocess.run([PEL, "build", root, "-o", cls.program, "--obligations", report],
                       check=True, stdout=subprocess.PIPE, timeout=60)
        cls.claims = json.loads(report.read_bytes())

    def count(self, n):
        return subprocess.run([self.program], input=b"x" * n, capture_output=True, timeout=10,
                              preexec_fn=disable_core_dumps)

    def test_caller_uses_actual_result_despite_unproved_postcondition(self):
        functions = self.claims["functions"]
        self.assertIn("pairs_needed", functions["pel_local.main"]["calls"])
        component = functions["pairs_needed"]
        self.assertEqual(component["kind"], "component")
        self.assertEqual(component["module"], "seats")
        self.assertEqual(component["status"], "open")
        for n, expected in [(8, b"all paired"), (9, b"one left")]:
            with self.subTest(n=n):
                result = self.count(n)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, expected)

    def test_out_of_domain_call_traps_even_when_helper_would_succeed(self):
        result = self.count(10)
        self.assertEqual(result.returncode, -signal.SIGTRAP)
        self.assertEqual(result.stdout, b"")


if __name__ == "__main__":
    unittest.main()
