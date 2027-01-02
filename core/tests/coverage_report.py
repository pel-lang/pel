from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import application
import pel


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
HEADER = ROOT / "examples/phnum"
SOURCE = """fn mix(a: usize, b: usize) -> usize {
    return a ^ b;
}

pub fn blend(a: usize, b: usize) -> usize {
    return mix(a, b);
}

pub fn sum(a: usize, b: usize) -> usize {
    return a ^ b;
}

pub fn low(n: usize) -> usize {
    return n & 15;
}

pub fn high(n: usize) -> usize {
    return n >> 4;
}

fn main() -> error {
    if high(49) != 3 || low(49) != 1 || blend(75, 21) != sum(75, 21) { return 1; }
    return 0;
}
"""


class Coverage(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.main = self.root / "main.pel"
        self.main.write_text(SOURCE)
        self.out = self.root / "review results"
        self.low = self.root / "lower.peli"
        self.low.write_text("fn low(n: usize) -> usize stack 0 ensures result == (n & 15);")
        self.high = self.root / "higher.peli"
        self.high.write_text("fn high(n: usize) -> usize stack 0 ensures result == (n >> 4);")

    def invoke(self, *args, status=0, cwd=None):
        p = subprocess.run([PEL, *args], cwd=cwd or self.root, capture_output=True, timeout=240)
        self.assertEqual(p.returncode, status, (args, p.stdout[-800:], p.stderr[-800:]))
        return p.stdout

    def check(self, project, *names, status=0):
        result = self.invoke("check", project, *names, "--coverage", "--json", "--out", self.out, status=status)
        self.assertEqual(result, (self.out / "coverage.json").read_bytes())
        report = json.loads(result)
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["accepted"], status == 0)
        return report

    def test_whole_and_inlined_results_share_one_program(self):
        app = self.root / "app"
        self.invoke("build", self.main, "-o", app)
        report = self.check(self.root, "low", "main.mix", "missing", "--expect", "high", self.high,
                            "--program", app, status=1)
        self.assertEqual(app.read_bytes(), (self.out / "program").read_bytes())
        self.assertEqual([p.relative_to(self.out) for p in self.out.rglob("program")], [Path("program")])
        low, local, absent, high = report["functions"]
        self.assertEqual([r["function_status"] for r in report["functions"]], ["proved", "open", "open", "proved"])
        self.assertEqual((low["contract"], high["contract"]), ("inferred", "selected"))
        self.assertNotIn("path", absent)
        self.assertNotIn("component", local)
        self.assertEqual(local["observation"]["entry_status"], "assumed")
        self.assertEqual(local["observation"]["site"]["symbol"], "blend")
        self.assertNotIn("sites", local["observation"])
        self.assertEqual(len(report["replay"]), 2)
        group, site = report["replay"]
        self.assertEqual(group, ["pel", "verify", ".", "expected-0.peli", "expected-3.peli",
                                 "--object", "component.o", "--program", "program", "--python"])
        self.assertEqual(site, ["pel", "verify", "1/proof", "expected-1.peli",
                                "--program", "program", "--python", "--site", "1/site.json"])
        shutil.copy(self.low, self.out / "expected-0.peli")
        shutil.copy(self.high, self.out / "expected-3.peli")
        (self.out / "expected-1.peli").write_text("fn pel_local_mix(a: usize, b: usize) -> usize stack 0 ensures result == (a ^ b);")
        (self.out / "coverage.json").unlink()
        for argv in (group, site):
            command = [a for a in argv[1:] if a != "--python"]
            replay = json.loads(self.invoke(*command, "--json", cwd=self.out))
            self.assertTrue(replay["accepted"])
            self.assertEqual(replay["program_status"], "open")
        self.assertEqual(replay["receipt"]["Claim"], local["observation"]["component"]["receipt"]["Claim"])
        self.assertEqual(replay["entry_status"], "assumed")
        self.invoke("verify", "1/proof", "expected-1.peli", "--program", "program", "--site", "1/site.json",
                    "--from-entry", cwd=self.out, status=1)
        (self.out / "expected-0.peli").write_text(self.low.read_text().replace("15", "7"))
        altered = json.loads(self.invoke(*[arg for arg in group[1:] if arg != "--python"], "--json",
                                         cwd=self.out, status=1))
        self.assertFalse(altered.get("accepted", False))
        self.assertEqual(altered["program_status"], "open")

    def test_selected_contract_is_never_substituted(self):
        self.low.write_text(self.low.read_text().replace("15", "14"))
        report = self.check(self.main, "--expect", "low", self.low, "--expect", "high", self.high, status=1)
        rejected, accepted = report["functions"]
        self.assertEqual(rejected["contract"], "selected")
        self.assertEqual(rejected["function_status"], "open")
        self.assertNotIn("path", rejected)
        self.assertFalse((self.out / "symbols/low").exists())
        self.assertEqual(accepted["function_status"], "proved")
        self.assertEqual((self.out / accepted["path"] / "contract.peli").read_bytes(), self.high.read_bytes())
        self.assertEqual(report["replay"], [accepted["replay"]])
        self.assertEqual(accepted["replay"][2], "symbols/high")

    def test_incorrect_names_do_not_fall_back_to_inference(self):
        report = self.check(self.main, "--expect", "low", self.high, "--expect", "ghost", self.low, status=1)
        self.assertEqual([r["function_status"] for r in report["functions"]], ["open", "open"])
        self.assertTrue(all(r["contract"] == "selected" and "path" not in r for r in report["functions"]))
        self.assertEqual(report["replay"], [])
        self.assertEqual(list(self.out.iterdir()), [self.out / "coverage.json"])

    def test_helper_is_resolved_from_the_actual_call(self):
        expected = HEADER / "phnum.peli"
        report = self.check(HEADER, "--expect", "phnum", expected)
        row, = report["functions"]
        self.assertEqual(row["scope"], "linked-call")
        self.assertEqual(row["through"], "count_offset")
        self.assertEqual(row["contract"], "selected")
        self.assertEqual(row["declaration"], expected.read_text())
        self.assertEqual(row["replay"][-2:], ["--through", "count_offset"])
        replay = json.loads(self.invoke("verify", self.out / "0/proof", expected, "--program", self.out / "program",
                                        "--through", "count_offset", "--json"))
        self.assertTrue(replay["accepted"])
        self.assertEqual(replay["receipt"], row["component"]["receipt"])

    def test_changed_inputs_do_not_publish(self):
        self.invoke("check", self.main, "low", "--coverage", "--out", self.out, "--program", self.main, status=1)
        self.assertFalse(self.out.exists())
        current = application.Generation.current

        app = self.root / "app"
        self.invoke("build", self.main, "-o", app)
        args = ["check", str(self.root), "--coverage", "--expect", "low", str(self.low), "--json",
                "--out", str(self.out), "--program", str(app)]

        for path in (self.low, app, self.main):
            with self.subTest(path=path):
                original = path.read_bytes()

                def update(state):
                    path.write_bytes(original + b" ")
                    return current(state)

                with patch.object(application.Generation, "current", update), redirect_stdout(io.StringIO()) as output:
                    status = pel.execute(pel.parser(args).parse_args(args))
                path.write_bytes(original)
                self.assertEqual(status, 1)
                self.assertIn("changed", json.loads(output.getvalue())["reason"])
                self.assertFalse(self.out.exists())

    def test_requests_and_destination(self):
        for options in [[], ["low", "low"], ["main"], ["low", "--watch"], ["low", "--types"],
                        ["low", "--requests"], ["low", "--through", "high"], ["low", "--keep-proved"],
                        ["low", "--contract", self.low], ["low", "--site", self.low],
                        ["--expect", "low", self.low, "--expect", "low", self.high],
                        ["--expect", "main", self.low], ["--expect", "low", self.main]]:
            self.invoke("check", self.main, *options, "--coverage", "--out", self.out, status=2)
            self.assertFalse(self.out.exists())
        self.invoke("check", self.main, "low", "--expect", "low", self.low, status=2)
        self.out.symlink_to("missing")
        self.invoke("check", self.main, "low", "--coverage", "--out", self.out, status=2)
        self.assertTrue(self.out.is_symlink())


if __name__ == "__main__":
    unittest.main()
