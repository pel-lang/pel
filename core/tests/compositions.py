import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import application
import objects


ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
DIGITS = (ROOT / "examples/digits/main.pel").read_text()


class Compositions(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.work = Path(root.name)
        self.source = self.work / "main.pel"

    def build(self, *flags):
        with tempfile.TemporaryDirectory(dir=self.work) as out:
            folder = Path(out)
            report, binary, parts = folder / "open.json", folder / "digits", folder / "obj"
            subprocess.run([PEL, "build", self.source, *flags, "-o", binary,
                            "--objects", parts, "--obligations", report],
                           capture_output=True, check=True, timeout=60)
            model = json.loads(report.read_bytes())
            self.assertEqual(model["status"], "open")
            units = model["functions"]
            obj = parts / "pel.program.o"
            for unit in units.values():
                for row in unit.get("compositions", ()):
                    self.assertNotIn(row["symbol"], units)
                    self.assertEqual(row["status"], "open")
                    self.assertTrue(objects.whole(obj, row["symbol"])[0])
            data = bytes(range(256)) * 37
            run = subprocess.run([binary], input=data, capture_output=True, check=True, timeout=10)
            return units, obj.read_bytes(), run.stdout

    def test_only_generated_calls_are_listed_and_the_source_graph_survives(self):
        for public in (True, False):
            self.source.write_text(DIGITS if public else DIGITS.replace("pub fn", "fn"))
            first, second = ("digits", "ascii") if public else ("pel_local.digits", "pel_local.ascii")
            keep = "" if public else "main."
            for flags in ((), ("--without-search",), ("--keep-call", keep + "digits"),
                          ("--keep-call", keep + "ascii")):
                with self.subTest(public=public, flags=flags):
                    units, _, output = self.build(*flags)
                    self.assertEqual(output, b"0123456789" * 37)
                    caller = units["pel_local.emit"]
                    self.assertEqual(caller["calls"], [first, second, "pel_local.write_all"])
                    if flags:
                        self.assertTrue(all("compositions" not in u for u in units.values()))
                        continue
                    row, = caller["compositions"]
                    self.assertEqual(row["first"], first)
                    self.assertEqual(row["second"], second)
                    self.assertEqual(row["symbol"], "pel_compose_6_digits_ascii" if public else
                                     "pel_compose_16_pel_local_digits_pel_local_ascii")
                    for stage in (first, second):
                        self.assertTrue(units[stage]["inlined"])
                        self.assertEqual(units[stage]["direct_branches"], 0)

    def test_an_unused_worker_is_not_a_composed_call(self):
        text = DIGITS.replace("let live =", "if false { let live =")
        self.source.write_text(text.replace("data[..n])?;", "data[..n])?; }"))
        units, _, output = self.build()
        self.assertEqual(output, b"")
        self.assertNotIn("compositions", units["pel_local.emit"])

    def test_repeated_calls_and_a_second_target_stay_distinct(self):
        second = DIGITS[DIGITS.index("pub fn ascii"):DIGITS.index("fn emit")]
        text = DIGITS.replace("fn emit", second.replace("ascii", "convert") + "fn emit")
        self.source.write_text(text.replace("let n = ascii(data[..live]);", """
            let a = ascii(data[..live]);
            let next = digits(data);
            let b = ascii(data[..next]);
            let last = digits(data);
            let n = convert(data[..last]);"""))
        units, _, output = self.build()
        first, repeated, last = units["pel_local.emit"]["compositions"]
        self.assertEqual(first, repeated)
        self.assertEqual(first["second"], "ascii")
        self.assertEqual(last["second"], "convert")
        self.assertNotEqual(first["symbol"], last["symbol"])
        self.assertEqual(output, self.build("--without-search")[2])

    def test_watch_tracks_the_actual_target_after_edits_and_undo(self):
        frame = self.work / "frame"
        command = [application.compiler(), "watch-build", self.source, ROOT / "lib", application.SYSTEM, frame]
        self.source.write_text(DIGITS)
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as server:
            for text, expected in (
                (DIGITS, "ascii"),
                (DIGITS.replace("ascii", "encode"), "encode"),
                (DIGITS.replace("data[i] <= 9", "data[i] <= 9 && data[i] < 20"), None),
                (DIGITS.replace("+ 48", "+ 51"), "ascii"),
                (DIGITS, "ascii"),
            ):
                self.source.write_text(text)
                kind, data = application.request(server, b"?")
                self.assertEqual(kind, b"built", data)
                units = application.inventory(data.split("\n", 1)[1])
                if expected:
                    row, = units["pel_local.emit"]["compositions"]
                    self.assertEqual(row["second"], expected)
                else:
                    self.assertNotIn("compositions", units["pel_local.emit"])
                fresh, code, _ = self.build()
                self.assertEqual(units, fresh)
                self.assertEqual((frame / "unit.o").read_bytes(), code)
                self.assertEqual(application.request(server, b"!"), (b"same", ""))
                shutil.rmtree(frame)
        self.assertEqual(server.returncode, 0)

    def test_bad_inventory_references_are_refused(self):
        base = "body\temit\nbody\ta\nbody\tb\ncall\temit\ta\ncall\temit\tb\n"
        for row in ("emit\tpel_compose_1_a_b\ta\tmissing", "absent\tpel_compose_1_a_b\ta\tb",
                    "emit\tpel_compose_1_a_b\ta\ta", "emit\t../worker\ta\tb", "emit\tworker"):
            with self.assertRaises(application.Usage):
                application.inventory(base + "compose\t" + row + "\n")


if __name__ == "__main__":
    unittest.main()
