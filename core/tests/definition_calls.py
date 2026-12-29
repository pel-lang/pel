import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import unittest

CORE = Path(__file__).resolve().parents[1]
PEL = CORE.parent / "bin/pel"
sys.path.insert(0, str(CORE))
from author.joined import graph
from verify import Rejected

SOURCE = """fn choose(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize,
        g: usize, h: usize, i: usize, j: usize, k: usize, l: usize, last: usize) -> usize {
    if a < last { return a; }
    return last;
}
pub fn run(args: &[u8]) -> usize with io stack 160 {
    if args.len() < 2 { return 1; }
    if args[args.len() - 2] == 65 {
        return choose(23, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11);
    }
    return choose(7, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19);
}
"""


class DefinitionCalls(unittest.TestCase):
    def command(self, *args, success=True):
        result = subprocess.run([PEL, *args], capture_output=True, timeout=180)
        self.assertEqual(result.returncode == 0, success, (result.stdout, result.stderr))
        return result

    def test_selection(self):
        for options in ((), ("--definition", "--program", "app"), ("--entry", "run", "--program", "app")):
            with self.subTest(options=options):
                result = self.command("check", "caller.pel", "choose", "--calls", *options, success=False)
                self.assertEqual(result.returncode, 2)
                self.assertIn(b"--calls needs", result.stderr)

    def test_whole_caller(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            self.skipTest("native AArch64 required")
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        work = Path(folder.name)
        source, driver = work / "pair.pel", work / "driver.c"
        pair = """fn clip(n: usize) -> usize {
    if n > 40 { return 40; }
    return n;
}
pub fn combine(n: usize) -> usize stack 64 {
    let x = clip(n);
    let y = clip(x + 1);
    return x + y;
}
"""
        driver.write_text("""#include "pair.h"
int main(void) {
    for (size_t i = 0; i <= 100; ++i) {
        size_t x = i > LIMIT ? LIMIT : i;
        if (combine(i) != x + (x < LIMIT ? x + 1 : LIMIT)) return 1;
    }
    return combine((size_t)-1) != 2 * LIMIT;
}
""")
        obj, app, proof = work / "pair.o", work / "app", work / "proof"
        isolate = ("--isolate", "clip")
        claim = (source, "combine", "--definition", *isolate, "--object", obj, "--program", app, "--json")

        def build(limit):
            source.write_text(pair.replace("40", str(limit)))
            self.command("build", source, "combine", "--library", *isolate, "-o", obj)
            subprocess.run(["cc", f"-DLIMIT={limit}", driver, obj, "-o", app], check=True, timeout=30)
            subprocess.run([app], check=True, timeout=10)

        build(40)
        made = json.loads(self.command("check", *claim, "--out", proof).stdout)
        received = json.loads(self.command("verify", proof, *claim, "--python").stdout)
        self.assertTrue(received["receipt"]["Python"])
        self.assertEqual(received["receipt"]["Symbol"], "combine")
        self.assertEqual(received["caller"], made["caller"])
        helper, = made["caller"]["helpers"]
        self.assertEqual(len(helper["calls"]), 2)
        raw = (proof / "body.bin").read_bytes()
        for role, file in (("object", obj), ("program", app)):
            at = made[role]["at"]
            self.assertEqual(file.read_bytes()[at : at + len(raw)], raw)

        source.write_text(pair.replace("stack 64", "stack 64 requires n < 123"))
        stale = json.loads(self.command("verify", proof, *claim, success=False).stdout)
        self.assertIn("contract", stale["reason"])

        build(32)
        changed = json.loads(self.command("check", *claim).stdout)
        self.assertEqual(changed["caller"]["sha256"], made["caller"]["sha256"])
        self.assertNotEqual(changed["receipt"]["Image"], made["receipt"]["Image"])
        stale = json.loads(self.command("verify", proof, *claim, success=False).stdout)
        self.assertFalse(stale["accepted"])

    def test_no_arguments(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / "constant.pel"
            text = """fn amount() -> usize { return 7; }
pub fn total() -> usize stack 16 {
    let x = amount();
    return x + 1;
}
"""
            source.write_text(text)
            claim = (source, "total", "--definition", "--isolate", "amount", "--json")
            report = json.loads(self.command("check", *claim).stdout)
            self.assertTrue(report["accepted"])
            source.write_text(text.replace("x + 1", "x + 18446744073709551615"))
            failed = json.loads(self.command("check", *claim, success=False).stdout)
            self.assertIn("addition", failed["reason"])

    def test_two_helpers(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        work = Path(folder.name)
        source, obj = work / "pieces.pel", work / "pieces.o"
        text = """fn half(n: usize) -> usize { return n / 2; }
fn quarter(n: usize) -> usize { return n / 4; }
pub fn combine(n: usize) -> usize stack 64 {
    let x = half(n);
    let y = quarter(x);
    let z = half(y);
    return x + z;
}
"""
        source.write_text(text)
        isolate = ("--isolate", "half", "--isolate", "quarter")
        self.command("build", source, "combine", "--library", "--system", "linux", *isolate, "-o", obj)
        claim = (source, "combine", "--definition", *isolate, "--json")
        made = json.loads(self.command("check", *claim, "--object", obj).stdout)
        calls = {h["name"]: len(h["calls"]) for h in made["caller"]["helpers"]}
        self.assertEqual(calls, {"half": 2, "quarter": 1})
        self.assertEqual(len(made["receipt"]["Pieces"]), 4)
        for bad, reason in (
            (text.replace("return x + z", "return n + z"), "addition"),
            (text.replace("usize { return n / 2", "usize requires n < 99 { return n / 2"), "precondition"),
        ):
            source.write_text(bad)
            failed = json.loads(self.command("check", *claim, success=False).stdout)
            self.assertIn(reason, failed["reason"])

    def test_shared_leaf(self):
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            source, proof = work / "graph.pel", work / "proof"
            text = """fn half(n: usize) -> usize { return n / 2; }
fn quarter(n: usize) -> usize {
    let k = half(n);
    return half(k);
}
fn small(n: usize) -> usize {
    if n < 10 { return n; }
    return half(n);
}
pub fn combine(n: usize) -> usize stack 128 {
    let q = quarter(n);
    let t = small(n);
    return q + t;
}
"""
            source.write_text(text)
            isolate = ("--isolate", "small", "--isolate", "quarter", "--isolate", "half")
            claim = (source, "combine", "--definition", *isolate, "--json")
            made = json.loads(self.command("check", *claim, "--out", proof).stdout)
            helpers = {h["name"]: h for h in made["caller"]["helpers"]}
            self.assertEqual(len(helpers), 3)
            self.assertEqual(helpers["half"]["kind"], "leaf")
            uses = helpers["half"]["sites"]
            self.assertCountEqual([s["caller"] for s in uses], ["small", "quarter", "quarter"])
            for name in ("small", "quarter"):
                self.assertEqual(helpers[name]["kind"], "internal")
                self.assertEqual([s["caller"] for s in helpers[name]["sites"]], ["combine"])
            image = bytearray((proof / "body.bin").read_bytes())
            for helper in helpers.values():
                for at in helper["calls"]:
                    branch = int.from_bytes(image[at : at + 4], "little")
                    self.assertEqual(branch, 0x94000000 + (helper["at"] - at) // 4)
            regions = [(h["name"], h["at"], h["bytes"]) for h in helpers.values()]
            rows = [f"{h['name']}\t{s['caller']}\t{s['at']}\t0\t0\n".encode()
                    for h in helpers.values() for s in h["sites"]]
            calls = b"".join(rows)
            graph("combine", regions, image, calls)
            for wrong in (calls + rows[-1], b"".join(rows[:-1]), calls.replace(b"half\tquarter", b"half\tcombine")):
                with self.assertRaises(Rejected):
                    graph("combine", regions, image, wrong)
            at, = helpers["quarter"]["calls"]
            branch = 0x94000000 + (helpers["small"]["at"] - at) // 4
            image[at : at + 4] = branch.to_bytes(4, "little")
            with self.assertRaises(Rejected):
                graph("combine", regions, image, calls)
            bad = work / "redirected.bin"
            bad.write_bytes(image)
            changed = self.command("verify", proof, *claim, "--image", bad, success=False)
            self.assertIn("image", json.loads(changed.stdout)["reason"])
            source.write_text(text.replace("n / 2", "n / 4"))
            stale = self.command("verify", proof, *claim, success=False)
            self.assertFalse(json.loads(stale.stdout)["accepted"])
            source.write_text(text.replace("usize { return n / 2", "usize requires n < 99 { return n / 2"))
            failed = self.command("check", *claim, success=False)
            self.assertIn("precondition", json.loads(failed.stdout)["reason"])

    def test_read_only_chain(self):
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            source = CORE / "examples/refusal.pel"
            isolate = ("--isolate", "number_at", "--isolate", "pick")
            for name in ("missing", "why_define"):
                obj = work / f"{name}.o"
                self.command("build", source, name, "--library", "--system", "linux", *isolate, "-o", obj)
                command = ("check", source, name, "--definition", *isolate, "--object", obj, "--json")
                report = json.loads(self.command(*command).stdout)
                helpers = {h["name"]: h for h in report["caller"]["helpers"]}
                uses = helpers["number_at"]["sites"]
                callers = ["pick"] if name == "missing" else ["pick", name]
                self.assertCountEqual([s["caller"] for s in uses], callers)
                self.assertEqual(len(report["receipt"]["Pieces"]), 4)

    def test_generated_calls(self):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in ("darwin", "linux"):
            self.skipTest("native AArch64 required")
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        work = Path(folder.name)
        source, app, bundle = work / "caller.pel", work / "app", work / "bundle"
        source.write_text(SOURCE)

        def build(path):
            self.command("build", source, "run", "--isolate", "choose", "-o", path)

        def claim(path):
            return (
                source,
                "choose",
                "--entry",
                "run",
                "--program",
                path,
                "--definition",
                "--calls",
                "--json",
            )

        def refuse(path):
            result = self.command("verify", bundle, *claim(path), success=False)
            report = json.loads(result.stdout)
            self.assertFalse(report["accepted"])
            return report["reason"]

        build(app)
        for arg, code in (("A", 11), ("B", 7)):
            self.assertEqual(subprocess.run([app, arg], timeout=10).returncode, code)
        checked = json.loads(self.command("check", *claim(app), "--out", bundle).stdout)
        verified = json.loads(self.command("verify", bundle, *claim(app), "--python").stdout)
        self.assertTrue(verified["accepted"] and verified["python"])
        self.assertEqual(checked["receipt"], verified["receipt"])
        self.assertEqual(verified["scope"], "calls")
        self.assertEqual(verified["program_status"], "open")
        self.assertEqual([site["caller"] for site in verified["calls"]], ["run", "run"])
        adapter = verified["adapter"]
        self.assertTrue(adapter["save_x15"])
        self.assertEqual(adapter["stack_words"], 5)
        start, entry = verified["payload"]["at"], verified["program"]["at"]
        stop = entry + verified["program"]["bytes"]
        original = app.read_bytes()
        self.assertEqual((bundle / "body.bin").read_bytes(), original[start:stop])
        edited = work / "edited"
        for offset in (start, *(c["at"] for c in verified["calls"]), adapter["at"], entry):
            with self.subTest(offset=offset):
                changed = bytearray(original)
                if offset == start:
                    branch = 0x94000000 + (adapter["at"] - offset) // 4
                    changed[offset : offset + 4] = branch.to_bytes(4, "little")
                else:
                    changed[offset] ^= 1
                edited.write_bytes(changed)
                self.assertIn("recompiled", refuse(edited))

        source.write_text(SOURCE.replace("return a;", "return last;"))
        self.assertIn("recompiled", refuse(app))
        source.write_text(SOURCE.replace("-> usize {", "-> usize requires 0 < a {"))
        premise = work / "premise"
        build(premise)
        self.assertEqual(premise.read_bytes()[start:stop], original[start:stop])
        self.assertIn("rejected", refuse(app))
        refused = work / "refused"
        failed = self.command("check", *claim(premise), "--out", refused, success=False)
        self.assertIn("entry conditions", json.loads(failed.stdout)["reason"])
        self.assertFalse(refused.exists())
        source.write_text(SOURCE.replace("choose(23,", "choose(5,"))
        self.assertIn("recompiled", refuse(app))
        replacement = work / "replacement"
        build(replacement)
        self.assertEqual(subprocess.run([replacement, "A"], timeout=10).returncode, 5)
        self.assertIn("image", refuse(replacement))


if __name__ == "__main__":
    unittest.main()
