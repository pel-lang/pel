import hashlib
import json
from pathlib import Path
import select
import signal
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
from author.execution import Execution
from verify import ROOT, Rejected, digest


PEL = Path(__file__).resolve().parents[2] / "bin/pel"
LIB = """fn compute(x: usize) -> usize
    ensures result == x
{
    return x;
}
fn earlier(x: usize) -> usize {
    return x / 2;
}
fn transform(x: usize) -> usize {
    return compute(x) ^ earlier(x);
}
"""
APP = """use helpers;
pub fn run(args: &[u8]) -> usize with io {
    return transform(args.len());
}
"""
BAD = LIB.replace("result == x", "result == 17")


class Retained(unittest.TestCase):
    def setUp(self):
        files = tempfile.TemporaryDirectory()
        self.addCleanup(files.cleanup)
        self.root = Path(files.name)
        self.source = self.root / "app.pel"
        self.source.write_text(APP)
        self.lib = self.root / "helpers.pel"
        self.lib.write_text(LIB)
        self.program = self.root / "app"
        self.group = [self.source, "--retained", "run", "--program", self.program]

    def pel(self, *args, status=0):
        task = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, timeout=240)
        self.assertEqual(task.returncode, status, (task.stdout, task.stderr))
        return task.stdout

    def build(self, *labels, output=None, system="linux"):
        return self.pel("build", self.source, "run", "--system", system, *labels, "-o", output or self.program)

    def report(self, *args, status=0):
        return json.loads(self.pel(*args, "--json", status=status))

    def selected(self, result):
        self.assertEqual(result["scope"], "retained")
        self.assertEqual(result["program_status"], "open")
        self.assertEqual(result["entry"], "run")
        self.assertEqual(result["unselected"]["run"], "entry")
        self.assertEqual(result["executable"], hashlib.sha256(self.program.read_bytes()).hexdigest())
        reports = {r["symbol"]: r for r in result["definitions"]}
        self.assertEqual(len(reports), result["selected"])
        self.assertEqual(result["checked"], sum(r["accepted"] for r in reports.values()))
        self.assertEqual(result["accepted"], result["checked"] == result["selected"])
        for r in reports.values():
            self.assertEqual(r["origin"]["module"], "helpers")
            if r["accepted"]:
                self.assertEqual(r["receipt"]["Linked"], result["executable"])
                self.assertEqual(r["receipt"]["Input"], r["selected"])
            else:
                self.assertNotIn("receipt", r)
        return reports

    def test_check_inventory_and_changed_placement(self):
        for system in ("linux", "macos"):
            with self.subTest(system=system):
                original = self.build(system=system)
                bare = self.report("check", *self.group, status=1)
                self.assertIn("no labeled pure helpers", bare["reason"])
                marked = self.build("--locate-all", system=system)
                self.assertEqual(original.split(b",", 1)[0], marked.split(b",", 1)[0])
                made = self.selected(self.report("check", *self.group, "--out", system))
                self.assertEqual(set(made), {"compute", "earlier", "transform"})
                verified = self.selected(self.report("verify", system, *self.group, "--python"))
                self.assertEqual(set(made), set(verified))
                for name, result in verified.items():
                    self.assertTrue(result["receipt"]["Python"])
                    self.assertEqual(result["receipt"]["Image"], made[name]["receipt"]["Image"])
                image = bytearray(self.program.read_bytes())
                image[verified["compute"]["program"]["at"]] ^= 1
                self.program.write_bytes(image)
                edited = self.selected(self.report("verify", system, *self.group, status=1))
                self.assertFalse(edited["compute"]["accepted"])
                self.assertFalse(edited["transform"]["accepted"])
                self.assertTrue(edited["earlier"]["accepted"])
                self.build("--locate", "earlier", system=system)
                subset = self.report("verify", system, *self.group, status=1)
                self.assertIn("outside the current selection", subset["reason"])

    def test_thread_helpers_and_startup_names(self):
        self.lib.write_text("""fn spawn(x: usize) -> usize { return x / 2; }
fn finish(x: usize) -> usize { return x ^ spawn(x); }
fn main(x: usize) -> usize { return x ^ 1; }
fn _mh_execute_header(x: usize) -> usize { return x ^ 2; }
fn _start(x: usize) -> usize { return x ^ 4; }
fn pthread_create(x: usize) -> usize { return x ^ 8; }
""")
        self.source.write_text("""use helpers;
pub fn run(args: &[u8], threads: &mut Threads) -> usize with io stack 16384 {
    let mut lanes: [u64; 2];
    together i in 0..2 {
        lanes[i] = finish(args.len() + i);
    } stack 4096;
    let n = args.len();
    return lanes[0] ^ lanes[1] ^ main(n) ^ _mh_execute_header(n) ^ _start(n) ^ pthread_create(n);
}
""")
        names = {"spawn", "finish", "main", "_mh_execute_header", "_start", "pthread_create"}
        for system, reserved in (("linux", {"_start"}), ("macos", {"main", "_mh_execute_header", "pthread_create"})):
            with self.subTest(system=system):
                self.build("--locate-all", system=system)
                got = self.report("check", *self.group, "--out", system)
                self.assertEqual(set(self.selected(got)), names - reserved)
                for name in reserved:
                    self.assertEqual(got["unselected"][name], "unlabeled")
                verified = self.selected(self.report("verify", system, *self.group, "--python"))
                self.assertEqual(set(verified), names - reserved)
                for result in verified.values():
                    self.assertTrue(result["receipt"]["Python"])
                image = bytearray(self.program.read_bytes())
                image[verified["spawn"]["program"]["at"]] ^= 1
                self.program.write_bytes(image)
                edited = self.selected(self.report("verify", system, *self.group, status=1))
                self.assertEqual({name for name, row in edited.items() if not row["accepted"]}, {"spawn", "finish"})

    def test_argument_entry_and_retained_spans(self):
        source = Path(__file__).with_name("argv_tail.pel").resolve()
        build = ("build", source, "argv_tail", "--system", "linux", "--fixed-start", "-o", self.program)
        self.pel(*build)
        plain = self.program.read_bytes()
        message = self.pel(*build, "--locate-all")
        self.assertIn(b"--process", message)
        self.assertIn(b"--retained", message)
        marked = self.program.read_bytes()
        end = int.from_bytes(plain[96:104], "little")
        self.assertEqual(plain[:end], marked[:end])
        self.assertNotEqual(plain, marked)
        linked = hashlib.sha256(marked).hexdigest()
        process = (source, "argv_tail", "--process", "--program", self.program)
        helpers = (source, "--retained", "argv_tail", "--program", self.program)
        start = self.report("check", *process, "--out", "entry")
        got = self.report("verify", "entry", *process, "--python")
        self.assertTrue(got["receipt"]["Python"])
        for r in (start, got):
            self.assertEqual(r["program_status"], "entry-to-exit-request")
            self.assertEqual(r["program"]["at"], 4120)
            self.assertEqual(r["entry"]["application"], 0x400000 + 4208)
            self.assertEqual(r["receipt"]["Linked"], linked)
            self.assertEqual(r["receipt"]["Image"], hashlib.sha256(plain[4120:end]).hexdigest())
        made = self.report("check", *helpers, "--out", "labels")
        checked = self.report("verify", "labels", *helpers, "--python")
        for r in (made, checked):
            self.assertEqual(r["program_status"], "open")
            self.assertEqual(r["unselected"]["argv_tail"], "entry")
            self.assertEqual(r["checked"], 3)
            self.assertEqual(r["executable"], linked)
        spans = {r["symbol"]: r["program"] for r in checked["definitions"]}
        self.assertEqual(set(spans), {"status", "changed_bits", "skip"})
        for item in checked["definitions"]:
            self.assertTrue(item["receipt"]["Python"])
            self.assertEqual(item["receipt"]["Linked"], linked)
            self.assertGreaterEqual(item["program"]["at"], 4208)
        outer, inner = spans["status"], spans["changed_bits"]
        self.assertLess(outer["at"], inner["at"])
        self.assertGreaterEqual(outer["at"] + outer["bytes"], inner["at"] + inner["bytes"])

        def shift(label, delta):
            value = 0x400000 + label["at"]
            extent = struct.pack("<QQ", value, label["bytes"])
            self.assertEqual(marked.count(extent), 1)
            self.program.write_bytes(marked.replace(extent, struct.pack("<QQ", value + delta, label["bytes"])))

        shift(outer, -88)
        bad = self.report("verify", "labels", *helpers, status=1)
        self.assertEqual([r["symbol"] for r in bad["definitions"] if not r["accepted"]], ["status"])
        self.assertTrue(self.report("verify", "entry", *process)["accepted"])
        shift(start["program"], 88)
        self.assertFalse(self.report("verify", "entry", *process, status=1)["accepted"])
        self.program.write_bytes(plain)
        reused = self.report("verify", "entry", *process)
        self.assertEqual(reused["receipt"]["Text"], start["receipt"]["Text"])
        self.assertNotEqual(reused["receipt"]["Linked"], linked)

    def test_partial_results_and_individual_submission(self):
        self.build("--locate-all")
        self.report("check", *self.group, "--out", "before")
        prior = self.program.read_bytes()
        self.lib.write_text(BAD)
        self.build("--locate-all")
        self.assertEqual(prior, self.program.read_bytes())
        stale = self.selected(self.report("verify", "before", *self.group, status=1))
        self.assertFalse(stale["compute"]["accepted"])
        partial = self.selected(self.report("check", *self.group, "--out", "partial", status=1))
        self.assertFalse(partial["compute"]["accepted"])
        self.assertTrue(partial["earlier"]["accepted"])
        expected = {name for name in partial if partial[name]["accepted"]}
        proofs = self.root / "partial/symbols"
        self.assertEqual({p.name for p in proofs.iterdir()}, expected)
        checked = self.selected(self.report("verify", "partial", *self.group, "--python", status=1))
        self.assertEqual({name for name in checked if checked[name]["accepted"]}, expected)
        solo = self.report("verify", proofs / "earlier", self.source, "earlier", "--execution",
                           "--entry", "run", "--program", self.program, "--python")
        self.assertEqual(solo["receipt"]["Image"], checked["earlier"]["receipt"]["Image"])

    def test_private_leaf_keeps_the_selected_source(self):
        leaf = """fn blank(c: usize) -> bool {
    return c == 32 || c >= 9 && c <= 13;
}
"""
        self.lib.write_text(leaf)
        self.source.write_text(APP.replace("return transform(args.len());",
                                           "if blank(args.len()) { return 1; } return 0;"))
        self.build("--locate-all")
        data = self.program.read_bytes()
        at, body = component.extract(data, "blank", True, retained=True)
        obj = self.root / "blank.o"
        self.pel("build", self.lib, "blank", "--system", "linux", "--library", "-o", obj)
        ordinary = component.extract(obj.read_bytes(), "blank")[1]
        self.assertLess(len(body), len(ordinary))
        exact = (self.source, "blank", "--execution", "--entry", "run", "--program", self.program)
        self.assertFalse(self.report("check", *exact, "--object", obj, status=1)["accepted"])
        made = self.selected(self.report("check", *self.group, "--out", "proofs"))["blank"]
        seen = self.selected(self.report("verify", "proofs", *self.group, "--python"))["blank"]
        self.assertTrue(seen["receipt"]["Python"])
        self.assertEqual(seen["receipt"]["Image"], digest(body))
        self.assertEqual(made["reference"], seen["reference"])
        self.assertEqual(made["demands"], seen["demands"])
        altered = bytearray(data)
        altered[at] ^= 1
        self.program.write_bytes(altered)
        for action in (("verify", "proofs"), ("check",)):
            refused = self.selected(self.report(*action, *self.group, status=1))
            self.assertFalse(refused["blank"]["accepted"])
        self.lib.write_text(leaf.replace("return c", "let unused = 3 / c; return c"))
        self.build("--locate-all")
        self.assertEqual(data, self.program.read_bytes())
        stale = self.selected(self.report("verify", "proofs", *self.group, status=1))
        self.assertIn("does not prove this contract", stale["blank"]["reason"])
        bad = self.selected(self.report("check", *self.group, "--without", "haste", status=1))
        self.assertIn("cannot prove division", bad["blank"]["reason"])

    def test_private_caller_needs_complete_reachable_code(self):
        src = ROOT / "core/examples/json_lines.pel"
        build = ("build", src, "json_lines", "--system", "linux", "-o", self.program)
        claim = (src, "argument", "--execution", "--entry", "json_lines", "--program", self.program)
        self.pel(*build, "--locate-all")
        data = self.program.read_bytes()
        at, body = component.extract(data, "argument", True, retained=True)
        made = self.report("check", *claim, "--out", "argument")
        got = self.report("verify", "argument", *claim, "--python")
        self.assertTrue(got["receipt"]["Python"])
        self.assertEqual(got["receipt"]["Image"], digest(body))
        self.assertEqual(made["receipt"]["Linked"], digest(data))
        self.assertEqual(got["program_status"], "open")
        calls = [(i, word & 0x1ffffff) for i, (word,) in enumerate(struct.iter_unpack("<I", body))
                 if word >> 25 == 0x4a]
        self.assertGreaterEqual(len(calls), 2)
        first, distance = calls[0]
        for index in (0, first, first + distance):
            changed = bytearray(data)
            changed[at + 4 * index] ^= 1
            self.program.write_bytes(changed)
            for action in (("verify", "argument"), ("check",)):
                self.assertFalse(self.report(*action, *claim, status=1)["accepted"])
        self.pel(*build, "--locate", "argument")
        shorter = component.extract(self.program.read_bytes(), "argument", True, retained=True)[1]
        self.assertTrue(body.startswith(shorter) and len(shorter) < len(body))
        self.assertFalse(self.report("check", *claim, status=1)["accepted"])

    def test_private_entries_refuse_missing_adapters_and_tables(self):
        self.lib.write_text("""const LABEL: [u8; 3] = b"TAG";
fn letter(i: usize) -> usize {
    if i < 3 { return LABEL[i]; }
    return 0;
}
fn half(x: u8) -> usize { return x / 2; }
fn mix(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize, h: usize, i: usize) -> usize {
    return a ^ i;
}
""")
        self.source.write_text("""use helpers;
pub fn run(args: &[u8]) -> usize with io {
    if args.len() == 0 { return 0; }
    let here = half(args[0]);
    let ch = letter(args.len());
    return mix(ch, 2, 3, 4, 5, 6, 7, 8, here);
}
""")
        self.build("--locate-all")
        refused = self.selected(self.report("check", *self.group, status=1))
        for name in ("half", "mix"):
            self.assertIn("adapter", refused[name]["reason"])
        self.assertIn("embedded tables", refused["letter"]["reason"])

    def test_receiver_rebinds_only_the_proved_image(self):
        self.build("--locate-all")
        origin = self.program.read_bytes()
        source = LIB.partition("fn earlier")[0].encode()
        bundle = self.root / "observed"
        image = component.extract(origin, "compute", True, retained=True)[1]
        linked = self.program, "compute"
        with Execution(ROOT / "target/release", ROOT / "prover/theories", revisions=True, cache=None) as session:
            first = session.check(source, image, bundle, linked=linked)
            self.assertFalse(first.get("Retained"))
            place = session.linked_execution(bundle, source, image)
            receiver = session.receiver
            with patch.object(receiver, "receive", wraps=receiver.receive) as submit:
                current = place(source, linked)
                request = submit.call_args.args[0]
            self.assertTrue(current["Retained"])
            self.assertEqual(current["Replayed"], 0)
            self.assertEqual(current["Hits"], first["Files"])
            for field in ("Image", "Symbol", "Linked", "Model", "Reference", "Demands", "Steps"):
                self.assertEqual(first[field], current[field])
            with self.assertRaises(Rejected):
                place(source + b"\n", linked)

            def refuse(**changes):
                result = receiver.request({**request, **changes})
                self.assertFalse(result["OK"], result)
                self.assertFalse(result.get("Retained"), result)

            for role in ("Reference", "Demands", "Source", "Candidate", "Delivery", "Image"):
                with self.subTest(role=role):
                    refuse(**{role: dict(request[role], SHA256="0" * 64)})
            for i in range(len(request["Model"])):
                model = request["Model"].copy()
                model[i] = dict(model[i], SHA256="0" * 64)
                refuse(Model=model)
            refuse(Pieces=[request["Candidate"]])
            refuse(Linked=dict(request["Linked"], Symbol="earlier"))
            refuse(Linked=dict(request["Linked"], Process=True))
            refuse(Policy=request["Candidate"], Client=request["Delivery"])
            other = self.root / "other"
            different = bytes([image[0] ^ 1]) + image[1:]
            other.write_bytes(different)
            refuse(Image=dict(request["Image"], Path=str(other), SHA256=digest(different)))
            at = component.extract(origin, "compute", True, retained=True)[0]
            modified = origin[:at] + different + origin[at + len(different):]
            self.program.write_bytes(modified)
            self.assertFalse(receiver.request(request)["OK"])
            mismatch = receiver.request(dict(request, Linked=dict(request["Linked"], SHA256=digest(modified))))
            self.assertTrue(mismatch["Retained"])
            self.assertFalse(mismatch["OK"])
            self.program.write_bytes(origin)
            self.assertEqual(place(source, linked)["Linked"], digest(origin))

    def test_build_checks_each_installed_revision(self):
        with subprocess.Popen([PEL, "build", self.source, "run", "--system", "linux",
                               "--watch", "--prove", "--json", "-o", self.program],
                              cwd=self.root, start_new_session=True, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0) as task:
            def event(revision, kind):
                self.assertTrue(select.select([task.stdout], [], [], 90)[0], kind)
                raw = task.stdout.readline()
                self.assertTrue(raw, task.poll())
                reply = json.loads(raw)
                self.assertEqual((reply["revision"], reply["event"]), (revision, kind))
                self.assertEqual(reply["program_status"], "open")
                return reply

            def next_build(number, content=None, *, valid=True):
                if content is not None:
                    staged = self.root / "staged"
                    staged.write_text(content)
                    staged.replace(self.lib)
                build = event(number, "build")
                self.assertEqual(build["built"], valid, build)
                if valid:
                    checked = event(number, "retained")
                    for name in ("snapshot", "executable"):
                        self.assertEqual(checked[name], build[name])
                    return self.selected(checked)

            try:
                prior = next_build(1)
                self.assertEqual(set(prior), {"compute", "earlier", "transform"})
                self.assertTrue(all(item["accepted"] for item in prior.values()))
                failed = next_build(2, BAD)
                self.assertFalse(failed["compute"]["accepted"])
                self.assertNotIn("receipt", failed["compute"])
                self.assertTrue(failed["earlier"]["proof_reused"])
                before = self.program.read_bytes()
                next_build(3, LIB + "fn broken(", valid=False)
                self.assertEqual(before, self.program.read_bytes())
                edited = next_build(4, LIB.replace("/ 2", "/ 4"))
                self.assertTrue(all(item["accepted"] for item in edited.values()))
                self.assertFalse(edited["earlier"]["proof_reused"])
                self.assertNotEqual(prior["earlier"]["receipt"]["Image"], edited["earlier"]["receipt"]["Image"])
                self.assertNotEqual(before, self.program.read_bytes())
            finally:
                task.send_signal(signal.SIGINT)
                try:
                    task.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    task.kill()
                    raise

    def test_watch_binds_reuse_to_inputs(self):
        self.build("--locate-all")
        with subprocess.Popen([PEL, "check", *self.group, "--watch", "--json"],
                              cwd=self.root, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as task:
            def read(change=None, target=None):
                if change is not None:
                    staged = self.root / "updated"
                    staged.write_bytes(change)
                    staged.replace(target)
                self.assertTrue(select.select([task.stdout], [], [], 240)[0])
                return self.selected(json.loads(task.stdout.readline()))

            try:
                original = read()
                self.assertTrue(all(r["accepted"] and not r["proof_reused"] for r in original.values()))
                failed = read(BAD.encode(), self.lib)
                self.assertFalse(failed["compute"]["accepted"])
                self.assertTrue(failed["earlier"]["proof_reused"])
                exact = self.program.read_bytes()
                changed = bytearray(exact)
                changed[original["earlier"]["program"]["at"]] ^= 1
                repeated = read(changed, self.program)
                self.assertFalse(repeated["earlier"]["accepted"])
                self.assertTrue(repeated["compute"]["diagnostic_reused"])
                self.assertEqual(repeated["compute"]["reason"], failed["compute"]["reason"])
                fixed = read(LIB.encode(), self.lib)
                self.assertTrue(fixed["compute"]["accepted"])
                self.assertFalse(fixed["earlier"]["accepted"])
                repaired = read(exact, self.program)
                self.assertTrue(all(r["accepted"] for r in repaired.values()))
                self.assertTrue(repaired["compute"]["proof_reused"])
                self.assertNotEqual(fixed["compute"]["receipt"]["Linked"], repaired["compute"]["receipt"]["Linked"])
            finally:
                task.send_signal(signal.SIGINT)
                try:
                    task.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    task.kill()
                    raise


if __name__ == "__main__":
    unittest.main()
