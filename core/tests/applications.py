from contextlib import contextmanager
from hashlib import sha256
import json
import os
import select
import signal
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import application
import objects

ROOT = Path(__file__).resolve().parents[2]
PEL = ROOT / "bin/pel"
EXAMPLE = ROOT / "examples/reverse_lines"


def identity(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest()}


class Applications(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)

    def invoke(self, *args, data=b"", status=0, env=None):
        result = subprocess.run(args, input=data, capture_output=True, cwd=self.work, timeout=60, env=env)
        self.assertEqual(result.returncode, status, (args, result.stderr[-700:]))
        return result

    @contextmanager
    def watching(self, *command, timeout=10):
        with subprocess.Popen([*command, "--watch"], cwd=self.work, start_new_session=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
            def edit(source=None, text=None):
                if source:
                    if text is None:
                        source.unlink()
                    else:
                        staged = source.with_suffix(".saving")
                        staged.write_bytes(text.encode() if isinstance(text, str) else text)
                        staged.replace(source)
                report = b""
                while b"waiting for a change" not in report:
                    self.assertTrue(select.select([child.stdout], [], [], timeout)[0], (source, report))
                    data = os.read(child.stdout.fileno(), 65536)
                    self.assertTrue(data, report)
                    report += data
                return report.split(b" changed\n")[-1].split(b"waiting for a change")[0]

            try:
                yield edit
            finally:
                if child.poll() is None:
                    child.send_signal(signal.SIGINT)
                try:
                    child.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    child.kill()
                    raise
            self.assertEqual(child.returncode, 0, child.stdout.read(1500) if child.returncode else None)

    def assert_edits(self, path, edits, *options):
        command = [PEL, "check", "--types", path, *options]
        with self.watching(*command) as edit:
            for source, text, status in edits:
                actual = edit(source, text)
                fresh = self.invoke(*command, status=status)
                self.assertEqual(actual, fresh.stdout + fresh.stderr, source)

    def assert_fresh(self, result, *args):
        fresh = self.work / "fresh"
        self.invoke(PEL, "build", *args, "-o", fresh)

        def instructions(path):
            return [(name, data[lo:hi]) for _, data, name, lo, hi, _ in objects.rows(path)]

        code = instructions(result)
        self.assertTrue(code)
        self.assertEqual(code, instructions(fresh))

    def test_edit_during_link_and_immediate_undo(self):
        app = self.work / "main.pel"
        frame = self.work / "frame"
        original = "fn main() -> error { return 0; }"
        app.write_text(original)
        command = [application.compiler(), "watch-build", app, ROOT / "lib", application.SYSTEM, frame]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as server:
            self.assertEqual(application.request(server, b"?")[0], b"built")
            code = (frame / "unit.o").read_bytes()
            self.assertIn(os.fsencode(app), application.request(server, b"@")[1].split(b"\0"))
            app.write_text(original.replace("0", "1"))
            self.assertEqual(application.request(server, b"!"), (b"dirty", ""))
            shutil.rmtree(frame)
            app.write_text(original)
            self.assertEqual(application.request(server, b"?")[0], b"built")
            self.assertEqual(code, (frame / "unit.o").read_bytes())
            self.assertEqual(application.request(server, b"!"), (b"same", ""))
            self.assertEqual(application.request(server, b"?"), (b"same", ""))
        self.assertEqual(server.returncode, 0)

    def test_build_watch_components_and_errors(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        version = body.read_text()
        declaration = policy.read_text()
        out = self.work / "decode"
        frame = b"\3\0abc"
        with self.watching(PEL, "build", packet, "-o", out) as edit:
            self.assertIn(b"machine obligations open", edit())
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
            self.assert_fresh(out, packet)
            original = identity(out)
            self.assertNotIn(b"wrote ", edit(policy, None))
            self.assertEqual(identity(out), original)
            self.assertIn(b"wrote ", edit(policy, declaration))
            self.assertRegex(edit(body, "impl load16 { return 0; }"), rb"reused [1-9][0-9]* of")
            self.invoke(out, data=frame, status=1)
            self.assert_fresh(out, packet)
            previous = identity(out)
            self.assertNotIn(b"wrote ", edit(body, "impl load16 { return true; }"))
            self.assertEqual(identity(out), previous)
            self.assertIn(b"wrote ", edit(body, version))
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
        for option in ("--objects", "--obligations"):
            self.invoke(PEL, "build", packet, "--watch", option, out, status=2)
        self.invoke(PEL, "build", packet, "--watch", "-o", body, status=2)
        self.assertEqual(body.read_text(), version)

    def test_build_watch_replaced_object(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        code = self.work / "reader.o"
        alternate = self.work / "second.o"
        out = self.work / "decode"
        frame = b"\3\0abc"
        self.invoke(PEL, "build", body, "--contract", policy, "--library", "-o", code)
        body.write_text("impl load16 { return 0; }")
        self.invoke(PEL, "build", body, "--contract", policy, "--library", "-o", alternate)
        args = [packet, "--link", policy, code]
        with self.watching(PEL, "build", *args, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.assertEqual(self.invoke(out, data=frame).stdout, b"abc")
            original = identity(out)
            self.assertIn(b"link failed", edit(code, b"not an object"))
            self.assertEqual(identity(out), original)
            self.assertIn(b"wrote ", edit(code, alternate.read_bytes()))
            self.invoke(out, data=frame, status=1)
            self.assert_fresh(out, *args)

    def test_reachable_native_calls(self):
        app = self.work / "main.pel"
        source = """seal {
    private unsafe extern "C" fn getpid() -> u32 with io;
    private extern fn unavailable() -> error with io;
    fn unused() -> error with io { unavailable()?; return 0; }
    fn status() -> usize with io { return RESULT; }
}
fn main() -> error with io { return status(); }
"""
        initial = source.replace("RESULT", "0")
        app.write_text(initial)
        out = self.work / "program"
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source.replace("RESULT", "getpid()")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, initial))
            self.invoke(out)
            self.assert_fresh(out, app)
        checked = self.invoke(PEL, "check", "--types", "--json", app)
        self.assertFalse(any(f["kind"] == "host" for f in json.loads(checked.stdout)["functions"].values()))

    def test_target_modules(self):
        app = self.work / "main.pel"
        app.write_text("use config: code; fn main() -> error { return code(); }")
        sources = {osname: self.work / f"config.{osname}.pel" for osname in ("linux", "macos")}
        chosen = sources[application.SYSTEM]
        shared = self.work / "config.pel"
        body = "fn code() -> usize { return 0; }"
        for path in sources.values():
            path.write_text(body if path == chosen else "invalid on this target")
        out = self.work / "program"
        report = self.work / "open.json"
        self.invoke(PEL, "build", app, "-o", out, "--obligations", report)
        inputs = json.loads(report.read_text())["inputs"]
        self.assertEqual(inputs, {app.name: identity(app), chosen.name: identity(chosen)})
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assertIn(b"wrote ", edit(chosen, body.replace("0", "1")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"ambiguous module", edit(shared, body))
            self.invoke(out, status=1)
            self.assertIn(b"wrote ", edit(chosen, None))
            self.invoke(out)
            self.assert_fresh(out, app)
        for path in [shared, *sources.values()]:
            self.invoke(PEL, "build", app, "-o", path, status=2)
        self.assertEqual(shared.read_text(), body)
        self.assertFalse(chosen.exists())

    def test_target_component_uses_the_shared_declaration(self):
        packet = self.work / "decoder"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / f"load16.{application.SYSTEM}.pel"
        (packet / "load16.pel").rename(body)
        policy = packet / "load16.peli"
        out = self.work / "decode"
        report = self.work / "open.json"
        self.invoke(PEL, "build", packet, "-o", out, "--obligations", report)
        inputs = json.loads(report.read_text())["inputs"]
        self.assertEqual(inputs[body.name], identity(body))
        self.assertEqual(inputs[policy.name], identity(policy))
        self.assertEqual(self.invoke(out, data=b"\3\0abc").stdout, b"abc")
        policy.rename(body.with_suffix(".peli"))
        self.invoke(PEL, "build", packet, "-o", out, status=1)

    def test_build_watch_native_symbol(self):
        app = self.work / "main.pel"
        source = r"""unsafe extern "C" fn compare(a:ptr &[u8], b:ptr &[u8], n:usize) -> u32 with io = "memcmp";
fn main() -> error with io {
    if compare("a\0b", "a\0c", 3) == 0 { return 1; }
    return 0;
}
"""
        app.write_text(source)
        out = self.work / "program"
        with self.watching(PEL, "build", app, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source.replace("memcmp", "strncmp")))
            self.invoke(out, status=1)
            self.assert_fresh(out, app)
            self.assertIn(b"wrote ", edit(app, source))
            self.invoke(out)
            self.assert_fresh(out, app)
        functions = json.loads(self.invoke(PEL, "check", "--types", "--json", app).stdout)["functions"]
        self.assertEqual(functions["memcmp"], {"abi": "C", "pointer_args": [0, 1],
                                               "kind": "host", "calls": [], "status": "open"})
        self.assertIn("memcmp", functions["pel_local.main"]["calls"])

    def test_build_watch_host(self):
        app = self.work / "main.pel"
        host = self.work / "host.c"
        app.write_text("""seal {
    private extern fn respond() -> error with io;
    fn call() -> error with io { respond()?; return 0; }
}
fn main() -> error with io { call()?; return 0; }""")
        source = "uint64_t pel_host_respond(void) { return 0; }"
        host.write_text(source)
        out = self.work / "program"
        args = [app, "--host", host]
        with self.watching(PEL, "build", *args, "-o", out) as edit:
            self.assertIn(b"wrote ", edit())
            self.invoke(out)
            previous = identity(out)
            self.assertNotIn(b"wrote ", edit(host, None))
            self.assertEqual(identity(out), previous)
            self.assertIn(b"wrote ", edit(host, source.replace("0;", "1;")))
            self.invoke(out, status=1)
            self.assert_fresh(out, *args)

    def test_component_feedback(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        main = packet / "main.pel"
        original = body.read_text()
        page = policy.read_text()
        command = [PEL, "check", packet, "--component", "load16", "--json"]
        with self.watching(*command, timeout=90) as edit:
            def check(*change, accepted=True, reused=False):
                report = json.loads(edit(*change))
                self.assertEqual(report["scope"], "component")
                self.assertEqual(report["program_status"], "open")
                answer = report["component"]
                self.assertEqual(answer["accepted"], accepted, answer)
                if not accepted:
                    self.assertNotIn("receipt", answer)
                    return answer["reason"]
                receipt = answer["receipt"]
                self.assertEqual(answer["proof_reused"], reused)
                self.assertEqual(receipt["Symbol"], "load16")
                self.assertEqual(receipt["Interface"], identity(policy)["sha256"])
                self.assertEqual(receipt["Linked"], answer["program"]["sha256"])
                return receipt

            first = check()
            spaced = check(body, "  " + original, reused=True)
            self.assertEqual(first["Linked"], spaced["Linked"])
            revised = check(policy, page + "\n")
            self.assertEqual(first["Image"], revised["Image"])
            self.assertNotEqual(first["Interface"], revised["Interface"])
            caller = check(main, main.read_text().replace("return 0;", "return 1;"), reused=True)
            self.assertNotEqual(first["Linked"], caller["Linked"])
            self.assertEqual(first["Image"], caller["Image"])
            self.assertIn("postcondition", check(body, "impl load16 { return 0; }", accepted=False))
            self.assertEqual(check(body, original)["Image"], first["Image"])
            self.assertIn("postcondition", check(policy, page.replace("le u16", "be u16"), accepted=False))
            changed = check(body, original.replace("le u16", "be u16"))
            self.assertNotEqual(first["Image"], changed["Image"])
            self.assertIn("no linked component", check(main, "fn main() -> error { return 0; }", accepted=False))
        self.invoke(*command, "--types", status=2)
        self.invoke(*command, "--watch", "--out", self.work / "proof", status=2)

    def test_choice_depends_on_the_contract(self):
        path = self.work / "main.pel"
        source = """pub fn offset(x: usize, n: usize) -> usize
    requires x <= n
    ensures x <= result, result <= n
{ choose; }
fn main() -> error {
    if offset(1, 2) < 1 { return 1; }
    return 0;
}
"""
        path.write_text(source)
        report = json.loads(self.invoke(PEL, "check", self.work, "--types", "--json").stdout)
        self.assertFalse(report["proved"])
        function = report["functions"]["offset"]
        self.assertEqual(function["status"], "open")
        self.assertEqual([c["body"] for c in function["choices"]], ["return x;", "return n;"])
        a, b = function["choices"]
        self.assertLess(a["standalone_bytes"], b["standalone_bytes"])
        with self.watching(PEL, "check", self.work, "offset", "--json", timeout=90) as edit:
            first = json.loads(edit())["component"]["receipt"]
            changed = source.replace("x <= result, result <= n", "result == n")
            last = json.loads(edit(path, changed))["component"]["receipt"]
            self.assertNotEqual(first["Image"], last["Image"])
            self.assertNotEqual(first["Interface"], last["Interface"])
            bad = changed.replace("result == n", "result > n")
            refused = json.loads(edit(path, bad))["component"]
            self.assertFalse(refused["accepted"])
            self.assertNotIn("receipt", refused)
            self.assertIn("no implementation", refused["reason"])
            restored = json.loads(edit(path, source))["component"]["receipt"]
            self.assertEqual(first["Image"], restored["Image"])

    def test_program_function_feedback(self):
        caller = self.work / "main.pel"
        module = self.work / "data.pel"
        start = """use data: at;
fn main() -> error {
    if at("abc", 1) == 98 { return 0; }
    return 1;
}
"""
        source = """pub fn at(table: &[u8], i: usize) -> usize
    requires i < table.len()
    ensures result == table[i]
{
    return table[i];
}
"""
        caller.write_text(start)
        module.write_text(source)
        command = [PEL, "check", self.work, "at", "--json"]
        with self.watching(*command, timeout=90) as edit:
            def check(*change, accepted=True, reused=False):
                report = json.loads(edit(*change))
                self.assertEqual(report["symbol"], "at")
                self.assertEqual(report["program_status"], "open")
                answer = report["component"]
                self.assertEqual(answer["accepted"], accepted, answer)
                if not accepted:
                    self.assertNotIn("receipt", answer)
                    return answer["reason"]
                receipt = answer["receipt"]
                self.assertEqual(answer["proof_reused"], reused)
                self.assertEqual(receipt["Symbol"], "at")
                self.assertEqual(receipt["Interface"], sha256(report["declaration"].encode()).hexdigest())
                self.assertEqual(receipt["Linked"], answer["program"]["sha256"])
                return receipt

            original = check()
            self.assertEqual(original["Linked"], check(module, source + "\n", reused=True)["Linked"])
            caller_only = check(caller, start.replace("98", "97"), reused=True)
            self.assertNotEqual(original["Linked"], caller_only["Linked"])
            self.assertEqual(original["Image"], caller_only["Image"])
            self.assertIn("trap", check(module, source.replace("requires i < table.len()", ""), accepted=False))
            self.assertIn("postcondition", check(module, source.replace("== table[i]", "== 0"), accepted=False))
            self.assertIn("postcondition", check(module, source.replace("return table[i]", "return 0"), accepted=False))
            self.assertIn("public function", check(module, source.replace("pub ", ""), accepted=False))
            self.assertEqual(check(module, source)["Interface"], original["Interface"])
        self.invoke(*command, "--types", status=2)
        self.invoke(*command, "--component", "data", status=2)
        self.invoke(PEL, "check", caller, "at", "at", status=2)

    def test_linked_coordinate_contracts(self):
        (self.work / "main.pel").write_text("""pub fn column(row: usize, pitch: usize, col: usize, step: usize) -> usize
    requires row < 4294967295, pitch <= 4294967295, col < pitch, step <= pitch
    ensures result == (row * pitch + col + step) % pitch
{
    let start = row * pitch;
    return (start + col + step) % pitch;
}

pub fn line(row: usize, pitch: usize, col: usize, step: usize) -> usize
    requires row < 4294967295, pitch <= 4294967295, col < pitch, step <= pitch
    ensures result == (row * pitch + col + step) / pitch
{
    return (row * pitch + (col + step)) / pitch;
}

pub fn unbounded(row: usize, pitch: usize, col: usize) -> usize
    requires col < pitch
    ensures result == (row * pitch + col) / pitch
{
    return (row * pitch + col) / pitch;
}

fn main() -> error {
    if column(26, 12, 4, 9) != 1 || line(26, 12, 4, 9) != 27 { return 1; }
    if unbounded(26, 12, 4) != 26 { return 2; }
    return 0;
}
""")
        exe = self.work / "grid"
        self.invoke(PEL, "build", self.work, "-o", exe)
        self.invoke(exe)
        names = ["column", "line", "unbounded"]
        report = json.loads(self.invoke(PEL, "check", self.work, *names, "--json", status=1).stdout)
        self.assertEqual(report["program_status"], "open")
        self.assertEqual([row["symbol"] for row in report["components"]], names)
        first, second, open_case = [row["component"] for row in report["components"]]
        for name, result in zip(names, (first, second)):
            self.assertTrue(result["accepted"], result)
            self.assertEqual(result["receipt"]["Symbol"], name)
            self.assertEqual(result["receipt"]["Linked"], result["program"]["sha256"])
        self.assertEqual(first["receipt"]["Linked"], second["receipt"]["Linked"])
        self.assertFalse(open_case["accepted"])
        self.assertNotIn("receipt", open_case)
        self.assertIn("trap", open_case["reason"])

    def test_watch_argument_program(self):
        module = self.work / "steps.pel"
        source = "pub fn step(x: usize) -> usize { return x + 1; }\n"
        module.write_text(source)
        entry = self.work / "application.pel"
        text = """use steps: step;

pub fn invoke(args: &[u8], buf: &mut [u8]) -> usize with io stack 4096
    requires buf.len() == 16
{
    return step(40);
}
"""
        entry.write_text(text)
        exe = self.work / "command"
        other = self.work / "again" / "command"
        other.parent.mkdir()

        for options in ([], ["--isolate", "step"]):
            command = [PEL, "build", entry, "invoke", *options]
            with self.watching(*command, "-o", exe, timeout=30) as edit:
                def check(status, value):
                    self.assertIn(b"machine obligations open", status)
                    self.invoke(exe, status=value)
                    self.invoke(*command, "-o", other)
                    self.assertEqual(exe.read_bytes(), other.read_bytes())

                check(edit(), 41)
                old = exe.read_bytes()
                self.assertIn(b"could not build", edit(module, source.replace("x + 1", "unknown")))
                self.assertEqual(exe.read_bytes(), old)
                self.assertIn(b"could not build", edit(module))
                self.assertEqual(exe.read_bytes(), old)
                check(edit(module, source.replace("1;", "2;")), 42)
                self.assertIn(b"could not build", edit(entry, text.replace("pub fn", "fn")))
                check(edit(entry, text.replace("step(40)", "step(37)")), 39)
                self.assertIn(b"could not build", edit(entry, text.replace("buf:", "buf")))
                check(edit(entry, text), 42)
                check(edit(module, source), 41)
                self.assertEqual(exe.read_bytes(), old)
        self.invoke(PEL, "build", entry, "invoke", "--watch", "-o", module, status=2)
        self.invoke(PEL, "build", entry, "invoke", "--watch", "--checks", "-o", exe, status=2)
        error = self.invoke(PEL, "build", entry, "invoke", "--watch", "--without", "missing", "-o", exe, status=2)
        self.assertIn(b"no fact is called", error.stderr)
        self.assertNotIn(b"Traceback", error.stderr)
        self.assertEqual(module.read_text(), source)

    def test_watch_named_program_proof(self):
        limit = self.work / "limits.pel"
        budget = "const LIMIT: usize = 100;\n"
        limit.write_text(budget)
        page = self.work / "step.pel"
        source = """use limits;

pub fn step(x: usize) -> usize
    requires x < LIMIT
    ensures result == x + 1
{
    return x + 1;
}
"""
        page.write_text(source)
        entry = self.work / "command.pel"
        text = """use step: step;

pub fn invoke(args: &[u8]) -> usize with io stack 4096
{
    return step(40);
}
"""
        exe = self.work / "command"
        proof = self.work / "proof"
        self.invoke(PEL, "check", page, "step", "--out", proof)

        def build(current, value):
            entry.write_text(current)
            self.invoke(PEL, "build", entry, "invoke", "--isolate", "step", "-o", exe)
            self.invoke(exe, status=value)
            return exe.read_bytes()

        second = build(text.replace("step(40)", "step(41)"), 42)
        first = build(text, 41)
        self.assertNotEqual(first, second)
        command = [PEL, "verify", proof, page, "step", "--program", exe, "--json"]

        def accepted(report, program):
            self.assertTrue(report["accepted"], report)
            receipt = report["receipt"]
            self.assertEqual(receipt["Symbol"], "step")
            self.assertEqual(receipt["Linked"], sha256(program).hexdigest())
            self.assertEqual(receipt["Linked"], report["program"]["sha256"])
            self.assertEqual(receipt["Image"], identity(proof / "body.bin")["sha256"])
            return receipt

        self.assertTrue(accepted(json.loads(self.invoke(*command, "--python").stdout), first)["Python"])
        with self.watching(*command, timeout=60) as edit:
            def refused(path, data):
                rejected = json.loads(edit(path, data))
                self.assertFalse(rejected["accepted"], rejected)
                self.assertNotIn("receipt", rejected)

            report = json.loads(edit())
            self.assertEqual(report["program_status"], "open")
            self.assertGreater(accepted(report, first)["Replayed"], 0)
            changed = json.loads(edit(exe, second))
            self.assertEqual(accepted(changed, second)["Replayed"], 0)
            bad = bytearray(second)
            bad[changed["program"]["at"]] ^= 1
            refused(exe, bad)
            self.assertEqual(accepted(json.loads(edit(exe, first)), first)["Replayed"], 0)
            refused(page, source.replace("== x + 1", "== x + 2"))
            accepted(json.loads(edit(page, source)), first)
            refused(limit, budget.replace("100", "200"))
            accepted(json.loads(edit(limit, budget)), first)
            refused(exe, None)
            (proof / "source.holproof").write_bytes(b"broken")
            accepted(json.loads(edit(exe, second)), second)
        self.invoke(*command, status=1)

    def test_program_function_group(self):
        main = self.work / "main.pel"
        start = """pub fn bump(x: usize) -> usize
    requires x < 100
    ensures result > x, result <= x + 2
{
    return x + 1;
}

pub fn down(x: usize) -> usize
    requires x > 0
    ensures result == x - 1
{
    return x - 1;
}

fn main() -> error {
    if down(bump(5)) < 5 { return 1; }
    return 0;
}
"""
        main.write_text(start)
        command = [PEL, "check", self.work, "bump", "down", "--json"]

        def results(raw, *, failed=False):
            group = json.loads(raw)
            self.assertEqual(group["scope"], "components")
            self.assertEqual(group["program_status"], "open")
            reports = group["components"]
            self.assertEqual([r["symbol"] for r in reports], ["bump", "down"])
            for i, report in enumerate(reports):
                self.assertEqual(report["program_status"], "open")
                result = report["component"]
                self.assertEqual(result["accepted"], i > 0 or not failed, result)
                if not result["accepted"]:
                    self.assertNotIn("receipt", result)
                    continue
                receipt = result["receipt"]
                self.assertEqual(receipt["Symbol"], report["symbol"])
                self.assertEqual(receipt["Interface"], sha256(report["declaration"].encode()).hexdigest())
                self.assertEqual(receipt["Linked"], result["program"]["sha256"])
            a, b = (r["component"] for r in reports)
            if not failed:
                self.assertEqual(a["receipt"]["Linked"], b["receipt"]["Linked"])
                self.assertEqual(a["object"]["sha256"], b["object"]["sha256"])
            return a, b

        revised = start.replace("return x + 1;", "return x + 2;")
        broken = start.replace("result > x", "result > x + 1")
        with self.watching(*command, timeout=90) as edit:
            first, other = results(edit())
            self.assertFalse(first["proof_reused"] or other["proof_reused"])
            changed, rest = results(edit(main, revised))
            self.assertFalse(changed["proof_reused"])
            self.assertTrue(rest["proof_reused"])
            self.assertTrue(rest["receipt"]["Retained"])
            self.assertFalse(rest.get("receipt_reused"))
            self.assertNotEqual(first["receipt"]["Image"], changed["receipt"]["Image"])
            self.assertEqual(other["receipt"]["Image"], rest["receipt"]["Image"])
            self.assertNotEqual(other["receipt"]["Linked"], rest["receipt"]["Linked"])
            lost, kept = results(edit(main, broken), failed=True)
            self.assertIn("postcondition", lost["reason"])
            self.assertTrue(kept["proof_reused"])
            hidden, kept = results(edit(main, start.replace("pub fn bump", "fn bump")), failed=True)
            self.assertIn("public function", hidden["reason"])
            self.assertTrue(kept["proof_reused"])
            fixed, rest = results(edit(main, start))
            self.assertFalse(fixed["proof_reused"])
            self.assertTrue(rest["proof_reused"])
            self.assertEqual(first["receipt"]["Image"], fixed["receipt"]["Image"])
            a, b = results(edit(main, start + "\n"))
            self.assertTrue(a["proof_reused"] and b["proof_reused"])
            self.assertTrue(a["receipt_reused"] and b["receipt_reused"])
        self.invoke(PEL, "check", self.work, "main", "down", status=2)
        target = self.work / "proofs"
        main.write_text(broken)
        results(self.invoke(*command, "--out", target, status=1).stdout, failed=True)
        self.assertFalse(target.exists())
        main.write_text(start)
        a, b = results(self.invoke(*command, "--out", target).stdout)
        obj, exe = target / "component.o", target / "program"
        for result in (a, b):
            receipt = result["receipt"]
            self.assertEqual(receipt["Linked"], sha256(exe.read_bytes()).hexdigest())
            self.assertEqual(result["object"]["sha256"], sha256(obj.read_bytes()).hexdigest())
            bundle = target / "symbols" / receipt["Symbol"]
            self.assertEqual(receipt["Interface"], sha256((bundle / "contract.peli").read_bytes()).hexdigest())
            self.assertEqual(receipt["Image"], sha256((bundle / "body.bin").read_bytes()).hexdigest())
        page = self.work / "expected.peli"
        page.write_text("fn down(x: usize) -> usize stack 0 requires x > 0 ensures result == x - 1;")
        options = [page, "--object", obj, "--program", exe, "--json"]
        selected = target / "symbols" / "down"
        received = json.loads(self.invoke(PEL, "verify", selected, *options).stdout)
        self.assertEqual(received["receipt"]["Image"], b["receipt"]["Image"])
        swapped = self.invoke(PEL, "verify", target / "symbols" / "bump", *options, status=1)
        self.assertFalse(json.loads(swapped.stdout)["accepted"])

    def test_watch_program_and_selected_dependencies(self):
        entry = self.work / "main.pel"
        rows = self.work / "rows.pel"
        shadow = self.work / "io.pel"
        original = "fn main() -> error { return 0; }\n"
        entry.write_text(original)
        program = """use rows: lend;
use io: write_all;
fn main() -> error with io {
    let a = allocate[u8](4)?;
    let mut b = allocate[u8](4)?;
    let view = lend(a, b);
    resize(b, 10)?;
    write_all(1, view)?;
    return 0;
}
"""
        lend = "fn lend(a:&[u8], b:&[u8]) -> &[u8] { return a[..]; }\n"
        self.assert_edits(self.work, [
            (None, None, 0),
            (entry, program, 1),
            (rows, lend, 0),
            (rows, lend.replace("a[..]", "a[1..]"), 0),
            (rows, lend.replace("a[..]", "b[1..]"), 1),
            (rows, lend, 0),
            (entry, program.replace("with io", "with alloc"), 1),
            (entry, program.replace("return 0;", "return true;"), 1),
            (entry, program[:-2], 1),
            (entry, program, 0),
            (shadow, "", 1),
            (shadow, None, 0),
            (rows, None, 1),
            (entry, original, 0),
        ])
        self.invoke(PEL, "check", "--types", "--watch", self.work, "--json", status=2)

    def test_watch_component_body_contract_and_override(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        entry = packet / "main.pel"
        body = packet / "load16.pel"
        policy = packet / "load16.peli"
        declaration = policy.read_text()
        implementation = body.read_text()
        invalid = implementation.replace("data[i: le u16]", "true")
        self.assert_edits(entry, [
            (None, None, 0),
            (body, invalid, 1),
            (body, implementation, 0),
            (policy, declaration.replace("fn load16(", "fn changed("), 1),
            (policy, None, 1),
            (policy, declaration, 0),
        ])
        body.write_text(invalid)
        code = self.work / "load16.o"
        code.write_bytes(b"unverified")
        self.assert_edits(entry, [
            (None, None, 0),
            (policy, declaration.replace("fn load16(", "fn changed("), 1),
            (policy, declaration, 0),
            (code, "different", 0),
        ], "--link", policy, code)

    def test_component_selection_and_override(self):
        packet = self.work / "packet"
        shutil.copytree(ROOT / "examples/packet", packet)
        parts = self.work / "objects"
        binary = self.work / "decode"
        report = self.work / "open.json"
        page = packet / "load16.peli"
        code = parts / "load16.o"
        self.invoke(PEL, "build", packet, "--objects", parts, "-o", binary, "--obligations", report)
        model = json.loads(report.read_bytes())
        self.assertEqual(model["functions"]["load16"], {
            "kind": "component", "module": "load16", "status": "open", "calls": [],
        })
        self.assertEqual(model["object"], identity(parts / "pel.program.o"))
        self.assertEqual(model["components"]["load16"], {"object": identity(code), "policy": identity(page)})
        self.assertEqual(model["inputs"]["load16.peli"], identity(page))
        for data in [b"", b"ab\xff", bytes(range(256)) * 255]:
            frame = len(data).to_bytes(2, "little") + data
            self.assertEqual(self.invoke(binary, data=frame).stdout, data)
            self.invoke(binary, data=frame[:-1], status=1)
        (packet / "load16.pel").write_text("impl load16 { return missing; }\n")
        self.invoke(PEL, "check", "--types", packet, status=1)
        supplied = self.invoke(PEL, "run", packet, "--link", page, code, data=b"\3\0abc")
        self.assertEqual(supplied.stdout, b"abc")
        self.invoke(PEL, "build", packet, "--link", page, code, "-o", page, status=2)
        self.assertEqual(identity(page), model["components"]["load16"]["policy"])
        page.write_text(page.read_text().replace("fn load16(", "fn other("))
        out = self.invoke(PEL, "check", "--types", packet, status=1)
        self.assertIn(b"expected a contract for impl 'load16'", out.stderr)

    def test_dependency_of_a_component(self):
        entry = self.work / "main.pel"
        entry.write_text("""use outer: transform;
fn main() -> error { if transform(3) == 11 { return 0; } return 1; }
""")
        for module, name, expression, spec in [
            ("inner", "double", "x + x", "x * 2"),
            ("outer", "transform", "double(x) + 5", "x * 2 + 5"),
        ]:
            (self.work / (module + ".peli")).write_text(
                f"fn {name}(x: usize) -> usize requires x < 100 ensures result == {spec};\n")
            deps = "use inner: double;\n" if module == "outer" else ""
            (self.work / (module + ".pel")).write_text(f"{deps}impl {name} {{ return {expression}; }}\n")
        report = self.work / "report"
        self.invoke(PEL, "build", entry, "--obligations", report, "--objects", "parts")
        self.invoke(self.work / "main")
        model = json.loads(report.read_bytes())
        self.assertEqual(model["functions"]["transform"]["calls"], ["double"])
        self.assertEqual(model["functions"]["double"]["module"], "inner")
        self.assertEqual(model["functions"]["transform"]["status"], "open")
        self.assertEqual(model["components"]["inner"]["object"], identity(self.work / "parts/inner.o"))
        self.assertEqual(model["components"]["outer"]["object"], identity(self.work / "parts/outer.o"))

    def test_native_linking(self):
        disabled = self.work / "disabled"
        disabled.mkdir()
        names = ["cc", "c++", "gcc", "g++", "clang", "clang++", "llc", "opt", "llvm-as", "llvm-config"]
        for name in names:
            (disabled / name).symlink_to(shutil.which("false"))
        env = dict(os.environ, PATH=str(disabled) + os.pathsep + os.environ["PATH"])
        compiler = application.compiler()
        command = self.invoke(compiler, "linker", env=env).stdout.split(b"\0")
        self.assertEqual(command[0], b"ld")
        self.assertEqual(command.count(b""), 1)
        split = command.index(b"")
        if sys.platform == "darwin":
            self.assertIn(b"-lSystem", command[split + 1:])
        else:
            self.assertIn(b"-l:Scrt1.o", command[:split])
            self.assertIn(b"-lc", command[split + 1:])
            self.assertEqual(command[-1], b"-l:crtn.o")
        tools = ROOT / "compiler/programs"
        out = self.work / "two words"
        self.invoke(compiler, "exe", "--entry", "reverse", tools / "array.pel",
                    tools / "reverse.pel", "-o", out, env=env)
        data = b"one\0\ntwo\n"
        self.assertEqual(self.invoke(out, data=data, env=env).stdout, b"two\none\0\n")
        sample = self.work / "data file"
        sample.write_bytes(data)
        copied = self.invoke(PEL, "run", ROOT / "examples/cat", "--", sample, env=env)
        self.assertEqual(copied.stdout, data)

    def test_program_object_and_size_diff(self):
        tool = self.work / "size_diff"
        parts = self.work / "parts"
        report = self.work / "open.json"
        self.invoke(PEL, "build", ROOT / "examples/size_diff", "-o", tool,
                    "--objects", parts, "--obligations", report)
        program = parts / "pel.program.o"
        manifest = json.loads(report.read_bytes())
        self.assertEqual(manifest["status"], "open")
        self.assertEqual(manifest["object"], identity(program))
        self.assertEqual(manifest["components"], {})
        self.assertGreater(len(objects.rows(program)), 1)

        source = ROOT / "examples/packet/load16.pel"
        page = source.with_suffix(".peli")
        mac = self.work / "apple.o"
        linux = self.work / "linux.o"
        for target, output in (("macos", mac), ("linux", linux)):
            self.invoke(PEL, "build", source, "--contract", page, "--library",
                        "--system", target, "-o", output)

        def sizes(path):
            result = {}
            for _, _, name, lo, hi, _ in objects.rows(path):
                result[name] = result.get(name, 0) + hi - lo
            return result

        for a, b in ((program, program), (mac, linux), (program, linux), (mac, program)):
            before, after = sizes(a), sizes(b)
            expected = {k: (before.get(k, 0), after.get(k, 0)) for k in before.keys() | after.keys()}
            header, *lines = self.invoke(tool, a, b).stdout.decode().splitlines()
            self.assertEqual(header, "before\tafter\tname")
            seen, changes = {}, []
            for line in lines:
                x, y, name = line.split("\t")
                self.assertNotIn(name, seen)
                seen[name] = (int(x), int(y))
                changes.append(abs(int(x) - int(y)))
            self.assertEqual(seen, expected)
            self.assertEqual(changes, sorted(changes, reverse=True))

        bad = self.work / "short.o"
        for path in (mac, linux):
            data = path.read_bytes()
            for prefix in (b"", data[:3], data[:24], data[:len(data) // 2]):
                bad.write_bytes(prefix)
                self.assertEqual(self.invoke(tool, program, bad, status=1).stdout, b"")
        self.assertEqual(self.invoke(tool, program, status=1).stdout, b"")

    def test_run_binary_stream(self):
        result = self.invoke(PEL, "run", EXAMPLE, data=b"first\n\n\xff\x00\r\nlast")
        self.assertEqual(result.stdout, b"last\n\xff\x00\r\n\nfirst")

    def test_checked_sources_and_open_machine_obligations(self):
        entry = EXAMPLE / "main.pel"
        self.invoke(PEL, "check", "--types", entry)
        check = json.loads(self.invoke(PEL, "check", "--json", EXAMPLE, status=1).stdout)
        self.assertEqual(check["types"], "checked")
        self.assertEqual(check["status"], "open")
        self.assertIs(check["proved"], False)
        self.assertEqual(check["entry"], "main")
        functions = check["functions"]
        self.assertTrue(all(unit["status"] == "open" and unit["kind"] == "body" for unit in functions.values()))
        self.assertEqual(functions["pel_local.main"]["calls"], [
            "pel_local.read_all", "pel_local.reverse_lines", "pel_local.items.8", "pel_local.write_all",
        ])
        self.assertCountEqual(functions["pel_local.reverse_lines"]["calls"], [
            "pel_local.vector.8", "pel_local.reserve.8", "pel_local.append.8", "pel_local.append.8",
        ])
        self.assertEqual(functions["pel_local.append.8"]["calls"], ["pel_local.reserve.8"])

        binary = self.work / "reverse_lines"
        report = self.work / "open.json"
        self.invoke(PEL, "build", entry, "-o", binary, "--obligations", report)
        model = json.loads(report.read_bytes())
        self.assertEqual(model["format"], "pel-program-obligations-v1")
        self.assertEqual(model["status"], "open")
        self.assertEqual(model["entry"], "main")
        self.assertEqual(model["functions"], functions)
        self.assertEqual(model["components"], {})
        self.assertEqual(model["executable"], identity(binary))
        modules = [entry, EXAMPLE / "lines.pel", ROOT / "lib/io.pel", ROOT / "lib/vector.pel"]
        self.assertEqual(model["inputs"], {path.name: identity(path) for path in modules})

        long_line = b"\x80" * 65537
        for data, expected in [
            (b"", b""),
            (b"\n", b"\n"),
            (b"abc", b"abc"),
            (b"\na", b"a\n"),
            (b"ab\n\n", b"\nab\n"),
            (b"x\ny", b"y\nx"),
            (b"x\ny\n", b"y\nx\n"),
            (b"\nfoo\n\nbar\n", b"bar\n\nfoo\n\n"),
            (b"a\n" + long_line, long_line + b"\na"),
        ]:
            with self.subTest(size=len(data)):
                self.assertEqual(self.invoke(binary, data=data).stdout, expected)

    def test_loan_error_points_to_imported_source(self):
        (self.work / "main.pel").write_text("""use rows: print_row;

fn main() -> error with io {
    print_row()?;
    return 0;
}
""")
        rows = self.work / "rows.pel"
        rows.write_text("""use io: write_all;
use vector: vector, items, reserve;

fn print_row() -> error with io {
    let mut row = vector[u8]()?;
    let view = items(row);
    reserve(row, 42)?;
    write_all(1, view)?;
    return 0;
}
""")
        result = self.invoke(PEL, "check", "--types", self.work, status=1)
        self.assertIn(f"{rows}:7:", result.stderr.decode())
        self.assertIn(b"live view", result.stderr)


if __name__ == "__main__":
    unittest.main()
