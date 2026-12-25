import contextlib
import functools
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import switches
import unneeded
import verify
from contract import functions

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
BIN = ROOT / "target/release"
EXAMPLES = CORE / "examples"

PAIR = """pub fn halves(text: &[u8], out: &mut [u8]) -> (usize, u8)
    requires text.len() <= out.len()
    ensures result.0 == text.len() / 2
{
    for i in 0..text.len() { out[i] = text[i]; }
    return (text.len() / 2, 7);
}

pub fn plain(x: usize) -> usize { return x; }
"""
CALL = """#include <stdio.h>
#include "halves.h"
int main(void) {
    uint8_t out[4] = {0};
    struct halves_result r = halves((const uint8_t *)"abcd", 4, out, 4);
    printf("%llu %llu %.4s\\n", (unsigned long long)r.first, (unsigned long long)r.second, out);
}
"""


class Command(unittest.TestCase):
    resume = False

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)

    def pel(self, *args, status=0, given=b""):
        command = [sys.executable, "-IB", CORE / "pel.py", *args]
        done = subprocess.run(command, input=given, capture_output=True, cwd=self.work)
        text = (done.stdout + done.stderr).decode()
        self.assertEqual(done.returncode, status, text)
        self.assertNotIn("Traceback", text)
        return text

    def test_pel_help(self):
        whole = self.pel("--help")
        for name in ("check", "build", "run", "verify"):
            self.assertIn(name, whole)
            self.assertIn("pel " + name, self.pel(name, "--help"))

    def test_answer_of_the_prover_comes_first(self):
        (self.work / "pair.pel").write_text(PAIR)
        command = [sys.executable, "-IB", CORE / "pel.py", "check", "pair.pel", "halves"]
        ours, theirs = os.openpty()
        done = subprocess.run(command, stdout=subprocess.PIPE, stderr=theirs, cwd=self.work)
        shown = b""
        os.set_blocking(ours, False)
        with contextlib.suppress(OSError):
            while more := os.read(ours, 4096):
                shown += more
        os.close(theirs)
        os.close(ours)
        self.assertEqual(done.returncode, 0)
        self.assertRegex(shown.decode(), r"halves \.\.\..*the prover has a proof \(.* s\), the checker reads it \.\.\.")
        self.assertRegex(done.stdout.decode(), r"\Ahalves: proved, ")

    def test_pel_check_watch(self):
        source = self.work / "pair.pel"
        source.write_text("use half;\n" + PAIR)
        (self.work / "half.pel").write_text("fn unused(x: usize) -> usize { return x; }\n")
        command = [sys.executable, "-IB", CORE / "pel.py", "check", "pair.pel", "halves", "--watch"]
        pipes = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE, "text": True}
        listen = functools.partial(signal.signal, signal.SIGINT, signal.SIG_DFL)
        done = subprocess.Popen(command, cwd=self.work, start_new_session=True, preexec_fn=listen, **pipes)
        self.addCleanup(done.kill)
        answers = []
        for text in (None, PAIR.replace("i in 0..text.len()", "i in 0..text.len() + 1"), PAIR.replace("pub fn halves", "pub fn other"), "fn (", PAIR.replace("{ out[i]", "{ out]i["), PAIR):
            if text is not None:
                source.write_text(text)
            shown = ""
            while "waiting for a change" not in shown:
                line = done.stderr.readline()
                self.assertTrue(line, shown)
                shown += line
            answers.append(shown)
        source.unlink()
        time.sleep(0.3)
        source.write_text(PAIR.replace("7", "8"))
        while "waiting for a change" not in done.stderr.readline():
            pass
        os.killpg(done.pid, signal.SIGINT)
        out, left = done.communicate(timeout=60)
        self.assertEqual(done.returncode, 0, left)
        self.assertNotIn("Traceback", left)
        parts = out.split(" changed\n")
        self.assertEqual(len(parts), 7, out)
        for i, words in enumerate(("halves: proved,", "halves: not proved", "has no function 'halves'", "", "line 5: ", "halves: proved,", "halves: proved,")):
            self.assertIn(words, parts[i])
        self.assertNotIn("proved,", parts[3] + parts[4])
        self.pel("check", "pair.pel", "--watch", "--json", status=1)

    def test_unknown_setting_stops_a_run(self):
        (self.work / "pair.pel").write_text(PAIR)
        with mock.patch.dict(os.environ, PEL_UNKNOWN="1"):
            for run in (("check", "pair.pel", "halves"), ("build", "--library", "pair.pel", "halves")):
                self.assertIn("unknown setting PEL_UNKNOWN", self.pel(*run, status=1))
            runners = ("verify.py", "program.py", "tests/verification.py", "tests/command.py", "tests/submission.py", "tests/parallel.py")
            for name in runners:
                more = ["pair.pel", "halves", "--out", "x"] if name == "program.py" else ["pair.pel"] if name == "verify.py" else []
                command = [sys.executable, "-IB", CORE / name, *more]
                done = subprocess.run(command, cwd=self.work, capture_output=True, text=True, timeout=60)
                with self.subTest(name=name):
                    self.assertNotEqual(done.returncode, 0)
                    self.assertIn("unknown setting PEL_UNKNOWN", done.stderr)

    def test_every_proof_names_its_switches(self):
        (self.work / "pair.pel").write_text(PAIR)
        cache = str(self.work / "cache")
        with mock.patch.dict(os.environ, PEL_CACHE=cache):
            command = [sys.executable, "-IB", CORE / "pel.py", "check", "pair.pel", "halves", "--json"]
            for extra, told, stored in (
                ({}, "no switches", "allowed, none counted"),
                ({"PEL_JUMP": "0", "PEL_FAST": "1"}, "PEL_JUMP=0, PEL_FAST=1", r"used for \d+ searches and \d+ proofs"),
                ({"PEL_CACHE": "0"}, "no switches", "off"),
            ):
                command += ["--python"] * ("PEL_JUMP" in extra)
                done = subprocess.run(command, env=os.environ | extra, cwd=self.work, capture_output=True, text=True)
                self.assertTrue(json.loads(done.stdout)[0]["proved"])
                last = done.stderr.splitlines()[-1]
                self.assertRegex(last, rf"\Arun: {told}; compiler [0-9a-z +./]+; stored answers {stored}\Z")
        tools = self.work / "tools"
        tools.mkdir()
        for name in ("pel-core", "pel-prover"):
            shutil.copy(BIN / name, tools / name)
        with mock.patch.dict(os.environ, PEL_COMMIT="0123abcd+"):
            switches.record(tools)
        self.assertEqual(switches.commit(tools), "0123abcd+")
        shared = tools / "shared.txt"
        os.link(tools / "built.txt", shared)
        with mock.patch.dict(os.environ, PEL_COMMIT="89abcdef"):
            switches.record(tools)
        self.assertEqual(switches.commit(tools), "89abcdef")
        self.assertTrue(shared.read_text().startswith("0123abcd+ "))
        with open(tools / "pel-core", "ab") as file:
            file.write(b"x")
        self.assertEqual(switches.commit(tools), "not built with core/build.sh")

    def test_tools_tell_the_switches_they_saw(self):
        for name, value in (("PEL_JUMP", "0"), ("PEL_JUMP", "1"), ("PEL_TRACE", "2")):
            with mock.patch.dict(os.environ, {name: value}):
                self.assertEqual(switches.ask(BIN)[name][1], value)
                self.assertEqual(switches.environment(BIN)[name], value)
        self.assertEqual(switches.ask(BIN)["PEL_JUMP"], ("1", "1"))
        read = set()
        for path in [*CORE.rglob("*.py"), *(ROOT / "hol").glob("*.py"), *(ROOT / "hol").glob("*.go")]:
            words = r"""(?:environ[^\n]{0,8}|Getenv\(|[({]\s*)["'](PEL_[A-Z_0-9]+)|"(PEL_[A-Z_0-9]+)" (?:not )?in os"""
            read |= {a or b for a, b in re.findall(words, path.read_text())}
        self.assertGreater(len(read), 8)
        self.assertEqual(read - switches.SETTINGS - switches.names(BIN) - {"PEL_UNKNOWN", "PEL_EARLY"}, set())

    def test_pel_check_and_verify(self):
        (self.work / "pair.pel").write_text(PAIR)
        text = self.pel("check", "pair.pel", "halves", "--out", "bundle")
        self.assertIn("halves: proved", text)
        self.assertIn("it reads only text and out and writes only out", text)
        self.assertIn("result.0 == text.len() / 2", text)
        self.assertIn("what out holds afterwards", text)
        self.assertIn("pel verify bundle pair.pel halves\n", text)
        text = self.pel("verify", "bundle", "pair.pel", "halves")
        self.assertIn("accepted", text)
        self.assertIn("less than 2^63 bytes", text)
        said = json.loads(self.pel("verify", "bundle", "pair.pel", "halves", "--json"))
        self.assertTrue(said["accepted"])
        self.assertIn("refused", self.pel("verify", "bundle", "pair.pel", "plain", status=1))
        body = self.work / "bundle/body.bin"
        code = bytearray(body.read_bytes())
        code[0] ^= 1
        body.write_bytes(code)
        self.assertIn("refused", self.pel("verify", "bundle", "pair.pel", "halves", status=1))

    def test_pel_writes_the_contract(self):
        (self.work / "pair.pel").write_text(PAIR)
        self.assertIn("--write-contract takes one function", self.pel("check", "pair.pel", "--write-contract", "halves.peli", status=1))
        text = self.pel("check", "pair.pel", "halves", "--write-contract", "halves.peli", "--out", "bundle")
        self.assertIn("pel verify bundle halves.peli", text)
        page = (self.work / "halves.peli").read_text()
        self.assertNotIn("{", page.split("fn halves")[1])
        text = self.pel("verify", "bundle", "halves.peli", "--records")
        for part in ("accepted", "with up to 4096 bytes of stack", "the checker written in Pel accepted it too"):
            self.assertIn(part, text)
        quiet = page.replace("\n    ", "\n    stack 0\n    ", 1)
        (self.work / "quiet.peli").write_text(quiet)
        self.assertIn("also nothing on the stack", self.pel("check", "pair.pel", "halves", "--contract", "quiet.peli"))
        for command in (("verify.py", "pair.pel", "--function", "halves", "--interface", "quiet.peli", "--out", "whole"), ("offer.py", "pack", "whole", "foreign")):
            subprocess.run([sys.executable, "-IB", CORE / command[0], *command[1:]], cwd=self.work, check=True, capture_output=True)
        self.assertIn("accepted", self.pel("verify", "foreign", "quiet.peli", "--python"))
        self.assertIn("write 'stack 0' in halves.peli", self.pel("verify", "foreign", "halves.peli", status=1))
        shutil.copytree(self.work / "foreign", self.work / "upset")
        for word, reason in ((0x911003FF, "moves the stack pointer"), (0xAA0003F2, "names the register x18")):
            (self.work / "upset/body.bin").write_bytes(word.to_bytes(4, "little"))
            text = self.pel("verify", "upset", "quiet.peli", status=1)
            self.assertIn(f"the word at byte 0 {reason}: a signal or the system can break such code", text)
        self.assertIn("takes a contract file", self.pel("verify", "foreign", "pair.pel", "halves", status=1))
        self.pel("check", "pair.pel", "halves", "--write-contract", "halves.peli")
        text = self.pel("verify", "bundle", "halves.peli")
        self.assertIn("the same holds if signal handlers run on this stack at any time during the call", text)
        self.assertNotIn("what happens if", text)
        self.pel("check", "pair.pel", "halves", "--contract", "quiet.peli", "--out", "still")
        text = self.pel("verify", "still", "quiet.peli")
        self.assertIn("the same holds if signal handlers run on this stack at any time during the call, if each returns and changes neither the slices nor the saved registers, and if no slice lies below the stack pointer", text)
        self.assertNotIn("what happens if", text)
        (self.work / "still/body.bin").write_bytes((0x911003FF).to_bytes(4, "little"))
        text = self.pel("verify", "still", "quiet.peli", status=1)
        self.assertIn("the word at byte 0 moves the stack pointer: a signal or the system can break such code", text)
        for name, text in (("halves.peli", page), ("quiet.peli", quiet)):
            (self.work / name).write_text(text.replace("/ 2", "/ 3", 1))
        self.assertIn("says something else", self.pel("check", "pair.pel", "halves", "--write-contract", "halves.peli", status=1))
        for proof, law in (("bundle", "halves.peli"), ("foreign", "quiet.peli")):
            self.assertIn("refused", self.pel("verify", proof, law, status=1))
        (self.work / "halves.peli").write_text(page)
        (self.work / "quiet.peli").write_text(quiet)

        self.pel("build", "--library", "pair.pel", "halves")
        (self.work / "main.c").write_text(CALL)
        subprocess.run(["cc", "main.c", "halves.o", "-o", "main"], cwd=self.work, check=True)
        for proof, law in (("bundle", "halves.peli"), ("foreign", "quiet.peli")):
            text = self.pel("verify", proof, law, "--program", "main")
            self.assertRegex(text, r"the function 'halves' in main is exactly this code, at byte \d+")
        (self.work / "other.peli").write_text(page.replace("fn halves", "fn split"))
        text = self.pel("verify", "bundle", "other.peli", "--program", "main")
        self.assertRegex(text, r"main contains exactly this code, once, at byte \d+\n  no function there has the name 'split'")
        (self.work / "other.peli").write_text(page.replace("fn halves", "fn main"))
        text = self.pel("verify", "bundle", "other.peli", "--program", "main", status=1)
        self.assertIn("a function 'main' in main is other code than the proved one", text)
        for name in ("cleared", "wrong"):
            text = PAIR.replace("result.0 == text.len() / 2", "result.0 == text.len()") if name == "wrong" else "pub fn halves(n: usize) -> usize\n    stack 64 cleared\n    ensures result == n\n{\n    return n;\n}\n"
            (self.work / f"{name}.pel").write_text(text)
            self.pel("check", f"{name}.pel", "halves", "--write-contract", f"{name}.peli", status=1)
            self.assertFalse((self.work / f"{name}.peli").exists())

    def test_the_proved_code_outside_the_function(self):
        table = "const T: [u8; 4] = [1, 2, 3, 4];\n\npub fn letter(n: usize) -> usize\n    requires n < 4\n    ensures result == T[n]\n"
        (self.work / "letter.pel").write_text(table + "{\n    return T[n];\n}\n")
        text = self.pel("check", "letter.pel", "--write-contract", "letter.peli", "--out", "bundle")
        self.assertIn("it reads only its own code with its tables", text)
        self.assertNotIn("reads no memory", self.pel("verify", "bundle", "letter.peli"))
        code = ", ".join(str(b) for b in (self.work / "bundle/body.bin").read_bytes())
        start = "int main(void) { return 0; }\n"
        for name, text, told in (
            ("data", f"unsigned char copy[] = {{{code}}};\nunsigned long letter(unsigned long n) {{ return n + 1; }}\n", "letter"),
            ("none", f"unsigned char copy[] = {{{code}}};\n", "no function there has the name 'letter'"),
        ):
            (self.work / f"{name}.c").write_text(text + start)
            subprocess.run(["cc", f"{name}.c", "-o", name], cwd=self.work, check=True)
            with self.subTest(name=name):
                said = self.pel("verify", "bundle", "letter.peli", "--program", name, status=int(name == "data"))
                self.assertIn(told, said)
                self.assertEqual("no function there" in said, name == "none")
        subprocess.run(["cc", "-c", "data.c", "-o", "data.o"], cwd=self.work, check=True)
        if sys.platform == "darwin":
            said = self.pel("verify", "bundle", "letter.peli", "--program", "data.o")
            self.assertIn("names are only looked up in executables", said)
            self.assertNotIn("no function there", said)

    def test_pel_build_fastest(self):
        head = "pub fn total(s: &[u8]) -> usize\n    requires s.len() < 1000000\n    ensures result == upto(s, s.len())\n"
        spec = "spec fn upto(s: &[u8], n: usize) -> usize { if n == 0 { 0 } else { upto(s, n - 1) + s[n - 1] } }\n\n"
        slow = """{
    let mut sum = 0;
    for i in 0..s.len()
        invariant sum == upto(s, i), sum <= 255 * i
    {
        for k in 0..20 { if k > 30 { sum = 0; } }
        sum = sum + s[i];
    }
    return sum;
}
"""
        quick = slow.replace("        for k in 0..20 { if k > 30 { sum = 0; } }\n", "")
        parts = {"total": slow.replace("for k in 0..20 { if k > 30 { sum = 0; } }", "let mut k = 0; while k < 20 invariant k <= 20 { k = k + 1; }"), "quick": quick, "wrong": "{\n    return 0;\n}\n"}
        for name, text in parts.items():
            (self.work / f"{name}.pel").write_text(spec + head + text)
        inputs = self.work / "in.json"
        inputs.write_text('[{"s": "short text"}, {"s": {"repeat": [1, 2, 3], "times": 1000}}]')
        build = ("build", "--library", "total.pel", "--fastest", "in.json", "--variant", "quick.pel", "--variant", "wrong.pel")
        text = self.pel(*build)
        self.assertIn("no proof: wrong.pel", text)
        self.assertIn("chosen and proved: quick.pel", text)
        self.assertIn("accepted", self.pel("verify", "total.proof", "total.peli"))
        for word in ("quick", "fastest", "variant"):
            self.assertNotIn(word, (self.work / "total.peli").read_text())
        code = (self.work / "total.proof/body.bin").read_bytes()
        self.assertIn("exists, remove it", self.pel(*build, status=1))
        shutil.rmtree(self.work / "total.proof")
        text = self.pel(*build)
        self.assertIn("total.chosen names the code", text)
        self.assertNotIn("measured", text)
        self.assertEqual((self.work / "total.proof/body.bin").read_bytes(), code)
        shutil.rmtree(self.work / "total.proof")
        for given, told in (
            ('[{"s": {"repeat": [1], "times": 1000000}}]', "an input does not keep the contract"),
            ('[{"t": "short"}]', "needs values for exactly: s"),
            ('[{"s": {"times": 3}}]', "cannot read"),
            ("[]", "needs a list of inputs"),
        ):
            inputs.write_text(given)
            with self.subTest(given=given):
                self.assertIn(told, self.pel(*build, status=1))
                self.assertFalse((self.work / "total.proof").exists())

    def test_pel_check_refuses(self):
        wrong = PAIR.replace("result.0 == text.len() / 2", "result.0 == text.len()")
        (self.work / "pair.pel").write_text(wrong)
        text = self.pel("check", "pair.pel", status=1)
        self.assertIn("halves: not proved", text)
        self.assertIn("plain: proved", text)
        self.assertNotIn("/tmp", text)
        self.assertNotIn("checked_", text)
        self.assertIn("no function 'other'", self.pel("check", "pair.pel", "other", status=1))
        self.assertIn("pel build --library pair.pel halves | plain", self.pel("build", "--library", "pair.pel", status=1))
        self.pel("check", "missing.pel", status=1)
        told = self.pel("check", CORE / "lib/bytes.pel")
        for name in ("copy", "fill", "same", "starts_with", "find"):
            self.assertRegex(told, rf"(?m)^{name}: proved")
        self.assertEqual(told.count("no claim names it"), 1)

    def test_pel_check_names_what_it_covers(self):
        half = "fn half(x: usize) -> usize ensures result == x / 2 { return x / 2; }\n"
        lost = "fn lost(x: usize) -> usize ensures result == 3 { return x; }\n"
        gone = "inline fn gone(x: usize) -> usize { return x; }\n"
        call = "fn both(x: usize) -> usize requires x < 100 ensures result == x / 2 { return half(x); }\n"
        path = self.work / "covers.pel"
        path.write_text(half + lost + gone + "pub " + call)
        text = self.pel("check", "covers.pel")
        self.assertIn("checked with it: half\n", text)
        self.assertIn("not checked, because no public function calls them: lost, gone\n", text)
        text = self.pel("check", "covers.pel", "both")
        self.assertIn("checked with it: half\n", text)
        self.assertIn("lost: not proved", self.pel("check", "covers.pel", "lost", status=1))
        path.write_text(half + lost.replace("== 3", "== x") + "pub " + call.replace("return half(x)", "return lost(half(x))"))
        text = self.pel("check", "covers.pel")
        self.assertIn("checked with it: half, lost\n", text)
        self.assertNotIn("not checked", text)
        path.write_text(path.read_text().replace("ensures result == x {", "ensures result == 3 {"))
        self.pel("check", "covers.pel", status=1)

    def test_released_elements_are_told(self):
        part = (
            "fn part(out: &mut [u8], s: &[u8], x: u8) -> usize requires out.len() >= s.len()\n"
            "    ensures result <= s.len(), forall i in 0..result: out[i] == s[i]\n"
            "    releases out[result..s.len()]\n{ return 0; }\n"
        )
        head = "pub fn whole(out: &mut [u8], s: &[u8], x: u8) -> usize requires out.len() >= s.len() ensures result <= s.len()"
        copied = ", forall i in 0..result: out[i] == s[i]"
        anything = "may hold anything afterwards, also data that the function has read"
        calls = "\n{ return part(out, s, x); }\n"
        for source, told in (
            (part + head + copied + calls, f"out[result..out.len()] {anything}"),
            (part + head + calls, f"each element of out {anything}"),
            (part + head + ", result == out[0]" + calls, f"each element of out that these lines do not name {anything}"),
            (part + "fn next" + (head + calls)[12:] + head + "\n{ return next(out, s, x); }\n", f"each element of out {anything}"),
        ):
            with self.subTest(told=told):
                contract = functions(source)["whole"]
                self.assertIn(f"  - {told}\n", contract.told() + "\n")
                self.assertIn(f" * For the caller: {told}.\n", contract.header())
        full = ", forall i in 0..out.len(): out[i] == 7"
        self.assertNotIn(anything, functions(part + head + full + calls)["whole"].told())
        alone = functions(head + copied + "\n{ return 0; }\n")["whole"]
        self.assertNotIn(anything, alone.told() + alone.header())
        self.assertIn(f"out[result..out.len()] {anything}", alone.told(room=4096))
        own = functions(part, private=True)["part"]
        self.assertIn(f" * For the caller: out[result..s.len()] {anything}.\n", own.header())
        case = functions(head + copied + "\n    releases result == 0 ==> out[0..1]\n{ return 0; }\n")["whole"].told()
        self.assertIn(f"if result == 0, out[0..1] {anything}", case)
        self.assertIn("what out[result..out.len()] holds afterwards", case)
        used = functions("use parts;\n" + head + "\n{ return parts::part(out, s, x); }\n", part)["whole"]
        self.assertIn(anything, used.told())

    def test_pel_library(self):
        (self.work / "pair.pel").write_text(PAIR)
        self.pel("build", "--library", "pair.pel", "halves")
        head = (self.work / "halves.h").read_text()
        for line in ("requires text.len() <= out.len()", "less than 2^63 bytes", "out may also be written and overlaps no other slice"):
            self.assertIn(line, head)
        (self.work / "main.c").write_text(CALL)
        command = ["cc", "main.c", "halves.o", "-o", "main"]
        subprocess.run(command, cwd=self.work, check=True)
        done = subprocess.run([self.work / "main"], capture_output=True, text=True)
        self.assertEqual(done.stdout, "2 7 abcd\n")

    def test_pel_library_with_checks(self):
        source = "pub fn two(s: &[u8]) -> usize\n    ensures result == 1, forall j in 0..s.len(): s[j] == 7\n{\n    return 2;\n}\n"
        (self.work / "two.pel").write_text(source)
        text = self.pel("build", "--library", "two.pel", "--checks")
        self.assertIn("2 tests at run time\n1 condition has no test:\n  postcondition: line 2\n", text)
        host = '#include "two.h"\nint main(void) { return two((const uint8_t *)"", 0); }\n'
        (self.work / "main.c").write_text(host)
        command = ["cc", "main.c", "two.o", CORE / "checks.c", "-o", "main"]
        subprocess.run(command, cwd=self.work, check=True)
        done = subprocess.run([self.work / "main"], capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stderr), (134, "line 4: the postcondition in line 2 is false\n"))

    def test_pel_program(self):
        source = CORE / "tests/library.pel"
        for given, args, answer, status in (
            (b"007", (), "7", 0),
            (b"18446744073709551615", (), "18446744073709551615", 0),
            (b"18446744073709551616", (), "", 2),
            (b"12", ("--", "123"), "", 3),
        ):
            with self.subTest(given=given):
                text = self.pel("run", source, "echo", *args, given=given, status=status)
                self.assertEqual(text, answer)
        self.pel("check", source, "echo", "--out", "bundle")
        self.pel("build", source, "echo", "--out", "echo")
        text = self.pel("verify", "bundle", source, "echo", "--program", "echo")
        self.assertRegex(text, r"echo contains exactly this code, once, at byte \d+")
        self.pel("build", source, "echo", "--checks", "--out", "echo")
        text = self.pel("verify", "bundle", source, "echo", "--program", "echo", status=1)
        self.assertIn("does not contain the proved code", text)

    def test_pel_build_writes_one_file(self):
        (self.work / "pair.pel").write_text(PAIR)
        text = self.pel("build", "pair.pel", status=1)
        self.assertIn("pair.pel has no program", text)
        self.assertIn("pel build --library pair.pel", text)
        self.assertEqual(text.count("\n"), 1)
        self.assertEqual([p.name for p in self.work.iterdir()], ["pair.pel"])
        self.pel("build", EXAMPLES / "json_check.pel")
        names = sorted(p.name for p in self.work.iterdir())
        self.assertEqual(names, ["json_check", "pair.pel"])
        done = subprocess.run([self.work / "json_check"], input=b"[1]", capture_output=True)
        self.assertEqual(done.stdout, b"valid\n")
        self.pel("run", EXAMPLES / "json_check.pel", given=b"[1", status=1)
        self.assertEqual(names, sorted(p.name for p in self.work.iterdir()))

    def test_pel_sizes_of_rooms(self):
        tools = [p for p in EXAMPLES.glob("*.pel") if re.search(r"^pub fn \w+\(args: .*-> usize with io$", p.read_text(), re.M)]
        self.assertGreater(len(tools), 12)
        for path in tools:
            with self.subTest(name=path.stem):
                self.pel("build", path, "--out", "made")

    def test_pel_stated_rooms(self):
        (self.work / "odd.pel").write_text(
            "const HALF: usize = 6;\n"
            "const ALL: usize = HALF * 2 + 9 / 2;\n"
            "pub fn odd(args: &[u8], a: &mut [u64], b: &mut [u8]) -> usize with io\n"
            "    requires a.len() == ALL - 1, b.len() == a.len() + 1\n"
            "{\n"
            "    return a.len();\n"
            "}\n"
        )
        text = self.pel("run", "odd.pel", status=1)
        self.assertIn("line 4", text)
        self.assertIn("not given: b,", text)
        self.assertIn("--room b=", text)
        self.pel("run", "odd.pel", "--room", "b=16", status=15)

    def follow(self, page):
        text = (ROOT / "docs" / page).read_text()
        steps = re.findall(r"(?:`([\w.]+)`:\n\n)?```(\w+)\n(.*?)```", text, re.S)
        paths = {"PATH": f"{ROOT / 'bin'}:{os.environ['PATH']}"}
        said, own = "", None
        for name, kind, text in steps:
            if kind == "sh":
                command = ["sh", "-euc", text]
                done = subprocess.run(command, cwd=self.work, env=os.environ | paths, capture_output=True, text=True)
                self.assertEqual(done.returncode, 0, text + done.stdout + done.stderr)
                said += done.stdout
            elif kind != "text":
                own = own if not name else self.work / name
                before = own.read_text() + "\n" if own.exists() else ""
                own.write_text(before + text)
        return said, [text for _, kind, text in steps if kind == "text"]

    def told(self, line):
        return re.sub(r" \(.* s\)$|\d+ bytes", "", line).strip()

    def test_pages(self):
        said, shown = self.follow("start.md")
        for line in ("42\n", "sum: proved", "largest: proved", "sum contains exactly"):
            self.assertIn(line, said)
        self.assertEqual({p.suffix for p in self.work.iterdir()}, {".pel", ".peli", ""})
        whole = (self.work / "largest.pel").read_text()
        (self.work / "wrong.pel").write_text(whole.replace("xs[i] > xs", "xs[i] < xs"))
        said += self.pel("check", "wrong.pel", status=1)
        told = {self.told(line) for line in said.split("\n")}
        self.assertEqual(len(shown), 3)
        for line in "".join(shown).split("\n"):
            if line.strip() != "...":
                self.assertIn(self.told(line), told)
        whole = (self.work / "sum.pel").read_text()
        (self.work / "sum.pel").write_text(whole.replace(" || value > MOST - total", ""))
        self.assertIn("line 17: cannot prove addition", self.pel("check", "sum.pel", status=1))
        said, _ = self.follow("library.md")
        self.assertEqual(re.findall(r"^1$", said, re.M), ["1", "1"])

    def test_tutorial(self):
        said, shown = self.follow("tutorial.md")
        self.assertIn("50656c", said)
        whole = (self.work / "hex.pel").read_text()
        for old, new, name, line in (
            ("requires 2 * s.len() <= out", "requires s.len() <= out", "encode", "line 14: cannot prove access (i * 2 < out.len())"),
            ("DIGITS[s[i] / 16];", "DIGITS[s[i] / 17];", "encode", "cannot prove invariant"),
            ("text.len() == 131072", "text.len() == 65536", "hex", "cannot prove precondition"),
            ("ensures result == value(c), ", "ensures ", "decode", "cannot prove invariant"),
            ('abcdef"', 'abcdfe"', "there_and_back", "not proved"),
            ("ensures forall j in 0..s.len(): result == true ==>", "ensures result == true, forall j in 0..s.len():", "there_and_back", "line 76: cannot prove postcondition (good == 1)"),
        ):
            with self.subTest(change=new):
                self.assertEqual(whole.count(old), 1)
                (self.work / "wrong.pel").write_text(whole.replace(old, new))
                text = self.pel("check", "wrong.pel", name, status=1)
                self.assertIn(line, text)
                said += text
        told = {self.told(line) for line in said.split("\n")}
        for line in "".join(shown).split("\n"):
            self.assertIn(self.told(line), told)
        small = whole.replace("text.len() == 131072", "text.len() == 65536")
        (self.work / "small.pel").write_text(small)
        (self.work / "zeros").write_bytes(bytes(40000))
        sizes = []
        for checks in ("--checks", "--checks-needed"):
            self.pel("build", "small.pel", checks)
            sizes.append((self.work / "small").stat().st_size)
            with (self.work / "zeros").open("rb") as zeros:
                done = subprocess.run([self.work / "small"], stdin=zeros, capture_output=True)
            with self.subTest(checks=checks):
                self.assertEqual(done.returncode, 134)
                self.assertIn(b"line 27: the precondition in line 7 is false", done.stderr)
        self.assertLessEqual(sizes[1], sizes[0])

    def test_table(self):
        said, _ = self.follow("table.md")
        self.assertEqual(re.findall(r"^(\w+): proved", said, re.M), ["find", "put", "put_then_find"])
        whole = (self.work / "table.pel").read_text()
        head, _, put = whole.partition("pub fn put(")
        for old, new, line in (
            ("if t[i] == 0 {", "if t[i] == 1 {", "cannot prove precondition"),
            ("if i == t.len() { i = 0; }", "if i == t.len() { i = 1; }", "cannot prove invariant"),
            ("  t[i] = k;", "  t[i] = k + 1;", "cannot prove addition"),
            ("            forall j in 0..t.len(): stays(before, t, i, j);\n", "", "seated(t, j) == true"),
        ):
            with self.subTest(change=new):
                self.assertEqual(put.count(old), 1)
                (self.work / "wrong.pel").write_text(f"{head}pub fn put({put.replace(old, new)}")
                self.assertIn(line, self.pel("check", "wrong.pel", "put", status=1))

    def test_rust(self):
        (block,) = re.findall(r"```pel\n(.*?)```", (ROOT / "docs/rust.md").read_text(), re.S)
        (self.work / "count.pel").write_text(block)
        self.pel("check", "count.pel")
        for line in ("for b in s { }", "for i in 0..=9 { }", "let a = if n == 0 { 1 } else { 2 };", "let a = 0xff;", "let a = 1_000;", "let f = |x| x;"):
            with self.subTest(line=line):
                (self.work / "count.pel").write_text(block.replace("    return n;", f"    {line}\n    return n;"))
                self.assertIn("expected", self.pel("check", "count.pel", status=1))

    def test_reader_that_leaves(self):
        (self.work / "f.pel").write_text("pub fn f(a: usize) -> usize { return a; }\n")
        for command in (["check", "f.pel"], ["--help"]):
            read, write = os.pipe()
            os.close(read)
            done = subprocess.run([ROOT / "bin/pel", *command], cwd=self.work, stdout=write, stderr=subprocess.PIPE)
            os.close(write)
            self.assertEqual((done.returncode, done.stderr), (141, b""))

    def test_private_function(self):
        text = (
            "fn half(a: usize) -> usize\n    ensures result == a / 2\n{\n    return a / 2;\n}\n\n"
            "pub fn twice(a: usize) -> usize\n    ensures result <= a\n{\n    return half(a) * 2;\n}\n"
        )
        (self.work / "f.pel").write_text(text)
        told = self.pel("check", "f.pel", "half")
        self.assertIn("half: proved", told)
        self.assertIn("no claim names it", told)
        self.assertIn("'half' is private", self.pel("check", "f.pel", "half", "--out", "o", status=1))
        self.assertIn("no function 'third'", self.pel("check", "f.pel", "third", status=1))
        (self.work / "f.pel").write_text(text.replace("return a / 2;", "return a / 3;"))
        told = self.pel("check", "f.pel", status=1)
        self.assertIn("line 4: cannot prove postcondition", told)
        self.assertIn("work on it alone: pel check f.pel half", told)
        self.assertNotIn("work on it alone", self.pel("check", "f.pel", "half", status=1))
        (self.work / "f.pel").write_text(text.replace("result <= a", "result < a"))
        self.assertNotIn("work on it alone", self.pel("check", "f.pel", "twice", status=1))

    def test_unneeded(self):
        text = (
            "lemma more(a: usize, b: usize)\n    requires a <= b, b < 100\n    ensures a <= b + 1\n{}\n\n"
            "lemma idle(a: usize)\n    ensures a <= a\n{}\n\n"
            "fn half(a: usize) -> usize\n    requires a < 1000\n    ensures result == a / 2, result <= a\n{\n    return a / 2;\n}\n\n"
            "pub fn sum(s: &[u8]) -> usize\n    requires s.len() < 1000\n    ensures result <= s.len() * 255\n{\n"
            "    let mut n = 0;\n    for i in 0..s.len()\n        invariant n <= i * 255, n <= 255 * i, n <= 255000\n    {\n"
            "        assert i < s.len();\n        n = n + s[i];\n    }\n    if n < 1000 {\n        more(1, 2);\n        n = n - half(n);\n    }\n    return n;\n}\n"
        )
        path = self.work / "f.pel"
        path.write_text(text)
        (self.work / "tmp").mkdir()
        env = os.environ | {"TMPDIR": str(self.work / "tmp")}
        command = [ROOT / "bin/pel", "check", "f.pel", "--unneeded", "--seconds", "120"]
        done = subprocess.run([*command, "--json"], cwd=self.work, env=env, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stderr)
        told = json.loads(done.stdout)
        self.assertTrue(told["finished"])
        self.assertEqual(told["pieces"], told["tried"])
        self.assertEqual(told["claims"], [{"line": text[: text.index("pub fn sum")].count("\n") + 1, "function": "sum", "requires": 1, "ensures": 1}])
        self.assertEqual(([row["text"] for row in told["alone"]], told["unused_lemmas"]), (["result <= a", "n <= 255000"], ["idle"]))
        found = [row["text"] for row in told["unneeded"]]
        self.assertIn("assert i < s.len();", found)
        self.assertIn("more(1, 2);", found)
        self.assertIn("b < 100", found)
        self.assertLessEqual({"n <= i * 255", "n <= 255 * i"}, set(found))
        self.assertNotIn("s.len() < 1000", found)
        self.assertNotIn("result <= s.len() * 255", found)
        self.assertEqual(path.read_text(), text)
        self.assertEqual(list((self.work / "tmp").iterdir()), [])
        lines = text.split("\n")
        for row in told["unneeded"]:
            self.assertIn(row["text"], lines[row["line"] - 1])
        source = unneeded.Source(text)
        gone = [p for p in source.pieces if source.told(p) in found]
        self.assertEqual(len(gone), len(found))
        (self.work / "less.pel").write_text(source.without(gone))
        self.assertIn("sum: proved", self.pel("check", "less.pel"))
        said = self.pel("check", "f.pel", "--unneeded")
        self.assertTrue(said.startswith("kept as the claim: sum, 1 requires, 1 ensures\n"), said)
        self.assertIn("no function uses these lemmas: idle", said)
        self.assertIn("2 more may not be needed. Each one alone can go, but not together with the others:", said)
        self.assertNotIn("stopped after", said)
        self.assertIn("the file is not changed", said)
        path.write_text(text.replace("result <= s.len() * 255", "result <= s.len() * 254"))
        self.assertIn("'sum' is not proved", self.pel("check", "f.pel", "--unneeded", status=1))
        path.write_text(text)
        self.assertIn("give it more with --seconds", self.pel("check", "f.pel", "--unneeded", "--seconds", "0", status=1))
        self.assertIn("looks at the whole file", self.pel("check", "f.pel", "sum", "--unneeded", status=1))
        path.write_text("fn f(a: usize) -> usize { assert a <= a; return a; }\n")
        bare = self.pel("check", "f.pel", "--unneeded")
        self.assertTrue(bare.startswith("nothing to keep as the claim: "), bare)
        self.assertIn("line 1, f: assert a <= a;", bare)

    def test_help_that_goes_together(self):
        search = unneeded.Search.__new__(unneeded.Search)
        search.gone, search.deadline, asked = [], float("inf"), []

        def settle(pieces, more=0):
            asked.append(pieces)
            held = not {1, 5} <= set(pieces)
            search.gone = pieces if held else search.gone
            return held

        search.settle = settle
        search.gather([[1, 2], [], [3], [5], [6]])
        self.assertEqual(search.gone, [1, 2, 3, 6])
        self.assertEqual(asked[0], [1, 2, 3, 5, 6])

    def test_pieces_of_help(self):
        text = (
            "enum M { A, B }\nstruct S { m: M, n: usize }\n"
            "spec fn f(a: usize) -> usize { if a == 0 { 0 } else { 1 } }\n"
            "inline fn g(a: usize) -> usize requires a < 9, a < 10 { assert a < 11; return a; }\n"
            "fn h(s: &[u8], c: u8) -> usize\n    requires c == b',', s.len() < 9 // no, not here\n"
            "    ensures result <= 9, forall j in 0..2: if c == 1 { j < 3 } else { j < 4 }, result < 10\n{\n"
            "    snapshot t = s;\n    return g(1);\n}\npub fn k(s: &[u8]) -> usize { return h(s, 1); }\n"
        )
        alone = unneeded.Source(text[: text.index("pub fn k")])
        self.assertEqual((alone.goals, [p.kind for p in alone.pieces]), (["h"], ["requires", "requires", "assert", "snapshot"]))
        self.assertEqual([(i.name, held) for i, held in alone.claims()], [("h", {"requires": 2, "ensures": 3})])
        source = unneeded.Source(text)
        self.assertEqual((source.goals, list(source.claims())), (["k"], []))
        found = [(p.kind, source.told(p)) for p in source.pieces]
        self.assertEqual(
            found,
            [
                ("requires", "a < 9"),
                ("requires", "a < 10"),
                ("assert", "assert a < 11;"),
                ("requires", "c == b','"),
                ("requires", "s.len() < 9"),
                ("ensures", "result <= 9"),
                ("ensures", "forall j in 0..2: if c == 1 { j < 3 } else { j < 4 }"),
                ("ensures", "result < 10"),
                ("snapshot", "snapshot t = s;"),
            ],
        )
        self.assertEqual(source.without([]), text)
        room = (
            "fn f(s: &[u8]) -> usize\n    requires s.len() < 9\n    stack 64\n{\n    let mut stack = 1;\n"
            "    while stack < 9\n        invariant s.len() * 1 == stack * 64 + 1, s.len() < stack,\n            stack < 9\n"
            "    { stack = stack + 1; }\n    return stack;\n}\n"
        )
        loop = [p for p in unneeded.Source(room).pieces if p.kind == "invariant"]
        self.assertEqual([unneeded.Source(room).told(p) for p in loop], ["s.len() * 1 == stack * 64 + 1", "s.len() < stack", "stack < 9"])
        self.assertNotRegex(unneeded.Source(room).without(unneeded.Source(room).pieces[-3:]), "invariant|, *$")
        for n, left in ((3, "requires s.len() < 9"), (4, "requires c == b','"), (6, "ensures result <= 9, result < 10")):
            self.assertIn(left, source.without([source.pieces[n]]))
        self.assertNotIn("ensures", source.without(source.pieces[5:8]))
        self.assertNotIn("requires", source.without([source.pieces[n] for n in (0, 1, 3, 4)]))

    def test_limits(self):
        def words(n, value="usize"):
            return ", ".join(f"a{k}: {value}" for k in range(n))

        wide = "pub fn f({}) -> usize {{ return a0; }}\n"
        spec = "spec fn g({}) -> usize {{ a0 }}\npub fn f(a: usize) -> usize ensures result == g({}) {{ return a; }}\n"
        for fine, text in (
            (True, wide.format(words(20))),
            (False, wide.format(words(21))),
            (True, spec.format(words(16), ", ".join("a" * 16))),
            (False, spec.format(words(17), ", ".join("a" * 17))),
        ):
            with self.subTest(text=text[:20], fine=fine):
                (self.work / "f.pel").write_text(text)
                told = self.pel("check", "f.pel", status=not fine)
                self.assertIn("f: proved" if fine else "too many", told)

    def test_header_of_structs(self):
        text = (
            "enum Side { Left, Right }\nstruct Range { start: usize, size: i32 }\nstruct Node { a: u32, b: u16, c: u8 }\n"
            "spec fn twice(n: usize) -> usize { 2 * n }\n"
            "pub fn part(s: &[u8], n: &[Node], r: Range, side: Side, k: i8) -> Range\n"
            "    requires r.start < 1000 ensures result.start == twice(r.start)\n"
            "{ return Range { start: r.start + r.start, size: r.size }; }\n"
            "pub fn sided(side: Side) -> (Side, u16) { return (side, 7); }\n"
        )
        (self.work / "r.pel").write_text(text)
        for name in ("part", "sided"):
            self.pel("build", "--library", "r.pel", name)
        self.assertIn("spec fn twice(n: usize) -> usize { 2 * n }", (self.work / "part.h").read_text())
        self.assertIn("spec fn twice(n: usize) -> usize { 2 * n }", self.pel("check", "r.pel", "part"))
        (self.work / "main.c").write_text(
            '#include "part.h"\n#include "sided.h"\nint main(void) {\n    struct Node n[1] = {{0}};\n'
            "    struct part_result p = part((const uint8_t *)\"abc\", 3, n, 1, 2, -5, Side_Left, 3);\n"
            "    struct sided_result q = sided(Side_Right);\n"
            "    return !(p.start == 4 && p.size == -5 && q.first == Side_Right && q.second == 7 && sizeof n == 8);\n}\n"
        )
        command = ["cc", "-Wall", "-Werror", "main.c", "part.o", "sided.o", "-o", "main"]
        subprocess.run(command, cwd=self.work, check=True)
        self.assertEqual(subprocess.run([self.work / "main"]).returncode, 0)

    def test_reference(self):
        text = (ROOT / "docs/reference.md").read_text()
        blocks = [b for b in re.findall(r"```pel\n(.*?)```", text, re.S) if "\npub fn " in "\n" + b and "\n}\n" in b]
        self.assertGreater(len(blocks), 1)
        for block in blocks:
            with self.subTest(block=block[:60]):
                (self.work / "block.pel").write_text(block)
                self.pel("check", "block.pel")

    def test_links(self):
        def headings(path):
            text = re.sub(r"```.*?```", "", path.read_text(), flags=re.S)
            for name in re.findall(r"^#+ (.*)$", text, re.M):
                yield re.sub(r"[^\w\- ]", "", name.lower()).replace(" ", "-")

        pages = [p for p in ROOT.glob("*.md")] + [p for d in ("docs", "core", "prover") for p in (ROOT / d).rglob("*.md")]
        self.assertGreater(len(pages), 20)
        for page in pages:
            text = re.sub(r"```.*?```", "", page.read_text(), flags=re.S)
            for link in re.findall(r"\]\(([^)\s]+)\)", text):
                if re.match(r"[a-z]+:", link):
                    continue
                path, _, place = link.partition("#")
                target = page.parent / path if path else page
                with self.subTest(page=page.name, link=link):
                    self.assertTrue(target.exists())
                    if place:
                        self.assertIn(place, headings(target))

    def test_every_contract_has_words(self):
        sys.path.insert(0, str(CORE))
        import contract

        text = "fn half(s: &[u8], a: usize) -> usize\n    requires a <= s.len()\n    example s.len() == 4, a == 2\n    ensures result <= s.len()\n{ return a; }"
        found = contract.functions(text)["half"]
        self.assertEqual((found.requires, found.ensures), (["a <= s.len()"], ["result <= s.len()"]))
        for path in [*EXAMPLES.glob("*.pel"), *(CORE / "lib").glob("*.pel")]:
            with self.subTest(name=path.name):
                text = path.read_text()
                found = contract.functions(text)
                public = re.findall(r"^pub fn (\w+)", text, re.M)
                self.assertEqual(list(found), public or list(found)[:1])
                for each in found.values():
                    self.assertIn("Not said", each.told())


if __name__ == "__main__":
    switches.begin(BIN, verify.shared_cache())
    unittest.main()
